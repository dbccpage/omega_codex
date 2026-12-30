import Gln.GaussianModel.AllRanks.Chain.Forms
import Mathlib.Algebra.Module.ZLattice.Basic

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Matrix Real

variable {n j j' : ℕ} {N : Window}

@[ext] structure FramedBall (n : ℕ) (N : Window) (j : ℕ) extends BallForms n j where
  tors : AddSubgroup (N.Cell n)
  cell : Matrix (Fin n) (Fin j) (ZMod N.size)

namespace FramedBall

variable (f : FramedBall n N j) (f' : FramedBall n N j')

abbrev Atom := (Fin j → ℤ) × f.tors

def coord : f.Atom →+ Fin j → ℝ := .mk' (fun a i => a.1 i / N.den) fun a b => by ext; simp [add_div]

def addr : f.Atom →+ N.Point n := .mk' (fun a => (f.pos (f.coord a), f.cell *ᵥ (fun i => a.1 i) + a.2.1)) fun a b =>
  Prod.ext (by simp) (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, ← Pi.add_def, mulVec_add, AddSubgroup.coe_add]; abel)

@[simp] theorem coord_apply (a : f.Atom) (i) : f.coord a i = a.1 i / N.den := rfl
@[simp] theorem addr_fst (a : f.Atom) : (f.addr a).1 = f.pos (f.coord a) := rfl
@[simp] theorem addr_snd (a : f.Atom) : (f.addr a).2 = f.cell *ᵥ (fun i => a.1 i) + a.2.1 := rfl

def Iso : Prop := f'.q' = f.q' ∧ ∃ e : f'.Atom ≃+ f.Atom, ∀ a, f.addr (e a) = f'.addr a ∧ f.quad (f.coord (e a)) = f'.quad (f'.coord a)

variable {f f'} in
theorem Iso.symm (h : f.Iso f') : f'.Iso f :=
  have ⟨q, e, h⟩ := h; ⟨q.symm, e.symm, fun a => by simpa only [e.apply_symm_apply, eq_comm] using h (e.symm a)⟩

variable (n N) in
instance setoid : Setoid (Σ j, FramedBall n N j) := ⟨fun a b => a.2.Iso b.2, fun _ => ⟨rfl, .refl _, fun _ => ⟨rfl, rfl⟩⟩, Iso.symm,
  fun ⟨q, e, h⟩ ⟨r, d, k⟩ => ⟨r.trans q, d.trans e, fun a => ⟨(h _).1.trans (k a).1, (h _).2.trans (k a).2⟩⟩⟩

def act (h : GL (Fin n) ℝ) (k : GL (Fin n) (ZMod N.size)) : FramedBall n N j :=
  ⟨f.toBallForms.act h, f.tors.map k.1.mulVecLin.toAddMonoidHom, k.1 * f.cell⟩

variable {f f'}

theorem fst_map_eq (e : f'.Atom ≃+ f.Atom) (a : f'.Atom) : (e (a.1, 0)).1 = (e a).1 := by
  have : N.size • ((a.1, 0) : f'.Atom) = N.size • a := Prod.ext rfl (by ext; simp)
  exact smul_right_injective _ N.size_ne_zero (by simpa only [map_nsmul] using! congrArg (fun x => (e x).1) this)

def freeEquiv (e : f'.Atom ≃+ f.Atom) : (Fin j' → ℤ) ≃ₗ[ℤ] Fin j → ℤ := AddEquiv.toIntLinearEquiv
  ⟨⟨fun t => (e (t, 0)).1, fun t => (e.symm (t, 0)).1, fun t => (fst_map_eq e.symm _).trans (by simp), fun t => (fst_map_eq e _).trans (by simp)⟩,
    fun s t => by simpa using congrArg Prod.fst (e.map_add (s, 0) (t, 0))⟩

theorem Iso.rank_eq (h : f.Iso f') : j = j' := by simpa using (freeEquiv h.2.choose).finrank_eq.symm

theorem Iso.tors_le (h : f.Iso f') : f'.tors ≤ f.tors := fun a m => by
  obtain ⟨-, e, h⟩ := h
  have z : (e (0, ⟨a, m⟩)).1 = 0 := (fst_map_eq e _).symm.trans (congrArg Prod.fst e.map_zero)
  have := congrArg Prod.snd (h (0, ⟨a, m⟩)).1
  simp only [addr_snd, z, Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, mulVec_zero, zero_add] at this
  exact this ▸ SetLike.coe_mem _

theorem cast_mulVec {R : Type} [CommRing R] (γ : Matrix (Fin j) (Fin j') ℤ) (t : Fin j' → ℤ) :
    (fun i => ((γ *ᵥ t) i : R)) = γ.map (Int.cast : ℤ → R) *ᵥ fun i => t i := by ext; simp [mulVec, dotProduct]

theorem coord_eq_smul (a : f.Atom) : f.coord a = (N.den : ℝ)⁻¹ • fun i => (a.1 i : ℝ) := by ext; simp [div_eq_inv_mul]

theorem iso_iff_matrix {f f' : FramedBall n N j} : f.Iso f' ↔ f'.q' = f.q' ∧ f'.tors = f.tors ∧ ∃ γ : GL (Fin j) ℤ,
    f'.g = f.g * γ.1.map (Int.cast : ℤ → ℝ) ∧ f'.q = (γ.1.map (Int.cast : ℤ → ℝ))ᵀ * f.q * γ.1.map (Int.cast : ℤ → ℝ) ∧
      ∀ i, (f'.cell - f.cell * γ.1.map (Int.cast : ℤ → ZMod N.size)).col i ∈ f.tors := by
  have quad (A : Matrix (Fin j) (Fin j) ℝ) (t) : f.quad (A *ᵥ t) = t ⬝ᵥ (Aᵀ * f.q * A) *ᵥ t := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have co {a : f.Atom} {a' : f'.Atom} {γ : Matrix _ _ ℤ} (h : a.1 = γ *ᵥ a'.1) : f.coord a = γ.map (Int.cast : ℤ → ℝ) *ᵥ f'.coord a' := by
    rw [coord_eq_smul, coord_eq_smul, h, cast_mulVec, mulVec_smul]
  have d : (N.den : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NeZero.ne _)
  refine ⟨fun h => ⟨h.1, h.tors_le.antisymm h.symm.tors_le, ?_⟩, fun ⟨q', T, γ, g, q, c⟩ => ⟨q', ?_⟩⟩
  · obtain ⟨-, e, h⟩ := h
    obtain ⟨γ, k⟩ : ∃ γ : GL (Fin j) ℤ, ∀ a, (e a).1 = γ.1 *ᵥ a.1 :=
      ⟨⟨LinearMap.toMatrix' (freeEquiv e).toLinearMap, LinearMap.toMatrix' (freeEquiv e).symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp],
        by simp [← LinearMap.toMatrix'_comp]⟩, fun a => by rw [LinearMap.toMatrix'_mulVec]; exact (fst_map_eq e a).symm⟩
    have one {R : Type} [CommRing R] (i : Fin j) : (fun k => ((Pi.single i 1 : Fin j → ℤ) k : R)) = Pi.single i 1 := by ext; simp [Pi.single_apply]
    refine ⟨γ, ext_of_mulVec_single fun i => ?_, BallForms.eq_of_form_eq f'.q_nonneg.1 ?_ fun t => ?_, fun i => ?_⟩
    · have := congrArg (·.1.ofLp) (h (Pi.single i 1, 0)).1
      simp only [addr_fst, BallForms.pos_apply, co (k _)] at this
      rw [mulVec_mulVec, coord_eq_smul, one, mulVec_smul, mulVec_smul] at this
      exact smul_right_injective _ d this.symm
    · simpa using isHermitian_conjTranspose_mul_mul (γ.1.map (Int.cast : ℤ → ℝ)) f.q_nonneg.1
    · have := (h (t, 0)).2
      rw [co (k _), quad, coord_eq_smul] at this
      simpa only [BallForms.quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_right_inj' d] using this.symm
    · have := congrArg Prod.snd (h (Pi.single i 1, 0)).1
      rw [addr_snd, addr_snd, k, cast_mulVec, one, AddSubgroup.coe_zero, add_zero, mulVec_mulVec] at this
      rw [← mulVec_single_one, sub_mulVec, ← this, add_sub_cancel_left]; exact SetLike.coe_mem _
  set D := f'.cell - f.cell * γ.1.map (Int.cast : ℤ → ZMod N.size) with hD
  let δ : (Fin j → ℤ) →+ f.tors := .mk' (fun t => ∑ i, t i • ⟨_, c i⟩) fun s t => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hδ (t) : (δ t).1 = D *ᵥ fun i => t i := by ext; simp [δ, mulVec, dotProduct, mul_comm]
  let τ := AddEquiv.addSubgroupCongr T
  let e : f'.Atom ≃+ f.Atom := ⟨⟨fun a => (γ.1 *ᵥ a.1, τ a.2 + δ a.1), fun a => (γ⁻¹.1 *ᵥ a.1, τ.symm (a.2 - δ (γ⁻¹.1 *ᵥ a.1))),
    fun a => by simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, add_sub_cancel_right, AddEquiv.symm_apply_apply],
    fun a => by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec, AddEquiv.apply_symm_apply, sub_add_cancel]⟩,
    fun a b => Prod.ext (mulVec_add γ.1 a.1 b.1) ((congrArg₂ (· + ·) (τ.map_add a.2 b.2) (δ.map_add a.1 b.1)).trans (add_add_add_comm ..))⟩
  refine ⟨e, fun a => ?_⟩
  have k : (e a).1 = γ.1 *ᵥ a.1 := rfl
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · simp only [addr_fst, BallForms.pos_apply, co k, g, mulVec_mulVec]
  · rw [addr_snd, addr_snd, k, cast_mulVec, show (e a).2.1 = a.2.1 + δ a.1 from rfl, hδ, hD, sub_mulVec, mulVec_mulVec]; abel
  · rw [co k, quad, ← q]; rfl

theorem Iso.range_eq (h : f.Iso f') : f.addr.range = f'.addr.range := by
  obtain ⟨-, e, h⟩ := h
  ext x; simp only [AddMonoidHom.mem_range, e.surjective.exists, (h _).1]

theorem Iso.sharp (h : f.Iso f') (s : f.q = 0 ∧ f.q' = 0) : f'.q = 0 ∧ f'.q' = 0 := by
  obtain rfl := h.rank_eq
  obtain ⟨a, -, γ, -, b, -⟩ := iso_iff_matrix.1 h
  simp [a, b, s]

theorem Iso.det_eq (h : f.Iso f') : f.block.det = f'.block.det := by
  obtain rfl := h.rank_eq
  obtain ⟨a, -, γ, g, b, -⟩ := iso_iff_matrix.1 h
  let D := fromBlocks (γ.1.map (Int.cast : ℤ → ℝ)) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)
  have e : f'.block = Dᵀ * f.block * D := by simp [D, BallForms.block, fromBlocks_transpose, fromBlocks_multiply, a, g, b]
  have d : D.det = γ.1.det := by simp [D, Int.cast_det]
  rw [e, det_mul, det_mul, det_transpose, d]
  obtain u | u := Int.isUnit_iff.1 (isUnits_det_units γ) <;> simp [u]

theorem Iso.act (i : f.Iso f') (h k) : (f.act h k).Iso (f'.act h k) := by
  obtain rfl := i.rank_eq
  obtain ⟨a, T, γ, g, b, c⟩ := iso_iff_matrix.1 i
  refine iso_iff_matrix.2 ⟨by simp [FramedBall.act, BallForms.act, a], by simp [FramedBall.act, T], γ,
    by simp [FramedBall.act, BallForms.act, g, Matrix.mul_assoc], b, fun i => ⟨_, c i, ?_⟩⟩
  change _ = (k.1 * f'.cell - k.1 * f.cell * γ.1.map (Int.cast : ℤ → ZMod N.size)).col i
  rw [Matrix.mul_assoc, ← Matrix.mul_sub]; rfl

end FramedBall

def AtomicBall (n : ℕ) (N : Window) := Quotient (FramedBall.setoid n N)

def FramedBall.ball (f : FramedBall n N j) : AtomicBall n N := Quotient.mk _ ⟨j, f⟩

namespace FramedBall

theorem ball_eq_iff {f : FramedBall n N j} {f' : FramedBall n N j'} : f.ball = f'.ball ↔ f.Iso f' := Quotient.eq

theorem ball_eq_iff_matrix {f f' : FramedBall n N j} : f.ball = f'.ball ↔ f'.q' = f.q' ∧ f'.tors = f.tors ∧ ∃ γ : GL (Fin j) ℤ,
    f'.g = f.g * γ.1.map (Int.cast : ℤ → ℝ) ∧ f'.q = (γ.1.map (Int.cast : ℤ → ℝ))ᵀ * f.q * γ.1.map (Int.cast : ℤ → ℝ) ∧
      ∀ i, (f'.cell - f.cell * γ.1.map (Int.cast : ℤ → ZMod N.size)).col i ∈ f.tors := ball_eq_iff.trans iso_iff_matrix

end FramedBall

namespace AtomicBall

open FramedBall

variable (B : AtomicBall n N) {B' : AtomicBall n N} (f : FramedBall n N j)

theorem exists_frame : ∃ j, ∃ f : FramedBall n N j, f.ball = B := Quotient.inductionOn B fun a => ⟨a.1, a.2, rfl⟩

instance instZero : Zero (AtomicBall n N) :=
  ⟨FramedBall.ball (j := 0) ⟨⟨0, 0, 0, n.zero_le, .zero, .zero, (BallForms.posDef_add_gram_iff .zero).2 fun _ _ _ => Subsingleton.elim _ _⟩, ⊥, 0⟩⟩

def rank : ℕ := Quotient.liftOn B (·.1) fun _ _ => Iso.rank_eq

def q' : Matrix (Fin n) (Fin n) ℝ := Quotient.liftOn B (·.2.q') fun _ _ h => h.1.symm

def tors : AddSubgroup (N.Cell n) := Quotient.liftOn B (·.2.tors) fun _ _ h => (Iso.tors_le h).antisymm' (Iso.symm h).tors_le

def points : AddSubgroup (N.Point n) := Quotient.liftOn B (·.2.addr.range) fun _ _ => Iso.range_eq

def IsSharp : Prop := Quotient.liftOn B (fun a => a.2.q = 0 ∧ a.2.q' = 0) fun _ _ h => propext ⟨Iso.sharp h, (Iso.symm h).sharp⟩

def theta (P : N.Point n → ℝ → ℝ) : ℝ := Quotient.liftOn B (fun a => ∑' t, P (a.2.addr t) (a.2.quad (a.2.coord t))) fun _ _ ⟨_, e, h⟩ =>
  (e.toEquiv.tsum_eq _).symm.trans (tsum_congr fun t => congrArg₂ P (h t).1 (h t).2)

def mass (φ : (Fin n → 𝔸) → ℝ) : ℝ := B.theta fun x b => exp (-π * b) * ∫ v, φ (N.point (x.1 + v, x.2)) ∂BallForms.gauss B.q'

def meanMass : ℝ := Quotient.liftOn B (fun a => Nat.card a.2.tors / √a.2.block.det) fun _ _ h => by
  simp only [Iso.det_eq h, (Iso.tors_le h).antisymm' (Iso.symm h).tors_le]

def act (h : GL (Fin n) ℝ) (k : GL (Fin n) (ZMod N.size)) : AtomicBall n N :=
  Quotient.liftOn B (fun a => (a.2.act h k).ball) fun _ _ i => FramedBall.ball_eq_iff.2 (Iso.act i h k)

@[simp] theorem rank_ball : f.ball.rank = j := rfl
@[simp] theorem q'_ball : f.ball.q' = f.q' := rfl
@[simp] theorem tors_ball : f.ball.tors = f.tors := rfl
@[simp] theorem points_ball : f.ball.points = f.addr.range := rfl
@[simp] theorem isSharp_ball : f.ball.IsSharp ↔ f.q = 0 ∧ f.q' = 0 := Iff.rfl
@[simp] theorem act_ball (h k) : f.ball.act h k = (f.act h k).ball := rfl
@[simp] theorem rank_zero : (0 : AtomicBall n N).rank = 0 := rfl
theorem theta_ball (P) : f.ball.theta P = ∑' t, P (f.addr t) (f.quad (f.coord t)) := rfl
theorem mass_ball (φ) : f.ball.mass φ = ∑' t, f.m (f.coord t) fun u => φ (N.point (u, (f.addr t).2)) := rfl
theorem meanMass_ball : f.ball.meanMass = Nat.card f.tors / √f.block.det := rfl

open Classical in
def sharp (L : AddSubgroup (N.Point n)) : AtomicBall n N := if h : ∃ B : AtomicBall n N, B.IsSharp ∧ B.points = L then h.choose else 0

theorem isSharp_sharp (L : AddSubgroup (N.Point n)) : (sharp L).IsSharp := by unfold sharp; split_ifs with h; exacts [h.choose_spec.1, ⟨rfl, rfl⟩]

theorem exists_isSharp {L : AddSubgroup (N.Point n)} (h : ∀ R : ℝ, {x | x ∈ L ∧ ‖x.1‖ ≤ R}.Finite) : ∃ B : AtomicBall n N, B.IsSharp ∧ B.points = L := by
  let Λ := (L.map (AddMonoidHom.fst _ _)).toIntSubmodule
  have disc : DiscreteTopology Λ := discreteTopology_iff_isOpen_singleton_zero.2 <| isOpen_singleton_of_finite_mem_nhds 0 (Metric.closedBall_mem_nhds 0 one_pos) <|
    (((h 1).image Prod.fst).preimage Subtype.val_injective.injOn).subset fun ⟨_, x, m, e⟩ l => ⟨x, ⟨m, by subst e; simpa using l⟩, e⟩
  obtain ⟨j, b⟩ : Σ j, Module.Basis (Fin j) ℤ Λ := ⟨_, Module.finBasis ℤ Λ⟩
  have sp : Submodule.span ℤ (Set.range fun i => (b i).1) = Λ := by
    rw [Set.range_comp' Subtype.val b]; exact (Submodule.span_image Λ.subtype).trans (by simp)
  have li : LinearIndependent ℝ fun i => (b i).1 := by
    rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete (by rwa [sp]), Set.finrank, sp, Module.finrank_eq_card_basis b]
  choose x m e using fun i => (b i).2
  simp only [← e, AddMonoidHom.coe_fst] at li sp
  have d : (N.den : ℝ) ≠ 0 := NeZero.ne _
  let f : FramedBall n N j := ⟨⟨.of fun k i => N.den * (x i).1 k, 0, 0, by simpa using li.fintype_card_le_finrank, .zero, .zero,
    (BallForms.posDef_add_gram_iff .zero).2 fun t _ z => funext <| Fintype.linearIndependent_iff.1 li t <| by
      ext k; simpa [mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, d, mul_comm (t _)] using congrFun z k⟩, L.comap (AddMonoidHom.inr _ _), .of fun k i => (x i).2 k⟩
  have addr (a : f.Atom) : f.addr a = ∑ i, a.1 i • x i + (0, a.2.1) := by
    ext k
    · simp [BallForms.pos_apply, f, mulVec, dotProduct, Prod.fst_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    · simp [f, mulVec, dotProduct, Prod.snd_sum, mul_comm]
  have mem (t : Fin j → ℤ) : ∑ i, t i • x i ∈ L := sum_mem fun i _ => zsmul_mem (m i) _
  refine ⟨f.ball, ⟨rfl, rfl⟩, le_antisymm ?_ fun y l => ?_⟩
  · rintro _ ⟨a, rfl⟩; rw [addr]; exact add_mem (mem _) a.2.2
  obtain ⟨t, s⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (sp.ge ⟨y, l, rfl⟩)
  have z : (0, (y - ∑ i, t i • x i).2) = y - ∑ i, t i • x i := Prod.ext (by simp [Prod.fst_sum, s]) rfl
  exact ⟨(t, ⟨(y - ∑ i, t i • x i).2, show (0, _) ∈ L from z.symm ▸ sub_mem l (mem t)⟩), (addr _).trans ((congrArg (_ + ·) z).trans (add_sub_cancel _ _))⟩

theorem points_sharp {L : AddSubgroup (N.Point n)} (h : ∀ R : ℝ, {x | x ∈ L ∧ ‖x.1‖ ≤ R}.Finite) : (sharp L).points = L := by
  rw [sharp, dite_eq_left (exists_isSharp h)]; exact (exists_isSharp h).choose_spec.2

variable {B}

theorem IsSharp.injective_pos {f : FramedBall n N j} (h : f.ball.IsSharp) : Function.Injective f.pos :=
  (injective_iff_map_eq_zero _).2 fun t z => f.eq_zero_of_quad (by simp [BallForms.quad, ((isSharp_ball f).1 h).1]) (congrArg WithLp.ofLp z)

theorem IsSharp.injective {f : FramedBall n N j} (h : f.ball.IsSharp) : Function.Injective f.addr := (injective_iff_map_eq_zero _).2 fun a z => by
  have e : a.1 = 0 := funext fun i => by
    simpa [NeZero.ne N.den] using congrFun (h.injective_pos ((congrArg Prod.fst z).trans f.pos.map_zero.symm)) i
  exact Prod.ext e (by simpa [e, ← Pi.zero_def] using congrArg Prod.snd z)

theorem IsSharp.eq_of_points (h : B.IsSharp) (h' : B'.IsSharp) (e : B.points = B'.points) : B = B' := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain ⟨j', f', rfl⟩ := B'.exists_frame
  refine FramedBall.ball_eq_iff.2 ⟨h'.2.trans h.2.symm,
    ((AddMonoidHom.ofInjective h'.injective).trans (.addSubgroupCongr e.symm)).trans (AddMonoidHom.ofInjective h.injective).symm, fun a => ⟨?_, ?_⟩⟩
  · exact AddMonoidHom.apply_ofInjective_symm h.injective _
  · simp [BallForms.quad, ((isSharp_ball f).1 h).1, ((isSharp_ball f').1 h').1]

theorem IsSharp.sharp_points (h : B.IsSharp) : sharp B.points = B := by
  have e : ∃ B' : AtomicBall n N, B'.IsSharp ∧ B'.points = B.points := ⟨B, h, rfl⟩
  rw [sharp, dite_eq_left e]; exact e.choose_spec.1.eq_of_points h e.choose_spec.2

theorem IsSharp.theta_eq (h : B.IsSharp) (P) : B.theta P = ∑' x : B.points, P x 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine (tsum_congr fun t => ?_).trans ((AddMonoidHom.ofInjective h.injective).toEquiv.tsum_eq fun x => P x 0)
  exact congrArg (P _) (by simp [BallForms.quad, ((isSharp_ball f).1 h).1])

theorem IsSharp.mass_eq (h : B.IsSharp) (φ) : B.mass φ = ∑' x : B.points, φ (N.point x) := by
  have : B.q' = 0 := by obtain ⟨j, f, rfl⟩ := B.exists_frame; exact h.2
  simp [mass, h.theta_eq, this]

theorem IsSharp.rank_eq (h : B.IsSharp) : B.rank = Module.finrank ℝ (Submodule.span ℝ (Prod.fst '' (B.points : Set (N.Point n)))) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  suffices Submodule.span ℝ (Prod.fst '' (f.ball.points : Set (N.Point n))) = LinearMap.range f.pos by
    rw [this, LinearMap.finrank_range_of_inj h.injective_pos]; simp
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, rfl⟩
  rintro _ ⟨t, rfl⟩
  have : t = ∑ i, (t i * N.den) • f.coord (Pi.single i 1, 0) := by ext k; simp [Pi.single_apply, ite_div, NeZero.ne N.den]
  rw [this, map_sum]
  exact sum_mem fun i _ => map_smul f.pos _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)

end AtomicBall

end Grand
