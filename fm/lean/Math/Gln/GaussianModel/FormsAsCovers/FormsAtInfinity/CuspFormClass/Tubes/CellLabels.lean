import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.GaussianPlanarChains
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Thom
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.LatticeDoubleCosets

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology NumberField
open Grand (Chain BlurredBall BallForms 𝔸f HasField Fld)
open Grand.𝔸 Patch
open Grand.Limit (Divisors units)
open Matrix hiding vec
open Polar hiding Frame
open Tests.Global (Frame adelic look mark residue frames)
open Near.Copy (Unimodular toComplex)
open FormsAsCovers.Tube (view)

noncomputable section

variable {n k N : ℕ} {K : Complexify n k} {c : Chain n} {x y : Point k} {κ κ' : Matrix (Fin n) (Fin n) Zhat}

theorem same_label (lab : HasLabel K c κ x) (lab' : HasLabel K c κ' y)
    (s : Commute κ (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) (s' : Commute κ' (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) :
    ∃ γ, IsUnit γ ∧ κ' = κ * intOver K Zhat γ ∧ ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ y = rescale c d (move 1 (complex γ) x) := by
  have : CharZero 𝔸f := (algebraMap ℚ 𝔸f).charZero_iff (algebraMap ℚ 𝔸f).injective |>.1 inferInstance
  have inj : Function.Injective ((Int.castRingHom Zhat).mapMatrix (m := Fin n)) := Matrix.map_injective Int.cast_injective
  have key {κ κ' x y} {M : ℕ} (lab : HasLabel K c κ x) (lab' : HasLabel K c κ' y) (z : M ≠ 0) (cong : Cong M κ' κ)
      (s : Commute κ (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) (s' : Commute κ' (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) :
      ∃ γ, κ' = κ * intOver K Zhat (1 + M • γ) ∧ ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ y = rescale c d (move 1 (complex (1 + M • γ)) x) := by
    obtain ⟨u, rfl⟩ := lab.isUnit
    obtain ⟨X, rfl⟩ : ∃ X, κ' = u * (1 + M • X) := cong.elim fun X e => ⟨u⁻¹.1 * X, by rw [e, mul_add, mul_one, mul_smul_comm, u.mul_inv_cancel_left]⟩
    obtain ⟨b, hb, e, r⟩ := lab
    obtain ⟨b', hb', e', r'⟩ := lab'
    have m : b'.measure.map ((1 : GL (Fin n) Grand.𝔸).1 *ᵥ ·) = b.measure := by simpa using hb'.flow_measure_eq hb 0
    obtain ⟨Γ, F, G, Q⟩ := exists_matrix m
    have q := (Chain.Motion.exists_atom m).1
    have F := fin_matrix F
    simp only [map_one, Units.val_one, one_mul, transpose_one, mul_one, e, e', map_mul] at F G q
    have F := (u.isUnit.map Zhat.subtype.mapMatrix).mul_left_cancel F
    have M0 : (M : ℚ) ≠ 0 := by simpa
    obtain ⟨Δ, rfl⟩ : ∃ Δ, Γ = 1 + M • Δ := ⟨(M : ℚ)⁻¹ • (Γ - 1), by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ M0]; abel⟩
    simp only [map_add, map_one, map_nsmul, add_right_inj] at F
    obtain ⟨A, rfl, rfl⟩ := exists_integral (smul_right_injective _ M0 (by simpa only [Nat.cast_smul_eq_nsmul] using F))
    obtain ⟨γ, rfl⟩ := exists_of_commute K (A := A) (by
      have := (s.units_inv_left.mul_left s').sub_left (Commute.one_left _)
      rw [u.inv_mul_cancel_left, add_sub_cancel_left, ← map_nsmul] at this
      have := (rot_eq K ▸ this.of_map inj : Commute (M • A) K.rot).eq
      rw [smul_mul_assoc, mul_smul_comm] at this
      exact Matrix.ext fun i j => nsmul_right_injective z (congrFun₂ this i j))
    have eq : (1 + M • (Int.castRingHom ℚ).mapMatrix (toInt K γ)).map Rat.cast = toReal K (complex (1 + M • γ)) := by
      rw [← over_real, ← map_over K (Rat.castHom ℝ), map_add (intOver K ℚ), map_one, map_nsmul (intOver K ℚ)]; rfl
    rw [eq] at G Q
    refine ⟨γ, by rw [map_add, map_one, map_nsmul]; rfl, ?_⟩
    generalize complex (1 + M • γ) = γ at G Q
    obtain ⟨d, d1, eα⟩ := exists_phase (a := y.2.2) (b := x.2.2 ᵥ* γ) (K.e.surjective.forall.2 fun v => by
      rw [← r'.quad, ← dotProduct_mulVec, ← e_toReal, ← r.quad]
      show v ⬝ᵥ b'.q *ᵥ v = (_ *ᵥ v) ⬝ᵥ b.q *ᵥ _ *ᵥ v
      rw [← Q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose])
    obtain ⟨c, c1, ep⟩ := exists_phase (a := y.2.1) (b := x.2.1) fun v => by
      obtain ⟨ξ, h⟩ := (dotProductEquiv ℝ (Fin n)).surjective (Complex.reLm ∘ₗ (dotProductBilin ℝ ℝ).flip v ∘ₗ K.e.toLinearMap)
      have h (p) : ξ ⬝ᵥ K.e.symm p = (p ⬝ᵥ v).re := by simpa using LinearMap.congr_fun h (K.e.symm p)
      have := (r'.blur ξ).symm.trans (q ▸ r.blur ξ)
      simpa [h, Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    refine ⟨c, d, c1, d1, Prod.ext (show of y.1 = 1 * of x.1 * γ from ext_iff_mulVec.2 (K.e.surjective.forall.2 fun v => ?_)) (by simp [rescale, move, ← ep, ← eα])⟩
    rw [← r'.pos, ← G, one_mul, ← mulVec_mulVec, ← mulVec_mulVec, r.pos, e_toReal]
  obtain ⟨γ, e, rest⟩ := key lab lab' one_ne_zero ⟨κ' - κ, by simp⟩ s s'
  obtain ⟨δ, e', -⟩ := key lab' lab one_ne_zero ⟨κ - κ', by simp⟩ s' s
  refine ⟨_, .of_mul_eq_one (1 + 1 • δ) (ext_iff_mulVec.2 (K.f.surjective.forall.2 fun v => ?_)), e, rest⟩
  rw [e, mul_assoc, ← map_mul, eq_comm, lab.isUnit.mul_eq_left, ← map_one (intOver K Zhat)] at e'
  rw [← f_toInt, inj e', f_toInt]

theorem move_label (lab : HasLabel K c κ x) (f : Frame n) {a} (e : toReal K a = f.1) (γ : GL (Fin k) GaussianInt) :
    letI v := c.G ((adelic f)⁻¹ • Chain.origin n) / c.z
    HasLabel K (adelic f • c) (f.2.1 * κ * intOver K Zhat γ.1) (rescale v.exp (-v).exp (move a (complex γ.1) x)) :=
  lab.smul _ (γ.isUnit.map (intOver K ℚ)).unit ((f.2.isUnit.mul lab.isUnit).mul (γ.isUnit.map _)) (by rw [Tests.Cusp.realGL_adelic, e])
    ((map_over K _ _).trans (over_real K _)) (by rw [map_mul, map_mul, map_over, IsUnit.unit_spec, map_over]; rfl)

theorem exp_phase (a : ℝ) : ‖(a.exp * (-a).exp : ℂ)‖ = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp

@[simp] theorem move_one : move 1 1 x = x := by simp [move]

@[simp] theorem rescale_one : rescale 1 1 x = x := by simp [rescale]

theorem rescale_inv {c d : ℂ} (e : ‖c * d‖ = 1) : ‖c⁻¹ * d⁻¹‖ = 1 ∧ x = rescale c⁻¹ d⁻¹ (rescale c d x) := by
  obtain ⟨a, b⟩ : c ≠ 0 ∧ d ≠ 0 := mul_ne_zero_iff.1 fun z => by simp [z] at e
  exact ⟨by rw [← mul_inv, norm_inv, e, inv_one], by simp [rescale_rescale', a, b]⟩

variable [NeZero N]

theorem cong_residue : Cong N κ κ' ↔ (residue N).mapMatrix κ = (residue N).mapMatrix κ' := by
  refine cong_iff.trans (.trans (forall₂_congr fun i j =>
    ((Grand.Window.mk 1 N N (one_mul N) (NeZero.ne N)).residue_eq_zero (y := κ i j - κ' i j)).symm.trans ?_) Matrix.ext_iff)
  rw [map_sub, sub_eq_zero]; rfl

theorem cells_iff {b : BlurredBall n n} : HasCells b N (fun i => finite (Tube.diag (Pi.single i 1))) ↔ (residue N).mapMatrix b.gf = 1 := by
  rw [← map_one (residue N).mapMatrix, ← cong_residue, ← hasCells_iff]; congr! 2 with i
  funext j; by_cases h : j = i <;> simp [finite, Tube.diag, h]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {P : Type} [Divisors P] {pr : P → Graph.Pair n} {p : P} {o h : Unimodular n} {γ : GL (Fin k) GaussianInt}

variable (K N o h γ) in
def Joins : Prop := (residue N).mapMatrix o.1.1.2.1 * intOver K (ZMod N) γ.1 = (residue N).mapMatrix h.1.1.2.1

theorem joins_one : Joins N K h h 1 := by simp only [Joins, Units.val_one, map_one, mul_one]

variable (K N) in
theorem exists_components : ∃ (ι : Type) (_ : Fintype ι) (o : ι → Unimodular n), (∀ h, ∃ j γ, Joins N K (o j) h γ) ∧ ∀ i j γ, Joins N K (o i) (o j) γ → i = j := by
  let ρ := Units.map (intOver K (ZMod N)).toMonoidHom
  let q (h : Unimodular n) : _ ⧸ ρ.range := (mark N h.1.1).2
  have e o h : q o = q h ↔ ∃ γ, Joins N K o h γ := QuotientGroup.eq.trans (exists_congr fun γ => eq_inv_mul_iff_mul_eq.trans Units.ext_iff)
  exact ⟨Set.range q, .ofFinite _, Set.rangeSplitting q, fun h => ⟨⟨_, h, rfl⟩, (e ..).1 (Set.apply_rangeSplitting q _)⟩,
    fun i j γ l => Subtype.ext (by simpa only [Set.apply_rangeSplitting] using (e ..).2 ⟨γ, l⟩)⟩

variable (K h)

def frameComplexMatrix : Matrix (Fin k) (Fin k) ℂ := of (toComplex K h.1.1.1)

def back : Matrix (Fin k) (Fin k) ℂ := of (toComplex K h.1.1.1⁻¹.1)

variable (pr) in
structure Planar : Prop where
  rot : ∃ i : 𝓞 (Fld n), i * i = -1 ∧ K.rot = Graph.GraphBandOrders.acting n i
  units : Tests.Flat.IsUnits fun p => (pr p).chain
  planar (p : P) : (pr p).chain.IsPlanar

variable {K h}

namespace Planar

variable (S : Planar K pr)
include S

theorem toReal_eq {f} (m : f ∈ frames n) : toReal K (of (toComplex K f.1)) = f.1 :=
  let ⟨_, hi, rot⟩ := S.rot
  ext_real K fun v => by rw [e_toReal, Near.Copy.toComplex_mulVec K (Near.Copy.commute_frame K hi rot m), K.e.symm_apply_apply]

theorem toReal_back : toReal K (back K h) = h.1.1.1⁻¹.1 := S.toReal_eq (inv_mem h.1.2)

theorem back_mul_fore_eq_one : back K h * frameComplexMatrix K h = 1 := ext_iff_mulVec.2 <| K.e.surjective.forall.2 fun v => by
  rw [← e_toReal, map_mul, S.toReal_back, frameComplexMatrix, S.toReal_eq h.1.2]; simp

theorem isComplex (p) (g : GL (Fin n) Grand.𝔸) (h : Commute g.1 (K.rot.map Int.cast)) : IsComplex K (g • view (pr p).chain 1) := by
  obtain ⟨i, hi, e⟩ := S.rot
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  let u : (Fld n)ˣ := ⟨i, -i, by simp [sq], by simp [sq]⟩
  have rot : (Tube.reframe.symm (Grand.multGL n u)).1 = K.rot.map Int.cast := by rw [e]; exact Tube.isInt_mult (a := i) rfl
  rw [view, one_mul, ← mul_smul, ← inv_inv (g * _)]
  refine isComplex_of_fixed (pr p).fixed (S.planar p) (i := u) (Units.ext (by simp [u]; grind)) ?_
  rw [← rot] at h ⊢
  rw [← h.units_of_val.mul_inv_cancel]; congr 1; simp [Tube.reframe, mul_assoc]

theorem isComplex_look : IsComplex K (look (view (pr p).chain 1) h.1) :=
  let ⟨_, hi, rot⟩ := S.rot
  Tests.Global.view_toGL (n := n) .. ▸ Boundary.Leaf.isComplex_view hi rot (pr p).fixed (S.planar p) h.1.2

variable [NeZero k]

def labels : Labels k P := have U := Tests.Global.isUnits_view S.units 1; Polar.labels K ⟨U.1, U.2⟩ S.isComplex

theorem z_eq (p) : S.labels.z p = (pr p).chain.z := Chain.smul_z ..

theorem exists_at (l : HasLabel K (view (pr p).chain 1) κ x) (ne : detAt x ≠ 0) : ∃ ν : Cell K, ν.1.1 = κ ∧ S.labels.At ν p x :=
  ⟨⟨l.isUnit.unit, l.commute (by simpa using S.isComplex p 1 (.one_left _)) ne⟩, rfl, l⟩

theorem at_iff (p x) (ne : detAt x ≠ 0) : (∃ κ, S.labels.At κ p x) ↔ ∃ κ, HasLabel K (view (pr p).chain 1) κ x :=
  ⟨fun ⟨_, l⟩ => ⟨_, l⟩, fun ⟨_, l⟩ => (S.exists_at l ne).imp fun _ => And.right⟩

def cell (h : Unimodular n) : Cell K := ⟨h.1.1.2, by
  obtain ⟨i, hi, rot⟩ := S.rot
  have := (Commute.map (Grand.mem_linearGL.1 h.1.2 (.mk0 (i : Fld n) (by simp; rintro rfl; simp at hi))) Tube.reframe.symm).units_val
  rw [Tube.isInt_mult (a := i) rfl, show Tube.reframe.symm (Tests.Global.Frame.toGL h.1.1) = adelic h.1.1 from Tube.reframe.symm_apply_apply _] at this
  rw [intOver, RingHom.comp_apply, ← rot_eq]
  exact Matrix.ext fun i j => Subtype.ext (by
    simpa [Matrix.mul_apply, Prod.snd_sum, Tests.Global.adelic_apply, rot, Graph.GraphBandOrders.acting] using congr(($this.eq i j).2))⟩

variable (N) in
abbrev Lies (o : Unimodular n) : P → Point k → Prop := S.labels.Lies N (S.cell o)

theorem exists_joins (l : S.Lies N o p x) (m : S.Lies N h p y) : ∃ γ, Joins N K o h γ ∧ ∃ c d : ℂ, ‖c * d‖ = 1 ∧ y = rescale c d (move 1 (complex γ.1) x) := by
  obtain ⟨⟨x, ⟨κ, a, e⟩, s, t, one, rfl⟩, y, ⟨ν, b, f⟩, u, v, two, rfl⟩ := And.intro l m
  obtain ⟨_, ⟨γ, rfl⟩, eq, c, d, c1, d1, rfl⟩ := same_label a b κ.2 ν.2
  have e := cong_residue.1 ((Cell.key_eq (NeZero.ne N)).1 e); have f := cong_residue.1 ((Cell.key_eq (NeZero.ne N)).1 f)
  rw [eq, map_mul, e, map_over] at f
  obtain ⟨one, e⟩ := rescale_inv (x := x) one
  refine ⟨γ, f, u * c * s⁻¹, v * d * t⁻¹, by rw [mul_mul_mul_comm, norm_mul, one, mul_mul_mul_comm, norm_mul, two]; simp [c1, d1], ?_⟩
  rw [← rescale_rescale' (u * c), ← move_rescale s⁻¹, ← e, rescale_rescale']

theorem exists_unit (h : Unimodular n) : ∃ v ∈ Grand.Limit.units P, ∀ {p κ x}, HasLabel K (look (view (pr p).chain 1) h.1) κ x → detAt x ≠ 0 → ∀ γ : GL (Fin k) GaussianInt,
    ∃ ν : Cell K, ν.1.1 = h.1.1.2.1 * κ * intOver K Zhat γ.1 ∧
      S.labels.At ν p (rescale (v p / (pr p).chain.z).exp (-(v p / (pr p).chain.z)).exp (move (frameComplexMatrix K h) (complex γ.1) x)) := by
  refine ⟨_, (Tests.Global.isUnits_view S.units h.1.1.toGL).unit ((adelic h.1.1)⁻¹ • Chain.origin n), fun {p κ x} l ne γ => S.exists_at ?_ ?_⟩
  · simpa only [Tests.Global.view_toGL, look, smul_inv_smul, Chain.smul_z, Tube.view_z, frameComplexMatrix] using move_label l h.1.1 (S.toReal_eq h.1.2) γ
  change (frameComplexMatrix K h * of x.1 * complex γ.1).det ≠ 0
  rw [det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero (det_ne_zero_of_left_inverse S.back_mul_fore_eq_one) ne) ((isUnit_iff_isUnit_det _).1 (γ.isUnit.map complex)).ne_zero

theorem exists_lies (l : HasLabel K (look (view (pr p).chain 1) h.1) κ x) (one : (residue N).mapMatrix κ = 1) (ne : detAt x ≠ 0) (j : Joins N K o h γ) :
    ∃ y, S.Lies N o p y ∧ move (back K h) (complex γ.1) y = x := by
  obtain ⟨ν, e, a⟩ := (S.exists_unit h).choose_spec.2 l ne γ⁻¹
  refine ⟨_, ⟨_, ⟨ν, a, (Cell.key_eq (NeZero.ne N)).2 (cong_residue.2 ?_)⟩, _, _, rescale_inv (exp_phase _)⟩, by
    rw [move_move, S.back_mul_fore_eq_one, ← map_mul, γ.inv_mul, map_one, move_one]⟩
  rw [e, map_mul, map_mul, one, mul_one, ← j, map_over, mul_assoc, ← map_mul, γ.mul_inv, map_one, mul_one]; rfl

theorem exists_ball (l : S.Lies N o p y) (j : Joins N K o h γ) : ∃ (b : BlurredBall n n) (c d : ℂ), ‖c * d‖ = 1 ∧ (look (view (pr p).chain 1) h.1).IsSmoothedChain b ∧
    (residue N).mapMatrix b.gf = 1 ∧ Represents K b.toBallForms (rescale c d (move (back K h) (complex γ.1) y)) := by
  obtain ⟨x, ⟨κ, a, e⟩, s, t, one, rfl⟩ := l
  obtain ⟨b, hb, f, r⟩ := move_label a h.1.1⁻¹ S.toReal_back γ
  obtain ⟨one, eq⟩ := rescale_inv (x := x) one
  rw [eq, move_rescale, rescale_rescale'] at r
  refine ⟨b, _, _, by rw [mul_mul_mul_comm, norm_mul, exp_phase, one, one_mul], by rwa [map_inv] at hb, ?_, r⟩
  rw [f, mul_assoc, map_mul, map_mul, cong_residue.1 ((Cell.key_eq (NeZero.ne N)).1 e), map_over, cell, j, ← map_mul, Prod.snd_inv, Units.inv_mul, map_one]

end Planar

end

end FormsAsCovers.Infinity.True.Tubes
