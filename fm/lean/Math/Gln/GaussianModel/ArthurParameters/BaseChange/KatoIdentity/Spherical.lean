import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.BernsteinLattice

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Matrix Chevalley Cartan
variable {ι n O K : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [CommRing O] [Field K] [Algebra O K]
  [TopologicalSpace K] [IsTopologicalRing K] (V : Type) [AddCommGroup V] [Module ℂ V] (L : Setting G O K)

local notation "Γ" => Extension.Γ (Setting.ext' L)
local notation "inc" => Extension.inc (Setting.ext' L)
local notation "τ" => Extension.t (Setting.ext' L)
local notation "I'" => Subgroup.map inc (Setting.I L)
local notation "J'" => Subgroup.map inc (Setting.J L)

variable {g χ : ι → ℂˣ}

def eval (g : ι → ℂˣ) : Poly ι →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ _ _ ⟨⟨fun μ => (char μ.toAdd g).1, by simp⟩, by simp [char_add]⟩

@[simp] theorem eval_X (μ) : eval g (X μ) = char μ g := by simp [eval, X]
theorem char_turn (w : C.Weyl) (μ) : char μ (turn g w) = char (w.co μ) g := char_eq μ ((charHom g).comp w.co.toAddMonoidHom)
theorem eval_turn (w : C.Weyl) (p) : eval (turn g w) p = eval g (coact w p) := by induction p using poly_induction <;> simp_all [char_turn]

variable (C) in
def Symm (t : Poly ι) : Prop := ∀ w : C.Weyl, coact w t = t

theorem exists_coact {B : Type} [CommRing B] [IsDomain B] (f g : Poly ι →+* B) (h : ∀ t, Symm C t → f t = g t) (p) : ∃ w : C.Weyl, f p = g (coact w p) := by
  let P := ∏ w : C.Weyl, (Polynomial.X - Polynomial.C (coact w p))
  have (v : C.Weyl) : P.map (coact v).toRingHom = P := by
    rw [Polynomial.map_prod]; exact Fintype.prod_equiv (.mulLeft v) _ _ (by simp [coact_mul])
  have : P.map f = P.map g := Polynomial.ext fun k => by simpa using h (P.coeff k) fun v => by simpa using congr(($(this v)).coeff k)
  have z : (P.map f).eval (f p) = 0 := by
    rw [Polynomial.map_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  rw [this] at z
  simpa [P, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using z

theorem exists_dominant_point {a : Ideal (Poly ι)} (ne : 1 ∉ a) {u : ℂ} (le : ‖u‖ ≤ 1)
    (h : ∀ i, ∀ p ∈ a, (X (-Pi.single i 1) - algebraMap ℂ _ u) * coact (C.s i) p ∈ a) : ∃ χ, Dominant χ ∧ ∀ p ∈ a, eval χ p = 0 := by
  obtain ⟨g, z⟩ : ∃ g, ∀ p ∈ a, eval g p = 0 := by
    obtain ⟨m, _, le⟩ := a.exists_le_maximal (a.ne_top_iff_one.2 ne)
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing ℂ (Poly ι ⧸ m)
    obtain ⟨f, z⟩ : ∃ f : Poly ι →ₐ[ℂ] ℂ, ∀ p ∈ a, f p = 0 :=
      ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ ℂ m), fun p h => by simp [Ideal.Quotient.eq_zero_iff_mem.2 (le h)]⟩
    let φ : (ι → ℤ) →+ Additive ℂˣ := .mk' (fun μ => .ofMul (.mkOfMulEqOne (f (X μ)) (f (X (-μ))) (by rw [← map_mul, X_neg, map_one])))
      fun a b => Units.ext ((congrArg f (X_add a b)).trans (map_mul ..))
    exact ⟨fun i => (φ (Pi.single i 1)).toMul, fun p m => .trans (poly_induction (P := fun p => eval _ p = f p) p (fun μ => by rw [eval_X, char_eq]; rfl)
      (by simp +contextual) (by simp +contextual)) (z p m)⟩
  obtain ⟨w, z, top⟩ := Set.exists_max_image {w : C.Weyl | ∀ p ∈ a, eval (turn g w) p = 0} (fun w => ‖(char C.reg (turn g w)).1‖) (Set.toFinite _)
    ⟨1, by simpa [eval_turn]⟩
  refine ⟨_, fun i => not_lt.1 fun lt => ?_, z⟩
  have pos (x : ℂˣ) : 0 < ‖x.1‖ := by simp
  replace lt := (one_lt_inv₀ (pos _)).2 lt
  refine (top (w * C.s i) fun p m => ?_).not_gt ?_
  · have := z _ (h i p m)
    rw [map_mul, map_sub, AlgHom.commutes, eval_turn w (coact _ _), ← coact_mul, ← eval_turn] at this
    exact (mul_eq_zero.1 this).resolve_left fun e => lt.not_ge (by rw [← norm_inv, show (turn g w i).1⁻¹ = u by simpa [sub_eq_zero] using e]; exact le)
  · rw [char_turn (w * _), Weyl.mul_co, ← char_turn w, Root.refl_co, sub_eq_add_neg, char_add, Units.val_mul, norm_mul]
    refine lt_mul_of_one_lt_right (pos _) ((one_lt_zpow₀ lt (C.A_reg_pos i)).trans_eq ?_)
    have : char ((C.A i ⬝ᵥ C.reg) • Pi.single i 1) (turn g w) = char (Pi.single i 1) (turn g w) ^ (C.A i ⬝ᵥ C.reg) := map_zsmul (charHom (turn g w)) _ _
    rw [char_neg, simple_wt, simple_co, this]; simp

theorem exists_socle {a : Ideal (Poly ι)} (z : ∀ p ∈ a, eval χ p = 0) (h : ∀ t, Symm C t → ∃ c, t - algebraMap ℂ _ c ∈ a) :
    ∃ r ∉ a, ∀ p, (p - algebraMap ℂ _ (eval χ p)) * r ∈ a := by
  have := Algebra.FiniteType.isNoetherianRing ℂ (Poly ι)
  have := RingHom.ker_isPrime (eval χ)
  obtain ⟨P, min, le⟩ := Ideal.exists_minimalPrimes_le (I := a) (J := RingHom.ker (eval χ)) z
  have prime := min.1.1
  obtain ⟨r, e⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes (N := a) (x := 1) (I := P) (by convert min; ext; simp)
  have val {p c} (m : p - algebraMap ℂ _ c ∈ P) : eval χ p = c := sub_eq_zero.1 (by simpa only [RingHom.mem_ker, map_sub, AlgHom.commutes] using! le m)
  refine ⟨r, by simpa [e] using prime.one_notMem, fun p => ?_⟩
  obtain ⟨w, m⟩ := exists_coact (C := C) (Ideal.Quotient.mk P) ((Ideal.Quotient.mk P).comp ((algebraMap ℂ _).comp (eval χ).toRingHom)) (fun t s => by
    obtain ⟨c, m⟩ := h t s
    obtain rfl := val (min.1.2 m)
    exact Ideal.Quotient.eq.2 (min.1.2 m)) p
  replace m : p - algebraMap ℂ _ (eval χ (coact w p)) ∈ P := Ideal.Quotient.eq.1 m
  rwa [← val m, e, Submodule.mem_colon_singleton] at m

namespace Setting
variable {M N : Subgroup (G.points K)}

theorem norm_lt : ‖(L.q : ℂ)⁻¹‖ < 1 := by
  have := Nat.finite_of_card_ne_zero (L.card.trans_ne L.ne)
  have := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top L.isField.not_isUnit)
  exact norm_inv (L.q : ℂ) ▸ inv_lt_one_of_one_lt₀ (by simpa using Finite.one_lt_card.trans_eq L.card)

def sph (x : G.points K) := hop V I' J' (inc x) * L.e V

def ω (g : ι → ℂˣ) (x : G.points K) : ℂ := mean L.J (x : _ ⧸ L.J) fun p => L.wave g p.out

variable {V} {ρ : Representation ℂ (G.points K) V} {ξ : V}

section
variable [Finitary (G.points K ⧸ L.I) M] [Finitary (L.ext'.1 ⧸ L.I.map L.ext'.3) (M.map L.ext'.3)] [Finitary (G.points K ⧸ N) M] (le : L.I ≤ M)
include le

theorem heckeOperator_inc_eq_mean {f : Γ ⧸ I' → V} {g : Γ} {F : G.points K → V} (e : ∀ y, f ↑(g * inc y) = F y) (h : ∀ y, ∀ k ∈ N, F (y * k) = F y) (x) :
    hop V I' (M.map inc) (inc x) f g = mean M (x : _ ⧸ N) fun p => F p.out := by
  have eq (x y) : (inc x : Γ ⧸ I') = inc y ↔ (x : _ ⧸ L.I) = y := by simp only [QuotientGroup.eq, ← map_inv, ← map_mul, inc_mem, L.mem_I]
  have out (k) : (inc (k • (x : _ ⧸ L.I)).out : Γ ⧸ I') = inc (k * x) := (eq _ _).2 (QuotientGroup.out_eq' _)
  rw [heckeOperator_apply₂ (Subgroup.map_mono le), mean_image (L := M) (p := (x : _ ⧸ L.I)) (fun p => (inc p.out : Γ ⧸ I')) (fun p q h => by simpa using (eq _ _).1 h)
    fun y => by simp only [out, Subgroup.mem_map, exists_exists_and_eq_and, map_mul]; rfl]
  refine mean_congr fun k _ => ?_
  obtain ⟨l, o⟩ := QuotientGroup.mk_out_eq_mul N (k * x)
  rw [out]
  exact (e _).trans ((congrArg F o).trans (h _ _ l.2)).symm

theorem heckeOperator_lift_eq_lift_avg (p : L.I ≤ N) (fix : Fixes N ρ ξ) (x) : hop V I' (M.map inc) (inc x) (L.lift (ρ · ξ)) = L.lift (ρ · (avg M N ρ x ξ)) := by
  have a (y k) (m : k ∈ L.I) : ρ (y * k) ξ = ρ y ξ := by simp [fix k (p m)]
  have b (y k) (m : k ∈ L.I) : ρ (y * k) (avg M N ρ x ξ) = ρ y (avg M N ρ x ξ) := by simp [fix.avg x k (le m)]
  refine funext (QuotientGroup.forall_mk.2 fun g => ?_)
  by_cases m : g ∈ (inc).range
  · obtain ⟨g, rfl⟩ := m
    rw [L.lift_inc b, avg_apply, map_mean]
    exact L.heckeOperator_inc_eq_mean le (F := fun y => ρ g (ρ y ξ)) (fun y => by rw [← map_mul, L.lift_inc a]; simp) (fun y k m => by simp [fix k m]) x
  · rw [L.lift_zero b m, L.heckeOperator_inc_eq_mean le (N := N) (F := 0) (fun y => L.lift_zero a (mt (Subgroup.mul_mem_cancel_right (inc).range ⟨y, rfl⟩).1 m)) fun _ _ _ => rfl]
    exact map_zero _

end

theorem lift_mul (c : ℂ) : L.lift (ρ · (c • ξ)) = c • L.lift (ρ · ξ) := by
  classical
  ext p; simp only [lift, Pi.smul_apply, Function.extend_def]; split_ifs <;> simp

theorem lift_spec (fix : Fixes L.I ρ ξ) : L.lift (ρ · ξ) (1 : Γ) = ξ ∧ ∀ x p, L.lift (ρ · ξ) (inc x • p) = ρ x (L.lift (ρ · ξ) p) := by
  have a (y k) (m : k ∈ L.I) : ρ (y * k) ξ = ρ y ξ := by simp [fix k m]
  exact ⟨by simpa using L.lift_inc (F := (ρ · ξ)) a 1, fun x => L.lift_smul a _ (by simp)⟩

theorem θ₀_lift (fix : Fixes L.I ρ ξ) (p) : ∃ φ, Fixes L.I ρ φ ∧ L.θ₀ V p (L.lift (ρ · ξ)) = L.lift (ρ · φ) := by
  classical
  refine Submodule.span_induction (p := fun (T : Module.End ℂ (Γ ⧸ I' → V)) _ => ∃ φ, Fixes L.I ρ φ ∧ T (L.lift (ρ · ξ)) = L.lift (ρ · φ))
    (Set.forall_mem_image.2 fun x _ => ⟨_, fix.avg x, L.heckeOperator_lift_eq_lift_avg le_rfl le_rfl fix x⟩) ⟨(0 : ℂ) • ξ, by simp [Fixes], by rw [lift_mul]; simp⟩
    (fun _ _ _ _ ⟨φ, a, b⟩ ⟨ψ, c, d⟩ => ⟨φ + ψ, fun k m => by simp [a k m, c k m], ?_⟩)
    (fun c _ _ ⟨φ, a, b⟩ => ⟨c • φ, fun k m => by simp [a k m], by rw [lift_mul, ← b]; rfl⟩) (L.θ₀_mem p)
  rw [LinearMap.add_apply, b, d]
  ext p; simp only [lift, Pi.add_apply, Function.extend_def]; split_ifs <;> simp

theorem e_vec (fix : Fixes L.J ρ ξ) : L.e V (L.lift (ρ · ξ)) = L.lift (ρ · ξ) := L.e_lift fun y k m => by simp [fix k m]

theorem sph_lift (fix : Fixes L.J ρ ξ) (x) : L.sph V x (L.lift (ρ · ξ)) = L.lift (ρ · (avg L.J L.J ρ x ξ)) := by
  rw [sph, Module.End.mul_apply, L.e_vec fix, L.heckeOperator_lift_eq_lift_avg L.le L.le fix]

section
variable (V) [Nontrivial V]

theorem exists_functional (g) : ∃ Λ : _ →ₗ[ℂ] ℂ, (∀ p, Λ (L.θ₀ V p * L.e V) = eval g p) ∧ ∀ x, Λ (L.sph V x) = L.ω g x := by
  obtain ⟨v, ne⟩ := exists_ne (0 : V)
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  have a (y k) (m : k ∈ L.J) : L.wave g (y * k) • v = L.wave g y • v := by rw [L.waveRightInvariant g y k m]
  have b (y k) (m : k ∈ L.I) := a y k (L.le m)
  have e := L.e_lift (F := (L.wave g · • v)) a
  refine ⟨φ ∘ₗ .proj ((1 : Γ) : Γ ⧸ I') ∘ₗ LinearMap.applyₗ (L.lift (L.wave g · • v)), fun p => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.proj_apply, sph, Module.End.mul_apply, e]
  · refine poly_induction p (fun μ => ?_) (by simp +contextual) (by simp +contextual)
    rw [θ₀_eq, ← t_zero, L.theta_apply_of_positive_root_invariant fun α p c => L.lift_smul b .id fun y => by simp [L.waveRootInvariant g c y p], zero_add, L.ext'.inner, L.lift_inc b]
    simp [one, δ_mulVec, L.waveToralEq]
  · rw [L.heckeOperator_inc_eq_mean L.le (F := (L.wave g · • v)) (fun y => by rw [one_mul, L.lift_inc b]) a, map_mean]; simp [one, ω]

theorem exists_satake (x) : ∃ t, Symm C t ∧ L.sph V x = L.θ₀ V t * L.e V ∧ ∀ g, eval g t = L.ω g x := by
  obtain ⟨μ, ⟨d, k, p, l, q, e⟩, -⟩ := G.cartan L.D (G.points_le_scheme x.2)
  have mem {k} (p : k ∈ G.hyper L.D) : inc ⟨k, G.scheme_eq_points.le p.1⟩ ∈ J' := Subgroup.mem_map_of_mem _ (L.mem_J.2 p)
  have two (y) : L.e V * L.T V y = hop V I' J' y := heckeOperator_mul_eq L.le' le_rfl fun k m => by rw [one_mul, heckeOperator_mul_left_of_mem (L.le' m)]
  obtain ⟨t, s, h⟩ := (L.isBernstein₀ V).exists_symm (((L.q : ℂ) ^ ∑ i, μ i)⁻¹ • X μ)
  rw [map_smul, L.θ₀_X d, inv_smul_smul₀ (zpow_ne_zero _ L.q_ne), ← mul_assoc, two, ← heckeOperator_mul_left_of_mem (mem p)] at h
  replace h : L.sph V x = L.θ₀ V t * L.e V := by
    rw [← h, show x = ⟨k, G.scheme_eq_points.le p.1⟩ * L.transl μ * ⟨l, G.scheme_eq_points.le q.1⟩ from Subtype.ext (by rwa [cochar_eq] at e)]
    refine LinearMap.ext fun f => funext (QuotientGroup.forall_mk.2 fun g => ?_)
    simp only [sph, Module.End.mul_apply, heckeOperator_apply₂ L.le' (L.e V f), map_mul]
    exact mean_congr fun j _ => .trans (by simp [mul_assoc]) (L.e_apply f (g * (j * (_ * _))) (mem q))
  refine ⟨t, fun w => by induction w using Weyl.induction <;> simp [coact_mul, *], h, fun g => ?_⟩
  obtain ⟨Λ, a, b⟩ := L.exists_functional V g
  rw [← a, ← b, h]

theorem symm_mem {t} (s : Symm C t) : L.θ₀ V t * L.e V ∈ Submodule.span ℂ (Set.range (L.sph V)) := by
  have B := L.isBernstein₀ V
  rw [← B.idem, ← mul_assoc, (B.commute fun _ => s _).eq]
  refine (Submodule.span_le (p := .comap (LinearMap.mulLeftRight ℂ (L.e V, L.e V)) (.span ℂ (Set.range (L.sph V))))).2 (Set.forall_mem_image.2 fun x _ => ?_) (L.θ₀_mem t)
  exact Submodule.subset_span ⟨x, congrArg (· * L.e V) (heckeOperator_mul_eq L.le' le_rfl fun k m => by rw [one_mul, heckeOperator_mul_left_of_mem (L.le' m)]).symm⟩

end

theorem ω_turn (w : C.Weyl) : L.ω (turn g w) = L.ω g := funext fun x => by
  obtain ⟨t, s, -, e⟩ := L.exists_satake ℂ x
  rw [← e, ← e, eval_turn, s]

theorem exists_turn (e : L.ω χ = L.ω g) : ∃ w : C.Weyl, χ = turn g w := by
  choose Λ a b using L.exists_functional ℂ
  have key := exists_coact (C := C) (eval χ).toRingHom (eval g).toRingHom fun t s => (a χ t).symm.trans <|
    (LinearMap.eqOn_span (f := Λ χ) (g := Λ g) (Set.forall_mem_range.2 fun x => by rw [b, b, e]) (L.symm_mem ℂ s)).trans (a g t)
  by_contra! no
  obtain ⟨p, ne⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun w : C.Weyl => (eval χ).toLinearMap - (eval (turn g w)).toLinearMap) fun w =>
    let ⟨i, ne⟩ := Function.ne_iff.1 (no w); ⟨X (Pi.single i 1), by simpa [sub_eq_zero, Units.val_inj] using ne⟩
  exact (key p).elim fun w e => ne w (sub_eq_zero.2 (e.trans (eval_turn w p).symm))

theorem continuous_ω : Continuous L.ω := continuous_pi fun x => by
  obtain ⟨t, -, -, e⟩ := L.exists_satake ℂ x
  simp only [← e]
  refine poly_induction t (fun μ => ?_) (fun _ _ p q => by simpa using! p.add q) fun c _ p => by simpa using p.const_mul c
  simp only [eval_X]
  exact Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)

theorem avg_comm (fix : Fixes L.J ρ ξ) (x y) : avg L.J L.J ρ x (avg L.J L.J ρ y ξ) = avg L.J L.J ρ y (avg L.J L.J ρ x ξ) := by
  nontriviality V
  choose t s e _ using L.exists_satake V
  have c (x) := (L.isBernstein₀ V).commute fun _ => s x _
  have : Commute (L.sph V x) (L.sph V y) := by
    rw [e, e]; exact (((Commute.all _ _).map _).mul_right (c x)).mul_left ((c y).symm.mul_right rfl)
  have key (x y) : L.sph V x (L.sph V y (L.lift (ρ · ξ))) (1 : Γ) = avg L.J L.J ρ x (avg L.J L.J ρ y ξ) := by
    rw [L.sph_lift fix, L.sph_lift (fix.avg y), (L.lift_spec fun k m => (fix.avg y).avg x k (L.le m)).1]
  rw [← key, ← key]
  exact congr($this _ _)

theorem exists_dominant (fix : Fixes L.J ρ ξ) (ne : ξ ≠ 0) {z : G.points K → ℂ} (h : ∀ x, avg L.J L.J ρ x ξ = z x • ξ) :
    ∃ χ, Dominant χ ∧ L.ω χ = z ∧ ∃ φ ≠ 0, Fixes L.I ρ φ ∧ ∀ μ, C.IsDominant μ → (L.q : ℂ) ^ (∑ i, μ i) • avg L.I L.I ρ (L.transl μ) φ = (char μ χ).1 • φ := by
  have := nontrivial_of_ne _ _ ne
  have B := L.isBernstein₀ V
  obtain ⟨one, -⟩ := L.lift_spec fun k m => fix k (L.le m)
  have stay := L.θ₀_lift fun k m => fix k (L.le m)
  have e := L.e_vec fix
  have eigen := L.sph_lift fix
  simp only [h, lift_mul] at eigen
  generalize L.lift (ρ · ξ) = f at one stay e eigen
  let a : Ideal (Poly ι) := ⟨⟨⟨{p | ∀ r, L.e V (L.θ₀ V (r * p) f) = 0}, by simp +contextual [mul_add]⟩, by simp⟩, fun c p h r => by simpa only [smul_eq_mul, mul_assoc] using h (r * c)⟩
  let b : Ideal (Poly ι) := ⟨⟨⟨{p | L.θ₀ V p f = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  have mem (p c) : p - algebraMap ℂ _ c ∈ b ↔ L.θ₀ V p f = c • f := by change L.θ₀ V _ f = 0 ↔ _; rw [map_sub, AlgHom.commutes]; exact sub_eq_zero
  obtain ⟨χ, dom, zero⟩ := exists_dominant_point (C := C) (a := a) (fun m => ne (by simpa [e, one] using congrFun (m 1) (1 : Γ))) L.norm_lt.le fun i p m r => by
    have := congr($(B.functional i (r * coact (C.s i) p)) f)
    rw [map_mul (coact _), B.invol, mul_add, ← mul_assoc _ _ p, ← mul_assoc _ _ p] at this
    simp only [Module.End.mul_apply, e, map_add, LinearMap.add_apply, m _, add_zero] at this
    rwa [mul_left_comm]
  replace zero (p) (m : p ∈ b) := zero p fun r => by simp [show L.θ₀ V p f = 0 from m]
  obtain ⟨r, ne, soc⟩ := exists_socle (C := C) zero fun t s => by
    have := (Submodule.span_le (p := .comap (LinearMap.applyₗ f) (ℂ ∙ f))).2 (Set.range_subset_iff.2 fun x => Submodule.mem_span_singleton.2 ⟨_, (eigen x).symm⟩) (L.symm_mem V s)
    exact (Submodule.mem_span_singleton.1 this).imp fun c h => (mem _ _).2 (by simpa [e] using h.symm)
  replace soc (p) : L.θ₀ V p (L.θ₀ V r f) = eval χ p • L.θ₀ V r f := by
    have : L.θ₀ V _ f = 0 := soc p
    rw [map_mul, map_sub, AlgHom.commutes] at this
    exact sub_eq_zero.1 this
  obtain ⟨φ, fix, eq⟩ := stay r
  refine ⟨χ, dom, funext fun x => ?_, φ, fun z => ne (eq.trans (by simpa [z] using L.lift_mul (ρ := ρ) (ξ := 0) 0)), fix, fun μ d => ?_⟩
  · obtain ⟨t, -, p, q⟩ := L.exists_satake V x
    have := zero _ ((mem t (z x)).2 (by simpa [p, e] using eigen x))
    rwa [map_sub, AlgHom.commutes, sub_eq_zero, q] at this
  · have := congrFun (soc (X μ)) (1 : Γ)
    rwa [eq, L.θ₀_X d, LinearMap.smul_apply, L.heckeOperator_lift_eq_lift_avg le_rfl le_rfl fix, Pi.smul_apply, Pi.smul_apply, (L.lift_spec fix).1, (L.lift_spec (fix.avg _)).1, eval_X] at this

theorem exists_spherical (fix : Fixes L.I ρ ξ) (ne : ξ ≠ 0) (dom : Dominant χ)
    (h : ∀ μ, Contracts C μ → (L.q : ℂ) ^ (∑ i, μ i) • avg L.I L.I ρ (L.transl μ) ξ = (char μ χ).1 • ξ) :
    ∃ a, ∃ φ ≠ 0, Fixes L.J (ρ.comp (outer G L.D.2 a)) φ ∧ ∀ x, avg L.J L.J (ρ.comp (outer G L.D.2 a)) x φ = L.ω χ x • φ := by
  have := nontrivial_of_ne _ _ ne
  obtain ⟨one, equi⟩ := L.lift_spec fix
  replace h (μ) (p : Contracts C μ) : L.θ₀ V (X μ) (L.lift (ρ · ξ)) = (char μ χ).1 • L.lift (ρ · ξ) := by
    rw [L.θ₀_X p.isDominant, LinearMap.smul_apply, L.heckeOperator_lift_eq_lift_avg le_rfl le_rfl fix, ← lift_mul, h μ p, lift_mul]
  generalize L.lift (ρ · ξ) = f at one equi h
  have eigen (p) : L.θ₀ V p f = eval χ p • f := by
    refine poly_induction p (fun μ => ?_) (by simp +contextual [add_smul]) (by simp +contextual [mul_smul])
    obtain ⟨ν, le⟩ := exists_above C (1 ⊔ (1 - C.A *ᵥ μ))
    rw [sup_le_iff, sub_le_iff_le_add', ← mulVec_add] at le
    have := h _ le.2
    rw [X_add, map_mul, Module.End.mul_apply, h ν le.1, map_smul, char_add, mul_comm, Units.val_mul, mul_smul] at this
    simpa using smul_right_injective _ (Units.ne_zero _) this
  obtain ⟨c, c0, num⟩ : ∃ c : ℂ, c ≠ 0 ∧ L.θ V (X (-1) * numer C.dual (L.q : ℂ)⁻¹) f = c • f := by
    rw [numer, mul_left_comm, ← mul_assoc, X_neg, one_mul]
    refine Finset.prod_induction _ (fun p => ∃ c : ℂ, c ≠ 0 ∧ L.θ V p f = c • f) (fun _ _ ⟨c, p, e⟩ ⟨d, q, h⟩ => ⟨_, mul_ne_zero q p, by simp [e, h, mul_smul]⟩)
      ⟨1, by simp⟩ fun α m => ?_
    obtain ⟨μ, p, e⟩ := (Finset.mem_filter.1 m).2.mem_cone
    refine ⟨_, ?_, .trans (by simp [θ₀_eq, e, Cartan.dual, vecMul_transpose, mulVec_neg]) (eigen (1 - (L.q : ℂ)⁻¹ • X (-μ)))⟩
    have : 1 ≤ ‖(char μ χ).1‖ := by simpa [char] using Finset.one_le_prod₀ (s := .univ) fun i _ => one_le_zpow₀ (dom i) (p i)
    rw [map_sub, map_one, map_smul, eval_X, sub_ne_zero]
    exact fun e => ((mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans_lt L.norm_lt).ne' (by simpa using congr(‖$e‖))
  obtain ⟨b, ne⟩ : ∃ b, L.e V (L.θ V b f) ≠ 0 := by
    by_contra! no
    obtain ⟨_, _, e⟩ := L.kato_identity_spherical V
    exact ne (by simpa [e, no, one, c0] using congrFun num.symm (1 : Γ))
  replace equi (x p) : L.e V (L.θ V b f) (inc x • p) = ρ x (L.e V (L.θ V b f) p) := heckeOperator_smul_equivariant L.le' _ (L.θ_smul _ (equi x) b) p
  obtain ⟨g, ne⟩ := QuotientGroup.exists_mk.1 (Function.ne_iff.1 ne)
  obtain ⟨y, a, rfl⟩ := L.ext'.cover g
  have val (x) : L.e V (L.θ V b f) ↑(τ a * inc x) = ρ.comp (outer G L.D.2 a) x (L.e V (L.θ V b f) (τ a)) := by rw [L.ext'.conj]; exact equi _ (τ a)
  have fix : Fixes L.J (ρ.comp (outer G L.D.2 a)) _ := fun k m => (val k).symm.trans (L.e_apply _ _ (Subgroup.mem_map_of_mem _ m))
  refine ⟨a, _, fun z => ne ((equi y (τ a)).trans (by simp [z])), fix, fun x => ?_⟩
  obtain ⟨t, s, e, h⟩ := L.exists_satake V x
  rw [avg_apply, ← L.heckeOperator_inc_eq_mean L.le val fun y k m => by rw [map_mul, Module.End.mul_apply, fix k m]]
  have : L.sph V x * L.θ V b = L.e V * L.θ V b * L.θ₀ V t := by
    rw [e, mul_assoc]; exact ((L.isBernstein₀ V).commute fun _ => s _).mul_right ((Commute.all _ _).map (L.θ V))
  simpa [eigen, h, sph] using congr($this f (τ a))

end Setting
end ArthurParameters.Change.KatoIdentity
