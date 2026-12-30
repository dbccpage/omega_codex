import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.IwahoriHecke
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.BernsteinRelations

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

theorem exists_algHom {R : Type} [Ring R] [Algebra ℂ R] (U : (ι → ℤ) → R) (add : ∀ {a b}, 0 ≤ a → 0 ≤ b → U (a + b) = U a * U b) (unit : ∀ {a}, 0 ≤ a → IsUnit (U a)) :
    ∃ θ : Poly ι →ₐ[ℂ] R, ∀ a, 0 ≤ a → θ (X a) = U a := by
  obtain ⟨f, key⟩ : ∃ f : _ → R, ∀ {a b}, 0 ≤ b → 0 ≤ a + b → f a * U b = U (a + b) := ⟨fun a => U a⁺ * Ring.inverse (U a⁻), fun {a b} p q => by
    have r := negPart_nonneg a
    refine (unit r).mul_right_cancel ?_
    rw [mul_assoc, ← add p r, add_comm b, add r p, ← mul_assoc, Ring.inverse_mul_cancel_right _ _ (unit r), ← add (posPart_nonneg a) p, ← add q r]
    exact congrArg U (by linear_combination posPart_sub_negPart a)⟩
  have one : U 0 = 1 := (unit le_rfl).mul_right_cancel (by simp [← add le_rfl le_rfl])
  have eq (a) (p : 0 ≤ a) : f a = U a := by simpa [one, p] using key (a := a) le_rfl
  refine ⟨AddMonoidAlgebra.lift ℂ _ _ ⟨⟨(f ·.toAdd), (eq 0 le_rfl).trans one⟩, fun (a b : ι → ℤ) => ?_⟩, fun a p => by simpa [X] using eq a p⟩
  obtain ⟨c, p, q, r⟩ : ∃ c, 0 ≤ c ∧ 0 ≤ b + c ∧ 0 ≤ a + b + c :=
    ⟨0 ⊔ (-b ⊔ -(a + b)), le_sup_left, neg_le_iff_add_nonneg'.1 (le_sup_of_le_right le_sup_left), neg_le_iff_add_nonneg'.1 (le_sup_of_le_right le_sup_right)⟩
  exact (unit p).mul_right_cancel (show f (a + b) * _ = f a * f b * _ by rw [key p r, mul_assoc, key p q, key q (by rwa [← add_assoc]), add_assoc])

variable (C) in
theorem exists_above (a : ι → ℤ) : ∃ μ, a ≤ C.A *ᵥ μ := ⟨C.A.adjugate *ᵥ a⁺, fun i => by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  exact (le_posPart a i).trans (le_mul_of_one_le_left (posPart_nonneg a i) ((C.A_reg_pos i).trans_eq (C.A_reg i)))⟩

variable (C) in
theorem mulVec_injective : Function.Injective (C.A *ᵥ ·) := fun _ _ e => C.dual.vecMul_injective (by simpa [Cartan.dual, vecMul_transpose] using e)

theorem dual_mulVec (i μ) : (C.dual.s i).wt (C.A *ᵥ μ) = C.A *ᵥ (C.s i).co μ := by
  rw [Root.refl_wt, Root.refl_co, mulVec_sub, mulVec_smul, simple_co, simple_co, mulVec_single_one, dotProduct_single_one]; rfl

def coact (w : C.Weyl) : Poly ι →ₐ[ℂ] Poly ι := push w.co

@[simp] theorem coact_X (w : C.Weyl) (μ) : coact w (X μ) = X (w.co μ) := push_X ..
@[simp] theorem coact_one (p) : coact (1 : C.Weyl) p = p := by induction p using poly_induction <;> simp_all
theorem coact_mul (v w : C.Weyl) (p) : coact (v * w) p = coact v (coact w p) := by induction p using poly_induction <;> simp_all

namespace Setting
variable {a b μ : ι → ℤ} {M N : Subgroup (G.points K)}

theorem q_ne : (L.q : ℂ) ≠ 0 := mod_cast L.ne

def alg (le : L.I ≤ M) : Subalgebra ℂ (Module.End ℂ (Γ ⧸ I' → V)) :=
  (Submodule.span ℂ ((fun x => L.T V (inc x)) '' M)).toSubalgebra (Submodule.subset_span ⟨1, one_mem _, by simp⟩) fun _ _ p q => by
    refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_le.2 ?_)) (Submodule.mul_mem_mul p q)
    rintro _ ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, rfl⟩
    refine heckeOperator_mul_mem le_rfl le_rfl _ ?_
    rintro _ ⟨k, m, rfl⟩
    exact Submodule.subset_span ⟨_, M.mul_mem a (M.mul_mem (le m) b), by simp⟩

theorem T_mem (x) : L.T V (inc x) ∈ L.alg V le_top := Submodule.subset_span ⟨x, trivial, rfl⟩

def δ (a : ι → ℤ) : ℂ := L.q ^ ∑ i, ((C.A.adjugate *ᵥ a) i / C.A.det : ℂ)

theorem δ_ne (a) : L.δ a ≠ 0 := by simp [δ, L.ne]
theorem δ_add (a b) : L.δ (a + b) = L.δ a * L.δ b := by simp [δ, mulVec_add, add_div, Finset.sum_add_distrib, Complex.cpow_add _ _ L.q_ne]

theorem δ_mulVec (μ) : L.δ (C.A *ᵥ μ) = L.q ^ ∑ i, μ i := by
  rw [δ, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, ← Complex.cpow_intCast, Int.cast_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  exact mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 ((C.A_reg_pos i).trans_eq (C.A_reg i)).ne')

theorem exists_unit (x) : ∃ u : (Module.End ℂ _)ˣ, u.1 = L.T V (inc x) ∧ u⁻¹.1 ∈ L.alg V le_top := by
  rw [T_inc]
  induction G.pos L.D x using AffWeyl.induction with
  | one => exact ⟨1, by simp⟩
  | step w s p ih =>
    obtain ⟨u, e, m⟩ := ih
    have mem : L.cell V s.refl ∈ L.alg V le_top := L.T_mem V _
    refine ⟨u * ⟨L.cell V s.refl, (L.q : ℂ) • (L.cell V s.refl - 1) + 1, ?_, ?_⟩, by rw [← L.cell_mul p, ← e]; rfl,
      Subalgebra.mul_mem _ (add_mem (Subalgebra.smul_mem _ (sub_mem mem (one_mem _)) _) (one_mem _)) m⟩ <;>
    simp [mul_add, add_mul, mul_sub, sub_mul, cell_sq, smul_inv_smul₀ L.q_ne]

theorem isUnit_T (p : 0 ≤ a) : IsUnit (L.T V (τ a)) := by
  obtain ⟨μ, le⟩ := exists_above C a
  obtain ⟨u, e, -⟩ := L.exists_unit V (L.transl μ)
  have q := sub_nonneg.2 le
  refine ((Commute.isUnit_mul_iff (b := L.T V (τ (C.A *ᵥ μ - a))) ?_).1 ?_).1
  · rw [commute_iff_eq, ← L.T_add p q, ← L.T_add q p, add_comm]
  · rw [← L.T_add p q, add_sub_cancel, L.ext'.inner]; exact ⟨u, e⟩

theorem exists_θ : ∃ θ : Poly ι →ₐ[ℂ] _, ∀ a, 0 ≤ a → θ (X a) = L.δ a • L.T V (τ a) :=
  exists_algHom _ (fun p q => by rw [smul_mul_smul_comm, δ_add, L.T_add p q]) fun p => (L.isUnit_T V p).smul (Units.mk0 _ (L.δ_ne _))

def θ := (L.exists_θ V).choose

def θ₀ := (L.θ V).comp (push C.A.mulVecLin)

variable {V}

theorem θ_X (p : 0 ≤ a) : L.θ V (X a) = L.δ a • L.T V (τ a) := (L.exists_θ V).choose_spec a p
theorem θ₀_eq (μ) : L.θ₀ V (X μ) = L.θ V (X (C.A *ᵥ μ)) := by simp [θ₀]
theorem θ₀_X (d : C.IsDominant μ) : L.θ₀ V (X μ) = (L.q : ℂ) ^ (∑ i, μ i) • L.T V (inc (L.transl μ)) := by
  rw [θ₀_eq, L.θ_X (a := C.A *ᵥ μ) d, δ_mulVec, L.ext'.inner]

theorem θ₀_mem (p) : L.θ₀ V p ∈ L.alg V le_top := by
  refine poly_induction p (fun μ => ?_) (fun _ _ a b => by simpa using add_mem a b) fun c _ a => by simpa using Subalgebra.smul_mem _ a c
  obtain ⟨ν, le⟩ := exists_above C (0 ⊔ -(C.A *ᵥ μ))
  rw [sup_le_iff, neg_le_iff_add_nonneg', ← mulVec_add] at le
  obtain ⟨u, e, m⟩ := L.exists_unit V (L.transl ν)
  have := congr($(L.θ₀_X (V := V) le.2) * u⁻¹.1)
  rw [X_add, map_mul, L.θ₀_X le.1, ← e, mul_smul_comm, smul_mul_assoc, Units.mul_inv_cancel_right, ← eq_inv_smul_iff₀ (zpow_ne_zero _ L.q_ne)] at this
  rw [this]
  exact Subalgebra.smul_mem _ (mul_mem (Subalgebra.smul_mem _ (L.T_mem V _) _) m) _

theorem θ_smul {f : Γ ⧸ I' → V} {y : Γ} (B : V →ₗ[ℂ] V) (h : ∀ x, f (y • x) = B (f x)) (p x) : L.θ V p f (y • x) = B (L.θ V p f x) := by
  refine poly_induction p (fun a => ?_) (by simp +contextual) (by simp +contextual)
  obtain ⟨μ, le⟩ := exists_above C (-a)
  have this (x) : L.θ₀ V (X (-μ)) f (y • x) = B (L.θ₀ V (X (-μ)) f x) :=
    Submodule.span_induction (p := fun (T : Module.End ℂ (Γ ⧸ I' → V)) _ => T f (y • x) = B (T f x)) (Set.forall_mem_image.2 fun _ _ => heckeOperator_smul_equivariant le_rfl B h x)
      (by simp) (by simp +contextual) (by simp +contextual) (L.θ₀_mem _)
  rw [← add_neg_cancel_right a (C.A *ᵥ μ), X_add, map_mul, ← mulVec_neg, ← θ₀_eq, L.θ_X (neg_le_iff_add_nonneg'.1 le)]
  simp [heckeOperator_smul_equivariant le_rfl B this]

theorem theta_apply_of_positive_root_invariant {f : Γ ⧸ I' → V} (h : ∀ α : C.Root, α.Pos → ∀ c x, f (inc (root G α c) • x) = f x) (a b) : L.θ V (X a) f (τ b) = L.δ a • f (τ (b + a)) := by
  have key {f : Γ ⧸ I' → V} (h : ∀ α : C.Root, α.Pos → ∀ c x, f (inc (root G α c) • x) = f x) {a} (p : 0 ≤ a) (b) : L.θ V (X a) f (τ b) = L.δ a • f (τ (b + a)) := by
    rw [L.θ_X p]
    refine congrArg (L.δ a • ·) ((heckeOperator_apply₂ le_rfl f _).trans (mean_const fun k m => ?_))
    let A : Subgroup Γ := ⟨⟨⟨{g | ∀ x, f (τ b • g • x) = f (τ b • x)}, by simp +contextual [mul_smul]⟩, by simp⟩, fun {g} h x => by simpa using (h (g⁻¹ • x)).symm⟩
    obtain ⟨u, e, j, q, rfl⟩ := L.split C.isRegular_reg A ((I').comap (MulAut.conj (τ a)⁻¹).toMonoidHom) (fun z => .inr (by rw [t_inv]; exact L.t_tor _ z))
      (fun α p c _ x => by rw [← mul_smul, L.ext'.conj, outer_root, mul_smul, h α p]) (fun α (q : ¬α.Pos) => by rw [ite_eq_right q]; exact L.into_inv p q) m
    refine .trans (congrArg f ?_) ((e (τ a)).trans (by rw [L.ext'.add]; rfl))
    exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using q)).symm
  have := key (f := L.θ V (X a) f) (fun α p c => L.θ_smul .id (h α p c) _) (negPart_nonneg a) (b - a⁻)
  rw [← Module.End.mul_apply, ← map_mul, ← X_add, key h (neg_le_iff_add_nonneg.1 (neg_le_negPart a)), δ_add, mul_smul, ← add_assoc, sub_add_cancel] at this
  exact (smul_right_injective V (L.δ_ne _) this).symm

def lift (F : G.points K → V) (p : Γ ⧸ I') : V := Function.extend inc F 0 p.out

theorem extend_mul {F : G.points K → V} (x y) (B : V →ₗ[ℂ] V) (h : ∀ z, F (x * z * y) = B (F z)) (g) :
    Function.extend inc F 0 (inc x * g * inc y) = B (Function.extend inc F 0 g) := by
  by_cases m : ∃ z, inc z = g
  · obtain ⟨z, rfl⟩ := m; simp only [← map_mul, L.ext'.injective.extend_apply, h]
  · rw [Function.extend_apply' _ _ _ m, Function.extend_apply' _ _ _ fun ⟨z, e⟩ => m ⟨x⁻¹ * z * y⁻¹, by simp [e, mul_assoc]⟩]; simp

section
variable {F : G.points K → V} (h : ∀ x, ∀ k ∈ L.I, F (x * k) = F x)
include h

theorem lift_mk (g : Γ) : L.lift F g = Function.extend inc F 0 g := by
  obtain ⟨⟨_, k, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul I' g
  simpa [lift, e] using L.extend_mul 1 k .id (by simpa using (h · k m)) g

theorem lift_inc (x) : L.lift F (inc x) = F x := (L.lift_mk h _).trans (L.ext'.injective.extend_apply ..)
theorem lift_zero {g} (m : g ∉ (inc).range) : L.lift F g = 0 := (L.lift_mk h _).trans (Function.extend_apply' _ _ _ m)

theorem lift_smul {x} (B : V →ₗ[ℂ] V) (e : ∀ y, F (x * y) = B (F y)) : ∀ p, L.lift F (inc x • p) = B (L.lift F p) :=
  QuotientGroup.forall_mk.2 fun g => by simpa [L.lift_mk h] using L.extend_mul x 1 B (by simpa using e) g

end

theorem e_lift {F : G.points K → V} (h : ∀ x, ∀ k ∈ L.J, F (x * k) = F x) : L.e V (L.lift F) = L.lift F :=
  funext <| QuotientGroup.forall_mk.2 fun g => (heckeOperator_apply₂ L.le' _ g).trans <| mean_const <| by
    rintro _ ⟨k, m, rfl⟩
    simpa [L.lift_mk fun x k m => h x k (L.le m)] using L.extend_mul 1 k .id (by simpa using (h · k m)) g

theorem e_apply (f) (g : Γ) {k} (m : k ∈ J') : L.e V f ↑(g * k) = L.e V f g := by
  simp only [heckeOperator_apply₂ L.le', mul_smul]; exact mean_smul (F := fun p => f (g • p)) m

theorem T_e {k} (m : k ∈ J') : L.T V k * L.e V = L.e V := LinearMap.ext fun f => funext <| QuotientGroup.forall_mk.2 fun g =>
  by rw [Module.End.mul_apply, heckeOperator_apply₂ le_rfl]; exact mean_const fun l h => L.e_apply f g (k := l * k) (mul_mem (L.le' h) m)

theorem refl_mem (i) : L.refl i ∈ J' := by
  refine Subgroup.mem_map_of_mem _ (L.mem_J.2 ((G.hyper_eq L.D).ge ⟨_, G.points_le_scheme (G.N_mem i), G.map_N _ _⟩))

variable (V) in
theorem span_cell : Submodule.span ℂ (Set.range fun w => L.cell V ⟨0, w⟩) = (Algebra.adjoin ℂ (Set.range fun i => L.T V (L.refl i))).toSubmodule ∧
    L.e V ∈ Algebra.adjoin ℂ (Set.range fun i => L.T V (L.refl i)) := by
  have a : (L.alg V L.le).toSubmodule ≤ .span ℂ (Set.range fun w => L.cell V ⟨0, w⟩) := Submodule.span_mono <| Set.image_subset_iff.2 fun x m =>
    have : (G.pos L.D x).shift = 0 := by simpa [pos_one] using G.shift_mul_hyper L.D (one_mem _) (L.mem_J.1 m)
    ⟨(G.pos L.D x).lin, by simp only [T_inc, ← this]⟩
  have b : .span ℂ (Set.range fun w => L.cell V ⟨0, w⟩) ≤ (Algebra.adjoin ℂ (Set.range fun i => L.T V (L.refl i))).toSubmodule := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun w => show _ ∈ Algebra.adjoin ℂ _ from ?_)
    induction w using Weyl.pos_induction with
    | one => exact Set.mem_of_eq_of_mem L.cell_one (Subalgebra.one_mem _)
    | step w i p m =>
      have e : (⟨0, w * C.s i⟩ : C.AffWeyl) = ⟨0, w⟩ * Node.refl (.inl i) := AffWeyl.ext (by simp [Node.aff]) rfl
      have pos : ((⟨0, w⟩ : C.AffWeyl) • Node.aff (.inl i : C.Node)).Pos := by simpa [AffRoot.Pos, Node.aff] using p
      rw [e, ← L.cell_mul pos, ← T_refl]
      exact mul_mem m (Algebra.subset_adjoin ⟨i, rfl⟩)
  have c : Algebra.adjoin ℂ (Set.range fun i => L.T V (L.refl i)) ≤ L.alg V L.le :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => let ⟨k, m, e⟩ := L.refl_mem i; Submodule.subset_span ⟨k, m, congrArg _ e⟩)
  refine ⟨b.antisymm fun _ m => a (c m), b (a ?_)⟩
  rw [← L.T_e (one_mem _)]
  exact heckeOperator_mul_mem le_rfl L.le' _ fun _ ⟨k, m, e⟩ => Submodule.subset_span ⟨k, m, by simp [e]⟩

theorem θ_injective [Nontrivial V] (p) (z : L.θ V p * L.e V = 0) : p = 0 := by
  classical
  obtain ⟨v, ne⟩ := exists_ne (0 : V)
  let F (x : G.points K) := if ∃ u ∈ G.U K C.reg, u * x.1 ∈ G.hyper L.D then v else 0
  have right (x k) (m : k ∈ L.J) : F (x * k) = F x := by simp only [F, Subgroup.coe_mul, ← mul_assoc, Subgroup.mul_mem_cancel_right _ (L.mem_J.1 m)]
  have h (x k) (m : k ∈ L.I) := right x k (L.le m)
  have wave := L.theta_apply_of_positive_root_invariant (f := L.lift F) fun α p c => L.lift_smul h .id fun y => if_congr
    ((Equiv.mulRight (G.x α c)).exists_congr fun u => by simp [Subgroup.mul_mem_cancel_right _ (G.x_mem_U α _ p c), mul_assoc, root]) rfl rfl
  have val (a) : L.lift F (τ a) = if a = 0 then v else 0 := by
    split_ifs with e
    · simpa [e] using (L.lift_inc h 1).trans (ite_eq_left ⟨1, one_mem _, by simp⟩)
    refine by_cases (fun m => ?_) (L.lift_zero h)
    obtain ⟨μ, rfl⟩ := L.ext'.of_mem a m
    rw [L.ext'.inner, L.lift_inc h]
    refine ite_eq_right fun ⟨u, p, q⟩ => e ?_
    rw [(G.iwasawa _ L.D C.isRegular_reg (G.points_le_scheme (L.transl μ).2)).unique (y₁ := μ) (y₂ := 0) ⟨1, one_mem _, 1, one_mem _, by simp [cochar_eq]; rfl⟩
      ⟨_, inv_mem p, _, q, by simp⟩, mulVec_zero]
  ext a
  have : L.θ V p (L.lift F) (τ (-a)) = p.coeff a • L.δ a • v :=
    poly_induction p (fun b => by by_cases e : b = a <;> simp [wave, val, neg_add_eq_sub, sub_eq_zero, e, -t_zero]) (by simp +contextual [add_smul]) (by simp +contextual [mul_smul])
  rw [← L.e_lift right, ← Module.End.mul_apply, z] at this
  simpa [ne, δ_ne] using this.symm

theorem rel (i p) : ∃ r, p - act (C.dual.s i) p = (1 - X (-C.dual.A i)) * r ∧
    L.T V (L.refl i) * L.θ V p = L.θ V (act (C.dual.s i) p) * L.T V (L.refl i) + (1 - (L.q : ℂ)⁻¹) • L.θ V r := by
  let A : Subalgebra ℂ (Poly ι) :=
    { carrier := {p | ∃ r, p - act (C.dual.s i) p = (1 - X (-C.dual.A i)) * r ∧
        L.T V (L.refl i) * L.θ V p = L.θ V (act (C.dual.s i) p) * L.T V (L.refl i) + (1 - (L.q : ℂ)⁻¹) • L.θ V r}
      algebraMap_mem' c := ⟨0, by simp only [AlgHom.commutes, sub_self, mul_zero], by simp only [AlgHom.commutes, Algebra.commutes, map_zero, smul_zero, add_zero]⟩
      add_mem' := fun ⟨r, a, b⟩ ⟨s, c, d⟩ => ⟨r + s, by rw [map_add]; linear_combination a + c, by simp only [map_add, mul_add, add_mul, b, d]; module⟩
      mul_mem' := fun {p q} ⟨r, a, b⟩ ⟨s, c, d⟩ => ⟨r * q + act (C.dual.s i) p * s, by rw [map_mul]; linear_combination q * a + act (C.dual.s i) p * c, by
        rw [map_mul, ← mul_assoc, b]; simp only [map_mul, map_add, mul_add, add_mul, mul_assoc, d, mul_smul_comm, smul_mul_assoc]; module⟩ }
  refine poly_induction (P := (· ∈ A)) p (fun a => ?_) (fun _ _ => A.add_mem) fun c _ m => A.smul_mem m c
  have neg {a} (m : X a ∈ A) : X (-a) ∈ A := by
    obtain ⟨r, p, q⟩ := m
    have e := congrArg (act (C.dual.s i)) (X_neg a)
    rw [map_mul, map_one, mul_comm] at e
    refine ⟨-(act (C.dual.s i) (X (-a)) * r * X (-a)), by linear_combination -act (C.dual.s i) (X (-a)) * X (-a) * p - X (-a) * e + act (C.dual.s i) (X (-a)) * X_neg a, ?_⟩
    have := congr(L.θ V (act (C.dual.s i) (X (-a))) * ($q * L.θ V (X (-a))))
    rw [mul_assoc, ← map_mul, X_neg] at this
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← map_mul, e, map_one, one_mul, mul_one] at this
    rw [this, map_neg]; module
  let B : AddSubgroup (ι → ℤ) := ⟨⟨⟨{a | X a ∈ A}, fun {a b} p q => show X (a + b) ∈ A from X_add a b ▸ A.mul_mem p q⟩, A.one_mem⟩, neg⟩
  rw [← Finset.univ_sum_single a]
  refine B.sum_mem fun j _ => Set.mem_of_eq_of_mem (by rw [← Pi.single_smul]; simp) (B.zsmul_mem (x := Pi.single j 1) ?_ (a j))
  have pos : (0 : ι → ℤ) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
  obtain ne | rfl := ne_or_eq j i
  · exact ⟨0, by simp [Root.refl_wt, ne], by simp [Root.refl_wt, ne, L.θ_X pos, (L.commute_refl (V := V) (i := i) pos (by simp [ne])).eq]⟩
  refine ⟨X (Pi.single j 1), by simp [Root.refl_wt, sub_eq_add_neg, X_add]; ring, ((IsUnit.of_mul_eq_one _ (X_neg (Pi.single j 1))).map (L.θ V)).mul_left_cancel ?_⟩
  have : L.δ ((C.dual.s j).wt (Pi.single j 1) + Pi.single j 1) = L.δ (Pi.single j 1) * L.δ (Pi.single j 1) * L.δ (C.A *ᵥ -Pi.single j 1) := by
    rw [← δ_add, ← δ_add, mulVec_neg, mulVec_single_one, show C.A.col j = C.dual.A j from rfl]
    exact congrArg _ (by simp [Root.refl_wt]; abel)
  rw [mul_add, ← mul_assoc _ (L.θ V _), ← map_mul, act_X, ← X_add, add_comm (Pi.single j 1), L.θ_X (wall_nonneg j), L.θ_X pos, this, δ_mulVec]
  simp only [smul_mul_assoc, mul_smul_comm, relation]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, Fintype.sum_pi_single', _root_.zpow_neg_one]
  module

variable (V) [Nontrivial V]

theorem isBernstein : IsBernstein (L.θ V) (fun i => L.T V (L.refl i)) (L.e V) (L.q : ℂ)⁻¹ (fun i => act (C.dual.s i)) fun i => X (-C.dual.A i) where
  rel := L.rel
  left i := L.T_e (L.refl_mem i)
  right i := heckeOperator_mul_eq L.le' le_rfl fun k m => by simpa using heckeOperator_mul_left_of_mem (V := V) (I := I') (x := 1) (mul_mem (L.le' m) (L.refl_mem i))
  idem := heckeOperator_mul_eq L.le' L.le' fun k m => by simpa using heckeOperator_mul_left_of_mem (V := V) (I := I') (x := 1) m
  mem := (L.span_cell V).2
  inj := L.θ_injective
  ne i c := X_ne c (neg_ne_zero.2 (C.dual.simple i).wt_ne_zero)
  inv i := by rw [act_X, map_neg, ← simple_wt, ← Root.smul_wt, Root.refl_self, Root.neg_wt, X_neg]
  invol i p := by simp [← act_mul]

theorem isBernstein₀ : IsBernstein (L.θ₀ V) (fun i => L.T V (L.refl i)) (L.e V) (L.q : ℂ)⁻¹ (fun i => coact (C.s i)) fun i => X (-Pi.single i 1) := by
  have B := L.isBernstein V
  refine ⟨fun i p => ?_, B.left, B.right, B.idem, B.mem, fun p z => ?_, fun i c => X_ne c (by simp), fun i => ?_, fun i p => by simp [← coact_mul]⟩
  · obtain ⟨r, e⟩ : 1 - X (-Pi.single i 1) ∣ p - coact (C.s i) p := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk ℂ]
      have : Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - X (-Pi.single i 1)}) (X (-Pi.single i 1)) = 1 := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).symm
      generalize Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - X (-Pi.single i 1)}) = f at this ⊢
      have : Function.Periodic (fun μ => f (X μ)) (-Pi.single i 1) := fun μ => by simp [X_add, this]
      exact poly_induction p (fun μ => by simpa [Root.refl_co, sub_eq_add_neg] using (this.zsmul (C.A i ⬝ᵥ μ) μ).symm) (by simp +contextual) (by simp +contextual)
    have : act (C.dual.s i) (push C.A.mulVecLin p) = push C.A.mulVecLin (coact (C.s i) p) :=
      poly_induction p (by simp [dual_mulVec]) (by simp +contextual) (by simp +contextual)
    obtain ⟨s, a, b⟩ := B.rel i (push C.A.mulVecLin p)
    obtain rfl : s = push C.A.mulVecLin r := mul_left_cancel₀ (B.sub_ne i) (by rw [← a, this, ← map_sub, e]; simp [mulVec_neg]; exact .inl rfl)
    exact ⟨r, e, by rwa [this] at b⟩
  · ext μ; rw [← coeff_push μ (f := C.A.mulVecLin) (mulVec_injective C), B.inj (push C.A.mulVecLin p) z]; rfl
  · rw [coact_X, map_neg, ← simple_co (C := C), ← Root.smul_co, Root.refl_self, Root.neg_co, X_neg]

theorem kato_identity_spherical : ∃ (c : ℂ) (s : Finset (Poly ι × Poly ι)), L.θ V (numer C.dual (L.q : ℂ)⁻¹) = ∑ x ∈ s, L.θ V (c • x.1) * (L.e V * L.θ V x.2) := by
  have (w : C.Weyl) : ∃ v : C.dual.Weyl, ∀ μ, v.wt (C.A *ᵥ μ) = C.A *ᵥ w.co μ :=
    Weyl.induction ⟨1, by simp⟩ (fun i w ⟨v, e⟩ => ⟨C.dual.s i * v, by simp [e, dual_mulVec]⟩) w
  choose f e using this
  refine (L.isBernstein V).kato_identity (L.span_cell V).1 (Fintype.card_le_of_injective f fun v w h => inv_mul_eq_one.1 (C.isRegular_reg.eq_one ?_))
  rw [Weyl.mul_co, show w.co C.reg = v.co C.reg from mulVec_injective C (by simp only [← e, h]), Weyl.inv_co_co]

end Setting
end ArthurParameters.Change.KatoIdentity
