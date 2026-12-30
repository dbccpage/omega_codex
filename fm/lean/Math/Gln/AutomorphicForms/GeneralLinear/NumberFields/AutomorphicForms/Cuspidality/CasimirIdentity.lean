import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
open Matrix
open LanglandsGroupTheory.Forms (tensorPower)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace GeneralLinearForms.Cuspidal.CasimirHermitianTopEigenspace
open GeneralLinearForms.LanglandsGroupStatements
variable {n : ℕ}
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

structure IsProj (𝔤 : Submodule ℂ (Mat n)) (p : Mat n →ₗ[ℂ] Mat n) : Prop where
  mem : ∀ M, p M ∈ 𝔤
  tr : ∀ M, ∀ X ∈ 𝔤, (X * p M).trace = (X * M).trace

theorem exists_proj {𝔤 : Submodule ℂ (Mat n)} (h : IsLieAlg 𝔤) : ∃ p, IsProj 𝔤 p := by
  let B : LinearMap.BilinForm ℂ (Mat n) := (LinearMap.mul ℂ (Mat n)).compr₂ (traceLinearMap (Fin n) ℂ ℂ)
  have hB : ∀ X Y, B X Y = (X * Y).trace := fun _ _ => rfl
  have hr : B.IsRefl := fun X Y h => by rw [hB, trace_mul_comm]; exact h
  have hn : (B.restrict 𝔤).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hr ?_
    rw [Submodule.disjoint_def]
    intro X hX hO
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 (hO _ (h.star X hX))
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr hn
  refine ⟨𝔤.subtype ∘ₗ 𝔤.projectionOnto _ hc, fun M => Subtype.prop _, fun M X hX => ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.existsUnique_add_of_isCompl hc M |>.imp fun a => Exists.imp fun b h => h.1
  have : (X * b.1).trace = 0 := b.2 X hX
  simp [mul_add, this]

variable {𝔤 : Submodule ℂ (Mat n)} {p : Mat n →ₗ[ℂ] Mat n}
theorem IsProj.eq (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) {M Y : Mat n} (hY : Y ∈ 𝔤) (e : ∀ X ∈ 𝔤, (X * Y).trace = (X * M).trace) : p M = Y := by
  have m := h.star _ (𝔤.sub_mem (hp.mem M) hY)
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff, mul_sub, trace_sub, hp.tr _ _ m, e _ m, sub_self]

theorem IsProj.star (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) (M : Mat n) : p Mᴴ = (p M)ᴴ :=
  hp.eq h (h.star _ (hp.mem M)) fun X hX => by
    have := congrArg Star.star (hp.tr M _ (h.star X hX))
    rwa [← trace_conjTranspose, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm, trace_mul_comm Mᴴ] at this

theorem IsProj.symm (hp : IsProj 𝔤 p) (M N : Mat n) : (p M * N).trace = (p N * M).trace := by
  rw [← hp.tr N _ (hp.mem M), ← hp.tr M _ (hp.mem N), trace_mul_comm]

theorem trace_mul_vecMulVec₂ (X : Mat n) (v w : Fin n → ℂ) : (X * vecMulVec v w).trace = w ⬝ᵥ X *ᵥ v := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
theorem IsProj.conj (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) {ρ : Param Γ n} (hs : Stable ρ 𝔤) (g : Γ) (M : Mat n) :
    p ((ρ g).val * M) * (ρ g).val = (ρ g).val * p (M * (ρ g).val) := by
  have u1 : (ρ g).valᴴ * (ρ g).val = 1 := (ρ g).2.1
  have u2 : (ρ g).val * (ρ g).valᴴ = 1 := (ρ g).2.2
  have e : p ((ρ g).val * M) = (ρ g).val * p (M * (ρ g).val) * (ρ g).valᴴ := hp.eq h (hs g _ (hp.mem _)) fun X hX => by
    have m := hs g⁻¹ X hX
    rw [map_inv, show ((ρ g)⁻¹).val = (ρ g).valᴴ from rfl, conjTranspose_conjTranspose] at m
    have := hp.tr (M * (ρ g).val) _ m
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, this, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, u2, one_mul]
  rw [e, mul_assoc, u1, mul_one]

def tp (a b : Fin n → ℂ) : (Fin 2 → Fin n) → ℂ := fun s => a (s 0) * b (s 1)
theorem sum_fin_two_fun (f : (Fin 2 → Fin n) → ℂ) : ∑ s, f s = ∑ i, ∑ j, f ![i, j] := by
  rw [← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Fin n)).symm.sum_comp]; rfl
theorem tensorPower_two_mulVec_tensorVec (U : Mat n) (a b) : tensorPower 2 U *ᵥ tp a b = tp (U *ᵥ a) (U *ᵥ b) := by
  ext s
  simp only [mulVec, dotProduct, tp, sum_fin_two_fun, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [tensorPower]; ring
theorem tp_vecMul_tensorPower_two (U : Mat n) (a b) : tp a b ᵥ* tensorPower 2 U = tp (a ᵥ* U) (b ᵥ* U) := by
  ext s
  simp only [vecMul, dotProduct, tp, sum_fin_two_fun, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [tensorPower]; ring
theorem tp_dotProduct_tp (a b c d : Fin n → ℂ) : tp a b ⬝ᵥ tp c d = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [dotProduct, tp, sum_fin_two_fun, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring
theorem tp_single_single (s : Fin 2 → Fin n) : tp (Pi.single (s 0) 1) (Pi.single (s 1) 1) = Pi.single s (1 : ℂ) := by
  ext t
  simp only [tp, Pi.single_apply, funext_iff, Fin.forall_fin_two]
  by_cases h0 : t 0 = s 0 <;> by_cases h1 : t 1 = s 1 <;> simp [h0, h1]
theorem tensorPowerOperator_ext_tensorVec {A B : TensorPowerOperator 2 n} (h : ∀ a b c d, tp a b ⬝ᵥ A *ᵥ tp c d = tp a b ⬝ᵥ B *ᵥ tp c d) : A = B := by
  ext s t
  simpa [tp_single_single] using h (Pi.single (s 0) 1) (Pi.single (s 1) 1) (Pi.single (t 0) 1) (Pi.single (t 1) 1)
theorem proj_two (s t : Fin 2 → Fin n) : proj true 2 n s t = 2⁻¹ * ((if s = t then 1 else 0) + if s = ![t 1, t 0] then 1 else 0) := by
  have : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have e : t ∘ Equiv.swap 0 1 = ![t 1, t 0] := by ext i; fin_cases i <;> simp
  simp only [proj, of_apply, this]
  rw [Finset.sum_pair (by decide), e]; simp
theorem tp_vecMul_proj_eq_symmetrization (a b : Fin n → ℂ) : tp a b ᵥ* proj true 2 n = (2⁻¹ : ℂ) • (tp a b + tp b a) := by
  ext t
  simp [vecMul, dotProduct, proj_two, mul_add, Finset.sum_add_distrib, tp]; ring
theorem proj_symmetric_mulVec_tensorVec (a b : Fin n → ℂ) : proj true 2 n *ᵥ tp a b = (2⁻¹ : ℂ) • (tp a b + tp b a) := by
  rw [← tp_vecMul_proj_eq_symmetrization, ← vecMul_transpose]
  congr 1
  ext s t
  simp only [transpose_apply, proj_two, funext_iff, Fin.forall_fin_two, cons_val_zero, cons_val_one]
  simp only [eq_comm (a := t _), and_comm]

def om (p : Mat n →ₗ[ℂ] Mat n) : TensorPowerOperator 2 n := of fun s t => p (single (t 0) (s 0) 1) (s 1) (t 1)
theorem tp_dotProduct_om_mulVec (w z v u : Fin n → ℂ) : tp w z ⬝ᵥ om p *ᵥ tp v u = z ⬝ᵥ p (vecMulVec v w) *ᵥ u := by
  have e : vecMulVec v w = ∑ i, ∑ k, (v k * w i) • single k i (1 : ℂ) := by
    rw [Finset.sum_comm]
    conv_lhs => rw [matrix_eq_sum_single (vecMulVec v w)]
    simp [vecMulVec_apply]
  simp only [e, map_sum, map_smul, sum_mulVec, dotProduct_sum]
  simp only [mulVec, dotProduct, tp, sum_fin_two_fun, om, of_apply, cons_val_zero, cons_val_one, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

def Ident (p : Mat n →ₗ[ℂ] Mat n) (c : ℂ) : Prop :=
  ∀ v w u, p (vecMulVec v w) *ᵥ u + p (vecMulVec u w) *ᵥ v = c • ((w ⬝ᵥ v) • u + (w ⬝ᵥ u) • v)

theorem ident (t : St_tensor) (hn : 0 < n) (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) {ρ : Param Γ n} (hs : Stable ρ 𝔤) (hi : Irred (pw true 2 ρ)) : ∃ c, Ident p c := by
  obtain ⟨c, hc⟩ := ((t.2 Γ n ρ hn true 2).2.1 hi).2 (om p) fun g => tensorPowerOperator_ext_tensorVec fun w z v u => by
    rw [← mulVec_mulVec, tensorPower_two_mulVec_tensorVec, tp_dotProduct_om_mulVec, ← mulVec_mulVec, dotProduct_mulVec (tp w z), tp_vecMul_tensorPower_two, tp_dotProduct_om_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← mul_vecMulVec, ← vecMulVec_mul, hp.conj h hs]
  refine ⟨c, fun v w u => ?_⟩
  refine dotProduct_eq _ _ fun z => ?_
  have e := congrArg (fun A => tp w z ⬝ᵥ A *ᵥ tp v u) hc
  simp only [← mulVec_mulVec, smul_mulVec] at e
  rw [dotProduct_mulVec (tp w z) (proj _ _ _), tp_vecMul_proj_eq_symmetrization, proj_symmetric_mulVec_tensorVec] at e
  simp only [mulVec_smul, mulVec_add, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, tp_dotProduct_om_mulVec, tp_dotProduct_tp, smul_eq_mul] at e
  have s1 := hp.symm (vecMulVec v z) (vecMulVec u w)
  have s2 := hp.symm (vecMulVec u z) (vecMulVec v w)
  simp only [trace_mul_vecMulVec₂] at s1 s2
  rw [dotProduct_comm, dotProduct_comm _ z]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul]
  linear_combination 2 * e - 2⁻¹ * s1 - 2⁻¹ * s2
end GeneralLinearForms.Cuspidal.CasimirHermitianTopEigenspace
