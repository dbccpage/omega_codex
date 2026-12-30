import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate
namespace ArtinGaloisProofs.SymplecticDiagonalization

structure Dat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  g : E →ₗ[ℂ] E
  j : E → E
  V : Submodule ℂ E
  hg : ∀ x y, ⟪g x, g y⟫_ℂ = ⟪x, y⟫_ℂ
  hjj : ∀ x ∈ V, j (j x) = -x
  hji : ∀ x ∈ V, ∀ y ∈ V, ⟪j x, j y⟫_ℂ = ⟪y, x⟫_ℂ
  hjs : ∀ (c : ℂ) x, j (c • x) = conj c • j x
  hgj : ∀ x, g (j x) = j (g x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma inner_g_eig (D : Dat E) {w x : E} {ν : ℂ} (hw : ⟪w, w⟫_ℂ = 1) (hgw : D.g w = ν • w)
    (h : ⟪w, x⟫_ℂ = 0) : ⟪w, D.g x⟫_ℂ = 0 := by
  have hν : ν ≠ 0 := by
    rintro rfl
    have := D.hg w w
    rw [hgw, zero_smul, inner_zero_left, hw] at this
    exact zero_ne_one this
  have := D.hg w x
  rw [hgw, inner_smul_left, h] at this
  exact (mul_eq_zero.mp this).resolve_left (by simpa using hν)

lemma inner_self_j (D : Dat E) {u : E} (hu : u ∈ D.V) (hju : D.j u ∈ D.V) : ⟪u, D.j u⟫_ℂ = 0 := by
  have h := D.hji (D.j u) hju u hu
  rw [D.hjj u hu, inner_neg_left] at h
  linear_combination (-(1 : ℂ) / 2) * h

lemma mem_orthogonal_span_pair {a b x : E} :
    x ∈ (Submodule.span ℂ (Set.range ![a, b]))ᗮ ↔ ⟪a, x⟫_ℂ = 0 ∧ ⟪b, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h a (Submodule.subset_span ⟨0, rfl⟩), h b (Submodule.subset_span ⟨1, rfl⟩)⟩
  · rintro ⟨ha, hb⟩ u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i <;> simp [ha, hb]
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]

variable [FiniteDimensional ℂ E]

theorem pairs (D : Dat E) (k : ℕ) : ∀ (U : Submodule ℂ E), Module.finrank ℂ U = k → U ≤ D.V →
    (∀ x ∈ U, D.g x ∈ U) → (∀ x ∈ U, D.j x ∈ U) →
    ∃ m, ∃ u : Fin m → E, 2 * m = k ∧ (∀ a, u a ∈ U) ∧ (∀ a, ∃ μ : ℂ, D.g (u a) = μ • u a) ∧
      (∀ a, ⟪u a, u a⟫_ℂ = 1) ∧ (∀ a b, a ≠ b → ⟪u a, u b⟫_ℂ = 0) ∧
      ∀ a b, ⟪u a, D.j (u b)⟫_ℂ = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U hk hUV hgU hjU
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact ⟨0, Fin.elim0, rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0⟩
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (hk ▸ hpos)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (D.g.restrict hgU)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : (v : E) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hgv : D.g v = μ • (v : E) := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    simpa using congrArg Subtype.val this
  set u₀ : E := ((‖(v : E)‖ : ℂ)⁻¹) • (v : E) with hu₀
  have hu₀U : u₀ ∈ U := U.smul_mem _ v.2
  have hu₀V : u₀ ∈ D.V := hUV hu₀U
  have hu₀n : ‖u₀‖ = 1 := by
    rw [hu₀, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hu₀1 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₀n]; simp
  have hgu₀ : D.g u₀ = μ • u₀ := by rw [hu₀, map_smul, hgv, smul_comm]
  set w₀ : E := D.j u₀ with hw₀
  have hw₀U : w₀ ∈ U := hjU _ hu₀U
  have hw₀V : w₀ ∈ D.V := hUV hw₀U
  have hw₀1 : ⟪w₀, w₀⟫_ℂ = 1 := by rw [hw₀, D.hji u₀ hu₀V u₀ hu₀V, hu₀1]
  have hw₀n : ‖w₀‖ = 1 := by rw [@norm_eq_sqrt_re_inner ℂ, hw₀1]; simp
  have hgw₀ : D.g w₀ = conj μ • w₀ := by rw [hw₀, D.hgj, hgu₀, D.hjs]
  have huw : ⟪u₀, w₀⟫_ℂ = 0 := inner_self_j D hu₀V hw₀V
  have hwu : ⟪w₀, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, huw, map_zero]
  set K₁ := Submodule.span ℂ (Set.range ![u₀, w₀]) with hK₁
  have hK₁U : K₁ ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu₀U
    · exact hw₀U
  have hon : Orthonormal ℂ ![u₀, w₀] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu₀n, hw₀n, huw, hwu]
  have hK₁2 : Module.finrank ℂ K₁ = 2 := by
    rw [hK₁, finrank_span_eq_card hon.linearIndependent]; simp
  set U' := K₁ᗮ ⊓ U with hU'
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hK₁U
  rw [hK₁2, hk] at hdim
  have memU' : ∀ x, x ∈ U' ↔ (⟪u₀, x⟫_ℂ = 0 ∧ ⟪w₀, x⟫_ℂ = 0) ∧ x ∈ U := by
    intro x; rw [hU', Submodule.mem_inf, hK₁, mem_orthogonal_span_pair]
  have hU'U : U' ≤ U := inf_le_right
  have hgU' : ∀ x ∈ U', D.g x ∈ U' := by
    intro x hx
    rw [memU'] at hx ⊢
    exact ⟨⟨inner_g_eig D hu₀1 hgu₀ hx.1.1, inner_g_eig D hw₀1 hgw₀ hx.1.2⟩, hgU _ hx.2⟩
  have hjU' : ∀ x ∈ U', D.j x ∈ U' := by
    intro x hx
    have hxV : x ∈ D.V := hUV ((memU' x).mp hx).2
    rw [memU'] at hx ⊢
    refine ⟨⟨?_, ?_⟩, hjU _ hx.2⟩
    · have h := D.hji (D.j x) (hUV (hjU _ hx.2)) u₀ hu₀V
      rw [D.hjj x hxV, inner_neg_left, ← hw₀, ← inner_conj_symm, hx.1.2] at h
      rw [← h]; simp
    · rw [hw₀, D.hji u₀ hu₀V x hxV, ← inner_conj_symm, hx.1.1, map_zero]
  have hU'dim : Module.finrank ℂ U' = k - 2 := by rw [hU']; omega
  obtain ⟨m, u, hm, huU, hue, hu1, huo, huj⟩ :=
    ih (k - 2) (by omega) U' hU'dim (le_trans hU'U hUV) hgU' hjU'
  have hmem : ∀ a, (⟪u₀, u a⟫_ℂ = 0 ∧ ⟪w₀, u a⟫_ℂ = 0) ∧ u a ∈ U := fun a => (memU' _).mp (huU a)
  have hmemj : ∀ a, (⟪u₀, D.j (u a)⟫_ℂ = 0 ∧ ⟪w₀, D.j (u a)⟫_ℂ = 0) ∧ D.j (u a) ∈ U :=
    fun a => (memU' _).mp (hjU' _ (huU a))
  refine ⟨m + 1, Fin.cons u₀ u, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hu₀U
    · simpa using (hmem a).2
  · intro a
    refine Fin.cases ?_ (fun a => ?_) a
    · exact ⟨μ, by simpa using hgu₀⟩
    · simpa using hue a
  · intro a
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hu₀1
    · simpa using hu1 a
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · intro h; exact absurd rfl h
    · intro _; simpa using (hmem b).1.1
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← inner_conj_symm, (hmem a).1.1, map_zero]
    · intro h; simpa using huo a b (fun e => h (by rw [e]))
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simpa using huw
    · simpa using (hmemj b).1.1
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hw₀, ← inner_conj_symm, (hmem a).1.2, map_zero]
    · simpa using huj a b

end ArtinGaloisProofs.SymplecticDiagonalization
