import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.TensorFactors
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
set_option autoImplicit false
open Polynomial
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility

theorem exists_poly {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (P : Set K) {x : V}
    (hx : x ∈ ⨆ a ∈ P, T.maxGenEigenspace a) :
    ∃ Q : K[X], Q ≠ 0 ∧ (∀ a, Q.IsRoot a → a ∈ P) ∧ aeval T Q x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => ∃ Q : K[X], Q ≠ 0 ∧ (∀ a, Q.IsRoot a → a ∈ P) ∧ aeval T Q x = 0)
    hx ?_ ⟨1, one_ne_zero, fun a ha => by simp at ha, map_zero _⟩ ?_
  · intro a y hy
    by_cases ha : a ∈ P
    · rw [iSup_pos ha, Module.End.mem_maxGenEigenspace] at hy
      obtain ⟨k, hk⟩ := hy
      refine ⟨(X - C a) ^ k, pow_ne_zero _ (X_sub_C_ne_zero a), fun b hb => ?_, ?_⟩
      · rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C] at hb
        rwa [sub_eq_zero.1 (eq_zero_of_pow_eq_zero hb)]
      · rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
        exact hk
    · rw [iSup_neg ha, Submodule.mem_bot] at hy
      exact ⟨1, one_ne_zero, fun a ha => by simp at ha, by rw [hy, map_zero]⟩
  · rintro y z ⟨Q, hQ, hQr, hQy⟩ ⟨R, hR, hRr, hRz⟩
    refine ⟨Q * R, mul_ne_zero hQ hR, fun a ha => ?_, ?_⟩
    · rcases (root_mul.1 ha) with h | h
      exacts [hQr a h, hRr a h]
    · have e1 : aeval T (Q * R) y = 0 := by rw [mul_comm, map_mul, Module.End.mul_apply, hQy, map_zero]
      have e2 : aeval T (Q * R) z = 0 := by rw [map_mul, Module.End.mul_apply, hRz, map_zero]
      rw [map_add, e1, e2, add_zero]

theorem ker_le {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (P : Set ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (hP : ∀ a, Q.IsRoot a → a ∈ P) : LinearMap.ker (aeval T Q) ≤ ⨆ a ∈ P, T.maxGenEigenspace a := by
  have key : ∀ s : Finset ℂ, ↑s ⊆ P →
      LinearMap.ker (aeval T (∏ a ∈ s, (X - C a) ^ Q.rootMultiplicity a)) ≤ ⨆ a ∈ P, T.maxGenEigenspace a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ x hx
      simp at hx
      simp [hx]
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have hco : IsCoprime ((X - C a) ^ Q.rootMultiplicity a) (∏ b ∈ s, (X - C b) ^ Q.rootMultiplicity b) :=
        IsCoprime.prod_right fun b hb =>
          ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (by rintro rfl; exact ha hb)).isUnit).pow)
      rw [← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hco]
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      refine sup_le (le_trans (fun x hx => ?_) (le_biSup _ hs.1)) (ih hs.2)
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨Q.rootMultiplicity a, ?_⟩
      rw [LinearMap.mem_ker, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hx
      exact hx
  have hfac : Q = C Q.leadingCoeff * ∏ a ∈ Q.roots.toFinset, (X - C a) ^ Q.rootMultiplicity a := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots]
    rw [Finset.prod_multiset_map_count]
    simp_rw [count_roots]
  intro x hx
  rw [hfac, LinearMap.mem_ker, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul, LinearMap.smul_apply,
    smul_eq_zero] at hx
  refine key _ (fun a ha => ?_) (hx.resolve_left (leadingCoeff_ne_zero.2 hQ))
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ] at ha
  exact hP a ha

theorem semi_aeval {K L : Type} [Field K] [Field L] (ι : K →+* L) {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W] (e : V →+ W) (he : ∀ (a : K) x, e (a • x) = ι a • e x) (T : Module.End K V)
    (E : Module.End L W) (hE : ∀ x, E (e x) = e (T x)) (Q : K[X]) (x : V) :
    aeval E (Q.map ι) (e x) = e (aeval T Q x) := by
  induction Q using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    rw [map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, he]
    refine congrArg _ ?_
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hE, ih]

theorem exists_poly_semi {K : Type} [Field K] (ι : K ≃+* ℂ) {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module ℂ W] (e : V →+ W) (he : ∀ (a : K) x, e (a • x) = ι a • e x) (T : Module.End K V)
    (E : Module.End ℂ W) (hE : ∀ x, E (e x) = e (T x)) (P : Set K) {x : V} (hx : x ∈ ⨆ a ∈ P, T.maxGenEigenspace a) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ (∀ a, Q.IsRoot a → ι.symm a ∈ P) ∧ aeval E Q (e x) = 0 := by
  obtain ⟨Q, hQ, hr, hx⟩ := exists_poly T P hx
  refine ⟨Q.map ι.toRingHom, (Polynomial.map_ne_zero_iff ι.injective).2 hQ, fun a ha => hr _ ?_, ?_⟩
  · rw [← RingEquiv.apply_symm_apply ι a] at ha
    exact (isRoot_map_iff ι.injective).1 ha
  · rw [semi_aeval ι.toRingHom e he T E hE, hx, map_zero]

section factor
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {H : Type} [AddCommGroup H] [Module ℂ H] (g : (⨂[ℂ] j, V j) →ₗ[ℂ] H)

omit [Fintype ι] in
theorem act_aeval (i : ι) (T : Module.End ℂ (V i)) (E : Module.End ℂ H) (hE : ∀ z, E (g z) = g (upd i T z)) (Q : ℂ[X])
    (z : ⨂[ℂ] j, V j) : aeval E Q (g z) = g (upd i (aeval T Q) z) := by
  have := semi_aeval (RingHom.id ℂ) g.toAddMonoidHom (fun a x => g.map_smul a x) (upd i T) E hE Q z
  rw [Polynomial.map_id] at this
  rw [← aeval_algHom_apply]
  exact this

omit [Fintype ι] in
theorem factorSupport_le_genEigenspaceSum (hg : Function.Injective g) (i : ι) (T : Module.End ℂ (V i)) (E : Module.End ℂ H)
    (hE : ∀ z, E (g z) = g (upd i T z)) (P : Set ℂ) {y : ⨂[ℂ] j, V j}
    (h : ∃ Q : ℂ[X], Q ≠ 0 ∧ (∀ a, Q.IsRoot a → a ∈ P) ∧ aeval E Q (g y) = 0) :
    factorSupport y i ≤ ArtinGalois.Fam.gE T P := by
  obtain ⟨Q, hQ, hr, hy⟩ := h
  rw [act_aeval g i T E hE Q y, ← map_zero g] at hy
  exact le_trans (iInf₂_le (aeval T Q) (hg hy)) (ker_le T P Q hQ hr)

omit [Fintype ι] in
theorem factorSupport_le_eigenspace (hg : Function.Injective g) (i : ι) (T : Module.End ℂ (V i)) (E : Module.End ℂ H)
    (hE : ∀ z, E (g z) = g (upd i T z)) (a : ℂ) {y : ⨂[ℂ] j, V j} (h : E (g y) = a • g y) :
    factorSupport y i ≤ LinearMap.ker (T - a • 1) := by
  refine iInf₂_le (T - a • 1) (hg ?_)
  rw [map_zero, map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
    map_smul, ← hE, h, sub_self]

end factor
end ArtinGaloisProofs.TensorFactorIrreducibility
