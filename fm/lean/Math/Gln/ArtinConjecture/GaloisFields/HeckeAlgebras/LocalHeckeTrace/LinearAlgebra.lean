import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
variable {L : Type} [Field L] {H : Type} [AddCommGroup H] [Module L H]

def rootPoly (s : Finset L) (k : ℕ) : L[X] := ∏ a ∈ s, (X - C a) ^ k

theorem ker_rootPoly (T : Module.End L H) (s : Finset L) (k : ℕ) :
    LinearMap.ker (aeval T (rootPoly s k)) ≤ ⨆ a ∈ s, T.maxGenEigenspace a := by
  induction s using Finset.induction_on with
  | empty => intro x hx; simpa [rootPoly] using hx
  | @insert a s ha ih =>
    have hco : IsCoprime ((X - C a) ^ k) (rootPoly s k) :=
      IsCoprime.prod_right fun b hb => ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id)
        (fun h : a = b => ha (h ▸ hb))).pow
    unfold rootPoly at hco ih ⊢
    rw [Finset.prod_insert ha, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hco]
    refine sup_le (fun x hx => ?_) (ih.trans (iSup₂_le fun b hb =>
      le_iSup₂_of_le (f := fun a _ => T.maxGenEigenspace a) b (Finset.mem_insert_of_mem hb) le_rfl))
    refine le_iSup₂_of_le (f := fun a _ => T.maxGenEigenspace a) a (Finset.mem_insert_self _ _) le_rfl ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨k, ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using hx

theorem mem_part (T : Module.End L H) (p : L → Prop) (x : H) :
    x ∈ ⨆ a : {a : L // p a}, T.maxGenEigenspace a.1 ↔
      ∃ s : Finset L, (∀ a ∈ s, p a) ∧ ∃ k : ℕ, aeval T (rootPoly s k) x = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
      refine ⟨{a.1}, by simp [a.2], k, ?_⟩
      simpa [rootPoly, Algebra.algebraMap_eq_smul_one] using hk
    | zero => exact ⟨∅, by simp, 0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, k, hk⟩ := hx
      obtain ⟨s', hs', k', hk'⟩ := hy
      refine ⟨s ∪ s', fun a ha => (Finset.mem_union.1 ha).elim (hs a) (hs' a), k + k', ?_⟩
      have key : ∀ (t : Finset L) (j : ℕ) (z : H), t ⊆ s ∪ s' → j ≤ k + k' → aeval T (rootPoly t j) z = 0 →
          aeval T (rootPoly (s ∪ s') (k + k')) z = 0 := by
        intro t j z ht hj hz
        obtain ⟨q, hq⟩ : rootPoly t j ∣ rootPoly (s ∪ s') (k + k') :=
          (Finset.prod_dvd_prod_of_dvd (fun a => (X - C a) ^ j) (fun a => (X - C a) ^ (k + k'))
            fun a _ => pow_dvd_pow _ hj).trans (Finset.prod_dvd_prod_of_subset _ _ _ ht)
        rw [hq, mul_comm, map_mul, Module.End.mul_apply, hz, map_zero]
      rw [map_add, key s k x Finset.subset_union_left (Nat.le_add_right _ _) hk,
        key s' k' y Finset.subset_union_right (Nat.le_add_left _ _) hk', add_zero]
  · rintro ⟨s, hs, k, hk⟩
    have h : (⨆ a ∈ s, T.maxGenEigenspace a) ≤ ⨆ a : {a : L // p a}, T.maxGenEigenspace a.1 :=
      iSup₂_le fun a ha => le_iSup (fun a : {a : L // p a} => T.maxGenEigenspace a.1) ⟨a, hs a ha⟩
    exact h (ker_rootPoly T s k hk)

theorem part_stable (T : Module.End L H) (Z : Submodule L H) (hT : ∀ z ∈ Z, T z ∈ Z) (Ψ : Module.End L Z)
    (hc : ∀ z : Z, ((Ψ ⟨T z, hT z z.2⟩ : Z) : H) = T (Ψ z)) (p : L → Prop) (z : Z)
    (hz : (z : H) ∈ ⨆ a : {a : L // p a}, T.maxGenEigenspace a.1) :
    ((Ψ z : Z) : H) ∈ ⨆ a : {a : L // p a}, T.maxGenEigenspace a.1 := by
  obtain ⟨s, hs, k, hk⟩ := (mem_part T p _).1 hz
  refine (mem_part T p _).2 ⟨s, hs, k, ?_⟩
  have hC : Commute Ψ (T.restrict hT) := LinearMap.ext fun y => Subtype.ext (hc y)
  have h1 : ∀ (q : L[X]) (y : Z), aeval T q (y : H) = ((aeval (T.restrict hT) q y : Z) : H) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => intro y; simp [Algebra.algebraMap_eq_smul_one]
    | add q r hq hr => intro y; simp [hq, hr]
    | monomial m a h =>
      intro y
      simp only [pow_succ, ← mul_assoc]
      simp only [map_mul (aeval T) (C a * X ^ m) X, map_mul (aeval (T.restrict hT)) (C a * X ^ m) X, aeval_X,
        Module.End.mul_apply]
      exact h ⟨T y, hT y y.2⟩
  rw [h1] at hk ⊢
  have h2 : Commute Ψ (aeval (T.restrict hT) (rootPoly s k)) := by
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton L (T.restrict hT) (p := rootPoly s k)) hC
  have := LinearMap.congr_fun h2 z
  rw [Module.End.mul_apply, Module.End.mul_apply] at this
  rw [← this, (ZeroMemClass.coe_eq_zero).1 hk, map_zero, Submodule.coe_zero]

theorem maxGen_stable (T : Module.End L H) (Z : Submodule L H) (hT : ∀ z ∈ Z, T z ∈ Z) (Ψ : Module.End L Z)
    (hc : ∀ z : Z, ((Ψ ⟨T z, hT z z.2⟩ : Z) : H) = T (Ψ z)) (b : L) (z : Z)
    (hz : (z : H) ∈ T.maxGenEigenspace b) : ((Ψ z : Z) : H) ∈ T.maxGenEigenspace b := by
  have := part_stable T Z hT Ψ hc (fun a => a = b) z
    ((le_iSup (fun a : {a : L // a = b} => T.maxGenEigenspace a.1) ⟨b, rfl⟩) hz)
  have h : (⨆ a : {a : L // a = b}, T.maxGenEigenspace a.1) ≤ T.maxGenEigenspace b := iSup_le fun a => le_of_eq (by rw [a.2])
  exact h this

theorem trace_hom {Y : Type} [AddCommGroup Y] [Module L Y] [FiniteDimensional L Y] {W : Type} [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] (Φ : Module.End L Y →ₐ[L] Module.End L W) :
    ∃ d : ℕ, Module.finrank L W = d * Module.finrank L Y ∧
      ∀ A, LinearMap.trace L W (Φ A) = (d : L) * LinearMap.trace L Y A := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · have h1 : (1 : Module.End L W) = 0 := by
      rw [← map_one Φ, Subsingleton.elim (1 : Module.End L Y) 0, map_zero]
    have hW : Subsingleton W := ⟨fun a b => (LinearMap.congr_fun h1 a).trans (LinearMap.congr_fun h1 b).symm⟩
    refine ⟨0, ?_, fun A => ?_⟩
    · simp [Module.finrank_zero_of_subsingleton]
    · rw [Subsingleton.elim A 0, map_zero, map_zero, map_zero, mul_zero]
  · let b := Module.finBasis L Y
    let k : Fin (Module.finrank L Y) := ⟨0, Module.finrank_pos⟩
    let Ψ : Matrix (Fin (Module.finrank L Y)) (Fin (Module.finrank L Y)) L →ₐ[L] Module.End L W :=
      Φ.comp (LinearMap.toMatrixAlgEquiv b).symm.toAlgHom
    let E : Module.End L W := Ψ (Matrix.single k k 1)
    have hE : E * E = E := by show Ψ _ * Ψ _ = Ψ _; rw [← map_mul, Matrix.single_mul_single_same, one_mul]
    have hp : LinearMap.IsProj (LinearMap.range E) E := ⟨fun x => LinearMap.mem_range_self _ x,
      fun x ⟨y, hy⟩ => by rw [← hy, ← Module.End.mul_apply, hE]⟩
    let d := Module.finrank L (LinearMap.range E)
    have key : ∀ M, LinearMap.trace L W (Ψ M) = (d : L) * Matrix.trace M := by
      intro M
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [map_sum]
      have hs : ∀ i j, LinearMap.trace L W (Ψ (Matrix.single i j (M i j))) = if i = j then (d : L) * M i j else 0 := by
        intro i j
        have e : Matrix.single i j (M i j) = M i j • (Matrix.single i k 1 * Matrix.single k j 1) := by
          rw [Matrix.single_mul_single_same, Matrix.smul_single, one_mul, smul_eq_mul, mul_one]
        rw [e, map_smul, map_mul, map_smul, LinearMap.trace_mul_comm, ← map_mul]
        split
        · next h =>
          subst h
          rw [Matrix.single_mul_single_same, one_mul, smul_eq_mul, mul_comm]
          exact congrArg (· * M i i) hp.trace
        · next h => rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h), map_zero, map_zero, smul_zero]
      simp [hs, Matrix.trace, Finset.mul_sum]
    have key' : ∀ A, LinearMap.trace L W (Φ A) = (d : L) * LinearMap.trace L Y A := by
      intro A
      have := key (LinearMap.toMatrixAlgEquiv b A)
      rw [show Ψ (LinearMap.toMatrixAlgEquiv b A) = Φ A by simp [Ψ]] at this
      rw [this, LinearMap.trace_eq_matrix_trace L b A]
      rfl
    refine ⟨d, ?_, key'⟩
    have h1 : Φ (1 : Module.End L Y) = 1 := map_one Φ
    let b' : Matrix (Fin (Module.finrank L Y)) (Fin (Module.finrank L Y)) L := 1
    have hsum : (1 : Module.End L W) = ∑ i, Ψ (Matrix.single i i 1) := by
      rw [← map_sum, ← map_one Ψ]
      congr 1
      ext i j
      rw [Matrix.sum_apply]
      by_cases h : i = j
      · subst h; simp [Matrix.single_apply]
      · rw [Matrix.one_apply_ne h, Finset.sum_eq_zero fun x _ => Matrix.single_apply_of_ne _ _ _ _ _ (fun hx => h (hx.1.symm.trans hx.2))]
    have hfd : ∀ i, Module.finrank L (LinearMap.range (Ψ (Matrix.single i i 1))) = d := by
      intro i
      refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear
        ((Ψ (Matrix.single k i 1)).restrict (fun x ⟨y, hy⟩ => ?_))
        ((Ψ (Matrix.single i k 1)).restrict (fun x ⟨y, hy⟩ => ?_)) ?_ ?_)
      · exact ⟨Ψ (Matrix.single k i 1) y, by
          rw [← hy]
          simp only [E, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_same, one_mul]⟩
      · exact ⟨Ψ (Matrix.single i k 1) y, by
          rw [← hy]
          simp only [E, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_same, one_mul]⟩
      · ext ⟨x, y, hy⟩
        simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.id_apply, ← hy, E, ← Module.End.mul_apply,
          ← map_mul, Matrix.single_mul_single_same, one_mul]
      · ext ⟨x, y, hy⟩
        simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.id_apply, ← hy, E, ← Module.End.mul_apply,
          ← map_mul, Matrix.single_mul_single_same, one_mul]
    clear b'
    let v : W →ₗ[L] ∀ i, LinearMap.range (Ψ (Matrix.single i i 1)) :=
      LinearMap.pi fun i => LinearMap.rangeRestrict (Ψ (Matrix.single i i 1))
    let u : (∀ i, LinearMap.range (Ψ (Matrix.single i i 1))) →ₗ[L] W :=
      ∑ i, (LinearMap.range (Ψ (Matrix.single i i 1))).subtype.comp (LinearMap.proj i)
    have huv : ∀ x, u (v x) = x := fun x => by
      have := LinearMap.congr_fun hsum x
      simpa [u, v, LinearMap.sum_apply] using this.symm
    have hvu : ∀ y, v (u y) = y := fun y => by
      funext i
      refine Subtype.ext ?_
      choose z hz using fun j => (y j).2
      show Ψ (Matrix.single i i 1) (u y) = (y i : W)
      simp only [u, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [← hz i, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_same, one_mul]
      · intro j _ hj
        rw [← hz j, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hj), map_zero,
          LinearMap.zero_apply]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [(LinearEquiv.ofLinear v u (LinearMap.ext hvu) (LinearMap.ext huv)).finrank_eq, Module.finrank_pi_fintype]
    simp [hfd, mul_comm]

theorem finrank_trace_eq_of_semilinear {L' : Type} [Field L'] (ι : L ≃+* L') {W : Type} [AddCommGroup W] [Module L' W] [FiniteDimensional L' W]
    (g : H ≃+ W) (hg : ∀ a x, g (a • x) = ι a • g x) :
    Module.finrank L H = Module.finrank L' W ∧ ∀ (A : Module.End L H) (T : Module.End L' W),
      (∀ x, g (A x) = T (g x)) → LinearMap.trace L H A = ι.symm (LinearMap.trace L' W T) := by
  let b := Module.finBasis L' W
  let r : H ≃ₗ[L] (Fin (Module.finrank L' W) → L) :=
    { toFun := fun x i => ι.symm (b.equivFun (g x) i)
      map_add' := fun x y => by funext i; simp [map_add]
      map_smul' := fun a x => by funext i; simp [hg, map_smul, map_mul]
      invFun := fun v => g.symm (b.equivFun.symm fun i => ι (v i))
      left_inv := fun x => by simp
      right_inv := fun v => by funext i; simp [-Module.Basis.equivFun_apply, -Module.Basis.equivFun_symm_apply] }
  let c : Module.Basis (Fin (Module.finrank L' W)) L H := Module.Basis.ofEquivFun r
  refine ⟨by rw [Module.finrank_eq_card_basis c, Fintype.card_fin], fun A T hAT => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace L c, LinearMap.trace_eq_matrix_trace L' b]
  simp only [Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hci : g (c i) = b i := by
    have : c i = g.symm (b.equivFun.symm fun j => ι ((Pi.single i 1 : _ → L) j)) := by simp [c, r]
    rw [this, AddEquiv.apply_symm_apply]
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rcases eq_or_ne j i with rfl | h <;> simp [Finsupp.single_apply, *, Ne.symm]
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  show c.repr (A (c i)) i = _
  rw [show c.repr (A (c i)) i = ι.symm (b.equivFun (g (A (c i))) i) from rfl, hAT, hci]
  rfl
end ArtinGaloisProofs.ProductLevelLocalAction
