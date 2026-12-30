import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.UnipotentCommutation
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

omit [Field Om] in
theorem au_mono_subgroup {N : B.HDiv ka K} {φ : Fam ka K k → Om} {Δ Δ'} (h : IsLeftRightInvariantOfLevel Δ N φ) (e : Δ' ≤ Δ) : IsLeftRightInvariantOfLevel Δ' N φ :=
  ⟨h.1, fun g hg γ hγ => h.2 g hg γ (e hγ)⟩

theorem constantTerm_constantTerm_eq_zero (g0 : G0) (c0 : C0) (f1 : F1) (fb : F1b) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N : B.HDiv ka K} {φ : Fam ka K k → Om} (au : IsLeftRightInvariantOfLevel ⊤ N φ)
    {i j : ℕ} (hj : j ≤ i) (h0 : ∀ g, IsAdelicFamily g → ct j φ g = 0) {G : Fam ka K k} (hG : IsAdelicFamily G) : ct j (ct i φ) G = 0 := by
  have c := fun l g u => ((c0 ka K Om gen K0 om ψ k fr N φ).2 l).2 g u (au_mono_subgroup au le_top)
  have aU : ∀ l u, AdV u → IsAdelicFamily (uj l u : Fam ka K k) := fun l u h => (c l G u hG h).2.1
  have sm : ∀ l g, IsAdelicFamily g → IsInvariantModDivisorAndRational fun u => φ (uj l u * g) := fun l g h => (c l g _ h (isAdelicVector_const 0)).1
  have F := f1 ka K Om gen K0 om ψ 0 fr (Fin k × Fin k)
  let φ0 : Fam ka K k → Om := fun g => av fun z => φ (uj i (UpperRightTruncation i j z) * g)
  have a1 : ∀ l, (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) → ∀ g, IsAdelicFamily g → ct l φ0 g = ct l φ g := fun l hl g hg => by
    obtain ⟨D, hD⟩ := sm l g hg
    simp only [ct, φ0, hl, ← mul_assoc, ← uj_add₂]
    rw [fubini_average_average_comm f1 fb fr _ D]
    · rw [average_congr_adelic (f' := fun _ => av fun u => φ (uj l u * g))]
      · exact (F _ ⟨0, fun _ _ _ _ _ => rfl⟩).2.2.1 _ fun _ _ => rfl
      · intro z hz
        simpa [add_comm] using (F _ (sm l g hg)).2.2.2.2.1 _ (adV_upperRightTruncation (i := i) (j := j) hz)
    · intro u u' y y' a a' p p' q q'
      obtain ⟨y'', e⟩ := exists_upperRightTruncation_cV_eq (ka := ka) (i := i) (j := j) y'
      have := hD _ (y'' + y) (UpperRightTruncation i j a' + a) (adV_add (adV_upperRightTruncation (i := i) (j := j) p') p) fun s => add_mem (upperRightTruncation_mem_adelicLattice q' s) (q s)
      beta_reduce at this
      rw [← this, upperRightTruncation_add, upperRightTruncation_add, e, show (cV (y'' + y) : PlaceIndexedVector ka K _) = cV y'' + cV y from rfl]
      congr 3; abel
  have a2 : ∀ l, (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) → ∀ g y, IsAdelicFamily g → φ0 (uj l (cV y) * g) = φ0 g := fun l hl g y hg =>
    average_congr_adelic fun z hz => by
      have := au.2 _ (adelic_mul (aU l _ (adV_upperRightTruncation (i := i) (j := j) hz)) hg)
        (gl (Matrix.of fun a b => if a = b then 1 else if (a : ℕ) < l ∧ l ≤ b then y (a, b) else 0)) trivial 1 fun V => cong_one₂ _ _
      rw [hl, ← this, ← mul_assoc, ← uj_add₂, add_comm, uj_add₂, mul_assoc, mul_one]; rfl
  obtain ⟨N', l1, -, hN'⟩ := (((g0 ka K Om gen K0 om ψ k fr).2.2 N au.1).2.2.1 G hG).2
  have a3 : ∀ l g a, IsAdelicFamily g → InV (-N') a → φ0 (g * uj l a * G) = φ0 (g * G) := fun l g a hg ha =>
    average_congr_adelic fun z hz => by
      have := au.2 _ (adelic_mul (aU i _ (adV_upperRightTruncation (i := i) (j := j) hz)) (adelic_mul hg hG)) 1 trivial _
        (hN' _ (kn_uj_of_inV_neg (j := l) (au.1.trans l1) fr.2.2.2.2.1.2.2.1 ha))
      rw [← this, show (cst 1 : Fam ka K k) = 1 from rfl]; congr 1; group
  have a4 : ∀ v w, AdV v → AdV w → φ0 (uj j v * uj i w * G) = φ0 (uj i w * uj j v * G) := fun v w hv hw => by
    obtain ⟨z, hz, e⟩ := exists_blockUnipotent_commutator hj (aU _ _ hv) (aU _ _ hw)
    obtain ⟨D, hD⟩ := sm i _ (adelic_mul (adelic_mul (aU i _ hw) (aU j _ hv)) hG)
    refine Eq.trans ?_ ((F (fun z => φ (uj i (UpperRightTruncation i j z) * (uj i w * uj j v * G))) ⟨D, fun u y a p q => ?_⟩).2.2.2.2.1 z hz)
    · simp only [φ0, e, upperRightTruncation_add, uj_add₂, mul_assoc]
    · obtain ⟨y', e⟩ := exists_upperRightTruncation_cV_eq (ka := ka) (i := i) (j := j) y
      simp only [upperRightTruncation_add, e]
      exact hD _ _ _ (adV_upperRightTruncation p) (upperRightTruncation_mem_adelicLattice q)
  have a5 : ∀ l l', (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) →
      (∀ v w, AdV v → AdV w → φ0 (uj l v * uj l' w * G) = φ0 (uj l' w * uj l v * G)) → ∀ v w y a, AdV v → AdV w → InV (-N') a →
      φ0 (uj l' w * uj l (v + cV y + a) * G) = φ0 (uj l v * uj l' w * G) := fun l l' hl sw v w y a hv hw ha => by
    have p := adV_add hv (isAdelicVector_const y)
    rw [uj_add₂, ← mul_assoc, a3 _ _ _ (adelic_mul (aU _ _ hw) (aU _ _ p)) ha, ← sw _ _ p hw, add_comm, uj_add₂, mul_assoc, mul_assoc,
      a2 l hl _ _ (adelic_mul (aU _ _ hv) (adelic_mul (aU _ _ hw) hG)), mul_assoc]
  have hj' := fun z : PlaceIndexedVector ka K (Fin k × Fin k) => (blockUnipotent_upperRightTruncation_eq (u := z) hj).symm
  have : ct j (ct i φ) G = av fun v => av fun w => φ0 (uj i w * uj j v * G) :=
    average_congr_adelic fun v hv => by rw [← a1 i (fun _ => rfl) _ (adelic_mul (aU _ _ hv) hG)]; simp only [ct, mul_assoc]
  rw [this, fubini_average_average_comm f1 fb fr _ (-N'), average_congr_adelic (f' := fun _ => 0)]
  · exact (F _ ⟨0, fun _ _ _ _ _ => rfl⟩).2.2.1 _ fun _ _ => rfl
  · intro w hw
    have := adelic_mul (aU i _ hw) hG
    rw [← h0 _ this, ← a1 j hj' _ this]
    exact average_congr_adelic fun v hv => by rw [← a4 _ _ hv hw, mul_assoc]
  · intro u u' y y' a a' p p' q q'
    rw [a5 j i hj' a4 _ _ _ _ p (adV_add (adV_add p' (isAdelicVector_const _)) (adV_of_inV q')) q, a5 i j (fun _ => rfl) (fun v w hv hw => (a4 _ _ hw hv).symm) _ _ _ _ p' p q']
end PadicSections.G.FunctionFieldLanglands.B2
