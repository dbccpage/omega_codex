import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Main
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem average_mul_const₂ (f1 : F1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {I : Type} [Fintype I] {f : PlaceIndexedVector ka K I → Om} (hf : IsInvariantModDivisorAndRational f) (c : Om) :
    av (fun u => f u * c) = av f * c := by
  have F := f1 ka K Om gen K0 om ψ 0 fr I
  have s0 : IsInvariantModDivisorAndRational (0 : PlaceIndexedVector ka K I → Om) := ⟨0, fun _ _ _ _ _ => rfl⟩
  have := ((F f hf).2.2.2.1 0 c s0).2.2
  rw [(F 0 s0).2.2.1 0 fun _ _ => rfl, add_zero, add_zero, mul_comm] at this
  rw [← this]; congr 1; funext u; exact mul_comm _ _

theorem ct_av_uj_mul_eq_zero (g0 : G0) (c0 : C0) (f1 : F1) (fb : F1b) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N : B.HDiv ka K} {φ : Fam ka K k → Om} (au : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ k K) N φ)
    {i j : ℕ} (hj : j ≤ i) (h0 : ∀ g, IsAdelicFamily g → ct j φ g = 0) {G : Fam ka K k} (hG : IsAdelicFamily G) {e : PlaceIndexedVector ka K (Fin k × Fin k) → Om} (se : IsInvariantModDivisorAndRational e)
    (he : ∀ z w, e (w + UpperRightTruncation i j z) = e w) : ct j (fun g => av fun w => φ (uj i w * g) * e w) G = 0 := by
  have c := fun l g u => ((c0 ka K Om gen K0 om ψ k fr N φ).2 l).2 g u au
  have aU : ∀ l u, AdV u → IsAdelicFamily (uj l u : Fam ka K k) := fun l u h => (c l G u hG h).2.1
  have sm : ∀ l g, IsAdelicFamily g → IsInvariantModDivisorAndRational fun u => φ (uj l u * g) := fun l g h => (c l g _ h (isAdelicVector_const 0)).1
  have F := f1 ka K Om gen K0 om ψ 0 fr (Fin k × Fin k)
  let φ0 : Fam ka K k → Om := fun g => av fun z => φ (uj i (UpperRightTruncation i j z) * g)
  have s0 : ∀ g, IsAdelicFamily g → IsInvariantModDivisorAndRational fun z => φ (uj i (UpperRightTruncation i j z) * g) := fun g hg => by
    obtain ⟨D, hD⟩ := sm i _ hg
    refine ⟨D, fun u y a p q => ?_⟩
    obtain ⟨y', e⟩ := exists_upperRightTruncation_cV_eq (ka := ka) (i := i) (j := j) y
    simp only [upperRightTruncation_add, e]
    exact hD _ _ _ (adV_upperRightTruncation p) (upperRightTruncation_mem_adelicLattice q)
  have a1 : ∀ l, (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) → ∀ e : PlaceIndexedVector ka K (Fin k × Fin k) → Om, IsInvariantModDivisorAndRational e →
      (∀ z w, e (w + UpperRightTruncation i j z) = e w) → ∀ g, IsAdelicFamily g →
      av (fun w => φ0 (uj l w * g) * e w) = av fun w => φ (uj l w * g) * e w := fun l hl e se he g hg => by
    have S : IsInvariantModDivisorAndRational fun u => φ (uj l u * g) * e u := ((F _ (sm l g hg)).2.2.2.1 e 0 se).2.1
    obtain ⟨D, hD⟩ := id S
    rw [average_congr_adelic (f' := fun w => av fun z => φ (uj l (w + UpperRightTruncation i j z) * g) * e (w + UpperRightTruncation i j z)), fubini_average_average_comm f1 fb fr _ D]
    · rw [average_congr_adelic (f' := fun _ => av fun u => φ (uj l u * g) * e u)]
      · exact (F _ ⟨0, fun _ _ _ _ _ => rfl⟩).2.2.1 _ fun _ _ => rfl
      · intro z hz
        exact (F _ S).2.2.2.2.1 _ (adV_upperRightTruncation (i := i) (j := j) hz)
    · intro u u' y y' a a' p p' q q'
      obtain ⟨y'', e⟩ := exists_upperRightTruncation_cV_eq (ka := ka) (i := i) (j := j) y'
      have := hD _ (y'' + y) (UpperRightTruncation i j a' + a) (adV_add p (adV_upperRightTruncation (i := i) (j := j) p')) fun s => add_mem (upperRightTruncation_mem_adelicLattice q' s) (q s)
      beta_reduce at this
      rw [← this, upperRightTruncation_add, upperRightTruncation_add, e, show (cV (y'' + y) : PlaceIndexedVector ka K _) = cV y'' + cV y from rfl]
      have : u + cV y + a + (UpperRightTruncation i j u' + cV y'' + UpperRightTruncation i j a') = u + UpperRightTruncation i j u' + (cV y'' + cV y) + (UpperRightTruncation i j a' + a) := by abel
      rw [this]
    · intro w hw
      rw [← average_mul_const₂ f1 fr (s0 _ (adelic_mul (aU _ _ hw) hg))]
      simp only [he]
      simp only [hl, ← mul_assoc, ← uj_add₂, add_comm]
  have a2 : ∀ l, (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) → ∀ g y, IsAdelicFamily g → φ0 (uj l (cV y) * g) = φ0 g := fun l hl g y hg =>
    average_congr_adelic fun z hz => by
      by_cases hP : Nonempty (P ka K)
      swap
      · congr 1; funext V; exact (hP ⟨V⟩).elim
      have := au.2 _ (adelic_mul (aU l _ (adV_upperRightTruncation (i := i) (j := j) hz)) hg)
        (uj l (cV y) hP.some) (Subgroup.subset_closure upperUnipotent_blockUnipotent) 1 fun V => cong_one₂ _ _
      rw [hl, ← this, ← mul_assoc, ← uj_add₂, add_comm, uj_add₂, mul_assoc, mul_one]; rfl
  obtain ⟨N', l1, -, hN'⟩ := (((g0 ka K Om gen K0 om ψ k fr).2.2 N au.1).2.2.1 G hG).2
  have a3 : ∀ l g a, IsAdelicFamily g → InV (-N') a → φ0 (g * uj l a * G) = φ0 (g * G) := fun l g a hg ha =>
    average_congr_adelic fun z hz => by
      have := au.2 _ (adelic_mul (aU i _ (adV_upperRightTruncation (i := i) (j := j) hz)) (adelic_mul hg hG)) 1 (one_mem _) _
        (hN' _ (kn_uj_of_inV_neg (j := l) (au.1.trans l1) fr.2.2.2.2.1.2.2.1 ha))
      rw [← this, show (cst 1 : Fam ka K k) = 1 from rfl]; congr 1; group
  have a4 : ∀ v w, AdV v → AdV w → φ0 (uj j v * uj i w * G) = φ0 (uj i w * uj j v * G) := fun v w hv hw => by
    obtain ⟨z, hz, e⟩ := exists_blockUnipotent_commutator hj (aU _ _ hv) (aU _ _ hw)
    refine Eq.trans ?_ ((F _ (s0 _ (adelic_mul (adelic_mul (aU i _ hw) (aU j _ hv)) hG))).2.2.2.2.1 z hz)
    simp only [φ0, e, upperRightTruncation_add, uj_add₂, mul_assoc]
  have a5 : ∀ l l', (∀ z : PlaceIndexedVector ka K (Fin k × Fin k), uj i (UpperRightTruncation i j z) = uj l (UpperRightTruncation i j z)) →
      (∀ v w, AdV v → AdV w → φ0 (uj l v * uj l' w * G) = φ0 (uj l' w * uj l v * G)) → ∀ v w y a, AdV v → AdV w → InV (-N') a →
      φ0 (uj l' w * uj l (v + cV y + a) * G) = φ0 (uj l v * uj l' w * G) := fun l l' hl sw v w y a hv hw ha => by
    have p := adV_add hv (isAdelicVector_const y)
    rw [uj_add₂, ← mul_assoc, a3 _ _ _ (adelic_mul (aU _ _ hw) (aU _ _ p)) ha, ← sw _ _ p hw, add_comm, uj_add₂, mul_assoc, mul_assoc,
      a2 l hl _ _ (adelic_mul (aU _ _ hv) (adelic_mul (aU _ _ hw) hG)), mul_assoc]
  have hj' := fun z : PlaceIndexedVector ka K (Fin k × Fin k) => (blockUnipotent_upperRightTruncation_eq (u := z) hj).symm
  have : ct j (fun g => av fun w => φ (uj i w * g) * e w) G = av fun v => av fun w => φ0 (uj i w * uj j v * G) * e w :=
    average_congr_adelic fun v hv => by
      beta_reduce
      rw [← a1 i (fun _ => rfl) e se he _ (adelic_mul (aU _ _ hv) hG)]; simp only [mul_assoc]
  obtain ⟨D, hD⟩ := se
  rw [this, fubini_average_average_comm f1 fb fr _ (-N' ⊓ D), average_congr_adelic (f' := fun _ => 0)]
  · exact (F _ ⟨0, fun _ _ _ _ _ => rfl⟩).2.2.1 _ fun _ _ => rfl
  · intro w hw
    have := adelic_mul (aU i _ hw) hG
    rw [← zero_mul (e w), ← h0 _ this, ct, ← average_mul_const₂ f1 fr (sm _ _ this), ← a1 j hj' (fun _ => e w) ⟨0, fun _ _ _ _ _ => rfl⟩ (fun _ _ => rfl) _ this]
    exact average_congr_adelic fun v hv => by rw [← a4 _ _ hv hw, mul_assoc]
  · intro u u' y y' a a' p p' q q'
    rw [a5 j i hj' a4 _ _ _ _ p (adV_add (adV_add p' (isAdelicVector_const _)) (adV_of_inV q')) fun s => boundedAdeles_mono inf_le_left (q s),
      a5 i j (fun _ => rfl) (fun v w hv hw => (a4 _ _ hw hv).symm) _ _ _ _ p' p fun s => boundedAdeles_mono inf_le_left (q' s),
      hD _ _ _ p' fun s => boundedAdeles_mono inf_le_right (q' s)]
end PadicSections.G.FunctionFieldLanglands.B2
