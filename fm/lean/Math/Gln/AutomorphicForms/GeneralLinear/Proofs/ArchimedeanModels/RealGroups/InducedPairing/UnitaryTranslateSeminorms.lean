import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.JointContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (pjH productEmbedding_eq_hom prod_place_embedding_one prod_place_embedding_mul_mulSingle)

section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem character_mul_conj_eq_one (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (e : CharacterEntry) (t : 𝕜ˣ) : ch e t * conj (ch (e.1, -conj e.2) t) = 1 := by
  have h1 := (((hch 𝕜).2.2.2.1 e).2.2 t t).2.2.2.2.2
  have h2 := (((hch 𝕜).2.2.2.1 (e.1, -conj e.2)).2.2 t t).2.2.2.2.2
  have h3 := (((hch 𝕜).2.2.2.1 (e.1, 0)).2.2 t t).2.2.2.2.1
  simp only [zero_re, Real.rpow_zero] at h3
  rw [h1, h2, map_mul, ← exp_conj, map_mul, map_neg, conj_conj, conj_ofReal]
  have h4 : ch (e.1, 0) t * conj (ch (e.1, 0) t) = 1 := by rw [mul_conj', h3]; simp
  calc _ = (ch (e.1, 0) t * conj (ch (e.1, 0) t)) * (exp (e.2 * Real.log (md t.val)) * exp (-e.2 * Real.log (md t.val))) := by ring
    _ = 1 := by rw [h4, ← exp_add]; simp

theorem mir_getD_eq (L : List CharacterEntry) (j : ℕ) : (mir L).getD j 0 = ((L.getD j 0).1, -conj (L.getD j 0).2) := by
  have hf0 : (((0 : CharacterEntry).1, -conj (0 : CharacterEntry).2) : CharacterEntry) = 0 := by simp [Prod.ext_iff]
  have := List.getD_map (l := L) (n := j) (d := (0 : CharacterEntry)) (fun e : CharacterEntry => (e.1, -conj e.2))
  rw [hf0] at this
  exact this

theorem mp_conj (t : 𝕜) (s : ℂ) : conj (mp t s) = mp t (conj s) := by
  simp only [mp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by unfold mp; rw [add_mul, Complex.exp_add]

theorem character_mul_conj_eq_modulus (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (L : List CharacterEntry) (t : Fin n → 𝕜ˣ) (a b : ℂ) :
    ((∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * a) *
      conj ((∏ i : Fin n, ch ((mir L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * b) =
    (∏ i : Fin n, mp (t i).val ((n : ℂ) - 1 - 2 * i.val)) * (a * conj b) := by
  rw [map_mul, map_prod]
  have e : ∀ i : Fin n, (ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) *
      conj (ch ((mir L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) = mp (t i).val ((n : ℂ) - 1 - 2 * i.val) := by
    intro i
    have hs : conj (((n : ℂ) - 1) / 2 - i.val) = ((n : ℂ) - 1) / 2 - i.val := by
      simp [map_sub, map_div₀, map_ofNat]
    rw [map_mul, mp_conj, hs, mir_getD_eq, show ((n : ℂ) - 1 - 2 * i.val) = (((n : ℂ) - 1) / 2 - i.val) + (((n : ℂ) - 1) / 2 - i.val) by ring, mp_add]
    linear_combination (mp (t i).val (((n : ℂ) - 1) / 2 - i.val) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * character_mul_conj_eq_one hch (L.getD i 0) (t i)
  rw [← Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib (s := Finset.univ) (f := fun i : Fin n => ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val))]
  generalize (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) = X
  generalize (∏ i : Fin n, conj (ch ((mir L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val))) = Y
  ring

end loc

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem rightTranslate_mul_apply (a b : G k n) (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ (a * b) v = RankinSelbergDefinitions.RightTranslationOperator₂ a (RankinSelbergDefinitions.RightTranslationOperator₂ b v) :=
  congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) (RtH.map_mul a b)

theorem Rt_pj_mul (A : UniformInfinitePlaces k 𝕜 ι) (o o' : ι → GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) :
    RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (o * o')) v = RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o') v) := by
  rw [productEmbedding_eq_hom, map_mul, ← productEmbedding_eq_hom, ← productEmbedding_eq_hom, rightTranslate_mul_apply]

theorem Rt_pj_mulSingle (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (g : GL (Fin n) 𝕜) : RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (Pi.mulSingle i g)) = RepresentationAtInfinitePlace A i g := by
  have h := prod_place_embedding_mul_mulSingle A 1 i g
  rw [one_mul, prod_place_embedding_one, one_mul] at h
  show RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i g)) = _
  rw [h]; rfl

theorem update_eq_mulSingle_mul_update_one {H : Type} [Group H] (o : ι → H) (i : ι) (y : H) : Function.update o i y = Pi.mulSingle i y * Function.update o i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj]

theorem update_mul_eq_update_mul_mulSingle {H : Type} [Group H] (o : ι → H) (i : ι) (y g : H) : Function.update o i (y * g) = Function.update o i y * Pi.mulSingle i g := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj]

variable {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

theorem mem_l (T : ∀ i, SmoothVectorSpace (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A)) (o : ι → GL (Fin n) 𝕜) {v : AdelicBoundedContinuous k n} (hv : v ∈ 𝒱) (l : List ι) :
    RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v ∈ 𝒱 := by
  induction l with
  | nil =>
    have : RankinSelbergDefinitions.RightTranslationOperator₂ (1 : G k n) v = v := congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) RtH.map_one
    simpa [this] using hv
  | cons i l ih => rw [List.map_cons, List.prod_cons, rightTranslate_mul_apply]; exact (T i).tr _ ih _

theorem rightTranslate_productEmbedding_mem (T : ∀ i, SmoothVectorSpace (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A)) (o : ι → GL (Fin n) 𝕜) {v : AdelicBoundedContinuous k n} (hv : v ∈ 𝒱) : RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v ∈ 𝒱 :=
  mem_l T o hv _

theorem seminormBound_rightTranslate_prod_unitary (T : ∀ i, SmoothVectorSpace (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A)) (N : ℕ) (l : List ι) : ∃ K : ℝ, ∀ v ∈ 𝒱, ∀ (B : ℝ) (o : ι → GL (Fin n) 𝕜), (∀ i, IsUnitaryGL (o i)) →
    DerivativeWordsBound A N v B → DerivativeWordsBound A N (RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v) (K * B) := by
  induction l with
  | nil =>
    refine ⟨1, fun v _ B o _ h => ?_⟩
    have : RankinSelbergDefinitions.RightTranslationOperator₂ (1 : G k n) v = v := congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) RtH.map_one
    simpa [this] using h
  | cons i l ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', M', h'⟩ := (T i).ng N
    refine ⟨K' * K, fun v hv B o ho h => ?_⟩
    rw [List.map_cons, List.prod_cons, rightTranslate_mul_apply]
    have := h' _ (mem_l T o hv l) _ (o i) 1 le_rfl (GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.bn1 (ho i)) (hK v hv B o ho h)
    rw [one_pow, mul_one, ← mul_assoc] at this
    exact this

end GeneralLinearForms.Proofs₂.InducedPairingBound
