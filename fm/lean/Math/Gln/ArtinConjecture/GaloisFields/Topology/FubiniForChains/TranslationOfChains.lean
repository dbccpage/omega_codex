import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.CoveringAndTranslation
import Gln.ArtinConjecture.GaloisFields.Topology.FubiniForChains.DoubleCosetDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetFubini
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.LabelFubiniReduction ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma integ_translate_chain {A : Type} [AddCommGroup A] (h : FiniteAdelicGeneralLinear₂ K N) (f : ArtinSoluble.L.Op.Chain K N)
    (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    ArtinSoluble.L.Op.integ (translateChain₂ h f) F = ArtinSoluble.L.Op.integ f fun t a => F t (a * h) := by
  unfold ArtinSoluble.L.Op.integ translateChain₂
  rw [Finsupp.sum_mapDomain_index]
  · intro _; exact zero_smul _ _
  · intro _ _ _; exact add_smul _ _ _

lemma integ_sum {A : Type} [AddCommGroup A] (f : ArtinSoluble.L.Op.Chain K N) {ι : Type} (T : Finset ι)
    (g : ι → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    (ArtinSoluble.L.Op.integ f fun t a => ∑ i ∈ T, g i t a) = ∑ i ∈ T, ArtinSoluble.L.Op.integ f (g i) := by
  unfold ArtinSoluble.L.Op.integ
  simp only [Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_comm

lemma cob_map {I A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (c : List I → A) (s : List I) :
    ArtinSoluble.Z.K.cob (fun t => φ (c t)) s = φ (ArtinSoluble.Z.K.cob c s) := by
  induction s generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob]
  | cons x s ih =>
    simp only [ArtinSoluble.Z.K.cob]
    rw [ih (fun t => c (x :: t)), map_sub]

def atV (X : Setup K N) (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU' : IsOpen (U' : Set (FiniteAdelicGeneralLinear₂ K N))) (b : FiniteAdelicGeneralLinear₂ K N) : Setup K N :=
  { X with
    U := ConjugateIntersectionLevel X.U U' b
    opn := by
      have e : ((ConjugateIntersectionLevel X.U U' b : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Set (FiniteAdelicGeneralLinear₂ K N)) = (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) ∩ (fun v => b⁻¹ * v * b) ⁻¹' U' := rfl
      rw [e]
      exact X.opn.inter (hU'.preimage (by fun_prop))
    cptU := by
      have e : ((ConjugateIntersectionLevel X.U U' b : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Set (FiniteAdelicGeneralLinear₂ K N)) = (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) ∩ (fun v => b⁻¹ * v * b) ⁻¹' U' := rfl
      refine X.cptU.of_isClosed_subset ?_ (fun v hv => hv.1)
      rw [e]
      exact (Subgroup.isClosed_of_isOpen _ X.opn).inter ((Subgroup.isClosed_of_isOpen _ hU').preimage (by fun_prop))
    neat := fun g a h hg => X.neat g a h.1 hg }

lemma atConjugateLevel_level (X : Setup K N) (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU' : IsOpen (U' : Set (FiniteAdelicGeneralLinear₂ K N))) (b : FiniteAdelicGeneralLinear₂ K N) :
    (atV X U' hU' b).U = ConjugateIntersectionLevel X.U U' b := rfl

lemma atConjugateLevel_std (X : Setup K N) (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU' : IsOpen (U' : Set (FiniteAdelicGeneralLinear₂ K N))) (b : FiniteAdelicGeneralLinear₂ K N)
    (hX : X.Std) : (atV X U' hU' b).Std := fun u hu w => hX u hu.1 w

lemma pkg_ex (hLab : ShortestVectorLabellingExists) (hSF : SmallFund) (Y : Setup K N) (o : Fin (Fintype.card Y.ι) ≃ Y.ι) (hY : Y.Std) :
    ∃ c ch L, Pkg Y o c ch L := by
  obtain ⟨L, hL⟩ := hLab K N Y hY
  obtain ⟨c₀, hc₀, H⟩ := hSF K N Y o hY
  have hN : (0 : ℝ) < 1 / (2 * N) := by
    have : (0 : ℝ) < N := by exact_mod_cast Y.pos
    positivity
  have h1 : 0 < min c₀ (1 / (2 * N)) / 2 := by have := lt_min hc₀ hN; linarith
  have h2 : min c₀ (1 / (2 * N)) / 2 < min c₀ (1 / (2 * N)) := by linarith
  obtain ⟨ch, hf, hs⟩ := H _ h1 (lt_of_lt_of_le h2 (min_le_left _ _))
  exact ⟨_, ch, L, h1, lt_of_lt_of_le h2 (min_le_right _ _), hf, hs, hL⟩

end ArtinGaloisProofs.DoubleCosetFubini
