import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.VerticesAndMeasure
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelTranslationSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem card_pos (X : Setup K N) : 0 < Fintype.card X.ι := by
  obtain ⟨σ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h : ∃ σ, σ ∈ X.Φ := by
    by_cases h0 : σ₀ ∈ X.Φ
    · exact ⟨σ₀, h0⟩
    · refine ⟨(starRingEnd ℂ).comp σ₀, ?_⟩
      by_contra h1
      exact h0 ((X.typ σ₀).2 h1)
  obtain ⟨σ, hσ⟩ := h
  exact Fintype.card_pos_iff.2 ⟨(⟨σ, hσ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩

theorem integ_labelSimplexChain {A : Type} [AddCommGroup A] (X : Setup K N) (L : X.Z → GL (Fin N) K) {n : ℕ}
    (ch : (Fin n → X.Z) →₀ ℤ) (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d = ch.sum fun σ m => m • d (List.ofFn fun i => L (σ i)) (X.tag σ).out := by
  unfold labelSimplexChain ArtinSoluble.L.Op.integ
  rw [Finsupp.sum_sum_index]
  · refine Finsupp.sum_congr fun σ _ => ?_
    rw [Finsupp.sum_single_index]
    exact zero_smul _ _
  · intro _; exact zero_smul _ _
  · intro _ _ _; exact add_smul _ _ _

theorem cob_apply {I G A : Type} [AddCommGroup A] (s : List I) (c : List I → G → A) (a : G) :
    ArtinSoluble.Z.K.cob c s a = ArtinSoluble.Z.K.cob (fun t => c t a) s := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    show (c s - ArtinSoluble.Z.K.cob (fun t => c (x :: t)) s) a = c s a - ArtinSoluble.Z.K.cob (fun t => c (x :: t) a) s
    rw [Pi.sub_apply, ih]

section tr
variable {X Y : Setup K N} {b : FiniteAdelicGeneralLinear₂ K N}

def TransportedSimplex (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z) :
    Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z := fun i => translatedVertex X Y b (σ i)

def chS (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) :
    (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ :=
  ch.mapDomain (TransportedSimplex X Y b)

variable (hb : ∀ u, u ∈ (lev X Y).U ↔ b⁻¹ * u * b ∈ X.U)
include hb

theorem F_inj : Function.Injective (TransportedSimplex X Y b) := fun _ _ h => funext fun i => zS_injective hb (congrFun h i)

theorem support_transportedChain (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) :
    (chS X Y b ch).support = ch.support.image (TransportedSimplex X Y b) :=
  Finsupp.mapDomain_support_of_injective (F_inj hb) ch

theorem transportedChain_apply (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (σ : Fin (Fintype.card X.ι) → X.Z) :
    chS X Y b ch (TransportedSimplex X Y b σ) = ch σ :=
  Finsupp.mapDomain_apply_of_injective (F_inj hb) ch σ

omit hb in
theorem tag_S (σ : Fin (Fintype.card X.ι) → X.Z) :
    (lev X Y).tag (TransportedSimplex X Y b σ) = qS X (lev X Y) b (X.tag σ) := by
  unfold Setup.tag
  rw [dif_pos (card_pos (lev X Y)), dif_pos (card_pos X)]
  rfl

end tr
end ArtinGaloisProofs.LabelTranslationSplit
