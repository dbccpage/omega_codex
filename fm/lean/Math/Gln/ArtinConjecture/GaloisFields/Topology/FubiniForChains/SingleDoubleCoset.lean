import Gln.ArtinConjecture.GaloisFields.Topology.FubiniForChains.TranslationOfChains
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetFubini
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.LabelFubiniReduction ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def diagMulRight {A : Type} [AddCommGroup A] (b : FiniteAdelicGeneralLinear₂ K N) : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) →+ (FiniteAdelicGeneralLinear₂ K N → A) :=
  AddMonoidHom.mk' (fun F a => F a (a * b)) fun _ _ => rfl

def diagMulRightInv {A : Type} [AddCommGroup A] (b : FiniteAdelicGeneralLinear₂ K N) : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) →+ (FiniteAdelicGeneralLinear₂ K N → A) :=
  AddMonoidHom.mk' (fun F a => F (a * b⁻¹) a) fun _ _ => rfl

theorem per_b (hCv : LabelCoveringCompat) (hTr : LabelTranslationCompat) (hLab : ShortestVectorLabellingExists) (hSF : SmallFund) (X X' : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (o' : Fin (Fintype.card X'.ι) ≃ X'.ι) (c c' : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (ch' : (Fin (Fintype.card X'.ι) → X'.Z) →₀ ℤ)
    (L : X.Z → GL (Fin N) K) (L' : X'.Z → GL (Fin N) K)
    (hΦ : X'.Φ = X.Φ) (ho : HEq o' o) (hX : X.Std) (hX' : X'.Std) (hP : Pkg X o c ch L) (hP' : Pkg X' o' c' ch' L')
    (A : Type) [AddCommGroup A] (c₀ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) (hcob : ArtinSoluble.Z.K.cob c₀ = 0)
    (hsp : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → c₀ t = 0)
    (hinv : ∀ γ t a a', ∀ u ∈ X.U, ∀ u' ∈ X'.U, c₀ (t.map (γ * ·)) (iK K N γ * a * u) (iK K N γ * a' * u') = c₀ t a a')
    (b : FiniteAdelicGeneralLinear₂ K N) :
    (ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) fun t a =>
        ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X.U X'.U b, if a⁻¹ * z.out ∈ X.U then c₀ t z.out (z.out * b) else 0) =
      ArtinSoluble.L.Op.integ (labelSimplexChain X' L' ch') fun t a' =>
        ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X'.U X.U b⁻¹, if a'⁻¹ * z.out ∈ X'.U then c₀ t (z.out * b⁻¹) z.out else 0 := by
  set Y := atV X X'.U X'.opn b with hYdef
  set Y' := atV X' X.U X.opn b⁻¹ with hY'def
  have hY : Y.Std := atConjugateLevel_std X X'.U X'.opn b hX
  have hY' : Y'.Std := atConjugateLevel_std X' X.U X.opn b⁻¹ hX'
  obtain ⟨e, chY, LY, hPY⟩ := pkg_ex hLab hSF Y o hY
  obtain ⟨e', chY', LY', hPY'⟩ := pkg_ex hLab hSF Y' o' hY'
  let d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A := fun t a => c₀ t a (a * b)
  let d' : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A := fun t a => c₀ t (a * b⁻¹) a
  have hd_cob : ArtinSoluble.Z.K.cob d = 0 := by
    funext s
    have h1 := cob_map (diagMulRight (A := A) b) c₀ s
    rw [hcob, Pi.zero_apply, map_zero] at h1
    exact h1
  have hd'_cob : ArtinSoluble.Z.K.cob d' = 0 := by
    funext s
    have h1 := cob_map (diagMulRightInv (A := A) b) c₀ s
    rw [hcob, Pi.zero_apply, map_zero] at h1
    exact h1
  have hd_sp : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0 := by
    intro t ht; funext a; simp [d, hsp t ht]
  have hd'_sp : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → d' t = 0 := by
    intro t ht; funext a; simp [d', hsp t ht]
  have hd_inv : ∀ γ t a, ∀ v ∈ Y.U, d (t.map (γ * ·)) (iK K N γ * a * v) = d t a := by
    intro γ t a v hv
    obtain ⟨hv1, hv2⟩ := hv
    show c₀ _ _ (iK K N γ * a * v * b) = c₀ t a (a * b)
    rw [show iK K N γ * a * v * b = iK K N γ * (a * b) * (b⁻¹ * v * b) by group]
    exact hinv γ t a (a * b) v hv1 _ hv2
  have hd'_inv : ∀ γ t a, ∀ w ∈ Y'.U, d' (t.map (γ * ·)) (iK K N γ * a * w) = d' t a := by
    intro γ t a w hw
    obtain ⟨hw1, hw2⟩ := hw
    rw [inv_inv] at hw2
    show c₀ _ (iK K N γ * a * w * b⁻¹) (iK K N γ * a * w) = c₀ t (a * b⁻¹) a
    rw [show iK K N γ * a * w * b⁻¹ = iK K N γ * (a * b⁻¹) * (b * w * b⁻¹) by group]
    exact hinv γ t (a * b⁻¹) a _ hw2 w hw1
  have s1 := hCv K N X Y o o c e ch chY L LY rfl HEq.rfl hX hY hP hPY (fun v hv => hv.1) A d hd_cob hd_sp hd_inv
  have hcond : ∀ u, u ∈ Y'.U ↔ b⁻¹⁻¹ * u * b⁻¹ ∈ Y.U := by
    intro u
    show u ∈ ConjugateIntersectionLevel X'.U X.U b⁻¹ ↔ b⁻¹⁻¹ * u * b⁻¹ ∈ ConjugateIntersectionLevel X.U X'.U b
    simp only [mem_conjugateIntersectionLevel, inv_inv]
    rw [show b⁻¹ * (b * u * b⁻¹) * b = u by group]
    exact And.comm
  have s2 := hTr K N Y Y' o o' e e' chY chY' LY LY' b⁻¹ hΦ ho hY hY' hPY hPY' hcond A d hd_cob hd_sp hd_inv
  have s3 := hCv K N X' Y' o' o' c' e' ch' chY' L' LY' rfl HEq.rfl hX' hY' hP' hPY' (fun v hv => hv.1) A d'
    hd'_cob hd'_sp hd'_inv
  have s23 : ArtinSoluble.L.Op.integ (labelSimplexChain Y' LY' chY') (fun t a => d t (a * b⁻¹)) = ArtinSoluble.L.Op.integ (labelSimplexChain Y' LY' chY') d' := by
    congr 1; funext t a; simp [d, d']
  exact s1.symm.trans (s2.symm.trans (s23.trans s3))

end ArtinGaloisProofs.DoubleCosetFubini
