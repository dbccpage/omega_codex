import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.DiscDecay
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EpsteinSummability
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MonodromySign
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
section
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace DiscMaximumDecay

theorem arcFr_lev (g : GL RankFourIndex F) (hg : IsUni g) (one : Bool) (T : ℕ) (hT : 1 ≤ T) (E : Matrix RankFourIndex RankFourIndex F)
    (hsk : (E.map (cmConj F))ᵀ * Sfm F = -(Sfm F * E)) (hW : ∀ v, E *ᵥ v ∈ cuspSubspace₂ g one) (Zf : ℂ → Frame₃ F)
    (u w : ℂ) : arcFr E (leviMatrix₂ g one T) Zf u w = actF (leviMatrix₂ g one T) (complexFrameAction₂ (unipotentAtPlaces E (w / (T : ℂ) ^ 2)) (Zf u)) := by
  have h := lev_mul_E g hg one T hT E hsk hW
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  funext pl
  have hp : (leviMatrix₂ g one T).map pl.embedding * E.map pl.embedding =
      ((T : ℂ) ^ 2) • (E.map pl.embedding * (leviMatrix₂ g one T).map pl.embedding) := by
    rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (fun x y => map_mul _ x y), Matrix.map_mul]
    simp
  simp only [arcFr, actF, complexFrameAction₂, unipotentAtPlaces]
  set A := (leviMatrix₂ g one T).map pl.embedding
  set E' := E.map pl.embedding
  calc (1 + w • E') * (A * Zf u pl) = A * Zf u pl + w • (E' * A * Zf u pl) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = A * Zf u pl + (w / (T : ℂ) ^ 2) • (A * E' * Zf u pl) := by
        rw [hp, Matrix.smul_mul, smul_smul]; congr 2; field_simp
    _ = A * ((1 + (w / (T : ℂ) ^ 2) • E') * Zf u pl) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

end DiscMaximumDecay

def NegativeOnShiftedHalfPlane (F : Type) [Field F] [NumberField F] [IsCMField F] (κ : ℝ) : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∃ b y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∀ σ : ℂ, -(κ * u.im - b) ≤ σ.im →
      IsNeg (complexFrameAction₂ (unipotentAtPlaces (γ.1.val - 1) σ) (Zf u))

def StripBound (F : Type) [Field F] [NumberField F] [IsCMField F] (κ : ℝ) : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ b C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∀ w : ℂ, -(κ * (T : ℝ) ^ 2 * u.im - b) ≤ w.im → w.im ≤ 0 →
        ‖f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ c'

def UnipotentOrbitVanishing (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f → VanishesAtCusps Γ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        Tendsto (fun w => f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)) (comap Complex.im atTop) (𝓝 0)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem arcEstimates_of_strip (hMon : DiscMonodromyDichotomy₂ F) (hNB : ∃ κ > 0, NegativeOnShiftedHalfPlane F κ ∧ StripBound F κ) (hV : UnipotentOrbitVanishing F) : UnipotentDiscEstimates F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  obtain ⟨κ, hκ, hN, hB⟩ := hNB
  refine ⟨κ, hκ, ?_⟩
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨bN, yN, hN'⟩ := hN Γ Λ n hA Zf c γ harc hγ
  obtain ⟨bB, C, c', yB, hB'⟩ := hB Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yV, hV'⟩ := hV Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  have hE2 : (γ.1.val - 1) * (γ.1.val - 1) = 0 := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1.2.1
  have hsk := DiscMaximumDecay.skew_of_uni γ.1.val (hA.uni γ γ.2) hE2
  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT)
  set b := max bB ((T : ℝ) ^ 2 * bN) with hb
  have hκT : 0 < κ * (T : ℝ) ^ 2 := by positivity
  refine ⟨b, C, c', max (max yN yB) (max yV ((b + 1) / (κ * (T : ℝ) ^ 2))), fun u hu hre => ?_⟩
  have hyN : yN ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hyB : yB ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hyV : yV ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hyP : (b + 1) / (κ * (T : ℝ) ^ 2) ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hpos : b + 1 ≤ κ * (T : ℝ) ^ 2 * u.im := by rwa [div_le_iff₀' hκT] at hyP
  refine ⟨by linarith, fun w hw => ?_, fun w hw => ?_, hV' u hyV hre⟩
  · rw [DiscMaximumDecay.arcFr_lev g hg one T hT _ hsk hW]
    refine UniformisedCompactification.Ctx.neg_act (UniformisedCompactification.Ctx.uni_lev g hg one T (by omega)) (hN' u hyN hre _ ?_)
    have him : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
      rw [show ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [him, le_div_iff₀ (by linarith)]
    have : (T : ℝ) ^ 2 * bN ≤ b := le_max_right _ _
    nlinarith
  · exact hB' u hyB hre w (by have : bB ≤ b := le_max_left _ _; linarith) (by linarith)

theorem uniformArcDecay_of_neg_bound_vanishing (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hNB : ∃ κ > 0, NegativeOnShiftedHalfPlane F κ ∧ StripBound F κ) (hV : UnipotentOrbitVanishing F) : TDecArcU F :=
  uniformArcDecay_of_arcEstimates hDisc hMon hWitt hHt hSieg (arcEstimates_of_strip hMon hNB hV)

theorem decArcA2 (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hNB : ∃ κ > 0, NegativeOnShiftedHalfPlane F κ ∧ StripBound F κ) (hV : UnipotentOrbitVanishing F) : TDecArc F :=
  decArcA hDisc hMon hWitt hHt hSieg (arcEstimates_of_strip hMon hNB hV)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace DiscMaximumDecay

lemma herm_swap {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : Mᴴ = M) (a b : n → ℂ) :
    star b ⬝ᵥ (M *ᵥ a) = star (star a ⬝ᵥ (M *ᵥ b)) := by
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hM]

lemma quad_add (M : Matrix RankFourIndex RankFourIndex ℂ) (hM : Mᴴ = M) (a b : RankFourIndex → ℂ) :
    (star (a + b) ⬝ᵥ (M *ᵥ (a + b))).re =
      (star a ⬝ᵥ (M *ᵥ a)).re + (star b ⬝ᵥ (M *ᵥ b)).re + 2 * (star a ⬝ᵥ (M *ᵥ b)).re := by
  rw [star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, herm_swap M hM a b]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

lemma dot_conj (Z : Matrix RankFourIndex (Fin 2) ℂ) (A : Matrix RankFourIndex RankFourIndex ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ ((Zᴴ * A * Z) *ᵥ x) = star (Z *ᵥ x) ⬝ᵥ (A *ᵥ (Z *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Zᴴ, star_mulVec]

lemma majorantMatrix_mul_frame₂ (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : majorantMatrix₂ Z * Z = -(Sfm ℂ * Z) := by
  have hA : IsUnit (Zᴴ * Sfm ℂ * Z) := by simpa using hZ.isUnit.neg
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  unfold majorantMatrix₂
  rw [Matrix.sub_mul, Matrix.smul_mul]
  have : Sfm ℂ * Z * (Zᴴ * Sfm ℂ * Z)⁻¹ * Zᴴ * Sfm ℂ * Z = Sfm ℂ * Z := by
    rw [show Sfm ℂ * Z * (Zᴴ * Sfm ℂ * Z)⁻¹ * Zᴴ * Sfm ℂ * Z =
      Sfm ℂ * Z * ((Zᴴ * Sfm ℂ * Z)⁻¹ * (Zᴴ * Sfm ℂ * Z)) by simp only [Matrix.mul_assoc]]
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [this, two_smul]; abel

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace DiscMaximumDecay

theorem neg_pert (Z : Matrix RankFourIndex (Fin 2) ℂ) (E : Matrix RankFourIndex RankFourIndex ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq₂ Z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq₂ Z v) (s : ℂ) (hs : s.im ^ 2 * ε ^ 2 ≤ 1 / 64) :
    (-(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z))).PosDef := by
  set S := Sfm ℂ with hS
  have hSh : Sᴴ = S := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hH : (-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))).IsHermitian :=
    (isHermitian_conjTranspose_mul_mul _ hSh).neg
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  set M := majorantMatrix₂ Z with hMd
  have hMh : Mᴴ = M := MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂ Z
  set v := Z *ᵥ x with hv
  set w := E *ᵥ v with hw
  have hSv : S *ᵥ v = -(M *ᵥ v) := by rw [hv, mulVec_mulVec, mulVec_mulVec, majorantMatrix_mul_frame₂ Z hZ, neg_mulVec, neg_neg]
  have hx2 : star v ⬝ᵥ (S *ᵥ w) = -(star v ⬝ᵥ (M *ᵥ w)) := by
    rw [herm_swap S hSh w v, hSv, dotProduct_neg, star_neg, ← herm_swap M hMh w v]
  have hval : star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x) =
      star v ⬝ᵥ (M *ᵥ v) + (s - star s) * (star v ⬝ᵥ (M *ᵥ w)) := by
    rw [hc, inner, neg_mulVec, dotProduct_neg, dot_conj, ← hv, add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, ← mulVec_mulVec, ← hw, hSv, hx2]
    simp only [dotProduct_neg, smul_eq_mul]; ring
  have hmv : 0 < majorantNormSq₂ Z v := by
    refine MajorantFiniteness.majorantNormSq_pos₂ Z hZ fun h0 => ?_
    have := (posDef_iff_dotProduct_mulVec.1 hZ).2 hx
    rw [neg_mulVec, dotProduct_neg, dot_conj, ← hv, h0] at this
    simp at this
  set c := star v ⬝ᵥ (M *ᵥ w) with hcd
  have hre : (star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x)).re = majorantNormSq₂ Z v - 2 * s.im * c.im := by
    rw [hval]
    simp only [majorantNormSq₂, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, ← hMd]
    ring
  have hq := quad_add M hMh v ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w)
  have hq0 : 0 ≤ (star (v + (((2 * s.im : ℝ) : ℂ) * Complex.I) • w) ⬝ᵥ
      (M *ᵥ (v + (((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re := MajorantFiniteness.majorantNormSq_nonneg₃ Z hZ _
  have hqb : (star ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w) ⬝ᵥ (M *ᵥ ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re =
      4 * s.im ^ 2 * majorantNormSq₂ Z w := by
    simp only [majorantNormSq₂, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hMd,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, RCLike.star_def]
    ring_nf
  have hqc : (star v ⬝ᵥ (M *ᵥ ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re = -(2 * s.im) * c.im := by
    rw [mulVec_smul, dotProduct_smul, ← hcd, smul_eq_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw1 : s.im ^ 2 * majorantNormSq₂ Z w ≤ s.im ^ 2 * (ε ^ 2 * majorantNormSq₂ Z v) := mul_le_mul_of_nonneg_left (hb v) (sq_nonneg _)
  have hw2 : s.im ^ 2 * ε ^ 2 * majorantNormSq₂ Z v ≤ 1 / 64 * majorantNormSq₂ Z v := mul_le_mul_of_nonneg_right hs hmv.le
  have him : (star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x)).im = 0 := by
    have e := herm_swap _ hH x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  rw [Complex.pos_iff]
  refine ⟨?_, him.symm⟩
  have hmaj : (star v ⬝ᵥ (M *ᵥ v)).re = majorantNormSq₂ Z v := rfl
  rw [hre]
  nlinarith

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stripNegative_of_monodromy (hMon : DiscMonodromyDichotomy₂ F) : ∃ κ > 0, ∀ κ' : ℝ, 0 < κ' → κ' ≤ κ → NegativeOnShiftedHalfPlane F κ' := by
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨1 / (8 * C₀), by positivity, fun κ' hκ' hle => ?_⟩
  intro Γ Λ n hA Zf c γ harc hγ
  obtain ⟨hIM, hbd⟩ := (hMo Γ Λ n hA Zf c γ harc).2 hγ
  refine ⟨κ' * c, c + 1, fun u hu _ σ hσ => ?_⟩
  have hy : 0 < u.im - c := by linarith
  by_cases ht : 0 ≤ σ.im
  · exact hIM.2.2 σ ht _ (harc.neg u (by linarith))
  · intro pl
    set E := γ.1.val - 1 with hE
    have hU : (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
      have h := UniformisedCompactification.Ctx.uni_at (hA.uni γ γ.2) pl
      have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
        ext i j; by_cases h : i = j <;> simp [hE, Matrix.one_apply, h]
      rwa [hT'] at h
    have hsq : E.map pl.embedding * E.map pl.embedding = 0 := by
      rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
    have hk : κ' * C₀ ≤ 1 / 8 := by
      rw [le_div_iff₀ (by positivity)] at hle
      have : κ' * (8 * C₀) ≤ 1 := by simpa using hle
      linarith
    have hs1 : -σ.im ≤ κ' * (u.im - c) := by linarith
    have h0 : 0 ≤ -σ.im * (C₀ / (u.im - c)) := mul_nonneg (by linarith) (div_nonneg hC₀.le hy.le)
    have h1 : -σ.im * (C₀ / (u.im - c)) ≤ 1 / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hy]
      nlinarith
    have hs : σ.im ^ 2 * (C₀ / (u.im - c)) ^ 2 ≤ 1 / 64 := by
      calc σ.im ^ 2 * (C₀ / (u.im - c)) ^ 2 = (-σ.im * (C₀ / (u.im - c))) ^ 2 := by ring
        _ ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 1 / 64 := by norm_num
    exact DiscMaximumDecay.neg_pert (Zf u pl) (E.map pl.embedding) (harc.neg u (by linarith) pl) hU hsq _
      (fun v => hbd u hu pl v) σ hs

theorem stripBound_mono₂ {κ κ' : ℝ} (h : StripBound F κ) (h0 : 0 ≤ κ') (hle : κ' ≤ κ) : StripBound F κ' := by
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨b, C, c', y₀, hb⟩ := h Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  refine ⟨b, C, c', max y₀ 0, fun u hu hre w hw hw' => hb u (le_trans (le_max_left _ _) hu) hre w ?_ hw'⟩
  have hy : 0 ≤ u.im := le_trans (le_max_right _ _) hu
  have : κ' * (T : ℝ) ^ 2 * u.im ≤ κ * (T : ℝ) ^ 2 * u.im := by gcongr
  linarith

theorem uniformArcDecay_of_bound_vanishing (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hV : UnipotentOrbitVanishing F) : TDecArcU F := by
  obtain ⟨κN, hκN, hN⟩ := stripNegative_of_monodromy hMon
  obtain ⟨κB, hκB, hBB⟩ := hB
  exact uniformArcDecay_of_neg_bound_vanishing hDisc hMon hWitt hHt hSieg ⟨min κN κB, lt_min hκN hκB,
    hN _ (lt_min hκN hκB) (min_le_left _ _), stripBound_mono₂ hBB (le_min hκN.le hκB.le) (min_le_right _ _)⟩ hV

theorem decArcA3 (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hV : UnipotentOrbitVanishing F) : TDecArc F := by
  obtain ⟨c₁, hc₁, h⟩ := uniformArcDecay_of_bound_vanishing hDisc hMon hWitt hHt hSieg hB hV
  exact fun Γ Λ n hA => ⟨c₁, hc₁, h Γ Λ n hA⟩

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def UnipotentRayVanishing (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f → VanishesAtCusps Γ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        Tendsto (fun y : ℝ => f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u (y * Complex.I))) atTop (𝓝 0)

def PGrowS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∃ (C : ℝ) (N : ℕ), ∀ w : ℂ, 1 ≤ w.im →
        ‖f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)‖ ≤ C * w.im ^ N

theorem stripVanishing_of_ray_growth (hMon : DiscMonodromyDichotomy₂ F) (hR : UnipotentRayVanishing F) (hGr : PGrowS F) : UnipotentOrbitVanishing F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yR, hR'⟩ := hR Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yG, hG'⟩ := hGr Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  have hsk := DiscMaximumDecay.skew_of_uni γ.1.val (hA.uni γ γ.2) hIM.2.1
  refine ⟨max (max yR yG) (c + 1), fun u hu hre => ?_⟩
  have hyR : yR ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hyG : yG ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hyc : c < u.im := by linarith [le_trans (le_max_right _ _) hu]
  obtain ⟨C, N, hgr⟩ := hG' u hyG hre
  set Φ := DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u with hΦ
  have hneg : ∀ w : ℂ, 0 ≤ w.im → IsNeg (Φ w) := by
    intro w hw
    rw [hΦ, DiscMaximumDecay.arcFr_lev g hg one T hT _ hsk hW]
    refine UniformisedCompactification.Ctx.neg_act (UniformisedCompactification.Ctx.uni_lev g hg one T (by omega)) (hIM.2.2 _ ?_ _ (harc.neg u hyc))
    have him : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
      rw [show ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [him]; positivity
  set P := actF (leviMatrix₂ g one T) (Zf u)
  set Q : Frame₃ F := fun pl => (γ.1.val - 1).map pl.embedding * actF (leviMatrix₂ g one T) (Zf u) pl
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => DiscMaximumDecay.arcFr_eq _ _ _ _ _
  let ψ : ℂ → ℂ := fun w => if 0 ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, 0 ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  have hE : (1 : Matrix RankFourIndex RankFourIndex F) + (γ.1.val - 1) = (γ : GL RankFourIndex F).val := by abel
  have hper : ∀ w, ψ (w + 1) = ψ w := fun w => by
    by_cases h : 0 ≤ w.im
    · have h' : 0 ≤ (w + 1).im := by simpa using h
      rw [hψ w h, hψ _ h', hΦ, DiscMaximumDecay.arcFr_succ _ _ hIM.2.1, hE]
      exact hf.inv _ γ.2 _ (hneg w h)
    · have h' : ¬ 0 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hd : DifferentiableOn ℂ ψ {w | 0 < w.im} := by
    refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
    exact (DiscMaximumDecay.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
      fun w _ => by rw [hΦe]
  have hgψ : ∀ w, 1 ≤ w.im → ‖ψ w‖ ≤ C * w.im ^ N := fun w hw => by
    rw [hψ w (by linarith)]; exact hgr w hw
  have hray : Tendsto (fun y : ℝ => ψ (y * Complex.I)) atTop (𝓝 0) := by
    refine (hR' u hyR hre).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (hψ _ (by simpa using hy)).symm
  refine (DiscMaximumDecay.ray_van ψ hper hd C N hgψ hray).congr' ?_
  have : ∀ᶠ w in comap Complex.im atTop, 0 ≤ w.im := tendsto_comap.eventually (eventually_ge_atTop 0)
  exact this.mono fun w hw => hψ w hw

theorem uniformArcDecay_of_bound_ray_growth (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hR : UnipotentRayVanishing F) (hGr : PGrowS F) : TDecArcU F :=
  uniformArcDecay_of_bound_vanishing hDisc hMon hWitt hHt hSieg hB (stripVanishing_of_ray_growth hMon hR hGr)

theorem decArcA4 (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hR : UnipotentRayVanishing F) (hGr : PGrowS F) : TDecArc F :=
  decArcA3 hDisc hMon hWitt hHt hSieg hB (stripVanishing_of_ray_growth hMon hR hGr)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace DiscMaximumDecay

theorem det_mono (P B : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.PosDef) (hB : B.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    P.det.re ≤ (P + (t : ℂ) • B).det.re := by
  have hP10 : P 1 0 = star (P 0 1) := (hP.1.apply 1 0).symm
  have hB10 : B 1 0 = star (B 0 1) := (hB.1.apply 1 0).symm
  have hp0 := Complex.pos_iff.1 (hP.diag_pos (i := 0))
  have hp1 := Complex.pos_iff.1 (hP.diag_pos (i := 1))
  have hb0 := Complex.nonneg_iff.1 (hB.diag_nonneg (i := 0))
  have hb1 := Complex.nonneg_iff.1 (hB.diag_nonneg (i := 1))
  have hdP := Complex.pos_iff.1 hP.det_pos
  have hdB := Complex.nonneg_iff.1 hB.det_nonneg
  simp only [Matrix.det_fin_two] at hdP hdB ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP10, hB10, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, ← hp0.2, ← hp1.2, ← hb0.2, ← hb1.2] at hdP hdB ⊢
  set p₁ := (P 0 0).re
  set p₂ := (P 1 1).re
  set q₁ := (B 0 0).re
  set q₂ := (B 1 1).re
  set a₁ := (P 0 1).re
  set a₂ := (P 0 1).im
  set b₁ := (B 0 1).re
  set b₂ := (B 0 1).im
  have hCS : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hA : a₁ ^ 2 + a₂ ^ 2 ≤ p₁ * p₂ := by nlinarith
  have hBd : b₁ ^ 2 + b₂ ^ 2 ≤ q₁ * q₂ := by nlinarith
  have h2 : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) ≤ (p₁ * p₂) * (q₁ * q₂) :=
    mul_le_mul hA hBd (by positivity) (by nlinarith)
  have h3 : 4 * ((p₁ * p₂) * (q₁ * q₂)) ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 := by nlinarith [sq_nonneg (p₁ * q₂ - p₂ * q₁)]
  have hX : 0 ≤ p₁ * q₂ + p₂ * q₁ := by nlinarith
  have hmid : 2 * (a₁ * b₁ + a₂ * b₂) ≤ p₁ * q₂ + p₂ * q₁ := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_nonneg ht (sub_nonneg.2 hmid), mul_nonneg (mul_nonneg ht ht) (sub_nonneg.2 hBd)]

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace DiscMaximumDecay

theorem form_id (Z : Matrix RankFourIndex (Fin 2) ℂ) (E : Matrix RankFourIndex RankFourIndex ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ)
    (hsq : E * E = 0) (s : ℂ) :
    -(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z)) =
      -(Zᴴ * Sfm ℂ * Z) + ((2 * s.im : ℝ) : ℂ) • (Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hsc : s - star s = -(((2 * s.im : ℝ) : ℂ) * (-Complex.I)) := by
    apply Complex.ext <;> simp; ring
  have ea : Zᴴ * (S + (s - star s) • (S * E)) * Z = Zᴴ * S * Z + (s - star s) • (Zᴴ * (S * E) * Z) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have eb : Zᴴ * ((-Complex.I) • (S * E)) * Z = (-Complex.I) • (Zᴴ * (S * E) * Z) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hc, inner, ea, eb, smul_smul, neg_add, ← neg_smul, hsc, neg_neg]

theorem posSemidef_monodromyForm_on_frame (Z : Matrix RankFourIndex (Fin 2) ℂ) (E : Matrix RankFourIndex RankFourIndex ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0)
    (hmon : ∀ y : ℝ, 0 ≤ y → (-(((1 + ((y : ℂ) * Complex.I) • E) * Z)ᴴ * Sfm ℂ *
      ((1 + ((y : ℂ) * Complex.I) • E) * Z))).PosDef) :
    (Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z).PosSemidef := by
  have hSh : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  have h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
    have := form_id Z E hU hsq 0
    have h1 : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = 0 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
      have e : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = (1 + Eᴴ) * Sfm ℂ * (1 + E) - Sfm ℂ := by noncomm_ring
      rw [e, hU, sub_self]
    have h2 : Eᴴ * Sfm ℂ * E = 0 := by
      have e : Eᴴ * Sfm ℂ * E = (Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E) * E - Sfm ℂ * (E * E)
          - Eᴴ * Sfm ℂ * (E * E) := by noncomm_ring
      rw [e, h1, hsq]; simp
    have e : Eᴴ * Sfm ℂ = (Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E) - Sfm ℂ * E - Eᴴ * Sfm ℂ * E := by abel
    rw [e, h1, h2]; abel
  have hK : ((-Complex.I) • (Sfm ℂ * E)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_mul, hSh, h3]
    simp
  have hH := isHermitian_conjTranspose_mul_mul Z hK
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  set B := Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z with hBd
  have him : (star x ⬝ᵥ (B *ᵥ x)).im = 0 := by
    have e := herm_swap B hH x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  by_cases hx : x = 0
  · simp [hx]
  by_contra hneg
  push Not at hneg
  set z := (star x ⬝ᵥ (B *ᵥ x)).re
  set p := (star x ⬝ᵥ ((-(Zᴴ * Sfm ℂ * Z)) *ᵥ x)).re
  have hp : 0 < p := (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 hZ).2 hx)).1
  set y : ℝ := p / (-2 * z) + 1
  have hy : 0 ≤ y := by
    have : 0 ≤ p / (-2 * z) := div_nonneg hp.le (by linarith)
    linarith
  have hpos := (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 (hmon y hy)).2 hx)).1
  rw [form_id Z E hU hsq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.mul_re, ← hBd] at hpos
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im] at hpos
  have hz2 : -2 * z ≠ 0 := by intro h; linarith
  have hr : p / (-2 * z) * (-2 * z) = p := div_mul_cancel₀ p hz2
  have e2 : 2 * y * z = -p + 2 * z := by
    simp only [y]; linear_combination (-1 : ℝ) * hr
  nlinarith

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace DiscMaximumDecay

theorem peterssonFactor_le_unipotent_ray (Z' : Frame₃ F) (hZ : IsNeg Z') (E : Matrix RankFourIndex RankFourIndex F)
    (hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ)
    (hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0)
    (hmon : ∀ s : ℂ, 0 ≤ s.im → IsNeg (complexFrameAction₂ (unipotentAtPlaces E s) Z')) (y : ℝ) (hy : 0 ≤ y) :
    petF Z' ≤ petF (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z') := by
  unfold petF
  refine Finset.prod_le_prod₀ (fun pl _ => ?_) (fun pl _ => ?_)
  · exact (by simpa using (Complex.lt_def.1 (hZ pl).det_pos).1 : (0 : ℝ) < _).le
  · show _ ≤ (-(((1 + ((y : ℂ) * Complex.I) • E.map pl.embedding) * Z' pl)ᴴ * Sfm ℂ *
      ((1 + ((y : ℂ) * Complex.I) • E.map pl.embedding) * Z' pl))).det.re
    rw [form_id (Z' pl) (E.map pl.embedding) (hU pl) (hsq pl)]
    refine det_mono _ _ (hZ pl) (posSemidef_monodromyForm_on_frame (Z' pl) (E.map pl.embedding) (hZ pl) (hU pl) (hsq pl)
      fun y' hy' => hmon ((y' : ℂ) * Complex.I) (by simpa using hy') pl) _ ?_
    simp [hy]

end DiscMaximumDecay

theorem unipotentRayVanishing_of_monodromy (hMon : DiscMonodromyDichotomy₂ F) : UnipotentRayVanishing F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  refine ⟨c + 1, fun u hu _ => ?_⟩
  set E := γ.1.val - 1 with hE
  set Z' := actF (leviMatrix₂ g one T) (Zf u) with hZ'd
  have hZ' : IsNeg Z' := UniformisedCompactification.Ctx.neg_act (UniformisedCompactification.Ctx.uni_lev g hg one T (by omega)) (harc.neg u (by linarith))
  have hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    intro pl
    have h := UniformisedCompactification.Ctx.uni_at (hA.uni γ γ.2) pl
    have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, Matrix.one_apply, h]
    rwa [hT'] at h
  have hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0 := fun pl => by
    rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
  have hv := hVc E hIM ⟨γ.1, γ.2, by rw [hE]; abel⟩ Z' hZ'
  have hp0 : 0 < petF Z' ^ k := pow_pos (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hZ') k
  have hsq2 : Tendsto (fun y : ℝ => ‖f (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z')‖ ^ 2) atTop (𝓝 0) := by
    have h2 := hv.div_const (petF Z' ^ k)
    rw [zero_div] at h2
    refine squeeze_zero' (Eventually.of_forall fun y => sq_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 0] with y hy
    rw [le_div_iff₀ hp0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hZ').le
      (DiscMaximumDecay.peterssonFactor_le_unipotent_ray Z' hZ' E hU hsq (fun s hs => hIM.2.2 s hs Z' hZ') y hy) k) (sq_nonneg _)
  show Tendsto (fun y : ℝ => f (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z')) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hsq2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

theorem uniformArcDecay_of_bound_growth (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hGr : PGrowS F) : TDecArcU F :=
  uniformArcDecay_of_bound_ray_growth hDisc hMon hWitt hHt hSieg hB (unipotentRayVanishing_of_monodromy hMon) hGr

theorem decArcA5 (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hGr : PGrowS F) : TDecArc F :=
  decArcA4 hDisc hMon hWitt hHt hSieg hB (unipotentRayVanishing_of_monodromy hMon) hGr

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonNormComparison
open MajorantFiniteness (quadFormFour)

lemma quadForm_matrix_add (A B : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) : quadFormFour (A + B) x = quadFormFour A x + quadFormFour B x := by
  simp only [quadFormFour, add_mulVec, dotProduct_add, Complex.add_re]

lemma quadForm_matrix_sub (A B : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) : quadFormFour (A - B) x = quadFormFour A x - quadFormFour B x := by
  simp only [quadFormFour, sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma quadForm_two_smul_matrix (A : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) : quadFormFour ((2 : ℂ) • A) x = 2 * quadFormFour A x := by
  simp only [quadFormFour, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  simp

lemma quadForm_smul_vector (A : Matrix RankFourIndex RankFourIndex ℂ) (c : ℂ) (x : RankFourIndex → ℂ) : quadFormFour A (c • x) = ‖c‖ ^ 2 * quadFormFour A x := by
  have h : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have e : star (c • x) ⬝ᵥ (A *ᵥ (c • x)) = (star c * c) * (star x ⬝ᵥ (A *ᵥ x)) := by
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [quadFormFour, e, h, Complex.re_ofReal_mul]; rfl

section
variable (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

lemma sq_plus : (1 + Sfm ℂ * majorantMatrix₂ z)ᴴ * majorantMatrix₂ z * (1 + Sfm ℂ * majorantMatrix₂ z) = (2 : ℂ) • majorantMatrix₂ z + (2 : ℂ) • Sfm ℂ := by
  have hp := MonodromyMajorant.psp z hz
  have hs := MonodromyMajorant.splitForm_mul_self₃
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂, MonodromyMajorant.hermitian_splitForm_conjTranspose_eq]
  set M := majorantMatrix₂ z
  set S := Sfm ℂ
  have e : (1 + M * S) * M * (1 + S * M) = M + M * S * M + M * S * M + M * S * M * (S * M) := by noncomm_ring
  rw [e, hp, ← Matrix.mul_assoc, hs, Matrix.one_mul, two_smul, two_smul]; abel

lemma sq_minus : (1 - Sfm ℂ * majorantMatrix₂ z)ᴴ * majorantMatrix₂ z * (1 - Sfm ℂ * majorantMatrix₂ z) = (2 : ℂ) • majorantMatrix₂ z - (2 : ℂ) • Sfm ℂ := by
  have hp := MonodromyMajorant.psp z hz
  have hs := MonodromyMajorant.splitForm_mul_self₃
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂, MonodromyMajorant.hermitian_splitForm_conjTranspose_eq]
  set M := majorantMatrix₂ z
  set S := Sfm ℂ
  have e : (1 - M * S) * M * (1 - S * M) = M - M * S * M - M * S * M + M * S * M * (S * M) := by noncomm_ring
  rw [e, hp, ← Matrix.mul_assoc, hs, Matrix.one_mul, two_smul, two_smul]; abel

lemma neg_quadForm_le_majorantNormSq (x : RankFourIndex → ℂ) : -quadFormFour (Sfm ℂ) x ≤ majorantNormSq₂ z x := by
  have h := MajorantFiniteness.majorantNormSq_nonneg₃ z hz ((1 + Sfm ℂ * majorantMatrix₂ z) *ᵥ x)
  rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour, MajorantFiniteness.quadFormFour_mulVec, sq_plus z hz, quadForm_matrix_add, quadForm_two_smul_matrix, quadForm_two_smul_matrix] at h
  rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour]; linarith

lemma quadForm_le_majorantNormSq (x : RankFourIndex → ℂ) : quadFormFour (Sfm ℂ) x ≤ majorantNormSq₂ z x := by
  have h := MajorantFiniteness.majorantNormSq_nonneg₃ z hz ((1 - Sfm ℂ * majorantMatrix₂ z) *ᵥ x)
  rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour, MajorantFiniteness.quadFormFour_mulVec, sq_minus z hz, quadForm_matrix_sub, quadForm_two_smul_matrix, quadForm_two_smul_matrix] at h
  rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour]; linarith

lemma pair_le (a b : RankFourIndex → ℂ) : 2 * (star a ⬝ᵥ (Sfm ℂ *ᵥ b)).re ≤ majorantNormSq₂ z a + majorantNormSq₂ z b := by
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  have h1 := DiscMaximumDecay.quad_add (Sfm ℂ) hS a b
  have h2 := DiscMaximumDecay.quad_add (Sfm ℂ) hS a (-b)
  have h3 := quadForm_le_majorantNormSq z hz (a + b)
  have h4 := neg_quadForm_le_majorantNormSq z hz (a + -b)
  have h5 := MajorantFiniteness.quadFormFour_parallelogram (majorantMatrix₂ z) a b
  have h6 : (star (-b) ⬝ᵥ (Sfm ℂ *ᵥ -b)).re = (star b ⬝ᵥ (Sfm ℂ *ᵥ b)).re := by
    simp [star_neg, mulVec_neg]
  have h7 : (star a ⬝ᵥ (Sfm ℂ *ᵥ -b)).re = -(star a ⬝ᵥ (Sfm ℂ *ᵥ b)).re := by
    simp [mulVec_neg]
  simp only [MajorantFiniteness.majorantNormSq_eq_quadFormFour, quadFormFour] at *
  rw [← sub_eq_add_neg] at h2 h4
  linarith

end

lemma form_conj_one_add_smul_nilpotent (E : Matrix RankFourIndex RankFourIndex ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (s : ℂ) :
    (1 + s • E)ᴴ * Sfm ℂ * (1 + s • E) = Sfm ℂ + (s - star s) • (Sfm ℂ * E) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
    neg_zero, smul_zero, add_zero, smul_neg]
  rw [sub_smul]; abel

lemma delta_le (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix RankFourIndex RankFourIndex ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq₂ z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq₂ z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) (x : RankFourIndex → ℂ) :
    |quadFormFour (Sfm ℂ) ((1 + s • E) *ᵥ x) - quadFormFour (Sfm ℂ) x| ≤ majorantNormSq₂ z x / 16 := by
  have hm : 0 ≤ majorantNormSq₂ z x := MajorantFiniteness.majorantNormSq_nonneg₃ z hz x
  set c := s - star s with hc
  have hcn : ‖c‖ ≤ 2 * ‖s‖ := by
    have := norm_sub_le s (star s)
    rwa [norm_star, ← two_mul] at this
  have e1 : quadFormFour (Sfm ℂ) ((1 + s • E) *ᵥ x) - quadFormFour (Sfm ℂ) x = (star x ⬝ᵥ (Sfm ℂ *ᵥ (c • (E *ᵥ x)))).re := by
    rw [MajorantFiniteness.quadFormFour_mulVec, form_conj_one_add_smul_nilpotent E hU hsq, quadForm_matrix_add]
    simp only [quadFormFour, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
    ring
  have key : ∀ (d : ℂ), ‖d‖ = ‖c‖ → 2 * (star ((1 / 4 : ℂ) • x) ⬝ᵥ (Sfm ℂ *ᵥ ((4 : ℂ) • d • (E *ᵥ x)))).re ≤
      majorantNormSq₂ z x / 8 := by
    intro d hd
    have h := pair_le z hz ((1 / 4 : ℂ) • x) ((4 : ℂ) • d • (E *ᵥ x))
    have h1 : majorantNormSq₂ z ((1 / 4 : ℂ) • x) = majorantNormSq₂ z x / 16 := by
      rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour, quadForm_smul_vector, ← MajorantFiniteness.majorantNormSq_eq_quadFormFour]; norm_num; ring
    have h2 : majorantNormSq₂ z ((4 : ℂ) • d • (E *ᵥ x)) = 16 * ‖c‖ ^ 2 * majorantNormSq₂ z (E *ᵥ x) := by
      rw [MajorantFiniteness.majorantNormSq_eq_quadFormFour, quadForm_smul_vector, quadForm_smul_vector, ← MajorantFiniteness.majorantNormSq_eq_quadFormFour, hd]; norm_num; ring
    have h3 : ‖c‖ ^ 2 * ε ^ 2 ≤ 1 / 256 := by
      have : ‖c‖ ^ 2 ≤ (2 * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcn 2
      nlinarith [sq_nonneg ε]
    have h4 : ‖c‖ ^ 2 * majorantNormSq₂ z (E *ᵥ x) ≤ ‖c‖ ^ 2 * (ε ^ 2 * majorantNormSq₂ z x) :=
      mul_le_mul_of_nonneg_left (hb x) (by positivity)
    have h5 : ‖c‖ ^ 2 * ε ^ 2 * majorantNormSq₂ z x ≤ 1 / 256 * majorantNormSq₂ z x := mul_le_mul_of_nonneg_right h3 hm
    rw [h1, h2] at h
    nlinarith
  have e2 : ∀ d : ℂ, (star ((1 / 4 : ℂ) • x) ⬝ᵥ (Sfm ℂ *ᵥ ((4 : ℂ) • d • (E *ᵥ x)))).re =
      (star x ⬝ᵥ (Sfm ℂ *ᵥ (d • (E *ᵥ x)))).re := by
    intro d
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have : star (1 / 4 : ℂ) = 1 / 4 := by simp
    rw [this]; ring_nf
  rw [e1, abs_le]
  have k1 := key c rfl
  have k2 := key (-c) (norm_neg c)
  rw [e2] at k1 k2
  have e3 : (star x ⬝ᵥ (Sfm ℂ *ᵥ ((-c) • (E *ᵥ x)))).re = -(star x ⬝ᵥ (Sfm ℂ *ᵥ (c • (E *ᵥ x)))).re := by
    simp [neg_smul, mulVec_neg]
  rw [e3] at k2
  constructor <;> linarith

end PeterssonNormComparison
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonNormComparison
open MajorantFiniteness (quadFormFour)

lemma im_sq_le (s : ℂ) : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
  have := Complex.abs_im_le_norm s
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma trans_id (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : RankFourIndex → ℂ) (p : Fin 2 → ℂ) :
    majorantNormSq₂ z (v + z *ᵥ p) + quadFormFour (Sfm ℂ) (v + z *ᵥ p) = majorantNormSq₂ z v + quadFormFour (Sfm ℂ) v := by
  have hM := MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂ z
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  have h1 := DiscMaximumDecay.quad_add (majorantMatrix₂ z) hM v (z *ᵥ p)
  have h2 := DiscMaximumDecay.quad_add (Sfm ℂ) hS v (z *ᵥ p)
  have hc : majorantMatrix₂ z *ᵥ (z *ᵥ p) = -(Sfm ℂ *ᵥ (z *ᵥ p)) := by
    rw [mulVec_mulVec, DiscMaximumDecay.majorantMatrix_mul_frame₂ z hz, neg_mulVec, mulVec_mulVec]
  rw [hc] at h1
  simp only [dotProduct_neg, Complex.neg_re] at h1
  simp only [majorantNormSq₂, quadFormFour]
  linarith

lemma two_mul_quadForm_sub_le_majorantNormSq (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : RankFourIndex → ℂ) (p : Fin 2 → ℂ) :
    2 * quadFormFour (Sfm ℂ) (v + z *ᵥ p) - quadFormFour (Sfm ℂ) v ≤ majorantNormSq₂ z v := by
  have h1 := trans_id z hz v p
  have h2 := PeterssonNormComparison.quadForm_le_majorantNormSq z hz (v + z *ᵥ p)
  linarith

lemma orth_dec (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : RankFourIndex → ℂ) :
    ∃ p : Fin 2 → ℂ, majorantNormSq₂ z v = quadFormFour (Sfm ℂ) (v - z *ᵥ p) - quadFormFour (Sfm ℂ) (z *ᵥ p) ∧
      quadFormFour (Sfm ℂ) v = quadFormFour (Sfm ℂ) (v - z *ᵥ p) + quadFormFour (Sfm ℂ) (z *ᵥ p) ∧
      majorantNormSq₂ z (v - z *ᵥ p) = quadFormFour (Sfm ℂ) (v - z *ᵥ p) := by
  have hM := MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂ z
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  have hA : IsUnit (zᴴ * Sfm ℂ * z) := by simpa using hz.isUnit.neg
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  set B := zᴴ * Sfm ℂ * z with hB
  set p := B⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v) with hp
  refine ⟨p, ?_⟩
  set x := v - z *ᵥ p with hx
  set c := z *ᵥ p with hc
  have horth : (zᴴ * Sfm ℂ) *ᵥ x = 0 := by
    rw [hx, mulVec_sub, hc, mulVec_mulVec, ← hB, hp, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, sub_self]
  have hMx : majorantMatrix₂ z *ᵥ x = Sfm ℂ *ᵥ x := by
    unfold majorantMatrix₂
    rw [sub_mulVec, smul_mulVec, ← hB]
    have : (Sfm ℂ * z * B⁻¹ * zᴴ * Sfm ℂ) *ᵥ x = (Sfm ℂ * z * B⁻¹) *ᵥ ((zᴴ * Sfm ℂ) *ᵥ x) := by
      rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
    rw [this, horth]; simp
  have hMz : ∀ q : Fin 2 → ℂ, majorantMatrix₂ z *ᵥ (z *ᵥ q) = -(Sfm ℂ *ᵥ (z *ᵥ q)) := fun q => by
    rw [mulVec_mulVec, DiscMaximumDecay.majorantMatrix_mul_frame₂ z hz, neg_mulVec, mulVec_mulVec]
  have hMc : majorantMatrix₂ z *ᵥ c = -(Sfm ℂ *ᵥ c) := hMz p
  have hxc : star x ⬝ᵥ (Sfm ℂ *ᵥ c) = 0 := by
    have e : star x ⬝ᵥ (Sfm ℂ *ᵥ c) = star ((zᴴ * Sfm ℂ) *ᵥ x) ⬝ᵥ p := by
      rw [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, hS, hc, mulVec_mulVec,
        dotProduct_mulVec]
    rw [e, horth]; simp
  have hv : v = x + c := by rw [hx]; abel
  have h1 := DiscMaximumDecay.quad_add (majorantMatrix₂ z) hM x c
  have h2 := DiscMaximumDecay.quad_add (Sfm ℂ) hS x c
  rw [hMc, dotProduct_neg, dotProduct_neg, hxc] at h1
  rw [hxc] at h2
  rw [← hv] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [majorantNormSq₂, quadFormFour]
    rw [h1, hMx]
    simp [sub_eq_add_neg]
  · simp only [quadFormFour]
    rw [h2]; simp
  · simp only [majorantNormSq₂, quadFormFour]; rw [hMx]

theorem majorantNormSq_div_four_le_perturb₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix RankFourIndex RankFourIndex ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq₂ z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq₂ z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ z v / 4 ≤ majorantNormSq₂ ((1 + s • E) * z) v := by
  have hs' : s.im ^ 2 * ε ^ 2 ≤ 1 / 64 := by nlinarith [im_sq_le s, sq_nonneg ε]
  have hz' := DiscMaximumDecay.neg_pert z E hz hU hsq ε hb s hs'
  set G := 1 + s • E with hG
  set v₀ := v - s • (E *ᵥ v) with hv₀
  have hEv₀ : E *ᵥ v₀ = E *ᵥ v := by
    rw [hv₀, mulVec_sub, mulVec_smul, mulVec_mulVec, hsq]; simp
  have hGv : G *ᵥ v₀ = v := by
    rw [hG, add_mulVec, one_mulVec, smul_mulVec, hEv₀, hv₀]; abel
  obtain ⟨p, h1, h2, h3⟩ := orth_dec z hz v₀
  set x := v₀ - z *ᵥ p with hx
  set c := z *ᵥ p with hc
  have hy : G *ᵥ x = v + (G * z) *ᵥ (-p) := by
    rw [hx, mulVec_sub, hGv, hc, mulVec_neg, mulVec_mulVec, sub_eq_add_neg]
  have hge := two_mul_quadForm_sub_le_majorantNormSq (G * z) hz' v (-p)
  rw [← hy] at hge
  have d1 := delta_le z hz E hU hsq ε hb s hs x
  have d2 := delta_le z hz E hU hsq ε hb s hs v₀
  rw [← hG] at d1 d2
  rw [hGv] at d2
  have a1 := (abs_le.1 d1).1
  have a2 := (abs_le.1 d2).2
  have hm0 : 0 ≤ majorantNormSq₂ z v₀ := MajorantFiniteness.majorantNormSq_nonneg₃ z hz _
  have hcq : quadFormFour (Sfm ℂ) c ≤ 0 := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 hz).2
    by_cases hp0 : p = 0
    · simp [hc, hp0, quadFormFour]
    have h := Complex.pos_iff.1 (this hp0)
    have e := DiscMaximumDecay.dot_conj z (Sfm ℂ) p
    rw [neg_mulVec, dotProduct_neg, e] at h
    simp only [Complex.neg_re] at h
    have : quadFormFour (Sfm ℂ) c = (star (z *ᵥ p) ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ p))).re := rfl
    linarith [h.1]
  have hxm : majorantNormSq₂ z x ≤ majorantNormSq₂ z v₀ := by linarith
  have hvv : majorantNormSq₂ z v ≤ 3 * majorantNormSq₂ z v₀ := by
    have e : v = v₀ + s • (E *ᵥ v₀) := by rw [hEv₀, hv₀]; abel
    have q := MajorantFiniteness.quadFormFour_parallelogram (majorantMatrix₂ z) v₀ (s • (E *ᵥ v₀))
    have q1 : 0 ≤ quadFormFour (majorantMatrix₂ z) (v₀ - s • (E *ᵥ v₀)) := MajorantFiniteness.majorantNormSq_nonneg₃ z hz _
    rw [← e, quadForm_smul_vector] at q
    have q2 : ‖s‖ ^ 2 * majorantNormSq₂ z (E *ᵥ v₀) ≤ ‖s‖ ^ 2 * (ε ^ 2 * majorantNormSq₂ z v₀) :=
      mul_le_mul_of_nonneg_left (hb v₀) (by positivity)
    have q3 : ‖s‖ ^ 2 * ε ^ 2 * majorantNormSq₂ z v₀ ≤ 1 / 1024 * majorantNormSq₂ z v₀ := mul_le_mul_of_nonneg_right hs hm0
    simp only [← MajorantFiniteness.majorantNormSq_eq_quadFormFour] at q q1
    nlinarith
  linarith

end PeterssonNormComparison
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonNormComparison
open MajorantFiniteness (quadFormFour)

theorem det_gram_div_four_le_perturb (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix RankFourIndex RankFourIndex ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq₂ z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq₂ z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) :
    (-(zᴴ * Sfm ℂ * z)).det.re / 4 ≤ (-(((1 + s • E) * z)ᴴ * Sfm ℂ * ((1 + s • E) * z))).det.re := by
  have hSh : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromyMajorant.hermitian_splitForm_conjTranspose_eq
  set G := 1 + s • E with hG
  set A := -(zᴴ * Sfm ℂ * z) with hA
  set A' := -((G * z)ᴴ * Sfm ℂ * (G * z)) with hA'
  have hHA : A.IsHermitian := (isHermitian_conjTranspose_mul_mul z hSh).neg
  have hHA' : A'.IsHermitian := (isHermitian_conjTranspose_mul_mul (G * z) hSh).neg
  set P := (1 / 2 : ℂ) • A with hP
  have hPd : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · unfold IsHermitian
      rw [hP, conjTranspose_smul, hHA.eq]; simp
    · have h := (posDef_iff_dotProduct_mulVec.1 hz).2 hx
      rw [hP, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) h
  have hB : (A' - P).PosSemidef := by
    have hH : (A' - P).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_sub, hHA'.eq, hPd.1.eq]
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have him : (star x ⬝ᵥ ((A' - P) *ᵥ x)).im = 0 := by
      have e := DiscMaximumDecay.herm_swap _ hH x x
      rw [Complex.ext_iff] at e
      simp only [Complex.star_def, Complex.conj_im] at e
      linarith [e.2]
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    set v := z *ᵥ x with hv
    have e1 : (star x ⬝ᵥ (A *ᵥ x)).re = -quadFormFour (Sfm ℂ) v := by
      rw [hA, neg_mulVec, dotProduct_neg, DiscMaximumDecay.dot_conj]; simp [quadFormFour, hv]
    have e2 : (star x ⬝ᵥ (A' *ᵥ x)).re = -quadFormFour (Sfm ℂ) (G *ᵥ v) := by
      rw [hA', neg_mulVec, dotProduct_neg, DiscMaximumDecay.dot_conj, hv, mulVec_mulVec]; simp [quadFormFour]
    have e3 : majorantNormSq₂ z v = -quadFormFour (Sfm ℂ) v := by
      simp only [majorantNormSq₂, quadFormFour, hv]
      rw [mulVec_mulVec, DiscMaximumDecay.majorantMatrix_mul_frame₂ z hz, neg_mulVec, mulVec_mulVec]; simp
    have hd := delta_le z hz E hU hsq ε hb s hs v
    rw [← hG] at hd
    have hd1 := (abs_le.1 hd).2
    have hm : 0 ≤ majorantNormSq₂ z v := MajorantFiniteness.majorantNormSq_nonneg₃ z hz v
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hP, smul_mulVec, dotProduct_smul, smul_eq_mul, e2,
      Complex.mul_re, e1]
    simp
    linarith
  have h := DiscMaximumDecay.det_mono P (A' - P) hPd hB 1 zero_le_one
  have e : P + ((1 : ℝ) : ℂ) • (A' - P) = A' := by simp
  rw [e, hP, det_smul] at h
  simp only [Fintype.card_fin] at h
  have e2 : ((1 / 2 : ℂ) ^ 2 * A.det).re = A.det.re / 4 := by
    rw [show ((1 / 2 : ℂ) ^ 2) = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num, Complex.re_ofReal_mul]; ring
  rwa [e2] at h

lemma majorantNormSq_comparison_mul_unitary (P : Matrix RankFourIndex RankFourIndex ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (z z' : Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ)
    (h : ∀ v, c * majorantNormSq₂ z v ≤ majorantNormSq₂ z' v) (v : RankFourIndex → ℂ) : c * majorantNormSq₂ (P * z) v ≤ majorantNormSq₂ (P * z') v := by
  have hl : (Sfm ℂ * Pᴴ * Sfm ℂ) * P = 1 := by
    rw [show Sfm ℂ * Pᴴ * Sfm ℂ * P = Sfm ℂ * (Pᴴ * Sfm ℂ * P) by simp only [Matrix.mul_assoc], hU, MonodromyMajorant.splitForm_mul_self₃]
  have hr : P * (Sfm ℂ * Pᴴ * Sfm ℂ) = 1 := mul_eq_one_comm.1 hl
  have := h ((Sfm ℂ * Pᴴ * Sfm ℂ) *ᵥ v)
  rwa [← MajorantStandardSequence.majorantNormSq_unitary_invariant₂ P hU z, ← MajorantStandardSequence.majorantNormSq_unitary_invariant₂ P hU z', mulVec_mulVec, hr, one_mulVec] at this

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure SmallAt (Z : Frame₃ F) (E : Matrix RankFourIndex RankFourIndex F) (ε : ℝ) (s : ℂ) : Prop where
  neg : IsNeg Z
  uni : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ
  sq : E * E = 0
  bd : ∀ (pl : InfinitePlace F) v, majorantNormSq₂ (Z pl) (E.map pl.embedding *ᵥ v) ≤ ε ^ 2 * majorantNormSq₂ (Z pl) v
  sm : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024

lemma SmallAt.sq_at {Z : Frame₃ F} {E : Matrix RankFourIndex RankFourIndex F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s)
    (pl : InfinitePlace F) : E.map pl.embedding * E.map pl.embedding = 0 := by
  rw [← Matrix.map_mul, h.sq, Matrix.map_zero _ (map_zero _)]

theorem peterssonFactor_le_four_pow_mul {Z : Frame₃ F} {E : Matrix RankFourIndex RankFourIndex F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s) :
    petF Z ≤ 4 ^ Fintype.card (InfinitePlace F) * petF (complexFrameAction₂ (unipotentAtPlaces E s) Z) := by
  have h1 : ∏ pl : InfinitePlace F, ((-((Z pl)ᴴ * Sfm ℂ * Z pl)).det.re / 4) ≤ petF (complexFrameAction₂ (unipotentAtPlaces E s) Z) := by
    unfold petF
    refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ =>
      det_gram_div_four_le_perturb (Z pl) (h.neg pl) _ (h.uni pl) (h.sq_at pl) ε (h.bd pl) s h.sm
    have := (h.neg pl).det_pos
    have := (Complex.lt_def.1 this).1
    simp only [Complex.zero_re] at this
    positivity
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] at h1
  have h4 : (0 : ℝ) < 4 ^ Fintype.card (InfinitePlace F) := by positivity
  rw [div_le_iff₀ h4] at h1
  unfold petF at *
  linarith

theorem nrm_cmp {Z : Frame₃ F} {E : Matrix RankFourIndex RankFourIndex F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s)
    (a : Matrix RankFourIndex RankFourIndex F) (ha : Ctx.UniMat a) (v : RankFourIndex → F) :
    nrmF (actF a Z) v ≤ 4 ^ Fintype.card (InfinitePlace F) * nrmF (actF a (complexFrameAction₂ (unipotentAtPlaces E s) Z)) v := by
  have h1 : ∏ pl : InfinitePlace F, (majorantNormSq₂ (actF a Z pl) (fun i => pl.embedding (v i)) / 4) ≤
      nrmF (actF a (complexFrameAction₂ (unipotentAtPlaces E s) Z)) v := by
    unfold nrmF
    refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ => ?_
    · have := MajorantFiniteness.majorantNormSq_nonneg₃ (actF a Z pl) (Ctx.neg_act ha h.neg pl) (fun i => pl.embedding (v i))
      positivity
    · have := majorantNormSq_comparison_mul_unitary (a.map pl.embedding) (Ctx.uni_at ha pl) (Z pl) (unipotentAtPlaces E s pl * Z pl) (1 / 4)
        (fun x => by
          have := majorantNormSq_div_four_le_perturb₂ (Z pl) (h.neg pl) _ (h.uni pl) (h.sq_at pl) ε (h.bd pl) s h.sm x
          simp only [unipotentAtPlaces]
          linarith) (fun i => pl.embedding (v i))
      simp only [actF, complexFrameAction₂]
      linarith
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] at h1
  have h4 : (0 : ℝ) < 4 ^ Fintype.card (InfinitePlace F) := by positivity
  rw [div_le_iff₀ h4] at h1
  unfold nrmF at *
  linarith

theorem peterssonFactor_act_unitaryMatrix {a : Matrix RankFourIndex RankFourIndex F} (ha : Ctx.UniMat a) (Z : Frame₃ F) : petF (actF a Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun pl _ => ?_
  have e : (actF a Z pl)ᴴ * Sfm ℂ * actF a Z pl = (Z pl)ᴴ * Sfm ℂ * Z pl := by
    simp only [actF, conjTranspose_mul]
    calc (Z pl)ᴴ * (a.map pl.embedding)ᴴ * Sfm ℂ * (a.map pl.embedding * Z pl)
        = (Z pl)ᴴ * ((a.map pl.embedding)ᴴ * Sfm ℂ * a.map pl.embedding) * Z pl := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Ctx.uni_at ha pl]
  rw [e]

end PeterssonNormComparison
end UniformisedCompactification
end
end
