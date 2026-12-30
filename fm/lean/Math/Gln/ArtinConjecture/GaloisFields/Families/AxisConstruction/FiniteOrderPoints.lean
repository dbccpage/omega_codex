import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.LimitMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open scoped Classical

theorem unr_line {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (hV : V.Unr)
    (hs : LocalCorrespondence.WD.IsSum U 0 V) (g : x.W) (hg : LocalCorrespondence.LF.deg g = 0) (i : Fin n) : (U i).ρ g 0 0 = 1 := by
  obtain ⟨-, j, hj, hint⟩ := hs
  have h1 : V.ρ g = 1 := by
    have hle : V.inv ≤ LinearMap.ker (V.ρ g - 1).mulVecLin := (iInf_le _ g).trans (iInf_le _ hg)
    rw [hV.2, top_le_iff, LinearMap.ker_eq_top] at hle
    exact sub_eq_zero.1 (Matrix.ext_iff_mulVec.2 fun v => by
      rw [Matrix.zero_mulVec]; exact LinearMap.congr_fun hle v)
  have h2 := (hint i).2 g
  simp only [Pi.zero_apply, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_smul, h1] at h2
  rw [Matrix.one_mul] at h2
  have h3 : j i ≠ 0 := by
    intro h0
    have hle : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
        Submodule.span ℂ ↑((Finset.univ.erase i).image fun k => fun r => j k r 0) := by
      rw [← hj, iSup_le_iff]
      rintro k _ ⟨v, rfl⟩
      have : (j k).mulVecLin v = v 0 • fun r => j k r 0 := by
        funext r; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [this]
      by_cases hk : k = i
      · subst hk
        exact Submodule.smul_mem _ _ ((show (fun r => j k r 0) = 0 by funext r; simp [h0]) ▸ Submodule.zero_mem _)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.2 ⟨k, by simp [hk], rfl⟩))
    have h4 := (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card _)
    have h5 := h4.trans Finset.card_image_le
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] at h5
    exact absurd h5 (by have := i.isLt; omega)
  obtain ⟨r, hr⟩ : ∃ r, j i r 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h3 (Matrix.ext fun r k => by rw [Fin.fin_one_eq_zero k, hc]; rfl)
  have h6 := congrFun (congrFun h2 r) 0
  simp [Matrix.mul_apply] at h6
  exact mul_left_cancel₀ hr (by rw [mul_one]; exact h6.symm)

theorem deg_zero {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x : LocalCorrespondence.LF} (g : x.W) (h : Valued.v ((a x g : x.Kˣ) : x.K) = 1) :
    LocalCorrespondence.LF.deg g = 0 := by
  have h1 := (ha x).2.1 g
  have h2 : ‖((a x g : x.Kˣ) : x.K)‖ = 1 := by
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)
  rw [h2] at h1
  have hq : (1 : ℝ) < x.q := by
    have h0 : x.q ≠ 0 := by
      rw [LocalCorrespondence.LF.q, Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
    have h1' : x.q ≠ 1 := by
      rw [LocalCorrespondence.LF.q, Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
    exact_mod_cast (show 1 < x.q by omega)
  exact (zpow_eq_one_iff_right₀ (by linarith) (ne_of_gt hq)).1 h1.symm

variable {B : Base} {D : Datum B}

theorem unr_V (hsmo : StrongMultiplicityOneHypothesis) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ) (w : RamanujanSelberg.Pl D.K) (hu : UnrAt w φ)
    {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) D.N} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) : V.Unr := by
  obtain ⟨a, ha⟩ := hu
  exact (((hsmo D.K D.N φ B.fp.out.pos hcu).1 ar ε r hL w).2.2 V a hV).1 ha |>.1

theorem ico (hsmo : StrongMultiplicityOneHypothesis) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ) (hu : ∀ w, UnrAt w φ) (c : Coef B)
    (w : RamanujanSelberg.Pl D.K) : IcO c w φ := by
  intro ar ε r hL V hV U hU i x z hx hz
  obtain ⟨g, hg⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
  have h1 := hz g hg
  rw [unr_line (unr_V hsmo hcu w (hu w) hL hV) hU g (deg_zero hL.1 g (by rw [hg]; exact hx)) i] at h1
  rw [← h1, map_one]
  exact one_mem _

theorem pts [CanP] (h101 : TwistedFormsAreAnchors) (h4 : AxisCharacterTheorem) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hN : D.LevelSupportedAwayFromP) (hne : D.Neat)
    (A : F0 D) {j : WeightGroup D →* A.Wax} (hj : A.IsWeightToAxisArtinMap j) {η : A.Wax →* (Ql B.p)ˣ} (hf : IsOfFinOrder η) :
    ∃ φ χ, A.IsPi η φ ∧ χ.μ = η.comp j ∧ Anchor χ φ ∧
      (∀ w P f a, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹) := by
  obtain ⟨φ, hφ, -⟩ := h4 B D A η hN hne hS0 hf
  obtain ⟨-, h2, h3⟩ := h101 B D A η φ hD hS0 hf hφ
  obtain ⟨χ, hμ, hanc, -⟩ := h3 j hj
  exact ⟨φ, χ, hφ, hμ, hanc, h2⟩

end ArtinGaloisProofs.F10_one
