import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.LocalNebentypus
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.ValuationsAboveP
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.CharacterSumTransport
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.DualIsomorphism
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

theorem weilDeligne_rank_one_entry_mul {x : LocalCorrespondence.LF} (V : WD x 1) (g g' : x.W) : V.ρ (g * g') 0 0 = V.ρ g 0 0 * V.ρ g' 0 0 := by
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem weilDeligne_rank_one_entry_pow {x : LocalCorrespondence.LF} (V : WD x 1) (g : x.W) (k : ℕ) : V.ρ (g ^ k) 0 0 = V.ρ g 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, weilDeligne_rank_one_entry_mul, ih, pow_succ]

def IsOrdinaryParameter (a : LocalCorrespondence.ArtinMapFamily) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ) (Φ : (LocalCorrespondence.lf w).W) (V : WD (LocalCorrespondence.lf w) D.N) (t : ℝ) : Prop :=
  ∃ U : Fin D.N → WD (LocalCorrespondence.lf w) 1, WD.IsSum U 0 V ∧
    ∀ k : Fin D.N, (k.val < D.N - 1 → (U k).Unr) ∧
      (k.val = D.N - 1 → (∀ g, LocalCorrespondence.LF.deg g = 0 → (U k).ρ g 0 0 = χw (a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K)) ∧
        (U k).N = 0 ∧ ArtinGalois.ParahoricJacquetModule.val B.iC ((U k).ρ Φ 0 0) = t)

theorem norm_nm_ne_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (he : e.deg ≠ 0) {b : y.K} (h0 : b ≠ 0) (hb : ‖b‖ ≠ 1) :
    ‖e.nm b‖ ≠ 1 := by
  letI := e.f.toAlgebra
  show ‖Algebra.norm x.K b‖ ≠ 1
  haveI : Module.Finite x.K y.K := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero he)
  haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
  have hc : Continuous (fun b : y.K => Algebra.norm x.K b) := by
    simp only [Algebra.norm_eq_matrix_det (Module.finBasis x.K y.K)]
    exact ((Algebra.leftMulMatrix (Module.finBasis x.K y.K)).toLinearMap.continuous_of_finiteDimensional).matrix_det
  have key : ∀ d : y.K, ‖d‖ < 1 → ‖Algebra.norm x.K d‖ ≠ 1 := by
    intro d hd h1
    have h2 := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd)
    have h3 := tendsto_norm.comp h2
    simp only [Function.comp_def, map_pow, norm_pow, h1, one_pow, Algebra.norm_zero, norm_zero] at h3
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h3)
  rcases lt_or_gt_of_ne hb with h | h
  · exact key b h
  · intro h1
    refine key b⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h) ?_
    have h4 : Algebra.norm x.K b * Algebra.norm x.K b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h5 := congrArg norm h4
    rwa [norm_mul, h1, one_mul, norm_one] at h5

theorem unit_v {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} (y : (v.adicCompletionIntegers F)ˣ) :
    Valued.v ((y : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
  have h1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (y : v.adicCompletionIntegers F).2
  have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((y⁻¹ : _) : v.adicCompletionIntegers F).2
  refine le_antisymm h1 ?_
  have h3 : ((y : v.adicCompletionIntegers F) : v.adicCompletion F) * ((y⁻¹ : _) : v.adicCompletionIntegers F) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one]
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((y : v.adicCompletionIntegers F) : v.adicCompletion F) *
        Valued.v (((y⁻¹ : _) : v.adicCompletionIntegers F) : v.adicCompletion F) := by rw [← map_mul, h3, map_one]
    _ ≤ _ := mul_le_of_le_one_right' h2

theorem under_eq {v : RamanujanSelberg.Pl D.F} (hov : PlaceLiesAbove w v) : w.under (𝓞 D.F) = v := by
  have h := ArtinGaloisProofs.LocalNormPrimesOver.liesOver D v w hov
  exact HeightOneSpectrum.ext h.over.symm

theorem nm_eq_localNorm {v : RamanujanSelberg.Pl D.F} [w.asIdeal.LiesOver v.asIdeal] (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : e.Over)
    (X : w.adicCompletion D.K) : e.nm X = ArtinGaloisProofs.LocalNormPrimesOver.nrm v w X := by
  have hf : e.f = ArtinGaloisProofs.LocalNormPrimesOver.ext (k := D.F) (L := D.K) v w :=
    DFunLike.coe_injective (ArtinGaloisProofs.e_deg.eq_on (v := v) e.cont
      (ArtinGaloisProofs.LocalNormPrimesOver.continuous_ext (k := D.F) (L := D.K) v w)
      fun z => (he z).trans (ArtinGaloisProofs.LocalNormPrimesOver.ext_coe (k := D.F) (L := D.K) v w z).symm)
  unfold LocalCorrespondence.Ext.nm ArtinGaloisProofs.LocalNormPrimesOver.nrm
  rw [hf]

theorem local_norm_isNorm {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) (hov : PlaceLiesAbove w v) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : e.Over)
    (X : w.adicCompletion D.K) : IsNorm (D := D) X (e.nm X) := by
  haveI := ArtinGaloisProofs.LocalNormPrimesOver.liesOver D v w hov
  rw [nm_eq_localNorm e he X]
  exact ArtinGaloisProofs.LocalNormPrimesOver.isLocalNorm_norm v w B.p (ArtinGaloisProofs.LocalNormPrimesOver.p_mem D v hv) X

theorem sum_last (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    ((∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, (basic D).a (rs D.hFK ι.1) (lastIndex₂ D) : ℤ) : ℝ) =
      -((ew w : ℝ) * ((fw w : ℝ) * (B.κ * B.b))) := by
  have := Fintype.ofFinite {ι : D.K →+* Ql B.p // Ind ι w}
  rw [finsum_eq_sum_of_fintype]
  simp only [basic_a, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, card_ind' hL hp]
  have h1 : ((lastIndex₂ D).val : ℝ) = 2 * B.b := by
    have h2 : (lastIndex₂ D).val = 2 * B.b := by
      have : (lastIndex₂ D).val = D.N - 1 := rfl
      have : D.N = 2 * B.b + 1 := B.hp
      omega
    exact_mod_cast h2
  push_cast
  rw [h1]
  ring

theorem last_iff (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) {z : ℂ} (hz : z ≠ 0) :
    ‖B.iC.symm z‖ ^ ew w = (B.p : ℝ) ^ (∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, (basic D).a (rs D.hFK ι.1) (lastIndex₂ D)) ↔
      ArtinGalois.ParahoricJacquetModule.val B.iC z = (fw w : ℝ) * (B.κ * B.b) := by
  have hp1 : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
  have hpos : 0 < ‖B.iC.symm z‖ := norm_pos_iff.2 ((map_ne_zero _).2 hz)
  have he0 : (ew w : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_ew w).ne'
  rw [ArtinGalois.ParahoricJacquetModule.val, ← Real.rpow_intCast, sum_last hL hp]
  constructor
  · intro h
    have := congrArg (Real.logb (B.p : ℝ)) h
    rw [Real.logb_pow, Real.logb_rpow (by linarith) hp1.ne'] at this
    field_simp at this
    linarith
  · intro h
    rw [← h, ← mul_neg, neg_neg, mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hp1.ne' hpos,
      Real.rpow_natCast]

theorem rho_ne {x : LocalCorrespondence.LF} (V : WD x 1) (g : x.W) : V.ρ g 0 0 ≠ 0 := by
  intro h
  have h1 := weilDeligne_rank_one_entry_mul V g g⁻¹
  rw [mul_inv_cancel, map_one, Matrix.one_apply_eq, h, zero_mul] at h1
  exact one_ne_zero h1

variable (χ : Arith D) (h : ∃ v : D.P, PlaceLiesAbove w v.1)

theorem localCharacter_eq_character_of_norm (e : LocalCorrespondence.Ext (LocalCorrespondence.lf h.choose.1) (LocalCorrespondence.lf w)) (he : e.Over) {z : w.adicCompletion D.K}
    (hz : Valued.v z = 1) : ∃ y : (h.choose.1.adicCompletionIntegers D.F)ˣ,
      e.nm z = ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) ∧
      Psi χ h z = B.iC ((χ.χ h.choose y : (Ql B.p)ˣ) : Ql B.p) := by
  have hy := (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose_spec
  refine ⟨_, ?_, Psi_eq χ h hz hy⟩
  exact ArtinGaloisProofs.NebentypusWeightPart.isNorm_unique (hEmb h) (local_norm_isNorm h.choose.2 h.choose_spec e he z) hy

theorem norm_Psi (hfin : IsOfFinOrder χ.μ) (hm : ∀ τ, χ.m τ = 0) {z : w.adicCompletion D.K}
    (hz : Valued.v z = 1) : ‖B.iC.symm (Psi χ h z)‖ = 1 := by
  rw [Psi, dif_pos hz, RingEquiv.symm_apply_apply, ← mu_eq χ hm]
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 ?_
  rw [← norm_pow, ← Units.val_pow_eq_pow_val]
  have e := DFunLike.congr_fun hpow
    (QuotientGroup.mk (atv h.choose (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose))
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply] at e
  rw [e, Units.val_one, norm_one]

theorem lamOf_a (hm : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) (i : Fin D.N) :
    (lamOf χ).a τ i = (basic D).a τ i := by
  simp [RegularWeightTuple.a, lamOf, hm]

theorem parameter_ordinary_of_ordinary (hL : LocalCorrespondence.LLC) (hfin : IsOfFinOrder χ.μ) (hm : ∀ τ, χ.m τ = 0)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal)
    (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hloc : ArtinGalois.Aut.Loc w φ σ)
    (hs1 : D.AbP w → σ' = σ) (hs2 : ¬ D.AbP w → σ.IsDual σ')
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hIs : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {π : (LocalCorrespondence.lf w).Kˣ} (hπ : IsUnif (D := D) (π : w.adicCompletion D.K)) (Φ : (LocalCorrespondence.lf w).W)
    (hΦ : (a (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).K) = π)
    (χw : (LocalCorrespondence.lf w).K →*₀ ℂ) (hχw : ∀ z : (LocalCorrespondence.lf w).K, Valued.v z = 1 → χw z = Psi χ h z) :
    ((∀ v : D.P, PlaceLiesAbove w v.1 → Ord (lamOf χ) v.1 (χ.χ v) w φ) →
      IsOrdinaryParameter a χw Φ (r (LocalCorrespondence.lf w) D.N σ') ((fw w : ℝ) * (B.κ * B.b))) := by
  intro hord
  have hA := hIs.1
  have hll := hIs.2.2
  obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf h.choose.1) (LocalCorrespondence.lf w), e.Over := by
    rw [← under_eq h.choose_spec]; exact hL.2.1.2.2 D.F D.K w
  obtain ⟨U, hU, hun, hχ, hval⟩ := hord h.choose h.choose_spec a ε r hIs (r (LocalCorrespondence.lf w) D.N σ) (r (LocalCorrespondence.lf w) D.N σ')
    ⟨σ, hloc, ⟨1, by simp, fun _ => by simp⟩⟩ (fun hs => by rw [hs1 hs]) (fun hs => hll.dual _ _ _ _ (hs2 hs))
  have hdeg0 : ∀ g, LocalCorrespondence.LF.deg g = 0 → (U (lastIndex₂ D)).ρ g 0 0 = χw (a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K) := by
    intro g hg
    have hv := ArtinGaloisProofs.f42.v_of_deg hA hg
    obtain ⟨y, hy, hPsi⟩ := localCharacter_eq_character_of_norm χ h e he hv
    rw [hχw _ hv, hPsi]
    exact hχ e he y (a (LocalCorrespondence.lf w) g) hy g rfl
  refine ⟨U, hU, fun k => ⟨fun hk => hun k fun hk' => ?_, fun hk => ?_⟩⟩
  · subst hk'
    exact lt_irrefl _ hk
  obtain rfl : k = lastIndex₂ D := Fin.ext hk
  refine ⟨hdeg0, ArtinGaloisProofs.F8f_ord.n1_zero _, ?_⟩
  obtain ⟨-, u, hu, hpu⟩ := p_split hp hπ
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
  obtain ⟨g, hg⟩ := (hA (LocalCorrespondence.lf w)).1 (Units.mk0 (u : (LocalCorrespondence.lf w).K) hu0)
  have hgv : Valued.v ((a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K)) = 1 := by rw [hg]; exact hu
  have hx : ((a (LocalCorrespondence.lf w) (Φ ^ ew w * g) : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) = (B.p : (LocalCorrespondence.lf w).K) := by
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hΦ, hg]
    exact hpu.symm
  have hz := hval (a (LocalCorrespondence.lf w) (Φ ^ ew w * g)) ((U (lastIndex₂ D)).ρ (Φ ^ ew w * g) 0 0) hx ?_
  · rw [weilDeligne_rank_one_entry_mul, weilDeligne_rank_one_entry_pow, hdeg0 g (ArtinGaloisProofs.f42.deg_zero_v hA hgv), hχw _ hgv, map_mul, norm_mul, map_pow, norm_pow,
      norm_Psi χ h hfin hm hgv, mul_one] at hz
    simp only [lamOf_a χ hm] at hz
    exact (last_iff hL hp (rho_ne _ _)).1 hz
  · intro g' hg'
    have e1 : a (LocalCorrespondence.lf w) ((Φ ^ ew w * g)⁻¹ * g') = 1 := by rw [map_mul, map_inv, hg', inv_mul_cancel]
    have e2 := hdeg0 _ (ArtinGaloisProofs.f42.deg_zero_v hA (w := (Φ ^ ew w * g)⁻¹ * g') (by rw [e1, Units.val_one, map_one]))
    rw [e1, Units.val_one, map_one] at e2
    calc (U (lastIndex₂ D)).ρ g' 0 0 = (U (lastIndex₂ D)).ρ ((Φ ^ ew w * g) * ((Φ ^ ew w * g)⁻¹ * g')) 0 0 := by
          rw [mul_inv_cancel_left]
      _ = _ := by rw [weilDeligne_rank_one_entry_mul _ (Φ ^ ew w * g), e2, mul_one]

theorem ordinary_of_parameter_ordinary (hL : LocalCorrespondence.LLC) (hfin : IsOfFinOrder χ.μ) (hm : ∀ τ, χ.m τ = 0) (hstrongMultOne : ArtinGalois.Fam.StrongMultiplicityOneHypothesis)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ) (hN : 0 < D.N) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal)
    (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hloc : ArtinGalois.Aut.Loc w φ σ)
    (hs1 : D.AbP w → σ' = σ) (hs2 : ¬ D.AbP w → σ.IsDual σ')
    {π : (LocalCorrespondence.lf w).Kˣ} (hπ : IsUnif (D := D) (π : w.adicCompletion D.K))
    (χw : (LocalCorrespondence.lf w).K →*₀ ℂ) (hχw : ∀ z : (LocalCorrespondence.lf w).K, Valued.v z = 1 → χw z = Psi χ h z)
    (hord : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Φ, (a (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).K) = π →
      IsOrdinaryParameter a χw Φ (r (LocalCorrespondence.lf w) D.N σ') ((fw w : ℝ) * (B.κ * B.b))) :
    ∀ v : D.P, PlaceLiesAbove w v.1 → Ord (lamOf χ) v.1 (χ.χ v) w φ := by
  intro v hov a ε r hIs V V' hV hV1 hV2
  obtain rfl : v = h.choose := Subtype.ext (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov h.choose_spec)
  have hA := hIs.1
  obtain ⟨Φ, hΦ⟩ := (hA (LocalCorrespondence.lf w)).1 π
  have hΦ' : (a (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).K) = π := congrArg Units.val hΦ
  obtain ⟨U, hU, hk⟩ := hord a ε r hIs Φ hΦ'
  have hlast := (hk (lastIndex₂ D)).2 rfl
  have hiso : V.Iso (r (LocalCorrespondence.lf w) D.N σ) :=
    ((hstrongMultOne D.K D.N φ hN hcu).1 a ε r hIs w).2.1 _ _ hV ⟨σ, hloc, ⟨1, by simp, fun _ => by simp⟩⟩
  have hiso' : V'.Iso (r (LocalCorrespondence.lf w) D.N σ') := by
    by_cases hs : D.AbP w
    · rw [hV1 hs, hs1 hs]; exact hiso
    · exact ArtinGaloisProofs.LocalFactorComparisonTwist.dual_iso hiso (hV2 hs) (hIs.2.2.dual _ _ _ _ (hs2 hs))
  refine ⟨U, ArtinGaloisProofs.F8f_ord.sum_iso hU hiso', fun i hi => (hk i).1 ?_, ?_, ?_⟩
  · have h1 := i.isLt
    have h2 : i.val ≠ D.N - 1 := fun hh => hi (Fin.ext hh)
    omega
  · intro e he y u hyu g hg
    have hdeg : e.deg ≠ 0 := by
      have hd := (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hL D.F D.K w)
      rw [under_eq h.choose_spec] at hd
      rw [(hd.2 e he).1]
      haveI := w.isPrime
      exact Nat.mul_ne_zero (Ideal.ramificationIdx_pos _ _).ne' (Ideal.inertiaDeg_pos _ _).ne'
    have hy1 : ‖((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F)‖ = 1 :=
      ArtinGaloisProofs.f42.v_one_norm (x := LocalCorrespondence.lf h.choose.1) (unit_v y)
    have hu1 : ‖(u : (LocalCorrespondence.lf w).K)‖ = 1 := by
      by_contra hne
      exact norm_nm_ne_one e hdeg u.ne_zero hne (by rw [hyu]; exact hy1)
    have hvu : Valued.v (u : (LocalCorrespondence.lf w).K) = 1 := le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hu1.le)
      (not_lt.1 fun hl => absurd (Valued.toNormedField.norm_lt_one_iff.2 hl) (by rw [hu1]; exact lt_irrefl _))
    rw [hlast.1 g (ArtinGaloisProofs.f42.deg_zero_v hA (by rw [hg]; exact hvu)), hg, hχw _ hvu]
    obtain ⟨y', hy', hPsi⟩ := localCharacter_eq_character_of_norm χ h e he hvu
    rw [hyu] at hy'
    rw [hPsi, show y = y' from Units.ext (Subtype.ext hy')]
  · intro x z hx hz
    obtain ⟨-, u, hu, hpu⟩ := p_split hp hπ
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
    obtain ⟨g, hg⟩ := (hA (LocalCorrespondence.lf w)).1 (Units.mk0 (u : (LocalCorrespondence.lf w).K) hu0)
    have hgv : Valued.v ((a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K)) = 1 := by rw [hg]; exact hu
    have hz' := hz (Φ ^ ew w * g) (by
      refine Units.ext ?_
      rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hΦ', hg, hx]
      exact hpu.symm)
    rw [← hz', weilDeligne_rank_one_entry_mul, weilDeligne_rank_one_entry_pow, hlast.1 g (ArtinGaloisProofs.f42.deg_zero_v hA hgv), hχw _ hgv, map_mul, norm_mul, map_pow,
      norm_pow, norm_Psi χ h hfin hm hgv, mul_one]
    simp only [lamOf_a χ hm]
    exact (last_iff hL hp (rho_ne _ _)).2 hlast.2.2

end ArtinGaloisProofs.OrdinaryPartLine
