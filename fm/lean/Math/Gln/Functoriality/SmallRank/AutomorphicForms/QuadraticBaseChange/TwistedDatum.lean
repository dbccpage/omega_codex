import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RamifiedGammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ThetaCharacterExistence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
open BaseChangeAndInduction.QuadraticBaseChangeDatum

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem cN_eq_cU_symm_of_SplE {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e)
    (χ : Chr (ptV k v)) : cN h w χ = cU e.symm χ := MonoidHom.ext fun b => by
  have hb : b = Units.map e.toRingHom.toMonoidHom (Units.map e.symm.toRingHom.toMonoidHom b) := Units.ext (by simp)
  conv_lhs => rw [hb]
  rw [characterCompNorm_apply, SplitPlaceTransport.localNorm_map_localIso hs]; rfl

theorem norm_nu {x : Pt} (z : ℂ) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = ‖(u : x.K)‖ ^ z.re := by
  have hq : 0 < (SymplecticTransfer.qv x.v : ℝ) := SymplecticTransfer.residueCard_pos₃ _
  have e0 : E.F.od u = F.od u := rfl
  rw [QuadraticCharacterInduction.nu_apply, e0, norm_zpow, Complex.norm_cpow_eq_rpow_re_of_pos hq, LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od u]
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  simp only [Complex.neg_re]
  ring

theorem re_of_unit {x : Pt} {z : ℂ} (h : ∀ u, ‖(nu x z u : ℂ)‖ = 1) : z.re = 0 := by
  have h1 := h (SymplecticTransfer.unif x.v)
  rw [QuadraticCharacterInduction.nu_unif, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)] at h1
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow (SymplecticTransfer.residueCard_pos₃ _), Real.log_one] at h2
  have h3 : Real.log (SymplecticTransfer.qv x.v) ≠ 0 := (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ _)).ne'
  simpa [h3] using h2

theorem irreducible_product_singleton {x : Pt} {ψ : AddChar x.K Circle} {a : Cl x} (h : 0 < dm a) (g : IsGenericClass ψ a) : IrrM ψ {a} := fun L e b hb => by
  obtain rfl : L = [a] := Multiset.coe_eq_singleton.1 e
  rw [(LocalHarmonicAnalysis.LinkedSegments.self_aux h).2 b hb]; exact g

theorem sph_data (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ k') {π : Cusp k (Fin 2)} (hu : π.Unitary) (θ : Hecke k') {w : AutomorphicTensorProduct.Pl k'}
    (hs : (π.loc (und h w)).Sph) : ∃ z₁ z₂ : ℂ, |z₁.re| < 1 / 2 ∧ |z₂.re| < 1 / 2 ∧
      TwistedBaseChangeLocalDatum h π θ w = {ch (lch θ w * nu _ z₁), ch (lch θ w * nu _ z₂)} ∧
      cc (localComponentClass π (und h w)) = nu _ z₁ * nu _ z₂ := by
  obtain ⟨Z, hZ, hb, -⟩ := sph_supp hG hE hu hs
  obtain ⟨-, -, -, hdm, -⟩ := hG k 2 π (und h w) two_pos
  have pos : 0 < dm (localComponentClass π (und h w)) := by rw [hdm]; norm_num
  have hc : Multiset.card Z = 2 := by
    have := rk_supp pos
    rw [hZ, hdm, rk, Multiset.map_map] at this
    simpa [Function.comp, dim_charClass (nu_cont _)] using this
  obtain ⟨z₁, z₂, rfl⟩ := Multiset.card_eq_two.1 hc
  refine ⟨z₁, z₂, hb _ (by simp), hb _ (by simp), ?_, ?_⟩
  · rw [Dw_eq_map_of_supp_eq_unramified hs hZ]; simp
  · rw [← multisetCentralChar_support pos, hZ]
    simp [ccM, centralChar_charClass (nu_cont _)]

theorem exists_SplE_fd_eq_one_Dw_eq_singleton {s σ η} (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin 2)} (hns : ∀ v, ¬ SplitIn C.le v → (π.loc v).Sph)
    (θ : Hecke k') {w : AutomorphicTensorProduct.Pl k'} (hn : ¬ (π.loc (und C.le w)).Sph) :
    ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e ∧ fd C.le w = 1 ∧
      TwistedBaseChangeLocalDatum C.le π θ w = {tw (lch θ w) (pull e.symm.toRingHom (localComponentClass π (und C.le w)))} := by
  have hv : SplitIn C.le (und C.le w) := by
    by_contra h; exact hn (hns _ h)
  obtain ⟨hf, e, he⟩ := ((AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two (und C.le w)).2.2.2.2.2.1 w rfl).2.2.2 hv
  exact ⟨e, he, hf, Dw_eq_singleton_of_split hn he fun e' h' => isSplitCompletionIso_unique h' he⟩
end BaseChangeAndInduction.ThetaCharacterExistence
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ThetaCharacterExistence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
open BaseChangeAndInduction.QuadraticBaseChangeDatum

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem psi_pull {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e) :
    pψ e.symm (ψv v) = ψv w := DFunLike.ext _ _ fun a => by
  show ψv v (e.symm a) = ψv w a
  rw [← addChar_isSplitCompletionIso_incl hs (e.symm a), e.apply_symm_apply]

theorem continuous_localChar_mul_unramified (θ : Hecke k') (w : AutomorphicTensorProduct.Pl k') (z : ℂ) : Continuous (lch θ w * nu (ptV k' w) z) := by
  show Continuous fun u => (lch θ w) u * (nu (ptV k' w) z) u
  exact (continuous_heckeChar_localChar θ w).mul (nu_cont z)

theorem lch_cenD_eq_cN_mul_sq {h : k ≤ k'} (ω : Hecke k) (θ : Hecke k') (w : AutomorphicTensorProduct.Pl k') :
    lch (datumCentralCharacter h ω θ) w = cN h w (lch ω (und h w)) * lch θ w ^ 2 := by
  have e1 : lch (datumCentralCharacter h ω θ) w = lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω) w * lch (θ.pow 2) w := localCharacter_mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω) (θ.pow 2) w
  rw [e1, localCharacter_nmH_eq_characterCompNorm rfl, localCharacter_zpow]
  rfl

theorem dat_sph {w : AutomorphicTensorProduct.Pl k'} {θ : Hecke k'} {z₁ z₂ : ℂ} (hθ : UH θ) (h1 : |z₁.re| < 1 / 2) (h2 : |z₂.re| < 1 / 2) :
    (∀ a ∈ ({ch (lch θ w * nu _ z₁), ch (lch θ w * nu _ z₂)} : Multiset (Cl (ptV k' w))), 0 < dm a ∧ IsGenericClass (ψv w) a) ∧
    rk ({ch (lch θ w * nu _ z₁), ch (lch θ w * nu _ z₂)} : Multiset (Cl (ptV k' w))) = 2 ∧
    IrrM (ψv w) ({ch (lch θ w * nu _ z₁), ch (lch θ w * nu _ z₂)} : Multiset (Cl (ptV k' w))) ∧
    ccM (({ch (lch θ w * nu _ z₁), ch (lch θ w * nu _ z₂)} : Multiset (Cl (ptV k' w))).bind supp) =
      (nu _ z₁ * nu _ z₂) * lch θ w ^ 2 := by
  have G := CuspFormLocalComponents₂.psi_good w
  have c₁ := continuous_localChar_mul_unramified θ w z₁
  have c₂ := continuous_localChar_mul_unramified θ w z₂
  have hm : ∀ z : ℂ, |z.re| < 1 / 2 → ∃ t : ℝ, |t| < 1 / 2 ∧
      ∀ u, ‖(((lch θ w * nu (ptV k' w) z : Chr (ptV k' w)) u : ℂˣ) : ℂ)‖ = ‖(u : (ptV k' w).K)‖ ^ t :=
    fun z h => ⟨z.re, h, fun u => by
      rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_localCharacter_eq_one hθ, one_mul, norm_nu]⟩
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨by rw [dim_charClass c₁]; norm_num, (cuspidal_charClass c₁).gp G⟩
    · exact ⟨by rw [dim_charClass c₂]; norm_num, (cuspidal_charClass c₂).gp G⟩
  · simp [rk, dim_charClass c₁, dim_charClass c₂]
  · have := irreducible_product_chars_of_small_exponent G {lch θ w * nu _ z₁, lch θ w * nu _ z₂} (fun χ hχ => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hχ
      rcases hχ with rfl | rfl
      exacts [c₁, c₂]) (fun χ hχ => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hχ
      rcases hχ with rfl | rfl
      exacts [hm _ h1, hm _ h2])
    simpa using this
  · rw [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, (cuspidal_charClass c₁).supp, (cuspidal_charClass c₂).supp]
    simp only [ccM, Multiset.map_add, Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton, centralChar_charClass c₁, centralChar_charClass c₂]
    refine MonoidHom.ext fun b => Units.ext ?_
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val]
    ring

theorem datOK_of_glob_of_expF (hG : Glob) (hE : LocalExponentBounds) : TwistedDatumWellFormed := by
  intro k k' _ _ s σ η C π θ ω S hu hns hθ hcc hae
  have key : ∀ w, (∀ a ∈ TwistedBaseChangeLocalDatum C.le π θ w, 0 < dm a ∧ IsGenericClass (ψv w) a) ∧ rk (TwistedBaseChangeLocalDatum C.le π θ w) = 2 ∧ IrrM (ψv w) (TwistedBaseChangeLocalDatum C.le π θ w) ∧
      ccM ((TwistedBaseChangeLocalDatum C.le π θ w).bind supp) = lch (datumCentralCharacter C.le ω θ) w := fun w => by
    by_cases hs : (π.loc (und C.le w)).Sph
    · obtain ⟨z₁, z₂, h1, h2, hD, hc⟩ := sph_data hG hE C.le hu θ hs
      rw [hD]
      obtain ⟨a, b, c, d⟩ := dat_sph (w := w) hθ h1 h2
      refine ⟨a, b, c, d.trans ?_⟩
      rw [lch_cenD_eq_cN_mul_sq, ← hcc, hc, compNorm_mul₂, characterCompNorm_nu rfl, characterCompNorm_nu rfl]
    · obtain ⟨e, he, hf, hD⟩ := exists_SplE_fd_eq_one_Dw_eq_singleton C hns θ hs
      rw [hD]
      have tp := (splE_incl he hf).symm
      obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π (und C.le w) two_pos
      have k₀ := continuous_heckeChar_localChar θ w
      have d₁ : dm (pull e.symm.toRingHom (localComponentClass π (und C.le w))) = 2 := (rank_pull_class tp _).trans hdm
      have d₂ : dm (tw (lch θ w) (pull e.symm.toRingHom (localComponentClass π (und C.le w)))) = 2 := (rank_class_twist k₀ _).trans d₁
      have g₂ : IsGenericClass (ψv w) (tw (lch θ w) (pull e.symm.toRingHom (localComponentClass π (und C.le w)))) := by
        have := generic_pull_class tp hgp
        rw [psi_pull he] at this
        exact this.tw k₀
      have p₂ : 0 < dm (tw (lch θ w) (pull e.symm.toRingHom (localComponentClass π (und C.le w)))) := by rw [d₂]; norm_num
      have p₁ : 0 < dm (pull e.symm.toRingHom (localComponentClass π (und C.le w))) := by rw [d₁]; norm_num
      have p₀ : 0 < dm (localComponentClass π (und C.le w)) := by rw [hdm]; norm_num
      refine ⟨fun a ha => ?_, ?_, irreducible_product_singleton p₂ g₂, ?_⟩
      · rw [Multiset.mem_singleton.1 ha]; exact ⟨p₂, g₂⟩
      · simp only [rk, Multiset.map_singleton, Multiset.sum_singleton]; exact d₂
      · rw [Multiset.singleton_bind, multisetCentralChar_support p₂, cc_tw k₀ p₁, d₁, cc_pull tp p₀, hcc, lch_cenD_eq_cN_mul_sq, cN_eq_cU_symm_of_SplE he]
        exact MonoidHom.ext fun b => mul_comm _ _
  refine ⟨⟨TwistedBaseChangeLocalDatum C.le π θ, fun v _ => ⟨(key v).1, (key v).2.1⟩, 1 / 2, ?_⟩, rfl, fun w _ => (key w).2.2⟩
  have hsph : ∀ᶠ u in cofinite, (π.loc u).Sph := by
    by_cases hne : Nonempty (AutomorphicTensorProduct.Pl k)
    · obtain ⟨v⟩ := hne
      exact (hG _ 2 π v two_pos).2.2.2.2.2.2.2.2.2.2.2.2
    · exact Filter.Eventually.of_forall fun x => (hne ⟨x⟩).elim
  filter_upwards [hae, eventually_placeUnder (h := C.le) hsph] with w ⟨z', hz'⟩ hs a ha
  obtain ⟨z₁, z₂, h1, h2, hD, -⟩ := sph_data hG hE C.le hu θ hs
  have hr : z'.re = 0 := re_of_unit fun u => by rw [← hz']; exact norm_localCharacter_eq_one hθ w u
  rw [hD] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨z' + z₁, by rw [Complex.add_re, hr, zero_add]; exact h1.le, by rw [hz', nu_add]⟩
  · exact ⟨z' + z₂, by rw [Complex.add_re, hr, zero_add]; exact h2.le, by rw [hz', nu_add]⟩
end BaseChangeAndInduction.ThetaCharacterExistence
end
end
