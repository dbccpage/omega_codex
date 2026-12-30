import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.CosetRepresentatives
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {f : AdelicMetaplecticGroup C M → ℂ} {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem strictAnti_neg_fin_intCast : StrictAnti fun i : Fin n => -(i : ℤ) := fun _ _ h => neg_lt_neg (by exact_mod_cast h)
theorem mem_leviUnipotentRadical_iff_components {a : AdelicGL F S0 (Fin n)} : a ∈ LeviUnipotentRadical F S0 n ↔ UniT a.1 ∧ UniT a.2 := by
  rw [mem_adelicRadicalGL_iff, isUnitriangular_iff_radical strictAnti_neg_fin_intCast, isUnitriangular_iff_radical strictAnti_neg_fin_intCast]
theorem adelicSiegelLevi_mem_borelRadical {a : AdelicGL F S0 (Fin n)} (h : a ∈ LeviUnipotentRadical F S0 n) : mA a ∈ adelicUnipotentRadicalSp S0 (wtB n) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((mem_leviUnipotentRadical_iff_components.1 h).1.map _), fun _ => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((mem_leviUnipotentRadical_iff_components.1 h).1.map _),
    siegelLevi_mem_unipotentRadical_wtB_iff.2 (mem_leviUnipotentRadical_iff_components.1 h).2⟩
theorem nA_mem_radA_wtB (b b') : (nA b b' : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => siegelUnipotent_mem_unipotentRadical_wtB _, fun _ => siegelUnipotent_mem_unipotentRadical_wtB _, siegelUnipotent_mem_unipotentRadical_wtB _⟩
theorem exists_borelRadical_decomposition {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) :
    ∃ a ∈ LeviUnipotentRadical F S0 n, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), x = mA a * u := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  choose a b ha e using fun w => mem_borelRadical_iff_levi_mul_unipotent.1 (h1 w)
  choose a' b' ha' e' using fun w => mem_borelRadical_iff_levi_mul_unipotent.1 (h2 w)
  obtain ⟨A, B, hA, E⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 h3
  obtain ⟨g, g1, g2⟩ := exists_semilocalGL_of_components a a'
  refine ⟨(g, A), mem_leviUnipotentRadical_iff_components.2 ⟨fun i j hij => ?_, hA⟩, ((fun w => nS (b w), fun v => nS (b' v)), nS B),
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, mem_siegelRadical_iff.2 ⟨_, rfl⟩⟩,
    Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) E⟩
  · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · have := ha w i j hij
      rw [← g1] at this
      refine this.trans ?_
      simp only [Matrix.one_apply]; split_ifs <;> rfl
    · have := ha' w i j hij
      rw [← g2] at this
      refine this.trans ?_
      simp only [Matrix.one_apply]; split_ifs <;> rfl
  · rw [e, ← g1]; rfl
  · rw [e', ← g2]; rfl
theorem ψL_N (a : AdelicGL F S0 (Fin n)) : ψL ψ a = ψ.N (mA a) := by
  simp only [ψL, GlobalAddCharacter.N, mA, spMap_siegelLevi, genericCharacterArg_siegelLevi, ← superdiagonalSum_map₂]; rfl
theorem adelicSiegelLevi_continuous : Continuous (mA : AdelicGL F S0 (Fin n) → GA F S0 n) := by
  have h1 (w) : Continuous (evR (S0 := S0) w) := (continuous_apply w).comp continuous_fst
  have h2 (w : S0) : Continuous (evS w) := (continuous_apply w).comp continuous_snd
  exact ((continuous_pi fun w => continuous_siegelLevi₂.comp ((glMap_cont (h1 w)).comp continuous_fst)).prodMk
    (continuous_pi fun w => continuous_siegelLevi₂.comp ((glMap_cont (h2 w)).comp continuous_fst))).prodMk
    (continuous_siegelLevi₂.comp continuous_snd)
theorem leviWhittaker_smul_rightTranslate (φ : AdelicGL F S0 (Fin n) → ℂ) (c : ℂ) (b a) : WL ψ l (c • rt b φ) a = c * WL ψ l φ (a * b) := by
  simp only [WL, ← integral_const_mul, Pi.smul_apply, rt, smul_eq_mul, mul_assoc]
theorem whittaker_eq_char_mul_one {φ : AdelicGL F S0 (Fin n) → ℂ} (h : ∀ γ a, φ (rationalToAdelicGL₃ γ * a) = φ a) {a} (ha : a ∈ LeviUnipotentRadical F S0 n) :
    WL ψ l φ a = ψ.N (mA a) * WL ψ l φ 1 := by
  have := l.q.integral_mul_right (f := fun u => φ u.1 * (ψL ψ u.1)⁻¹) (fun γ hγ u => by
    obtain ⟨δ, e⟩ := mem_ΓL.1 hγ
    rw [Subgroup.coe_mul, ψL_N, ψL_N, adelicSiegelLevi_mul, ψ.N_mul (adelicSiegelLevi_mem_borelRadical γ.2) (adelicSiegelLevi_mem_borelRadical u.2), ← e, h, mA_ratGL_eq_siegelLevi,
      ψ.N_Γ (mem_ΓG.2 ⟨_, rfl⟩), one_mul]) ⟨a, ha⟩
  simp only [WL, mul_one]
  rw [← this, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have := ψ.N_ne (mA a)
  simp only [Subgroup.coe_mul, ψL_N, adelicSiegelLevi_mul, ψ.N_mul (adelicSiegelLevi_mem_borelRadical u.2) (adelicSiegelLevi_mem_borelRadical ha)]
  field_simp
theorem sec_Psi (h : Sec C M ρ false f) (x) : ∃ φ ∈ ρ, Psi f x = ex φ := by
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 x
  exact ⟨φ, hφ, funext fun a => by
    rw [E4.Psi, e]; exact inv_mul_cancel_left₀ (mul_ne_zero (E4.γH_ne _) (ad_ne _ _)) _⟩
theorem Psi_rat (hn : 1 ≤ n) (hρ : l.Cusp ρ) (h : Sec C M ρ false f) (x γ a) :
    Psi f x (rationalToAdelicGL₃ γ * a) = Psi f x a := by
  obtain ⟨φ, hφ, e⟩ := sec_Psi h x
  rw [e, ex_rat hn hρ hφ]
theorem ω_gen (hΦ : IsPureSchwartzTensor Φ) (y) : Gen fun x : AdelicMetaplecticGroup C M => ωH C M ΦR Φ x y :=
  fun _ x hz => ωH_Z hΦ ⟨hz, rfl⟩ x y
theorem sectionWhittakerValue_genuine_of_genuine (h : Gen f) : Gen (Wh C M l f) := fun z x hz => by
  rw [sectionWhittakerValue_eq_leviWhittaker, sectionWhittakerValue_eq_leviWhittaker, Psi_gen h z x hz]
  simpa using leviWhittaker_smul_rightTranslate (ψ := ψ) (l := l) (Psi f x) (eR z.1 * eF z.2) 1 1
variable (ΦR Φ f l) in
def T1 (y : Fin n → F) (g : GA F S0 n) : ℂ := ωH C M ΦR Φ (liftH C M g) y * f (liftH C M g)
variable (ΦR Φ f l) in
def W1 (g : GA F S0 n) : ℂ := ωH C M ΦR Φ (liftH C M g) (eA n F) * Wh C M l f (liftH C M g)
theorem T1_eq (hΦ : IsPureSchwartzTensor Φ) (h : Gen f) {x g} (e : prH C M x = g) (y) :
    T1 f ΦR Φ y g = ωH C M ΦR Φ x y * f x := (ω_gen hΦ y).mul_eq h (by rw [metaplecticProjection_lift, e])
theorem W1_eq (hΦ : IsPureSchwartzTensor Φ) (h : Gen f) {x g} (e : prH C M x = g) :
    W1 l f ΦR Φ g = ωH C M ΦR Φ x (eA n F) * Wh C M l f x :=
  (ω_gen hΦ _).mul_eq (sectionWhittakerValue_genuine_of_genuine h) (by rw [metaplecticProjection_lift, e])
theorem ad_rat (r) (b : GL (Fin n) F) : ad r (rationalToAdelicGL₃ b : AdelicGL F S0 (Fin n)) = 1 := by simp [ad, adelicAbsDet_rationalGL]
theorem absDetPower_eq_one_of_mem_unipotent (r) {a : AdelicGL F S0 (Fin n)} (h : a ∈ LeviUnipotentRadical F S0 n) : ad r a = 1 := by
  simp [ad, mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ h)]
theorem T1_U (hΦ : IsPureSchwartzTensor Φ) (h : Sec C M ρ false f) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (g) :
    T1 f ΦR Φ 0 (u * g) = T1 f ΦR Φ 0 g := by
  rw [T1_eq hΦ (GenFn.gen h.1) (x := nH C M u * liftH C M g) (by rw [metaplecticProjection_mul, metaplecticProjection_unipotentLift hu, metaplecticProjection_lift]),
    h.2.2.1 u hu, T1]
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  rw [ωH_eq, ωA_n hΦ, ωH_eq]
  simp [dotProduct]
theorem T1_m (hn : 1 ≤ n) (hΦ : IsPureSchwartzTensor Φ) (hρ : l.Cusp ρ) (h : Sec C M ρ false f) (b y g) :
    T1 f ΦR Φ y (ιG S0 (mS b) * g) = T1 f ΦR Φ (y ᵥ* b.val) g := by
  rw [T1_eq hΦ (GenFn.gen h.1) (x := mH C M (rationalToAdelicGL₃ b) * liftH C M g)
    (by rw [metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_lift, mA_ratGL_eq_siegelLevi]), ωH_m hΦ, apply_leviLift_mul f, ad_rat, ← mul_one (rationalToAdelicGL₃ b),
    Psi_rat hn hρ h, Psi_one (GenFn.gen h.1), T1, mul_one, mul_one]
  have := E4.γH_ne (C := C) (M := M) (rationalToAdelicGL₃ b)
  field_simp
theorem W1_m (hΦ : IsPureSchwartzTensor Φ) (h : Sec C M ρ false f) (b g) : W1 l f ΦR Φ (ιG S0 (mS b) * g) =
    ωH C M ΦR Φ (liftH C M g) (eA n F ᵥ* b.val) * WL ψ l (Psi f (liftH C M g)) (rationalToAdelicGL₃ b) := by
  rw [W1_eq hΦ (GenFn.gen h.1) (x := mH C M (rationalToAdelicGL₃ b) * liftH C M g)
    (by rw [metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_lift, mA_ratGL_eq_siegelLevi]), ωH_m hΦ, sectionWhittakerValue_eq_leviWhittaker, Psi_leviLift_mul (GenFn.gen h.1) h.2.2.1,
    leviWhittaker_smul_rightTranslate, ad_rat, one_mul, mul_one]
  have := E4.γH_ne (C := C) (M := M) (rationalToAdelicGL₃ b)
  field_simp
theorem weil_leviLift_unipotent_mul (hΦ : IsPureSchwartzTensor Φ) {a} (ha : a ∈ LeviUnipotentRadical F S0 n) (x : AdelicMetaplecticGroup C M) :
    ωH C M ΦR Φ (mH C M a * x) (eA n F) = (γH C M a)⁻¹ * ωH C M ΦR Φ x (eA n F) := by
  rw [ωH_eq, ωA_m hΦ, ωH_eq, lastBasisVector_map, lastBasisVector_map, lastBasisVector_vecMul (mem_leviUnipotentRadical_iff_components.1 ha).1, lastBasisVector_vecMul (mem_leviUnipotentRadical_iff_components.1 ha).2,
    mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ ha)]
  simp
theorem ω_U (hΦ : IsPureSchwartzTensor Φ) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x : AdelicMetaplecticGroup C M) :
    ωH C M ΦR Φ (nH C M u * x) (eA n F) = ψ.N u * ωH C M ΦR Φ x (eA n F) := by
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  rw [ωH_eq, ωA_n hΦ, ωH_eq, lastBasisVector_map, lastBasisVector_map, ψ.N_eq, ← genericCharacterArg_siegelUnipotent, ← genericCharacterArg_siegelUnipotent]
  congr 3
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · refine (genericCharacterArg_spMap (evR w) _ _).symm.trans ?_
    rw [spMap_siegelUnipotent, show evR w (toSemilocalRing F S0 2⁻¹) = 2⁻¹ from
      (map_inv₀ ((evR w).comp (toSemilocalRing F S0)) 2).trans (by rw [map_ofNat])]; rfl
  · refine (genericCharacterArg_spMap (evS w) _ _).symm.trans ?_
    rw [spMap_siegelUnipotent, show evS w (toSemilocalRing F S0 2⁻¹) = 2⁻¹ from
      (map_inv₀ ((evS w).comp (toSemilocalRing F S0)) 2).trans (by rw [map_ofNat])]; rfl
theorem W1_N (hn : 1 ≤ n) (hΦ : IsPureSchwartzTensor Φ) (hρ : l.Cusp ρ) (h : Sec C M ρ false f) {x}
    (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g) : W1 l f ΦR Φ (x * g) = ψ.N x * W1 l f ΦR Φ g := by
  obtain ⟨a, ha, u, hu, rfl⟩ := exists_borelRadical_decomposition hx
  have hu' : u ∈ adelicUnipotentRadicalSp S0 (wtB n) := by obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu; exact nA_mem_radA_wtB _ _
  rw [W1_eq hΦ (GenFn.gen h.1) (x := mH C M a * (nH C M u * liftH C M g))
    (by rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hu, metaplecticProjection_lift, mul_assoc]), weil_leviLift_unipotent_mul hΦ ha, ω_U hΦ hu, sectionWhittakerValue_eq_leviWhittaker,
    Psi_leviLift_mul (GenFn.gen h.1) h.2.2.1, Psi_unipotentLift_mul (GenFn.gen h.1) h.2.2.1 hu, leviWhittaker_smul_rightTranslate, absDetPower_eq_one_of_mem_unipotent _ ha, one_mul, mul_one,
    whittaker_eq_char_mul_one (Psi_rat hn hρ h _) ha, W1, sectionWhittakerValue_eq_leviWhittaker, ψ.N_mul (adelicSiegelLevi_mem_borelRadical ha) hu']
  have := E4.γH_ne (C := C) (M := M) a
  field_simp
theorem W1_meas (hΦ : IsPureSchwartzTensor Φ) (h : Sec C M ρ false f) (hc : Continuous (T1 f ΦR Φ (eA n F))) :
    Measurable (W1 l f ΦR Φ) := by
  have := l.q.prob
  have : IsFiniteMeasure (l.ν.restrict l.E) := ⟨by simp⟩
  have : SigmaFinite (l.ν.restrict l.E) := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (l.ν.restrict l.E) := instSFiniteOfSigmaFinite
  have e : W1 l f ΦR Φ = fun g => ∫ u in l.E, T1 f ΦR Φ (eA n F) (mA u.1 * g) * (ψ.N (mA u.1))⁻¹ ∂l.ν := by
    funext g
    rw [W1, sectionWhittakerValue_eq_leviWhittaker, WL, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [T1_eq hΦ (GenFn.gen h.1) (x := mH C M u.1 * liftH C M g) (by rw [metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_lift]),
      weil_leviLift_unipotent_mul hΦ u.2, apply_leviLift_mul f, absDetPower_eq_one_of_mem_unipotent _ u.2, ψL_N, mul_one, mul_one]
    have := E4.γH_ne (C := C) (M := M) u.1
    field_simp
  have c1 : Continuous fun p : LeviUnipotentRadical F S0 n × GA F S0 n => mA p.1.1 :=
    adelicSiegelLevi_continuous.comp (continuous_subtype_val.comp continuous_fst)
  have c2 : Continuous fun p : LeviUnipotentRadical F S0 n × GA F S0 n =>
      T1 f ΦR Φ (eA n F) (mA p.1.1 * p.2) * (ψ.N (mA p.1.1))⁻¹ :=
    (hc.comp (c1.mul continuous_snd)).mul ((ψ.N_cont.comp c1).inv₀ fun _ => ψ.N_ne _)
  rw [e]
  exact c2.measurable.stronglyMeasurable.integral_prod_left'.measurable
theorem fourier (I : InFourier ψ l) (hρ : l.Cusp ρ) (h : Sec C M ρ false f)
    (hK : ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → IsSmoothKFiniteGL (Psi f k)) {R : Set (GL (Fin n) F)}
    (h1 : ∀ p ∈ R, eA n F ᵥ* p.val = eA n F)
    (h2 : ∀ p : GL (Fin n) F, eA n F ᵥ* p.val = eA n F → ∃! r, r ∈ R ∧ UniT (p * r⁻¹)) (x a) :
    HasSum (fun r : R => WL ψ l (Psi f x) (rationalToAdelicGL₃ r.1 * a)) (Psi f x a) := by
  obtain ⟨a0, u, hu, k, hk, rfl⟩ := cover_iwasawa_decomposition x
  obtain ⟨φ, hφ, e⟩ := sec_Psi h k
  rw [mul_assoc, Psi_leviLift_mul (GenFn.gen h.1) h.2.2.1, Psi_unipotentLift_mul (GenFn.gen h.1) h.2.2.1 hu, e]
  simp only [leviWhittaker_smul_rightTranslate, mul_assoc (rationalToAdelicGL₃ _)]
  exact ((I ρ hρ φ hφ).2 (e ▸ hK k hk) R h1 h2 (a * a0)).mul_left _
open Classical in
theorem sum_W1 (hn : 1 ≤ n) (I : InFourier ψ l) (hΦ : IsPureSchwartzTensor Φ) (hρ : l.Cusp ρ) (h : Sec C M ρ false f)
    (hK : ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → IsSmoothKFiniteGL (Psi f k)) {R : Set (GL (Fin n) F)} (hR : IsUnipotentCosetRepresentatives R) (g)
    (hs : Summable fun r : R => W1 l f ΦR Φ (ιG S0 (mS r.1) * g)) :
    ∑' r : R, W1 l f ΦR Φ (ιG S0 (mS r.1) * g) = ∑' y, if y = 0 then 0 else T1 f ΦR Φ y g := by
  let π : R → Fin n → F := fun r => eA n F ᵥ* r.1.val
  rw [← (Equiv.sigmaFiberEquiv π).tsum_eq]
  refine (Summable.tsum_sigma ((Equiv.sigmaFiberEquiv π).summable_iff.2 hs)).trans (tsum_congr fun y => ?_)
  split_ifs with hy
  · have : IsEmpty {r // π r = y} := ⟨fun r => row_ne hn r.1.1 (r.2.trans hy)⟩
    exact tsum_empty
  obtain ⟨a, rfl⟩ := exists_row hn hy
  have H := fourier I hρ h hK (R := {p | p * a ∈ R ∧ eA n F ᵥ* p.val = eA n F}) (fun p hp => hp.2)
    (fun p hp => by
      obtain ⟨r, ⟨r1, r2⟩, hu⟩ := hR (p * a)
      refine ⟨r * a⁻¹, ⟨⟨by simpa using r1, ?_⟩, by simpa [mul_assoc] using r2⟩, fun r' hr' =>
        eq_mul_inv_of_mul_eq (hu _ ⟨hr'.1.1, by simpa [mul_assoc] using hr'.2⟩)⟩
      rw [show r * a⁻¹ = (p * a * r⁻¹)⁻¹ * p by group, Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul r2.inv, hp])
    (liftH C M g) (rationalToAdelicGL₃ a)
  let e : {p : GL (Fin n) F | p * a ∈ R ∧ eA n F ᵥ* p.val = eA n F} ≃ {r // π r = eA n F ᵥ* a.val} :=
    { toFun := fun p => ⟨⟨p.1 * a, p.2.1⟩, by simp only [π, Units.val_mul, ← vecMul_vecMul, p.2.2]⟩
      invFun := fun r => ⟨r.1.1 * a⁻¹, by simpa using r.1.2, by
        rw [Units.val_mul, ← vecMul_vecMul, show eA n F ᵥ* r.1.1.val = _ from r.2, vecMul_vecMul]; simp⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← mul_one (rationalToAdelicGL₃ a), Psi_rat hn hρ h, Psi_one (GenFn.gen h.1), mul_one] at H
  rw [← e.tsum_eq, T1, ← H.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  refine (W1_m hΦ h (p.1 * a) g).trans ?_
  rw [rationalGL_mul, Units.val_mul, ← vecMul_vecMul, p.2.2]
end SymplecticTransfer.E6
