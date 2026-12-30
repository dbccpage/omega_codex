import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Part05
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerTranslate
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.KernelTranslate
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}

structure EigenformDecompositionPremises : Prop where
  m0 : DoubleCosetMass.M0
  lv : DoubleCosetMass.MassLevelChange
  c0 : C0
  zt : LocalZetaHeckeIdentity
  cl : FiniteCuspDataOfLevel
  ot : CuspFormOrthogonalUnlessDual
  ir : Irr1
  dg : Diag
  sc : ScC
  gb : Lo.LineStabilizerInvariantVanishing

def tr (f : Fam ka K k → Om) : Fam ka K k → Om := fun g => if IsAdelicFamily g then f g else 0
theorem tr_ad {f : Fam ka K k → Om} {g} (h : IsAdelicFamily g) : tr f g = f g := if_pos h
theorem truncation_eq_zero_of_not_isAdelicFamily {f : Fam ka K k → Om} {g} (h : ¬ IsAdelicFamily g) : tr f g = 0 := if_neg h

theorem c0_congr (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (c0 : C0) {N} {φ φ' : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (e : ∀ g, IsAdelicFamily g → φ' g = φ g) : IsCuspFormWithoutCentralCharacter N φ' := by
  refine ⟨h.1, fun g hg γ => by rw [e _ (ad_mul (E.cst γ) hg), e _ hg, h.2.1 g hg],
    fun g u hg hu => by rw [e _ (ad_mul hg (isAdelicFamily_of_KN hu)), e _ hg, h.2.2.1 g u hg hu], fun j a b g hg => ?_⟩
  obtain ⟨D, hD⟩ := h.2.2.2 j a b g hg
  refine ⟨D, fun D' hD' R hR nu hnu => (Finset.sum_congr rfl fun u _ => e _ (ad_mul ?_ hg)).trans (hD D' hD' R hR nu hnu)⟩
  have h1 := (((c0 ka K Om gen K0 om ψ k E.fr 0 0).2 j).2 g (fun ab => (u ab).1) ⟨le_rfl, fun _ _ _ _ _ _ => rfl⟩ hg fun ab => hR.1 _ (u ab).2).2.1
  convert h1 using 1
  funext V
  have : (nu u V).val = Matrix.of fun a b : Fin k => if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then (u (a, b)).1 V else 0 := by
    ext a b; exact hnu u V a b
  simp only [uj, ← this, gl, dif_pos (nu u V).det_ne_zero]
  exact Units.ext rfl

theorem eig_congr {φ φ' : Fam ka K k → Om} {V A} (h : EigAt sq φ V A) (e : ∀ g, IsAdelicFamily g → φ' g = φ g) : EigAt sq φ' V A :=
  ⟨h.1, fun n t ht g hg => by simp only [e _ hg, fun c => e _ (ad_mul hg (ad_single V c))]; exact h.2 n t ht g hg⟩

theorem finite_quotient_of_length (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (V : P ka K) (n : ℕ) : HasFinitelyManyIntegralCosets V fun c : GL (Fin k) K => Lo.Len V.1 (pi V) c n :=
  fin_len E.p.zm (E.loc V).2.choose_spec.1 n

def HeckeOperatorLinearMap₂ (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (V : P ka K) (n : ℕ) : (Fam ka K k → Om) →ₗ[Om] (Fam ka K k → Om) where
  toFun φ g := ∑ c ∈ (finite_quotient_of_length E V n).toFinset, φ (g * Pi.mulSingle V (Quotient.out c))
  map_add' a b := by ext g; simp [Finset.sum_add_distrib]
  map_smul' c a := by ext g; simp [Finset.mul_sum]

theorem eig_iff (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {φ : Fam ka K k → Om} (h0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0) {V} {A : Multiset Om} :
    EigAt sq φ V A ↔ A.card = k ∧ ∀ n, HeckeOperatorLinearMap₂ E V n φ = (sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC A n) • φ := by
  have e := fun n (F : GL (Fin k) K ⧸ Kx k V → Om) => finsum_mem_eq_finite_toFinset_sum F (finite_quotient_of_length E V n)
  refine and_congr_right fun _ => ⟨fun h n => funext fun g => ?_, fun h n t ht g hg => ?_⟩
  · by_cases hg : IsAdelicFamily g
    · exact (e n _).symm.trans (h n _ (E.un V) g hg)
    · change ∑ c ∈ _, _ = (_ : Om) * φ g
      rw [h0 g hg, mul_zero]
      exact Finset.sum_eq_zero fun c _ => h0 _ (by rwa [ad_iff (ad_single _ _)])
  · rw [unif_eq ht (E.un V)]
    exact (e n _).trans (congrFun (h n) g)

theorem ec_congr_off_places {S} {A A' : Sat ka K Om} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) (e : ∀ V, V ∉ S → A' V = A V) : IsCuspidalEigenformOrZero sq S A' φ := by
  refine ⟨h.1, h.2.imp id ?_⟩
  rintro ⟨⟨a, f, N', b1, b2, b3⟩, N, h1, h2⟩
  exact ⟨⟨a, f, N', b1, b2, fun V hV => by rw [e V (by rwa [mem_valuationSubring_set_iff] at hV)]; exact b3 V hV⟩, N, h1, fun V hV => by rw [e V hV]; exact h2 V hV⟩

theorem ec_of_eq_zero_or_eig {S} {A : Sat ka K Om} {φ : Fam ka K (k + 1) → Om} (h0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0) (h : φ = 0 ∨ Eig sq (sS S) φ A) : IsCuspidalEigenformOrZero sq S A φ := by
  refine ⟨h0, h.imp id fun h => ⟨⟨by omega, φ, h⟩, ?_⟩⟩
  obtain ⟨N, a, -, b⟩ := h
  exact ⟨N, isC0_of_isFiniteOrderCuspForm₂ a, fun V hV => b V (by rwa [mem_valuationSubring_set_iff])⟩

theorem eq_zero_or_eigenform_of_eigen_cuspidal (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S : Finset (P ka K)} (hS : S.Nonempty) (hS' : ∃ V, V ∉ S) {A : Sat ka K Om} {φ : Fam ka K (k + 1) → Om}
    (h : IsCuspidalEigenformOrZero sq S A φ) : φ = 0 ∨ Eig sq (sS S) φ A := by
  by_cases h0 : φ = 0
  · exact Or.inl h0
  obtain ⟨hc, N, h1, h2⟩ := h.2.resolve_left h0
  obtain ⟨V, hV⟩ := hS'
  have := E.fr.2.2.1
  obtain ⟨_, -, h3⟩ := (E.p.r0 ka K Om gen K0 om ψ (k + 1) E.fr sq S A E.sq hS hc).2
  obtain ⟨g, hg⟩ := Function.ne_iff.mp h0
  exact Or.inr ⟨N, (E.p.tw ka K Om gen K0 om ψ (k + 1) E.fr sq N φ φ V _ E.sq (au_top_of_isC0_of_adelic_cst E.cst h1) (h2 V hV).1 (h2 V hV).2).2.2.2.1 h1 (h3 V hV).1,
    ⟨g, by_contra fun e => hg (h.1 g e), hg⟩, fun V hV => h2 V (by rwa [mem_valuationSubring_set_iff] at hV)⟩

theorem decomp (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (c0 : C0) (S : Finset (P ka K)) {N : B.HDiv ka K} (hN : ∀ V, V ∉ S → N V = 0) {φ : Fam ka K (k + 1) → Om}
    (h0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0) {n : ℕ} (c : Fin n → Om) (f : Fin n → Fam ka K (k + 1) → Om) (A : Fin n → Sat ka K Om)
    (h1 : ∀ g, IsAdelicFamily g → φ g = ∑ i, c i * f i g) (h2 : ∀ i, IsFiniteOrderCuspForm N (f i) ∧ ∀ V, N V = 0 → EigAt sq (f i) V (A i V)) :
    ∃ (ι : Type) (s : Finset ι) (u : ι → Fam ka K (k + 1) → Om), φ = ∑ j ∈ s, u j ∧ ∀ j, (∃ A', IsCuspidalEigenformOrZero sq S A' (u j)) ∧
      (∀ (y : Fam ka K (k + 1)) (a b : Om), (∀ V, V ∉ S → ∀ h, y V * h = h * y V) → (∀ g, φ (g * y) * a = b * φ g) → ∀ g, u j (g * y) * a = b * u j g) ∧
      ∀ V, V ∉ S → ∀ A', EigAt sq φ V A' → EigAt sq (u j) V A' := by
  have := E.fr.2.2.1
  let T : {V // V ∉ S} × ℕ → (Fam ka K (k + 1) → Om) →ₗ[Om] (Fam ka K (k + 1) → Om) := fun j => HeckeOperatorLinearMap₂ E j.1.1 j.2
  let la : Fin n → {V // V ∉ S} × ℕ → Om := fun i j => sq ^ ((k + 1 - 1) * j.1.1.deg * j.2) * FunctionFieldLFunctionRoots.hC (A i j.1.1) j.2
  let v : Fin n → Fam ka K (k + 1) → Om := fun i => c i • tr (f i)
  have e1 : ∀ i V, V ∉ S → EigAt sq (tr (f i)) V (A i V) := fun i V hV => eig_congr ((h2 i).2 V (hN V hV)) fun _ => tr_ad
  have e2 : ∀ i j, T j (tr (f i)) = la i j • tr (f i) := fun i j => ((eig_iff E fun _ => truncation_eq_zero_of_not_isAdelicFamily).1 (e1 i _ j.1.2)).2 _
  have e3 : ∀ i j, T j (v i) = la i j • v i := fun i j => by simp only [v]; rw [map_smul, e2, smul_comm]
  have e4 : φ = ∑ i, v i := funext fun g => by
    by_cases hg : IsAdelicFamily g
    · simp [v, h1 g hg, tr_ad hg]
    · simp [v, h0 g hg, truncation_eq_zero_of_not_isAdelicFamily hg]
  have e5 : ∀ μ g, ¬ IsAdelicFamily g → (∑ i with la i = μ, v i) g = 0 := fun μ g hg => by simp [v, truncation_eq_zero_of_not_isAdelicFamily hg]
  refine ⟨_, Finset.univ.image la, fun μ => ∑ i with la i = μ, v i, ?_, fun μ => ⟨?_, fun y a b hy h g => ?_, fun V hV A' h => ?_⟩⟩
  · rw [Finset.sum_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem la hi, e4]
  · by_cases hz : ∃ i, la i = μ ∧ tr (f i) ≠ 0
    · obtain ⟨i₀, rfl, hi⟩ := hz
      obtain ⟨g, hg⟩ := Function.ne_iff.mp hi
      have hg' : IsAdelicFamily g := by_contra fun e => hg (truncation_eq_zero_of_not_isAdelicFamily e)
      have hc : Cusp (k + 1) sq (sS S) (A i₀) := ⟨by omega, f i₀, N, (h2 i₀).1, ⟨g, hg', by rwa [tr_ad hg'] at hg⟩,
        fun V hV => ⟨hN V (by rwa [mem_valuationSubring_set_iff] at hV), (h2 i₀).2 V (hN V (by rwa [mem_valuationSubring_set_iff] at hV))⟩⟩
      refine ⟨A i₀, (E.CuspidalEigenspace k S (A i₀)).sum_mem fun i hi => (E.CuspidalEigenspace k S (A i₀)).smul_mem _ ⟨fun _ => truncation_eq_zero_of_not_isAdelicFamily, Or.inr ⟨hc, N,
        c0_congr E c0 (isC0_of_isFiniteOrderCuspForm₂ (h2 i).1) fun _ => tr_ad, fun V hV => ⟨hN V hV, (eig_iff E fun _ => truncation_eq_zero_of_not_isAdelicFamily).2 ⟨(e1 i₀ V hV).1, fun m => ?_⟩⟩⟩⟩⟩
      have := e2 i (⟨V, hV⟩, m)
      rwa [(Finset.mem_filter.mp hi).2] at this
    · refine ⟨0, ?_⟩
      beta_reduce
      rw [Finset.sum_eq_zero]
      · exact isCuspidalEigenformOrZero_zero _ _
      · intro i hi
        have : tr (f i) = 0 := by_contra fun e => hz ⟨i, (Finset.mem_filter.mp hi).2, e⟩
        simp [v, this]
  · let L : (Fam ka K (k + 1) → Om) →ₗ[Om] (Fam ka K (k + 1) → Om) := a • LinearMap.funLeft Om Om (· * y) - b • LinearMap.id
    have hL : ∀ u g, L u g = u (g * y) * a - b * u g := fun u g => by simp [L, mul_comm]
    have := indep_part T la μ v e3 L (fun i j => funext fun g => by
      have cm : ∀ h, Pi.mulSingle j.1.1 h * y = y * Pi.mulSingle j.1.1 h := fun h => funext fun W => by
        by_cases e : W = j.1.1
        · subst e; simp [hy _ j.1.2]
        · simp [e]
      rw [hL]
      change ∑ c ∈ _, _ = (∑ c ∈ _, _) * a - b * ∑ c ∈ _, _
      simp only [hL, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, cm]) (by rw [← e4]; funext g; rw [hL, h, sub_self]; rfl)
    have := congrFun this g
    rwa [hL, Pi.zero_apply, sub_eq_zero] at this
  · rw [eig_iff E h0] at h
    refine (eig_iff E (e5 μ)).2 ⟨h.1, fun m => ?_⟩
    have := indep_part T la μ v e3 (T (⟨V, hV⟩, m) - (sq ^ ((k + 1 - 1) * V.deg * m) * FunctionFieldLFunctionRoots.hC A' m) • LinearMap.id)
      (fun i j => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, e3, smul_sub]; rw [smul_comm, smul_comm _ (la i j)])
      (by rw [← e4]; exact sub_eq_zero.mpr (h.2 m))
    exact sub_eq_zero.mp this
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
