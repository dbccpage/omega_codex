import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.LocalTransform
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
variable {x : P ka K} {χ : AddChar K Om} {n N : ℕ} {β : ℤ}
def HasCongruenceLevelAt (x : P ka K) (n : ℕ) (φ : Fam ka K k → Om) : Prop := ∀ g h, IsAdelicFamily g → Cong x n h → φ (g * Pi.mulSingle x h) = φ g
theorem normalisedKernelSum_const_mul (π : Kˣ) (χ : K → Om) (c : Om) (W : GL (Fin k) K → Om) : NormalisedKernelSum x π χ n β (fun g => c * W g) = c * NormalisedKernelSum x π χ n β W := by
  simp only [NormalisedKernelSum, mul_left_comm _ c, Sm_const_mul, mul_div_assoc]
theorem heckeEigen_mono_places {sq : Om} {S S' : ValuationSubringSet K} {φ : Fam ka K k → Om} {A : Sat ka K Om} (h : Eig sq S φ A) (e : ∀ V : P ka K, V.1 ∈ S → V.1 ∈ S') : Eig sq S' φ A :=
  h.imp fun _ a => ⟨a.1, a.2.1, fun V b => a.2.2 V (mt (e V) b)⟩
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem ri_of_hasCongruenceLevelAt {φ : Fam ka K k → Om} (h : HasCongruenceLevelAt x n φ) {g} (a : IsAdelicFamily g) : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k n) fun c => φ (g * Pi.mulSingle x c) := fun c u hu => by
  simp only [Pi.mulSingle_mul, ← mul_assoc]
  exact h _ u (adelic_mul a (ad_single _ _)) ((E.mem_cg (by omega)).1 hu)
theorem hasCongruenceLevelAt_of_isFiniteOrderCuspForm {L} {φ : Fam ka K k → Om} (cf : IsFiniteOrderCuspForm L φ) (h : L x ≤ n) : HasCongruenceLevelAt x n φ := fun g c a hc => cf.2.2.1 g _ a fun X => by
  by_cases i : X = x
  · subst i
    simpa using HeckeRootBoundMain.cong_mono (E.hp X) h hc
  · simpa [i] using cong_one₂ _ _
theorem normalisedKernelSum_comm_translate (f : Lo.Fr x.1 (pi x) χ) {φ : Fam ka K k → Om} (h : HasCongruenceLevelAt x n φ) (hn : 1 ≤ n) {g u} (a : IsAdelicFamily g) (b : IsAdelicFamily u) :
    (∃ M, ∀ N : ℕ, M ≤ N → IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k N) fun c => φ (g * Pi.mulSingle x c * u)) ∧ ∀ N : ℕ, 1 ≤ N → IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k N) (fun c => φ (g * Pi.mulSingle x c * u)) →
      NormalisedKernelSum x (pi x) χ N β (fun c => φ (g * Pi.mulSingle x c * u)) = NormalisedKernelSum x (pi x) χ n β fun c => φ (g * u * Pi.mulSingle x c) := by
  have e : ∀ c, g * oneOnPlaces {x} u * Pi.mulSingle x (c * u x) = g * Pi.mulSingle x c * u := fun c => funext fun V => by
    by_cases i : V = x
    · subst i; simp [oneOnPlaces, mul_assoc]
    · simp [oneOnPlaces, i]
  have e' : ∀ c, g * oneOnPlaces {x} u * Pi.mulSingle x (u x * c) = g * u * Pi.mulSingle x c := fun c => by
    rw [Pi.mulSingle_mul, ← mul_assoc, mul_assoc g, ← split_x]
  simpa only [e, e'] using E.normalisedKernelSum_right_translate_eq_left (β := β) f (E.ri_of_hasCongruenceLevelAt h (adelic_mul a (isAdelicFamily_oneOnPlaces {x} b))) hn (u x)
theorem normalisedKernelSum_mem_translateSpan (f : Lo.Fr x.1 (pi x) χ) {T : Finset (P ka K)} (hx : x ∈ T) (φ : Fam ka K (k + 1) → Om) :
    (fun g => NormalisedKernelSum x (pi x) χ n β fun c => φ (g * Pi.mulSingle x c)) ∈ TranslateSpan T φ := by
  have fi := (E.fi_localTraceKernel_mul (k := k + 1) (β := β) (W := fun _ => 1) f (le_refl n) fun _ _ _ => rfl).2
  convert Submodule.sum_mem (TranslateSpan T φ) (t := fi.toFinset) fun c _ => Submodule.smul_mem _ (LocalTraceKernel x (pi x) χ n β c.out / (LocalCongruenceSubgroup₂ x _ n).relIndex (Kx (k + 1) x))
    (Submodule.subset_span ⟨Pi.mulSingle x c.out, fun V a => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hx a).symm _, rfl⟩) using 1
  funext g
  rw [NormalisedKernelSum, CosetSum₅, finsum_eq_sum_of_support_subset (s := fi.toFinset) _ fun c a => by simpa using left_ne_zero_of_mul a, Finset.sum_div, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by simp [div_mul_eq_mul_div]
theorem normalisedKernelSum_eq_scalar_mul (f : Lo.Fr x.1 (pi x) χ) {sq : Om} (hs : sq ^ 2 = Nat.card ka) {A : Sat ka K Om} {T : Finset (P ka K)} (hx : x ∈ T) {φ₁ : Fam ka K (k + 1) → Om} (h1 : Eig sq (sS T) φ₁ A)
    (u2 : ∀ (S : Finset (P ka K)) (φ φ' : Fam ka K (k + 1) → Om), Eig sq (sS S) φ A → Eig sq (sS S) φ' A →
      ∃ c : Fam ka K (k + 1) →₀ Om, (∀ h ∈ c.support, IsSupportedOnPlaces₂ S h) ∧ ∀ g, IsAdelicFamily g → φ' g = c.sum fun h x => x * φ (g * h)) (β : ℤ) :
    ∃ γ : Om, ∀ (S : ValuationSubringSet K) (φ : Fam ka K (k + 1) → Om) (n : ℕ), S.Finite → Eig sq S φ A → 1 ≤ n → HasCongruenceLevelAt x n φ → ∀ g, IsAdelicFamily g →
      NormalisedKernelSum x (pi x) χ n β (fun c => φ (g * Pi.mulSingle x c)) = γ * φ g := by
  have g1 := E.kf.2.2.2.2.2.1
  obtain ⟨K1, om', wd, z⟩ := ((g1 ka K Om gen K0 om ψ 0 E.fr).2 T).1
  have hw : Howe := E.kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w1, w2⟩ := hw ka K Om gen K1 om' ψ k ⟨E.fr.1, E.fr.2.1, E.fr.2.2.1, E.fr.2.2.2.1, wd, E.fr.2.2.2.2.2⟩ sq pi T A hs E.hp z
  obtain ⟨m, hm⟩ := w2 φ₁ h1
  obtain ⟨φ₀, h0, ho, -⟩ := hm (m + 1) (by omega)
  obtain ⟨L, cf, -, eg⟩ := id h0
  have i0 : HasCongruenceLevelAt x ((L x).natAbs + 1) φ₀ := E.hasCongruenceLevelAt_of_isFiniteOrderCuspForm cf (by omega)
  have n1 : 1 ≤ (L x).natAbs + 1 := by omega
  generalize (L x).natAbs + 1 = n₀ at i0 n1
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ g, IsAdelicFamily g → NormalisedKernelSum x (pi x) χ n₀ β (fun c => φ₀ (g * Pi.mulSingle x c)) = γ * φ₀ g := by
    obtain ⟨L', cf', eg'⟩ := isHeckeEigenOrZero_of_mem_translateSpan E.kf.2.2.2.2.1 g1 E.fr E.hp (fun V => val_mem_sS_iff_mem.2) ⟨L, cf, eg⟩ (E.normalisedKernelSum_mem_translateSpan (n := n₀) (β := β) f hx φ₀)
    by_cases a : ∃ g, IsAdelicFamily g ∧ NormalisedKernelSum x (pi x) χ n₀ β (fun c => φ₀ (g * Pi.mulSingle x c)) ≠ 0
    swap
    · exact ⟨0, by simpa using a⟩
    refine w1 _ (by omega) _ _ h0 ⟨L', cf', a, eg'⟩ ho fun y hy g ag h hh => ?_
    have e := fun c => ho y hy _ (adelic_mul ag (ad_single x c)) h hh
    have := (E.normalisedKernelSum_comm_translate (β := β) f i0 n1 ag (ad_single y h)).2 n₀ n1
    simp only [e] at this
    exact (this fun c u hu => congrArg _ (E.ri_of_hasCongruenceLevelAt i0 ag c u hu)).symm.trans (normalisedKernelSum_const_mul _ _ _ _)
  refine ⟨γ, fun S φ n fS h hn i g ag => ?_⟩
  obtain ⟨c, c1, c2⟩ := u2 (T ∪ (fS.preimage Subtype.val_injective.injOn).toFinset) φ₀ φ (heckeEigen_mono_places h0 fun V a => val_mem_sS_iff_mem.2 (Finset.mem_union_left _ (val_mem_sS_iff_mem.1 a)))
    (heckeEigen_mono_places h fun V a => val_mem_sS_iff_mem.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 a)))
  have au : ∀ u : c.support, IsAdelicFamily u.1 := fun u => ad_of _ fun V a => c1 _ u.2 V a ▸ one_mem _
  have cm := fun u => E.normalisedKernelSum_comm_translate (β := β) f i0 n1 ag (au u)
  choose M hM using fun u => (cm u).1
  obtain ⟨M₀, m0⟩ := Finite.exists_le M
  have r := fun u => hM u (n + M₀) ((m0 u).trans (Nat.le_add_left _ _))
  rw [← E.normalisedKernelSum_eq_of_level_le f (E.ri_of_hasCongruenceLevelAt i ag) hn (Nat.le_add_right _ M₀), c2 g ag]
  simp only [fun y => c2 _ (adelic_mul ag (ad_single x y)), Finsupp.sum, ← Finset.sum_coe_sort c.support]
  rw [NormalisedKernelSum]
  simp only [Finset.mul_sum]
  have z := (Sm_finset_sum Finset.univ fun u : c.support => E.fi_localTraceKernel_mul (β := β) (W := fun y : GL (Fin (k + 1)) K => c u * φ₀ (g * Pi.mulSingle x y * u.1)) f le_rfl fun y v hv => congrArg (c u * ·) (r u y v hv)).2
  rw [z, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => (normalisedKernelSum_const_mul _ _ _ _).trans ?_
  rw [(cm u).2 _ (by omega) (r u), hγ _ (adelic_mul ag (au u)), mul_left_comm]
theorem normalisedKernelSum_change_of_character {χ' : AddChar K Om} (f : Lo.Fr x.1 (pi x) χ) (f' : Lo.Fr x.1 (pi x) χ') (n : ℕ) : ∃ z ∈ Kx k x, (∀ c, c * z = z * c) ∧ ∀ β (W : GL (Fin k) K → Om), IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k n) W →
    NormalisedKernelSum x (pi x) χ' n β W = NormalisedKernelSum x (pi x) χ n β fun c => W (z * c) := by
  obtain ⟨u, a, b⟩ := exists_unit_addChar_eq_comp_mul (E.hp x) (E.un x) f f' n
  have cm : ∀ c : GL (Fin k) K, c * Lo.pw u 1 = Lo.pw u 1 * c := fun c => (pw_const_mul_eq_mul_pw_const 1 c).symm
  have zK : Lo.pw u 1 ∈ Kx k x := mem_Kg_iff_integral_and_inv_integral.2 ⟨fun i j => ?_, fun i j => ?_⟩
  rotate_left
  · change diagonal _ i j ∈ _
    rw [diagonal_apply]; split_ifs
    exacts [(x.1.valuation_le_one_iff _).1 (by simp [a]), zero_mem _]
  · change diagonal _ i j ∈ _
    rw [diagonal_apply]; split_ifs
    exacts [(x.1.valuation_le_one_iff _).1 (by simp [a]), zero_mem _]
  refine ⟨_, zK, cm, fun β W r => ?_⟩
  rw [NormalisedKernelSum, ← (Sm_comp_mul_left _ (E.fi_localTraceKernel_mul f' le_rfl r).1 (Lo.pw u 1)).1, NormalisedKernelSum]
  congr 2
  funext c
  congr 1
  rw [← cm]
  refine if_ctx_congr (localKernelSupport_mul_iff c zK) (fun h => ?_) fun _ => rfl
  rw [b _ ((matrixEntriesDivisibleByPow_mul_inv_iff c zK).2 h.1).tr, ← smul_eq_mul, ← trace_smul]
  congr 2
  have : (Lo.pw u 1 : GL (Fin k) K).val = (u : K) • 1 := by rw [uniformizerDiagonal_val₃, smul_one_eq_diagonal]; simp
  rw [← one_mul (Units.val (c * _)⁻¹), ← smul_mul_assoc, ← this, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
