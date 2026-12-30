import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.Equivariance
import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2
structure WhittakerTranslatePremises : Prop where
  g0 : G0
  g1 : G1
  dv : CuspFormDualInvolution
  fs : CuspFormsFiniteSupport
  fo : Four
  wu : WhittakerFunctionUniqueness₂
  sw : ShintaniFormulaPlacewise
  ln : FormDeterminedByMirabolicWhittaker
  tw : CuspFormTwistsAndAdjoints
  cj : WhittakerChangeOfValues
  e1 : EulerProductLogDerivative₂
  e2 : EulerProductRankinSelbergExpansion
  ue : ThetaSeriesUnfolding
  th : ThetaSeriesTransformation
  r0 : R0
  r3 : R3
  iw : Lo.IwasawaCartanDecomposition
  zm : Lo.ZMu
  pi : Lo.Pieri
  ch : Lo.Chain
  se : SymmetricFunctionAlgebra.SchurFunctionExistsUnique

theorem ad_mul {g h : Fam ka K k} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (Set.Finite.union hg hh).subset fun V hV => by
    by_contra e
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at e
    exact hV (mul_mem e.1 e.2)
theorem ad_inv {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := Set.Finite.subset hg fun _ hV e => hV (inv_mem e)
theorem ad_off {g : Fam ka K k} (S : Finset (P ka K)) (h : ∀ V, V ∉ S → g V = 1) : IsAdelicFamily g :=
  S.finite_toSet.subset fun V hV => by
    by_contra e
    exact hV (h V e ▸ one_mem _)
theorem ad_single (x : P ka K) (h : GL (Fin k) K) : IsAdelicFamily (Pi.mulSingle x h : Fam ka K k) :=
  ad_off {x} fun V hV => Pi.mulSingle_eq_of_ne (by simpa using hV) _
theorem ad_iff {g h : Fam ka K k} (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) ↔ IsAdelicFamily g :=
  ⟨fun e => by simpa using ad_mul e (ad_inv hh), fun e => ad_mul e hh⟩
theorem isAdelicFamily_of_KN {N} {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N h) : IsAdelicFamily h := Set.finite_empty.subset fun V hV => hV (hh V).1
theorem unif_eq {V : P ka K} {t t' : K} (h : B.IsUnif V t) (h' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
theorem cong_mono {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {a b : ℤ} (hab : a ≤ b) {h : GL (Fin k) K} (hh : Cong V b h) : Cong V a h :=
  ⟨hh.1, fun t ht i j => (hh.2 t ht i j).trans (zpow_le_zpow_right_of_le_one₀ (by rw [unif_eq ht hπ]; simp [zero_lt_iff]) ht.1.le hab)⟩
theorem cong_one (V : P ka K) (a : ℤ) : Cong V a (1 : GL (Fin k) K) := ⟨one_mem _, fun t _ i j => by simp⟩
theorem c0_mono {pi : P ka K → Kˣ} (hπ : ∀ V, B.IsUnif V (pi V : K)) {N N' : B.HDiv ka K} (h : N ≤ N') {φ : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) : IsCuspFormWithoutCentralCharacter N' φ :=
  ⟨hφ.1.trans h, hφ.2.1, fun g u hg hu => hφ.2.2.1 g u hg fun V => cong_mono (hπ V) (h V) (hu V), hφ.2.2.2⟩
theorem c0_lin {N : B.HDiv ka K} {φ φ' : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) (hφ' : IsCuspFormWithoutCentralCharacter N φ') (c : Om) : IsCuspFormWithoutCentralCharacter N (c • φ + φ') := by
  refine ⟨hφ.1, fun g hg γ => by simp [hφ.2.1 g hg, hφ'.2.1 g hg], fun g h hg hh => by simp [hφ.2.2.1 g h hg hh, hφ'.2.2.1 g h hg hh], fun j h1 h2 g hg => ?_⟩
  obtain ⟨D, hD⟩ := hφ.2.2.2 j h1 h2 g hg
  obtain ⟨D', hD'⟩ := hφ'.2.2.2 j h1 h2 g hg
  refine ⟨D ⊓ D', fun E hE R hR nu hnu => ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hD E (hE.trans inf_le_left) R hR nu hnu, hD' E (hE.trans inf_le_right) R hR nu hnu]
theorem au_top_of_isC0_of_adelic_cst {N : B.HDiv ka K} {φ : Fam ka K k → Om} (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k)) (hφ : IsCuspFormWithoutCentralCharacter N φ) : IsLeftRightInvariantOfLevel ⊤ N φ :=
  ⟨hφ.1, fun g hg γ _ h hh => by rw [hφ.2.2.1 _ h (ad_mul (hc γ) hg) hh, hφ.2.1 g hg]⟩
theorem isC0_of_isFiniteOrderCuspForm₂ {N : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsFiniteOrderCuspForm N φ) : IsCuspFormWithoutCentralCharacter N φ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
theorem mem_valuationSubring_set_iff {S : Finset (P ka K)} {V : P ka K} : V.1 ∈ sS S ↔ V ∈ S :=
  ⟨fun ⟨_, hz, e⟩ => Subtype.ext e ▸ hz, fun h => ⟨V, h, rfl⟩⟩

structure WhittakerTranslateFrame (gen : ℤ) (K0 : B.HDiv ka K) (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (sq : Om) : Prop where
  p : WhittakerTranslatePremises
  fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ
  un : ∀ V, B.IsUnif V (pi V : K)
  sq : sq ^ 2 = Nat.card ka
def IsCuspidalEigenformOrZero (sq : Om) (S : Finset (P ka K)) (A : Sat ka K Om) (φ : Fam ka K (k + 1) → Om) : Prop := (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧
  (φ = 0 ∨ Cusp (k + 1) sq (sS S) A ∧ ∃ N, IsCuspFormWithoutCentralCharacter N φ ∧ ∀ V, V ∉ S → N V = 0 ∧ EigAt sq φ V (A V))
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
theorem WhittakerTranslateFrame.loc (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (V : P ka K) : Nat.card (Lo.κ V.1) = Nat.card ka ^ V.deg ∧ ∃ ψ' : AddChar K Om, Lo.Fr V.1 (pi V) ψ' ∧
    ∀ x, ψ' x = ψ (om (Pi.single V (x / (pi V : K) ^ K0 V))) := (E.p.g1 ka K Om gen K0 om ψ 0 E.fr).1 V _ (E.un V)
theorem WhittakerTranslateFrame.cst (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (γ : GL (Fin k) K) : IsAdelicFamily (cst γ : Fam ka K k) := ((E.p.g0 ka K Om gen K0 om ψ k E.fr).2.1 γ).1
theorem WhittakerTranslateFrame.deg (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (V : P ka K) : 1 ≤ V.deg := by
  obtain ⟨h, ψ', h1, -⟩ := E.loc V
  have := h1.1
  have h2 : 1 < Nat.card (Lo.κ V.1) := Finite.one_lt_card
  rcases Nat.eq_zero_or_pos V.deg with e | e
  · rw [h, e] at h2; simp at h2
  · exact e
theorem WhittakerTranslateFrame.eig_lin (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {φ φ' : Fam ka K k → Om} {V A} (h : EigAt sq φ V A) (h' : EigAt sq φ' V A) (c : Om) : EigAt sq (c • φ + φ') V A := by
  refine ⟨h.1, fun n t ht g hg => ?_⟩
  obtain ⟨-, ψ', h1, -⟩ := E.loc V
  have hF := fin_len (k := k) E.p.zm h1 n
  have a := h.2 n t ht g hg
  have b := h'.2 n t ht g hg
  rw [unif_eq ht (E.un V)] at a b ⊢
  have e := fun F : GL (Fin k) K ⧸ Kx k V → Om => finsum_mem_eq_finite_toFinset_sum F hF
  have a' := (e _).symm.trans a
  have b' := (e _).symm.trans b
  refine (e _).trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, a', b']
  ring
theorem WhittakerTranslateFrame.ec_smul_add (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} {φ φ' : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) (h' : IsCuspidalEigenformOrZero sq S A φ') (c : Om) : IsCuspidalEigenformOrZero sq S A (c • φ + φ') := by
  refine ⟨fun g hg => by simp [h.1 g hg, h'.1 g hg], ?_⟩
  rcases h.2 with rfl | ⟨hc, N, h1, h2⟩
  · simpa using h'.2
  rcases h'.2 with rfl | ⟨-, N', h1', h2'⟩
  · have e : c • φ + 0 = (c - 1) • φ + φ := by simp [sub_smul]
    rw [e]
    exact Or.inr ⟨hc, N, c0_lin h1 h1 _, fun V hV => ⟨(h2 V hV).1, E.eig_lin (h2 V hV).2 (h2 V hV).2 _⟩⟩
  exact Or.inr ⟨hc, N + N', c0_lin (c0_mono E.un (le_add_of_nonneg_right h1'.1) h1) (c0_mono E.un (le_add_of_nonneg_left h1.1) h1') _,
    fun V hV => ⟨by simp [(h2 V hV).1, (h2' V hV).1], E.eig_lin (h2 V hV).2 (h2' V hV).2 _⟩⟩
theorem isCuspidalEigenformOrZero_zero (S A) : IsCuspidalEigenformOrZero sq S A (0 : Fam ka K (k + 1) → Om) := ⟨fun _ _ => rfl, Or.inl rfl⟩
def WhittakerTranslateFrame.CuspidalEigenspace (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (k : ℕ) (S : Finset (P ka K)) (A : Sat ka K Om) : Submodule Om (Fam ka K (k + 1) → Om) where
  carrier := {φ | IsCuspidalEigenformOrZero sq S A φ}
  zero_mem' := isCuspidalEigenformOrZero_zero S A
  add_mem' := fun ha hb => by simpa using E.ec_smul_add ha hb 1
  smul_mem' := fun c a ha => by simpa using E.ec_smul_add ha (isCuspidalEigenformOrZero_zero S A) c
theorem single_comm {h : Fam ka K k} {V : P ka K} (hV : h V = 1) (c : GL (Fin k) K) : Pi.mulSingle V c * h = h * Pi.mulSingle V c := by
  ext1 W
  by_cases e : W = V
  · subst e; simp [hV]
  · simp [e]
theorem WhittakerTranslateFrame.ec_right_translate (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) {u : Fam ka K (k + 1)} (hu : IsSupportedOnPlaces₂ S u) : IsCuspidalEigenformOrZero sq S A fun g => φ (g * u) := by
  have au := ad_off S hu
  refine ⟨fun g hg => h.1 _ (by rwa [ad_iff au]), ?_⟩
  rcases h.2 with rfl | ⟨hc, N, h1, h2⟩
  · exact Or.inl rfl
  obtain ⟨N', n1, n2, n3⟩ := (((E.p.g0 ka K Om gen K0 om ψ (k + 1) E.fr).2.2 N h1.1).2.2.1 u au).2
  refine Or.inr ⟨hc, N', ⟨h1.1.trans n1, fun g hg γ => by beta_reduce; rw [mul_assoc, h1.2.1 _ (ad_mul hg au)], fun g v hg hv => ?_, fun j a b g hg => ?_⟩, fun V hV => ⟨?_, (h2 V hV).2.1, fun n t ht g hg => ?_⟩⟩
  · beta_reduce; rw [← h1.2.2.1 _ _ (ad_mul hg au) (n3 v hv)]; congr 1; group
  · simpa only [mul_assoc] using h1.2.2.2 j a b _ (ad_mul hg au)
  · rw [n2 V (hu V hV ▸ one_mem _), (h2 V hV).1]
  · simpa only [mul_assoc, single_comm (hu V hV)] using (h2 V hV).2.2 n t ht _ (ad_mul hg au)
theorem onS_mulSingle_of_mem {S : Finset (P ka K)} {x} (hx : x ∈ S) (h : GL (Fin k) K) : IsSupportedOnPlaces₂ S (Pi.mulSingle x h : Fam ka K k) :=
  fun V hV => Pi.mulSingle_eq_of_ne (fun e : V = x => hV (e ▸ hx)) _
theorem WhittakerTranslateFrame.cusp_ne (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S} {A : Sat ka K Om} (h : Cusp k sq (sS S) A) {V} (hV : V ∉ S) : (A V).card = k ∧ 0 ∉ A V := by
  obtain ⟨-, φ, N, h1, h2, h3⟩ := h
  have := h3 V (by rwa [mem_valuationSubring_set_iff])
  exact ⟨this.2.1, ((E.p.tw ka K Om gen K0 om ψ k E.fr sq N φ φ V _ E.sq (au_top_of_isC0_of_adelic_cst E.cst (isC0_of_isFiniteOrderCuspForm₂ h1)) this.1 this.2).2.1 _ h2 this.2).2⟩

def WhittakerFunctionOfForm (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (φ : Fam ka K (k + 1) → Om) : Fam ka K (k + 1) → Om := epsilon (IsWhittakerFunction₂ om ψ φ)
theorem exists_isC0_of_ec {S A} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) : ∃ N, IsCuspFormWithoutCentralCharacter N φ := by
  rcases h.2 with rfl | ⟨-, N, h1, -⟩
  · exact ⟨0, le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨0, fun _ _ _ _ _ _ => by simp⟩⟩
  · exact ⟨N, h1⟩
theorem WhittakerTranslateFrame.wf (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) : IsWhittakerFunction₂ om ψ φ (WhittakerFunctionOfForm om ψ φ) ∧ ∀ W, IsWhittakerFunction₂ om ψ φ W → WhittakerFunctionOfForm om ψ φ = W := by
  obtain ⟨N, hN⟩ := exists_isC0_of_ec h
  have := E.p.fo ka K Om gen K0 om ψ k E.fr N φ hN
  have h1 : IsWhittakerFunction₂ om ψ φ (WhittakerFunctionOfForm om ψ φ) := epsilon_spec this.exists
  exact ⟨h1, fun W hW => this.unique h1 hW⟩
theorem WhittakerTranslateFrame.wf_tr (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) {u : Fam ka K (k + 1)} (hu : IsSupportedOnPlaces₂ S u) :
    WhittakerFunctionOfForm om ψ (fun g => φ (g * u)) = fun g => WhittakerFunctionOfForm om ψ φ (g * u) :=
  (E.wf (E.ec_right_translate h hu)).2 _ ((E.p.wu ka K Om gen K0 om ψ k E.fr _ _ φ φ (E.wf h).1).2.2 u (ad_off S hu))
def WhittakerTranslateFrame.WhittakerLinearMap₂ (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (k : ℕ) (S : Finset (P ka K)) (A : Sat ka K Om) : E.CuspidalEigenspace k S A →ₗ[Om] (Fam ka K (k + 1) → Om) where
  toFun φ := WhittakerFunctionOfForm om ψ φ.1
  map_add' a b := (E.wf (a + b).2).2 _ (by simpa using (E.p.wu ka K Om gen K0 om ψ k E.fr _ _ _ _ (E.wf a.2).1).2.1 1 (E.wf b.2).1)
  map_smul' c a := (E.wf (c • a).2).2 _ (by simpa [sub_smul] using (E.p.wu ka K Om gen K0 om ψ k E.fr _ _ _ _ (E.wf a.2).1).2.1 (c - 1) (E.wf a.2).1)
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
