import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Legs
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.DefectRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TrivialCharacter
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om Q : Type} [Field Om] [Field Q]

theorem exists_ringHom_eq_of_isIntegral [IsAlgClosed Q] (j : Q →+* Om) {x : Om} (h : IsIntegral ℤ x) : ∃ y, j y = x := by
  letI := j.toAlgebra
  exact minpoly.mem_range_of_degree_eq_one Q x (IsAlgClosed.degree_eq_one_of_irreducible Q (minpoly.irreducible h.tower_top))

theorem ev_sign_mul_eq_powerSum {sq : Om} (A : Sat ka K Om) (u : Bool) {x : P ka K} {e n : ℕ} (h : x.deg * e = n) :
    ev (k + 1) sq A (x, (if u then 1 else -1) * (e : ℤ)) = (sq ^ k) ^ n * if u then psm (A x) e else psm (A.inv x) e := by
  rw [← pow_mul]
  cases u <;> simp [ev, psm, Sat.inv, ← h, mul_assoc]

theorem prod_map_ev_eq_pow_mul_prod_psm {sq : Om} (A : Sat ka K Om) {s} (up : Fin s → Bool) {x : Fin s → P ka K} {e : Fin s → ℕ} {n : ℕ} (h : ∀ i, (x i).deg * e i = n) :
    ((SignedLegs up x e).map (ev (k + 1) sq A)).prod = (sq ^ (k * s)) ^ n * ∏ i, if up i then psm (A (x i)) (e i) else psm (A.inv (x i)) (e i) := by
  simp only [SignedLegs, List.map_map, comp_def, ev_sign_mul_eq_powerSum A _ (h _)]
  rw [← Fin.prod_univ_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, pow_mul, pow_right_comm]

abbrev WeightDataMap (j : Q →+* Om) (D : WeightData ka K Q k) : WeightData ka K Om k := ⟨D.T, D.N, D.c, D.i, D.J, fun x g => j (D.W x g), D.z, D.t, D.M⟩

theorem isP_weightDataMap (j : Q →+* Om) {om} {ψ : AddChar ka Q} {pi m} {D : WeightData ka K Q (k + 1)} {x g} (h : IsTranslatedHoweType om ψ pi m D x g) :
    IsTranslatedHoweType om (j.toMonoidHom.compAddChar ψ) pi m (WeightDataMap j D) x g := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun u => by
  simp only [h.2.2.2.2 u]
  split_ifs
  · rw [map_mul, map_natCast]; rfl
  · exact map_zero j⟩

theorem tyP_weightDataMap (j : Q →+* Om) {om} {ψ : AddChar ka Q} {pi m} {D : WeightData ka K Q (k + 1)} (h : TyP om ψ pi m D) :
    TyP om (j.toMonoidHom.compAddChar ψ) pi m (WeightDataMap j D) :=
  ⟨h.1, h.2.1.imp fun _ a => ⟨a.1, isP_weightDataMap j a.2⟩, fun x a b => isP_weightDataMap j (h.2.2 x a b)⟩

theorem simpleType_weightDataMap (j : Q →+* Om) {om} {ψ : AddChar ka Q} {pi m} {D : WeightData ka K Q (k + 1)} {v ω ω'} (h : TyS om ψ pi m D v ω) (e : ∀ a, j (ω a) = ω' a) (h1 : ω' ≠ 1) :
    TyS om (j.toMonoidHom.compAddChar ψ) pi m (WeightDataMap j D) v ω' := by
  obtain ⟨a, -, b, c, d, f, g, i⟩ := h
  exact ⟨a, h1, b, c, d, f, fun u p w q => by simp only [g u p w q, map_mul, map_pow, map_natCast, e], fun x a b => isP_weightDataMap j (i x a b)⟩

theorem exists_mulChar_lift_ne_one [IsAlgClosed Q] (j : Q →+* Om) {F : Type} [Field F] [Finite F] {ω : MulChar F Om} (h : ω ≠ 1) : ∃ ω₀ : MulChar F Q, ω₀ ≠ 1 ∧ ∀ a, j (ω₀ a) = ω a := by
  have : ∀ a, ∃ y, j y = ω a := fun a => by
    by_cases e : a = 0
    · exact ⟨0, by rw [e, map_zero, ω.map_nonunit not_isUnit_zero]⟩
    · obtain ⟨n, p, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Units.mk0 a e))
      refine exists_ringHom_eq_of_isIntegral j (IsIntegral.of_pow p ?_)
      rw [← map_pow, show a ^ n = 1 by simpa using congrArg Units.val q, map_one]; exact isIntegral_one
  choose f hf using this
  refine ⟨⟨⟨⟨f, j.injective (by simp [hf])⟩, fun a b => j.injective (by simp [hf])⟩, fun a e => j.injective ((hf a).trans (by simp [ω.map_nonunit e]))⟩, fun e => h ?_, hf⟩
  ext a
  rw [← hf, show f a = (1 : MulChar F Q) a from DFunLike.congr_fun e _]; simp

theorem exists_compatible_globalCharacterFrames [Finite ka] [CharZero Q] [IsAlgClosed Q] [CharZero Om] [IsAlgClosed Om] (j : Q →+* Om) (hWD : FunctionFieldLFunctionRoots.WeilDifferentialExists) (hF : B.IsFunField ka K) (T : Finset (P ka K)) :
    ∃ (gen K0 om : _) (ψ : AddChar ka Q) (pi : P ka K → Kˣ), IsGlobalCharacterFrame ka K Q gen K0 om ψ ∧ IsGlobalCharacterFrame ka K Om gen K0 om (j.toMonoidHom.compAddChar ψ) ∧ (∀ V, B.IsUnif V (pi V : K)) ∧ ∀ z ∈ T, K0 z = 0 := by
  obtain ⟨gen, K1, om1, hW1⟩ := hWD ka K hF
  obtain ⟨K0, om, hW, hK⟩ := FunctionFieldLFunctionRoots₂.weilDataMovable_holds ka K hF gen K1 om1 T hW1
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one ka Q
  choose t ht using hW.2.2.1
  exact ⟨gen, K0, om, ψ, fun V => Units.mk0 (t V) fun e => B.Voc_unif_ne_zero V (ht V) (by rw [e, map_zero]), ⟨‹_›, hF, ‹_›, ‹_›, hW, hψ⟩,
    ⟨‹_›, hF, ‹_›, ‹_›, hW, fun e => hψ (AddChar.ext _ _ fun a => j.injective (by simpa using DFunLike.congr_fun e a))⟩, ht, hK⟩

theorem satake_twist_twist₂ (A : Sat ka K Om) (c c' : Om) (V) : (A.tw c).tw c' V = A.tw (c' * c) V := by
  simp [Sat.tw, mul_pow, mul_assoc]

theorem trace_kr_eq_spectral_sum [Finite ka] [CharZero Om] [IsAlgClosed Om] (hS1 : S1) (hTW : TwistsShareCoefficient) (hF : B.IsFunField ka K) (hk : 1 ≤ k) {D : WeightData ka K Om k} (hD : D.IsValidWeightData) {S : ValuationSubringSet K} (hT : ∀ x, x ∈ D.T ↔ x.1 ∈ S)
    {sq : Om} (hs : sq ^ 2 = Nat.card ka) {Φ₀} (h0 : IsShiftedBaseKernel (one ka K) D 0 Φ₀) (t : Sat ka K Om → Om) (ht : t = fun A => trc (one ka K) (HeckeEigenspace (one ka K) D D.N sq A) (Rop (one ka K) D.N Φ₀)) :
    ∃ (n : ℕ) (A : Fin n → Sat ka K Om), (∀ i, Cusp k sq S (A i)) ∧ (∀ i i', (∀ V : P ka K, V.1 ∉ S → A i V = A i' V) → i = i') ∧
      (∀ A', t A' ≠ 0 → (∀ c, c ^ D.b = 1 → ∃ i, ∀ V : P ka K, V.1 ∉ S → A i V = A'.tw c V) ∧ ∀ i c, (∀ V : P ka K, V.1 ∉ S → A i V = A'.tw c V) → c ^ D.b = 1 ∧ t (A i) = t A' ∧
        ∀ r l, IsLegListOffPlaces (one ka K) D r l → (l.map (ev k sq (A i))).prod = (l.map (ev k sq A')).prod) ∧
      ∀ r l Φ, IsLegListOffPlaces (one ka K) D r l → IsShiftedBaseKernel (one ka K) D r Φ → trc (one ka K) (CuspFormSpan (one ka K) D D.N fun _ => True) (Rop (one ka K) D.N (kr l Φ)) = ∑ i, t (A i) * (l.map (ev k sq (A i))).prod := by
  subst ht
  have h1 := trivialExtension_ok hF
  obtain ⟨n, A, cu, a, b, c⟩ := hS1 ka K (one ka K) _ k h1 hk inferInstance D D.N hD (pb_one_self _) _ Φ₀ hs h0
  have nS : ∀ x : P ka K, D.N x = 0 ↔ x.1 ∉ S := fun x => by rw [weightData_level_eq_zero_iff hD, hT]
  simp only [nS] at a b
  refine ⟨n, A, fun i => cusp_mono₂ (S := Pl' D.N.support) (fun V ⟨z, hz, e⟩ => by
    by_contra h; exact Finsupp.mem_support_iff.1 hz ((nS z).2 (e ▸ h))) (cu i), b, fun A' c0 => ?_, c⟩
  have eA : HeckeEigenspace (one ka K) D D.N sq A' ≠ ⊥ := fun e => c0 (by
    beta_reduce; rw [e, trc]; split_ifs
    · rw [Subsingleton.elim (Exists.choose _) 0, map_zero]
    · rfl)
  have tw := fun c => hTW ka K (one ka K) _ k h1 hk inferInstance D D.N hD (pb_one_self _) sq c A' Φ₀ hs h0 eA
  refine ⟨fun c hc => ((a _).1 ((tw c).1.2 hc)).imp fun i h V hV => (h V hV).symm, fun i c h => ?_⟩
  have hc := (tw c).1.1 ((a _).2 ⟨i, fun V hV => (h V hV).symm⟩)
  refine ⟨hc, ?_, fun r l lg => ?_⟩
  · beta_reduce
    rw [es_congr_of_eq_off_support (one ka K) D D.N sq fun V hV => h V ((nS V).1 hV), (tw c).2 hc]
  · rw [prod_ev_twist sq (fun e => by rw [e, zero_pow (period_pos₂ h1 hk hD).ne'] at hc; exact zero_ne_one hc) A' (A i) l fun u hu => h _ fun e => (lg.2 u hu).2 _ ((hT _).2 e) rfl,
      show dl l = _ from lg.1, _root_.zpow_mul, _root_.zpow_natCast, hc, _root_.one_zpow, one_mul]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
