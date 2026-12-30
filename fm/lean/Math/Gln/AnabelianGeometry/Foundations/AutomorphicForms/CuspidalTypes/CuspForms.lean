import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.ResidueClasses
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerTranslate
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.IndicatorFourierTransform
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem mem_kx_of_entries_mem_of_det {V : P ka K} {g : GL (Fin k) K} (h : ∀ a b, g.val a b ∈ V.1) (d : V.1.valuation g.val.det = 1) : g ∈ Kx k V := by
  obtain ⟨Y, hY⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices (V := V) (y := g.val) fun a b => (V.1.valuation_le_one_iff _).2 (h a b)
  have : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).2 ((V.1.valuation_eq_one_iff _).2 (by rw [← hY, ← RingHom.map_det] at d; exact d))
  exact ⟨this.unit, Units.ext hY⟩

theorem finite_places_valuation_ne_one₂ (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {f : K} (hf : f ≠ 0) : {V : P ka K | V.1.valuation f ≠ 1}.Finite := by
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 f hf
  refine E.hasFiniteSupport.subset fun V hV h0 => ?_
  obtain ⟨t, ht⟩ := hB.1 V
  exact hV (by rw [hE V t ht, h0, zpow_zero])

theorem affineSimpleCoord_in (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (f : K) : ∀ᶠ V : P ka K in Filter.cofinite, f ∈ V.1 := by
  by_cases hf : f = 0
  · simp [hf]
  · filter_upwards [(Filter.eventually_cofinite (p := fun V : P ka K => V.1.valuation f = 1)).2 (finite_places_valuation_ne_one₂ hB hf)] with V h
    exact (V.1.valuation_le_one_iff _).1 h.le

theorem eventually_mem_of_mem_rrAA (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {a : P ka K → K} (ha : a ∈ PadicSections.K.RepartitionSpace ka K) : ∀ᶠ V : P ka K in Filter.cofinite, a V ∈ V.1 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨E, hE⟩ := Set.mem_iUnion.1 h
    refine E.hasFiniteSupport.subset fun V hV h0 => ?_
    obtain ⟨t, ht⟩ := hB.1 V
    exact hV ((V.1.valuation_le_one_iff _).1 (by simpa [h0] using hE V t ht))
  | zero => simp
  | add a b _ _ h h' => filter_upwards [h, h'] with V h h' using add_mem h h'
  | smul c a _ h => filter_upwards [affineSimpleCoord_in hB c, h] with V h h' using mul_mem h h'

theorem affineSimpleCoord_isAdelicFamily {g : Fam ka K k} (h : ∀ a b, ∀ᶠ V : P ka K in Filter.cofinite, (g V).val a b ∈ V.1)
    (d : ∀ᶠ V : P ka K in Filter.cofinite, V.1.valuation (g V).val.det = 1) : IsAdelicFamily g := by
  have : ∀ᶠ V : P ka K in Filter.cofinite, g V ∈ Kx k V := by
    filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 (h a), d] with V h d using mem_kx_of_entries_mem_of_det h d
  exact this

theorem affineSimpleCoord_cst (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (γ : GL (Fin k) K) : IsAdelicFamily (cst γ : Fam ka K k) ∧ IsDeg (cst γ : Fam ka K k) 0 := by
  refine ⟨affineSimpleCoord_isAdelicFamily (fun a b => affineSimpleCoord_in hB (γ.val a b)) (finite_places_valuation_ne_one₂ hB γ.det_ne_zero), ?_⟩
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 _ γ.det_ne_zero
  exact ⟨E, hB.2.2.2.2.2.1 _ E γ.det_ne_zero hE, hE⟩

theorem isDeg_dg_of_ad (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) : IsDeg g (dg g) := by
  obtain ⟨E, hE⟩ := hB.2.2.2.2.2.2.2.2 ⟨_, detFamily_mem_ideles hg⟩
  exact epsilon_spec (p := IsDeg g) ⟨_, E, rfl, hE⟩

theorem deg_eq_of_isDeg (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g : Fam ka K k} {d} (hd : IsDeg g d) : dg g = d := by
  obtain ⟨E', h, hE'⟩ : IsDeg g (dg g) := epsilon_spec (p := IsDeg g) ⟨_, hd⟩
  obtain ⟨E, rfl, hE⟩ := hd
  rw [← h]
  congr 1
  ext V
  obtain ⟨t, ht⟩ := hB.1 V
  exact zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.ne ((hE' V t ht).symm.trans (hE V t ht))

theorem deg_mul_of_isDeg (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g h : Fam ka K k} (hg : IsAdelicFamily g) {d} (hd : IsDeg h d) : dg (g * h) = dg g + d ∧ dg (h * g) = dg g + d :=
  ⟨deg_eq_of_isDeg hB (isDeg_mul_add₂ (isDeg_dg_of_ad hB hg) hd), add_comm d _ ▸ deg_eq_of_isDeg hB (isDeg_mul_add₂ hd (isDeg_dg_of_ad hB hg))⟩

theorem affineSimpleCoord_congr (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {N} {φ φ' : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (e : ∀ g, IsAdelicFamily g → φ' g = φ g) : IsCuspFormWithoutCentralCharacter N φ' := by
  refine ⟨h.1, fun g hg γ => by rw [e _ hg, e _ (ad_mul (affineSimpleCoord_cst hB γ).1 hg), h.2.1 g hg], fun g u hg hu => by
    rw [e _ hg, e _ (ad_mul hg (isAdelicFamily_of_KN hu)), h.2.2.1 g u hg hu], fun j h1 h2 g hg => ?_⟩
  obtain ⟨D₀, H⟩ := h.2.2.2 j h1 h2 g hg
  refine ⟨D₀, fun D hD R hR nu hnu => (Finset.sum_congr rfl fun u _ => e _ (ad_mul (affineSimpleCoord_isAdelicFamily (fun a b => ?_) ?_) hg)).trans (H D hD R hR nu hnu)⟩
  · filter_upwards [eventually_mem_of_mem_rrAA hB (hR.1 _ (u (a, b)).2)] with V hV
    rw [hnu u V a b]
    split_ifs
    exacts [one_mem _, hV, zero_mem _]
  · simp [det_eq_one_of_un (hnu u)]

theorem affineSimpleCoord_prod {φ : Fam ka K k → Om} {T : Finset (P ka K)} {H : P ka K → GL (Fin k) K → Prop} {χ : P ka K → GL (Fin k) K → Om}
    (h0 : ∀ g h : Fam ka K k, IsAdelicFamily g → (∀ V, h V ∈ Kx k V) → (∀ V ∈ T, h V = 1) → φ (g * h) = φ g)
    (h1 : ∀ x ∈ T, ∀ g, IsAdelicFamily g → ∀ h, H x h → φ (g * Pi.mulSingle x h) = χ x h * φ g) {g h : Fam ka K k} (hg : IsAdelicFamily g)
    (hK : ∀ V, h V ∈ Kx k V) (hH : ∀ V ∈ T, H V (h V)) : φ (g * h) = (∏ x ∈ T, χ x (h x)) * φ g := by
  have key : ∀ S : Finset (P ka K), S ⊆ T → φ (g * fun V => if V ∈ T ∧ V ∉ S then 1 else h V) = (∏ x ∈ S, χ x (h x)) * φ g := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty, one_mul]
      exact h0 g _ hg (fun V => by split_ifs; exacts [one_mem _, hK V]) fun V hV => by simp [hV]
    | insert x S hx ih =>
      intro hs
      obtain ⟨a, b⟩ := Finset.insert_subset_iff.1 hs
      rw [Finset.prod_insert hx, mul_assoc, ← ih b, ← h1 x a _ (ad_mul hg (ad_of_forall_mem_Kx fun V => by split_ifs; exacts [one_mem _, hK V])) _ (hH x a), mul_assoc]
      congr 2
      funext V
      by_cases e : V = x
      · subst e; simp [a, hx]
      · simp [e]
  simpa using key T le_rfl

theorem isFiniteOrderCuspForm_of_central_invariant (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : ∀ V, B.IsUnif V (pi V : K)) {N} (h : IsCuspFormWithoutCentralCharacter N φ) {z : P ka K} {t : Kˣ} (ht : B.IsUnif z (t : K)) {M : ℕ} (hM : 1 ≤ M)
    (h0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0) (hz : ∀ g, φ (CentralElementAtPlace z t M * g) = φ g) : IsFiniteOrderCuspForm N φ := by
  have := fr.1
  have hB := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  have hf := finite_quotient_raySubgroup (Function.update pi z t) (fun V => by by_cases e : V = z; (subst e; simpa using ht); simpa [e] using un V) z (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K fr.2.1) hB N h.1
  let S : Subgroup (Fam ka K (k + 1)) := ⟨⟨⟨{c | ∀ g, φ (c * g) = φ g}, fun {a b} ha hb g => by rw [mul_assoc, ha, hb]⟩, fun g => by rw [one_mul]⟩,
    fun {a} ha g => by rw [← ha, mul_inv_cancel_left]⟩
  have mem : ∀ c, IsAdelicFamily c → (∀ g, IsAdelicFamily g → φ (c * g) = φ g) → c ∈ S := fun c hc H g => by
    by_cases hg : IsAdelicFamily g
    · exact H g hg
    · rw [h0 g hg, h0 _ fun e => hg (by simpa using ad_mul (ad_inv hc) e)]
  let F : FunctionFieldLFunctionRoots.Ide ka K →* Fam ka K (k + 1) := ((ScalarMatrixHomGL (k + 1) K).compLeft _).comp (FunctionFieldLFunctionRoots.Ide ka K).subtype
  have le : RaySubgroup (Function.update pi z t) z N ≤ (S.comap F).comap (powMonoidHom M) := by
    refine sup_le (le_trans (b := S.comap F) (sup_le ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)) fun x hx => (S.comap F).pow_mem hx M) (Subgroup.zpowers_le_of_mem ?_)
    · rintro x ⟨a, ha⟩
      have e : F x = cst (ScalarMatrixHomGL (k + 1) K a) := funext fun V => congrArg (ScalarMatrixHomGL (k + 1) K) (ha V)
      show F x ∈ S
      rw [e]
      exact mem _ (affineSimpleCoord_cst hB _).1 fun g hg => h.2.1 g hg _
    · rintro x ⟨h1, h2⟩
      have e : ∀ V, (F x V).val = diagonal fun _ => (x.1 V : K) := fun V => rfl
      have kn : IsInPrincipalCongruenceLevel N (F x) := fun V => by
        have h1 : V.1.valuation (x.1 V : K) = 1 := h1 V
        refine ⟨mem_kx_of_entries_mem_of_det (fun a b => ?_) (by simp [e, h1]), fun t ht a b => ?_⟩
        · rw [← V.1.valuation_le_one_iff, e, diagonal_apply]
          split_ifs <;> simp [h1]
        · rw [e, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
          split_ifs
          · exact h2 V t ht
          · simp
      refine mem _ (isAdelicFamily_of_KN kn) fun g hg => ?_
      rw [← h.2.2.1 g _ hg kn]
      exact congrArg φ (funext fun V => scalarMatrixHom_mul_comm _ _)
    · have e : F (FunctionFieldLFunctionRoots.piE (Function.update pi z t) (Finsupp.single z 1) ^ M) = CentralElementAtPlace z t M := funext fun V => by
        show ScalarMatrixHomGL (k + 1) K ((Function.update pi z t V ^ (Finsupp.single z (1 : ℤ) V)) ^ M) = _
        by_cases e : V = z
        · subst e; simp [CentralElementAtPlace]
        · simp [CentralElementAtPlace, e, Finsupp.single_eq_of_ne e]
      show F (_ ^ M) ∈ S
      rw [e]
      exact hz
  refine ⟨h.1, h.2.1, h.2.2.1, ⟨(RaySubgroup (Function.update pi z t) z N).index * M, Nat.mul_pos Nat.card_pos hM, fun g c _ hc hcc => ?_⟩, h.2.2.2⟩
  have : ∀ V, ∃ a, ScalarMatrixHomGL (k + 1) K a = c V := fun V => by
    have : c V ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun y => congrFun (Subgroup.mem_center_iff.1 hcc fun _ => y) V
    rw [GeneralLinearGroup.center_eq_range_scalar] at this
    exact this
  choose a ha using this
  have ai : a ∈ FunctionFieldLFunctionRoots.Ide ka K := Set.Finite.subset hc fun V hV H => hV (by
    have := valuation_det_eq_one_of_mem_Kx H
    rw [← ha, show (ScalarMatrixHomGL (k + 1) K (a V)).val = diagonal fun _ => (a V : K) from rfl] at this
    simpa using this)
  have := le (Subgroup.pow_index_mem _ ⟨a, ai⟩)
  rw [← show F ⟨a, ai⟩ = c from funext ha, ← map_pow, pow_mul]
  exact this g
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
