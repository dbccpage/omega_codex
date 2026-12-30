import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.LocalData
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalGauges
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.GaugeEstimates
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (WhittakerFunctionalData Wf)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
def LF (D : Dat k n) : Prop := LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (ccM ((D.φ.D v).bind supp)) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
theorem pure_component_mem_whittakerSpace (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    W v ∈ Wh (rho D.φ v.1) (ψv v.1) := by
  have := (hl.2 v.1 v.2).2.2.2.2
  rw [← this]; exact hW.1 v
theorem exists_whittakerFunctional_of_notMem (hl : LF D) (v) (hv : v ∉ D.S) : ∃ Λ, WhittakerFunctionalData (rho D.φ v).π (ψv v) Λ :=
  LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (F := k) (v := v) (ψ := ψv v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).2 (hl.2 v hv).1 (hl.2 v hv).2.1
theorem ω_nrm (D : Dat k n) (v) (hv : v ∉ D.S) (z) : ‖(ccM ((D.φ.D v).bind supp) z : ℂ)‖ = 1 :=
  (D.loc v hv).2 z
theorem nrm (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    ‖W v (u * g)‖ = ‖W v g‖ := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_component_mem_whittakerSpace hl hW v)
  rw [hy]; exact norm_whittaker_unipotent_mul Sw y u hu g
theorem pure_component_unipotent_equivariant (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    W v (u * g) = ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 (supA u.val) : Circle) : ℂ) * W v g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_component_mem_whittakerSpace hl hW v)
  rw [hy, Sw.uni hu]
  have : ψv v.1 = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 := UnitaryLift.PsiM.std_eq (ptV k v.1)
  rw [this]
theorem local_gauge_bound_of_pure (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (W v) g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_component_mem_whittakerSpace hl hW v)
  rw [hy]
  exact loc_gen Sw (hl.2 v.1 v.2).2.2.2.1 (ω_nrm D v.1 v.2) y
theorem loc_good (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (hs : SymplecticTransfer.IsNormalizedSphericalGL (W v))
    (hu : SymplecticTransfer.Unram v.1 (ψv v.1)) {b : ℝ} (hb : ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) {A : ℕ}
    (hA : (n + 1) * SphericalGaugeExponent n b ≤ A) : GaugeBoundOnTorusTimesIntegral A 0 1 (W v) := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem hl v.1 v.2
  obtain ⟨g, -, sp, cc, -⟩ := hl.2 v.1 v.2
  exact loc_sph g Sw cc (ω_nrm D v.1 v.2) sp hb hu (pure_component_mem_whittakerSpace hl hW v) hs hA
def φW (L : D.L) (b : Bool) (W : LocalFunctionFamily₃ D.S (n + 1)) (v : AutomorphicTensorProduct.Pl k) : LocalGL₆ (n + 1) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else W ⟨v, h⟩
theorem φW_S (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∈ D.S) : φW L b W v = (L v).w b := dif_pos h
theorem φW_N (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∉ D.S) : φW L b W v = W ⟨v, h⟩ := dif_neg h
def fL (L : D.L) (b : Bool) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a : GLFiniteAdeles k (n + 1)) : ℂ := ξ a * ∏ u ∈ D.S, (L u).w b (cp u a)
theorem finiteWhittaker_pure_eq_finprod₂ (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) :
    fL L b (productOutside W) = fun a => ∏ᶠ v, φW L b W v (cp v a) := funext fun a => by
  have fin : (Function.mulSupport fun v => φW L b W v (cp v a)).Finite := by
    refine (((finite_mulSupport_local_factors hW.2 a).image Subtype.val).union D.S.finite_toSet).subset fun v hv => ?_
    by_cases h : v ∈ D.S
    · exact Or.inr h
    · refine Or.inl ⟨⟨v, h⟩, ?_, rfl⟩
      show W ⟨v, h⟩ (cp v a) ≠ 1
      have : φW L b W v (cp v a) ≠ 1 := hv
      rwa [φW_N L b W h] at this
  rw [finprod_split D.S fin, fL, productOutside_def]
  congr 1
  · exact finprod_congr fun v => by rw [φW_N L b W v.2]
  · exact Finset.prod_congr rfl fun u hu => by rw [φW_S L b W hu]
theorem pure_fg (hl : LF D) (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b (productOutside W)) := by
  obtain ⟨b₀, hb⟩ := D.φ.unr
  have good : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) :=
    hW.2.and (Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb))
  let T : Finset (SymplecticTransfer.Pf k D.S) := (eventually_cofinite.1 good).toFinset
  have gv : ∀ v, v ∉ T → SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) := fun v h => by
    by_contra e; exact h ((eventually_cofinite.1 good).mem_toFinset.2 e)
  choose Av hAv using fun v : SymplecticTransfer.Pf k D.S => local_gauge_bound_of_pure hl hW v
  refine ⟨(n + 1) * SphericalGaugeExponent n b₀ + ∑ v ∈ T, Av v, fun A hA => ?_⟩
  have h1 : (n + 1) * SphericalGaugeExponent n b₀ ≤ A := le_trans (Nat.le_add_right _ _) hA
  have h2 : ∀ v ∈ T, Av v ≤ A := fun v hv =>
    le_trans (Finset.single_le_sum (f := Av) (fun _ _ => Nat.zero_le _) hv) (le_trans (Nat.le_add_left _ _) hA)
  rw [finiteWhittaker_pure_eq_finprod₂ L b hW]
  refine fg_prod _ A ?_ fun v g => ?_
  · have : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, v ∉ (T.image Subtype.val ∪ D.S) :=
      (Finset.finite_toSet _).eventually_cofinite_notMem
    filter_upwards [this] with v hv
    have hS : v ∉ D.S := fun h => hv (Finset.mem_union_right _ h)
    have hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∉ T := fun h => hv (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h, rfl⟩))
    obtain ⟨s, u, bb⟩ := gv _ hT
    rw [φW_N L b W hS]
    exact ⟨s, loc_good hl hW _ s u bb h1⟩
  · by_cases hS : v ∈ D.S
    · rw [φW_S L b W hS]; exact exists_localGaugeBoundAt_ramified (L v) b A g
    · rw [φW_N L b W hS]
      by_cases hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∈ T
      · exact hAv _ A (h2 _ hT) g
      · obtain ⟨s, u, bb⟩ := gv _ hT
        exact exists_LH_of_LK (nrm hl hW _) (loc_good hl hW _ s u bb h1) zero_le_one g
theorem finiteWhittaker_add₂ (L : D.L) (b) (x y) : fL L b (x + y) = fL L b x + fL L b y := funext fun a => by simp [fL, add_mul]
theorem finiteWhittaker_smul₂ (L : D.L) (b) (c : ℂ) (x) : fL L b (c • x) = c • fL L b x := funext fun a => by simp [fL, mul_assoc]
theorem finiteWhittaker_zero₂ (L : D.L) (b) : fL L b 0 = 0 := funext fun a => by simp [fL]
theorem finiteWhittaker_gauge_bound₂ (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ) :=
  Pif_ind (p := fun ξ => ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ)) (fun W hW => pure_fg hl L b hW)
    ⟨0, fun A _ => by rw [finiteWhittaker_zero₂]; exact HasFiniteGauge.zero A⟩
    (fun x _ y _ ⟨a, ha⟩ ⟨c, hc⟩ => ⟨max a c, fun A hA => by
      rw [finiteWhittaker_add₂]; exact (ha A (le_trans (le_max_left _ _) hA)).add (hc A (le_trans (le_max_right _ _) hA))⟩)
    (fun c x _ ⟨a, ha⟩ => ⟨a, fun A hA => by rw [finiteWhittaker_smul₂]; exact (ha A hA).smul c⟩) hξ
end SolubleTowers.UnitaryConverse.GaugeEstimates
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
namespace GaugeEstimates
open UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter χK finiteAdeleAddChar psi)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth UniT supA)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
theorem fs_prod (L : D.L) (b) (T : Finset (AutomorphicTensorProduct.Pl k)) : FSmooth fun a : GLFiniteAdeles k (n + 1) => ∏ u ∈ T, (L u).w b (cp u a) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (SymplecticTransfer.FSmooth.zero (H := GLFiniteAdeles k (n + 1)) (X := ℂ)).comp (fun _ => (1 : ℂ))
  | insert v T hv ih =>
    have := fs_mul (fs_w ((L v).sm b)) ih
    simp only [Finset.prod_insert hv]
    exact this
theorem finiteWhittaker_smooth₂ (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : FSmooth (fL L b ξ) :=
  fs_mul (fsmooth_Pif hl.1 hξ) (fs_prod L b D.S)
theorem whittaker_unipotent_mul_of_mem (hl : LF D) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    ξ (u * g) = ph D.S (supA u.val) * ξ g := by
  refine Pif_ind (p := fun ξ => ξ (u * g) = ph D.S (supA u.val) * ξ g) (fun W hW => ?_) (by simp)
    (fun x _ y _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c x _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
  have f1 : (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => pv (supA u.val) v.1).Finite :=
    (finite_mulSupport_localAddChar _).preimage Subtype.val_injective.injOn
  rw [productOutside_def, productOutside_def, ph, ← finprod_mul_distrib f1 (finite_mulSupport_local_factors hW.2 g)]
  refine finprod_congr fun v => ?_
  rw [map_mul, pure_component_unipotent_equivariant hl hW v _ (uniT_cp₂ hu v.1), superdiagonalSum_localComponent]; rfl
theorem finiteWhittaker_unipotent_mul (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    fL L b ξ (u * g) = ((finiteAdeleAddChar (supA u.val) : Circle) : ℂ) * fL L b ξ g := by
  have e : ∏ w ∈ D.S, (L w).w b (cp w (u * g)) = (∏ w ∈ D.S, pv (supA u.val) w) * ∏ w ∈ D.S, (L w).w b (cp w g) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_mul, (L w).wh b _ (uniT_cp₂ hu w), superdiagonalSum_localComponent]; rfl
  rw [fL, fL, whittaker_unipotent_mul_of_mem hl hξ hu, e, finiteAddChar_eq_finprod, finprod_split D.S (finite_mulSupport_localAddChar _), ph]
  ring
theorem globalWhittakerProduct_apply (L : D.L) (b W ξ) (g : G k (n + 1)) : GlobalWhittakerProduct L b W ξ g = W g.1 * fL L b ξ g.2 := by
  rw [GlobalWhittakerProduct, fL, mul_assoc]
theorem gauge_globalWhittakerProduct (hl : LF D) (L : D.L) {W} (hW : W ∈ D.𝒲) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b) : IsGaugeBounded true (GlobalWhittakerProduct L b W ξ) := by
  have hs := finiteWhittaker_smooth₂ hl L b hξ
  refine ⟨?_, fun u hu g => ?_, ?_, ?_⟩
  · have : GlobalWhittakerProduct L b W ξ = fun g => W g.1 * fL L b ξ g.2 := funext (globalWhittakerProduct_apply L b W ξ)
    rw [this]
    exact ((D.fam.cont W hW).comp continuous_fst).mul (hs.isLocallyConstant.continuous.comp continuous_snd)
  · obtain ⟨h1, h2⟩ := uni_parts hu
    rw [globalWhittakerProduct_apply, globalWhittakerProduct_apply, Prod.fst_mul, Prod.snd_mul, D.fam.wh W hW _ h1, finiteWhittaker_unipotent_mul hl L b hξ h2]
    have : RankinSelbergTheory.χb k true (supA (jG u).val) = genericUnipotentCharacter u.1 * finiteAdeleAddChar (supA u.2.val) := chi_split u
    rw [this, RankinSelbergTheory.cb, if_pos rfl]
    ring
  · refine ⟨SymplecticTransfer.stab (fL L b ξ), SymplecticTransfer.iff_stab.1 hs, fun u hu g => ?_⟩
    rw [globalWhittakerProduct_apply, globalWhittakerProduct_apply, Prod.fst_mul, Prod.snd_mul]
    have := congrFun hu g.2
    rw [rightTranslate_apply₂] at this
    simp only [mul_one]
    rw [this]
  · obtain ⟨A₁, hA₁⟩ := D.fam.bd W hW
    obtain ⟨A₀, hF⟩ := finiteWhittaker_gauge_bound₂ hl L b hξ
    refine ⟨max A₁ A₀, fun Ω hΩ => ?_⟩
    obtain ⟨Lf, Cf, p, c0, hf⟩ := fg_cpt hs (hF _ (le_max_right _ _)) hΩ
    refine ⟨Lf, p, fun M => ?_⟩
    obtain ⟨C, B, h⟩ := hA₁ (M + (max A₁ A₀ - A₁))
    refine ⟨C * Cf, B, fun t g ht hd hg e => ?_⟩
    rw [globalWhittakerProduct_apply, Prod.fst_mul, Prod.snd_mul] at e
    obtain ⟨m1, m2⟩ := hf t.2 hd g.2 hg (right_ne_zero_of_mul e)
    refine ⟨m1, ?_⟩
    have l1 := h t.1 g.1 ht
    have l2 : ‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 ≤ C * hI (K := k) g ^ B :=
      (mul_le_mul_of_nonneg_left (gauge_le_gauge_of_le (le_max_left _ _) M t.1) (norm_nonneg _)).trans l1
    rw [globalWhittakerProduct_apply, Prod.fst_mul, Prod.snd_mul, norm_mul]
    have X : 0 ≤ (∏ i, af (rtF t.2 i)) ^ max A₁ A₀ := pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_af _) _
    calc ‖W (t.1 * g.1)‖ * ‖fL L b ξ (t.2 * g.2)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀
        = (‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1) * (‖fL L b ξ (t.2 * g.2)‖ * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀) := by ring
      _ ≤ (C * hI (K := k) g ^ B) * Cf := mul_le_mul l2 m2 (mul_nonneg (norm_nonneg _) X)
          ((mul_nonneg (norm_nonneg _) (gauge_nonneg₂ _ _ _)).trans l2)
      _ = C * Cf * hI (K := k) g ^ B := by ring
end GaugeEstimates
theorem whittakerGaugeReduction_holds : WhittakerGaugeReduction₃ := fun hLF hIn k _ n D L W hW ξ hξ b => by
  have hl : GaugeEstimates.LF D := hLF hIn k n D
  have h := GaugeEstimates.gauge_globalWhittakerProduct hl L hW hξ b
  exact ⟨h, LocalGauges.isGaugeBounded_dualWhittaker h⟩
end SolubleTowers.UnitaryConverse
end
end
