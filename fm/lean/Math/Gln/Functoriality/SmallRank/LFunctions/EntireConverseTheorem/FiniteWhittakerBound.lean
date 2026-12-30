import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalGauges
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.WhittakerGauges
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
    IsLocalCentralCharacter (rho D.φ v) (lch D.ω v) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
theorem mem_whittaker_model_of_pure (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    W v ∈ Wh (rho D.φ v.1) (ψv v.1) := by
  have := (hl.2 v.1 v.2).2.2.2.2
  rw [← this]; exact hW.1 v
theorem exists_whittaker_functional_outside (hl : LF D) (v) (hv : v ∉ D.S) : ∃ Λ, WhittakerFunctionalData (rho D.φ v).π (ψv v) Λ :=
  LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (F := k) (v := v) (ψ := ψv v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).2 (hl.2 v hv).1 (hl.2 v hv).2.1
theorem ω_nrm (D : Dat k n) (v) (z) : ‖(lch D.ω v z : ℂ)‖ = 1 := by
  rw [BaseChangeAndInduction.localCharacter_apply]; exact D.uh _
theorem nrm (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    ‖W v (u * g)‖ = ‖W v g‖ := by
  obtain ⟨Λ, Sw⟩ := exists_whittaker_functional_outside hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittaker_model_of_pure hl hW v)
  rw [hy]; exact norm_whittaker_unipotent_mul Sw y u hu g
theorem whittaker_unipotent_mul_of_pure (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    W v (u * g) = ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 (supA u.val) : Circle) : ℂ) * W v g := by
  obtain ⟨Λ, Sw⟩ := exists_whittaker_functional_outside hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittaker_model_of_pure hl hW v)
  rw [hy, Sw.uni hu]
  have : ψv v.1 = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 := UnitaryLift.PsiM.std_eq (ptV k v.1)
  rw [this]
theorem local_whittaker_bound_outside (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (W v) g := by
  obtain ⟨Λ, Sw⟩ := exists_whittaker_functional_outside hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittaker_model_of_pure hl hW v)
  rw [hy]
  exact loc_gen Sw (hl.2 v.1 v.2).2.2.2.1 (ω_nrm D v.1) y
theorem loc_good (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (hs : SymplecticTransfer.IsNormalizedSphericalGL (W v))
    (hu : SymplecticTransfer.Unram v.1 (ψv v.1)) {b : ℝ} (hb : ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) {A : ℕ}
    (hA : (n + 1) * SphericalGaugeExponent n b ≤ A) : GaugeBoundOnTorusTimesIntegral A 0 1 (W v) := by
  obtain ⟨Λ, Sw⟩ := exists_whittaker_functional_outside hl v.1 v.2
  obtain ⟨g, -, sp, cc, -⟩ := hl.2 v.1 v.2
  exact loc_sph g Sw cc (ω_nrm D v.1) sp hb hu (mem_whittaker_model_of_pure hl hW v) hs hA
def φW (L : D.L) (b : Bool) (W : LocalFunctionFamily₃ D.S (n + 1)) (v : AutomorphicTensorProduct.Pl k) : LocalGL₆ (n + 1) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else W ⟨v, h⟩
theorem φW_S (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∈ D.S) : φW L b W v = (L v).w b := dif_pos h
theorem φW_N (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∉ D.S) : φW L b W v = W ⟨v, h⟩ := dif_neg h
def fL (L : D.L) (b : Bool) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a : GLFiniteAdeles k (n + 1)) : ℂ := ξ a * ∏ u ∈ D.S, (L u).w b (cp u a)
theorem finiteWhittaker_pure_eq_finprod (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) :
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
  choose Av hAv using fun v : SymplecticTransfer.Pf k D.S => local_whittaker_bound_outside hl hW v
  refine ⟨(n + 1) * SphericalGaugeExponent n b₀ + ∑ v ∈ T, Av v, fun A hA => ?_⟩
  have h1 : (n + 1) * SphericalGaugeExponent n b₀ ≤ A := le_trans (Nat.le_add_right _ _) hA
  have h2 : ∀ v ∈ T, Av v ≤ A := fun v hv =>
    le_trans (Finset.single_le_sum (f := Av) (fun _ _ => Nat.zero_le _) hv) (le_trans (Nat.le_add_left _ _) hA)
  rw [finiteWhittaker_pure_eq_finprod L b hW]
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
theorem finiteWhittaker_add (L : D.L) (b) (x y) : fL L b (x + y) = fL L b x + fL L b y := funext fun a => by simp [fL, add_mul]
theorem finiteWhittaker_smul (L : D.L) (b) (c : ℂ) (x) : fL L b (c • x) = c • fL L b x := funext fun a => by simp [fL, mul_assoc]
theorem finiteWhittaker_zero (L : D.L) (b) : fL L b 0 = 0 := funext fun a => by simp [fL]
theorem finiteWhittaker_gauge_bound (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ) :=
  Pif_ind (p := fun ξ => ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ)) (fun W hW => pure_fg hl L b hW)
    ⟨0, fun A _ => by rw [finiteWhittaker_zero]; exact HasFiniteGauge.zero A⟩
    (fun x _ y _ ⟨a, ha⟩ ⟨c, hc⟩ => ⟨max a c, fun A hA => by
      rw [finiteWhittaker_add]; exact (ha A (le_trans (le_max_left _ _) hA)).add (hc A (le_trans (le_max_right _ _) hA))⟩)
    (fun c x _ ⟨a, ha⟩ => ⟨a, fun A hA => by rw [finiteWhittaker_smul]; exact (ha A hA).smul c⟩) hξ
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.WhittakerGauges
