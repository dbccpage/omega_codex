import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart03
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergReduction
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {U V W : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso U V) (g : LocalCorrespondence.WD.Iso V W) :
    LocalCorrespondence.WD.Iso U W := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨Y, hN', hρ'⟩ := g
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hN', Matrix.mul_assoc, hN, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hρ', Matrix.mul_assoc, hρ w, Matrix.mul_assoc]

theorem ofForm_tr {F : Type} [Field F] [NumberField F] {r₀ r : LocalCorrespondence.Rec}
    (hU : ∀ x n σ, LocalCorrespondence.WD.Iso (r x n σ) (r₀ x n σ)) {f : RamanujanSelberg.Form F} {φ : ArtinGalois.Par.Fam F}
    (h : ArtinGalois.Par.OfForm r₀ f φ) : ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨hn, π, ψ, hRep, ⟨hFin, hAt⟩, hX⟩ := h
  refine ⟨hn, π, ψ, hRep, ⟨fun v => ?_, hAt⟩, hX⟩
  obtain ⟨σ, hl, hi⟩ := hFin v
  exact ⟨σ, hl, iso_trans (hU _ _ σ) hi⟩

theorem isRankinSelbergFamily_transfer {F : Type} [Field F] [NumberField F] {r₀ r : LocalCorrespondence.Rec}
    (hU : ∀ x n σ, LocalCorrespondence.WD.Iso (r x n σ) (r₀ x n σ)) {f g : RamanujanSelberg.Form F} {η : ArtinGalois.Par.Fam F}
    (h : ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r₀ f g η) : ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η := by
  obtain ⟨φ, ψ, ψ', h1, h2, h3, h4⟩ := h
  exact ⟨φ, ψ, ψ', ofForm_tr hU h1, ofForm_tr hU h2, h3, h4⟩

theorem eq_at {f1 f2 : ℂ → ℂ} {z₀ : ℂ} (hz : z₀.re = 0) (h1 : ContinuousAt f1 z₀) (h2 : ContinuousAt f2 z₀)
    (h : ∀ z : ℂ, 0 < z.re → f1 z = f2 z) : f1 z₀ = f2 z₀ := by
  have hne : (𝓝[{z : ℂ | 0 < z.re}] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_re]
    exact le_of_eq hz.symm
  exact tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
    ((h2.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall (s := {z : ℂ | 0 < z.re}) fun z hz => (h z hz).symm))

theorem ge_at {f : ℂ → ℝ} {z₀ : ℂ} (hz : z₀.re = 0) (h1 : ContinuousAt f z₀) (c : ℝ)
    (h : ∀ z : ℂ, 0 < z.re → c ≤ f z) : c ≤ f z₀ := by
  have hne : (𝓝[{z : ℂ | 0 < z.re}] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_re]
    exact le_of_eq hz.symm
  exact ge_of_tendsto (h1.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := {z : ℂ | 0 < z.re}) fun z hz => h z hz)

theorem core {B : Base} (S : Finset B.V) (π π' : B.Form) (hr : 1 ≤ B.rank π) (g Q E : ℂ → ℂ) (M : ℝ)
    (hg : Differentiable ℂ g) (hgD : ∀ z : ℂ, 0 < z.re →
      g z = (if π = π' then z else 1) * D (sh (off S (B.dat π)) z) (st (off S (B.dat π'))))
    (hQc : ∀ t : ℝ, ContinuousAt Q (t * I)) (hQb : ∀ z : ℂ, 0 ≤ z.re → ‖Q z‖⁻¹ ≤ M)
    (hDD : ∀ z : ℂ, 0 ≤ z.re → DDc B S π π' z = Q z * E (1 + z) * (if π = π' then (z + 1)⁻¹ else 1)) :
    0 < M ∧ ∀ t : ℝ, M⁻¹ * ‖E (1 + t * I)‖ ≤ ‖g (t * I)‖ := by
  have hx0 : -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hx : ∀ z : ℂ, -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < z.re → z + 1 ≠ 0 := by
    intro z hz h0
    have h1 : (1 : ℝ) ≤ (max (B.rank π) (B.rank π') : ℝ) := by
      have : 1 ≤ max (B.rank π) (B.rank π') := le_max_of_le_left hr
      exact_mod_cast this
    have h2 : -1 ≤ -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z / (z + 1) else 1) *
        D (sh (off S (B.dat π)) z) (st (off S (B.dat π'))) := by
    refine ⟨fun z => (if π = π' then (z + 1)⁻¹ else 1) * g z, fun z hz => ?_, fun z hz => ?_⟩
    · have hz1 := hx z hz
      by_cases hpp : π = π'
      · simp only [hpp, if_true]
        exact ((analyticAt_id.add analyticAt_const).inv hz1).mul (hg.analyticAt z)
      · simp only [hpp, if_false]
        exact analyticAt_const.mul (hg.analyticAt z)
    · have hz1 : z + 1 ≠ 0 := hx z (lt_trans hx0 hz)
      simp only
      rw [hgD z hz]
      by_cases hpp : π = π'
      · simp only [hpp, if_true]
        field_simp
      · simp only [hpp, if_false, one_mul]
  obtain ⟨hGa, hGe⟩ := hex.choose_spec
  have hDc : ∀ z, DDc B S π π' z = hex.choose z := fun z => by
    dsimp only [DDc]
    rw [dif_pos hex]
  have hG0 : ∀ z : ℂ, 0 < z.re → hex.choose z ≠ 0 := fun z hz => by
    have hz1 : z + 1 ≠ 0 := hx z (lt_trans hx0 hz)
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [hGe z hz]
    refine mul_ne_zero ?_ (by simp only [D]; exact Complex.exp_ne_zero _)
    by_cases hpp : π = π'
    · simp only [hpp, if_true]
      exact div_ne_zero hz0 hz1
    · simp only [hpp, if_false]
      exact one_ne_zero
  have hQne : ∀ z : ℂ, 0 < z.re → Q z ≠ 0 := fun z hz h0 => by
    have := hDD z hz.le
    rw [h0, zero_mul, zero_mul, hDc] at this
    exact hG0 z hz this
  have hM : 0 < M := lt_of_lt_of_le (inv_pos.2 (norm_pos_iff.2 (hQne 1 (by simp)))) (hQb 1 (by simp))
  have hQlow : ∀ z : ℂ, 0 < z.re → M⁻¹ ≤ ‖Q z‖ := fun z hz =>
    inv_le_of_inv_le₀ (norm_pos_iff.2 (hQne z hz)) (hQb z hz.le)
  refine ⟨hM, fun t => ?_⟩
  have hre : (t * I : ℂ).re = 0 := by simp
  have hQt : M⁻¹ ≤ ‖Q (t * I)‖ := ge_at hre (hQc t).norm _ hQlow
  have ht1 : (t * I : ℂ) + 1 ≠ 0 := hx _ (by rw [hre]; exact hx0)
  have hc1 : ContinuousAt (fun z : ℂ => if π = π' then z + 1 else 1) (t * I) := by
    by_cases hpp : π = π'
    · simp only [hpp, if_true]; fun_prop
    · simp only [hpp, if_false]; fun_prop
  have hgeq : g (t * I) = hex.choose (t * I) * (if π = π' then t * I + 1 else 1) := by
    refine eq_at (f2 := fun z => hex.choose z * (if π = π' then z + 1 else 1)) hre hg.continuous.continuousAt
      ((hGa _ (by simp only [Set.mem_ofPred_eq]; rw [hre]; exact hx0)).continuousAt.mul hc1) fun z hz => ?_
    have hz1 : z + 1 ≠ 0 := hx z (lt_trans hx0 hz)
    rw [hGe z hz, hgD z hz]
    by_cases hpp : π = π'
    · simp only [hpp, if_true]
      field_simp
    · simp only [hpp, if_false, mul_one]
  have hDt := hDD (t * I) hre.ge
  calc M⁻¹ * ‖E (1 + t * I)‖ ≤ ‖Q (t * I)‖ * ‖E (1 + t * I)‖ := mul_le_mul_of_nonneg_right hQt (norm_nonneg _)
    _ = ‖g (t * I)‖ := by
      rw [hgeq, ← hDc, hDt]
      by_cases hpp : π = π'
      · simp only [hpp, if_true]
        rw [mul_assoc (Q (t * I) * E (1 + t * I)), inv_mul_cancel₀ ht1, mul_one, norm_mul]
      · simp only [hpp, if_false, mul_one, norm_mul]

theorem cond_one_le {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine one_le_mul_of_one_le_of_one_le ?_ (Finset.one_le_prod₀ fun τ _ => ?_)
  · refine finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun a b => one_le_mul_of_one_le_of_one_le) fun v => ?_
    refine one_le_pow₀ ?_
    exact Nat.one_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  · have key : ∀ m : Multiset ℂ, 1 ≤ (m.map fun z => 1 + ‖z‖).prod := fun m => by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons z m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg z)) ih
    exact key _

theorem reduce (hq : ArtinGalois.PW.UniformLocalLanglandsBridge) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hD : ArtinGalois.AsaiFamilyMasses.L1D) : ArtinGalois.PW.FiniteRankinSelbergComparison := by
  intro k _ _ k' L K _ _ hS T gc hk a ε r hr R
  obtain ⟨a₀, ε₀, r₀, hr₀, hq'⟩ := hq k k' L K hS T hk
  have hU : ∀ x n σ, LocalCorrespondence.WD.Iso (r x n σ) (r₀ x n σ) := hT.llc.2.2.2.2.2.1 a ε r a₀ ε₀ r₀ hr hr₀
  obtain ⟨C, hC⟩ := hD k k' L K hS T gc hk R
  refine ⟨1, fun Tw n => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hq' R 1 one_pos Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  obtain ⟨K₂, hK₂⟩ := hC Tw n 1 le_rfl
  refine ⟨(max K₀ 1)⁻¹, by positivity, fun π π' hπ hπ' => ?_⟩
  obtain ⟨g, hg, -⟩ := hK₂ π π' hπ hπ'
  obtain ⟨Q, hQa, hQb, η, E, hη, hE, hDD⟩ := hK₀ π π' hπ hπ'
  refine ⟨g, hg, η, E, isRankinSelbergFamily_transfer hU hη, hE, fun t => ?_⟩
  have hR0 : -1 / ((R : ℝ) ^ 2 + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hc1 : 1 ≤ (base T).cond π * (base T).cond π' :=
    one_le_mul_of_one_le_of_one_le (cond_one_le _) (cond_one_le _)
  have hr1 : 1 ≤ (base T).rank π := π.out.1.pos
  obtain ⟨hM, hlow⟩ := core (PlacesOfRealSubfield Tw) π π' hr1 g Q E (K₀ * ((base T).cond π * (base T).cond π') ^ (1 : ℝ)) hg.1
    (fun z hz => hg.2 z hz)
    (fun t => (hQa _ (by simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; linarith)).continuousAt)
    (fun z hz => (hQb z (hR0.trans hz)).2) (fun z hz => hDD z (hR0.trans hz))
  rw [Real.rpow_one] at hM hlow
  have hK0 : 0 < K₀ := by
    by_contra h
    push Not at h
    have : K₀ * ((base T).cond π * (base T).cond π') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hcpos : 0 < (base T).cond π * (base T).cond π' := by linarith
  calc (max K₀ 1)⁻¹ * ((base T).cond π * (base T).cond π') ^ (-(1 : ℝ)) * ‖E (1 + t * I)‖
      ≤ (K₀ * ((base T).cond π * (base T).cond π'))⁻¹ * ‖E (1 + t * I)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.rpow_neg_one, mul_inv K₀]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hK0 (le_max_left _ _)) (inv_nonneg.2 hcpos.le)
    _ ≤ ‖g (t * I)‖ := hlow t

end ArtinGaloisProofs.RankinSelbergReduction
