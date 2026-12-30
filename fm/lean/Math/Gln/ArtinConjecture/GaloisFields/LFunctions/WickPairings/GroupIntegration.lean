import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.ContourData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def wt2 (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ) (t : ℝ) : ℂ :=
  ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I)

structure Cx (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ Kn Kw : ℝ) : Prop where
  ax : W.Ax c
  he : Env W c i
  Kn0 : 0 ≤ Kn
  hN : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ), (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧
    |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b) → ‖W.nu c i (W.ι i) Φ‖ ≤ Kn * b
  wc : Continuous (wt2 W i e₂)
  wi : Integrable (wt2 W i e₂)
  wb : ‖(2 * Real.pi : ℂ)⁻¹‖ * ∫ t, ‖wt2 W i e₂ t‖ ≤ Kw

abbrev HeightBoxPoint (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (m : ℕ) := {t : Fin m → ℝ // ∀ a, |t a| ≤ 3 * W.H c i}

def configOnLine {m : ℕ} (π : Fin m → B.Form) (σ : ℝ) (t : Fin m → ℝ) : List (Ptc B) :=
  List.ofFn fun a => (π a, (σ : ℂ) + t a * I)

def AdN (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {X : Type} [TopologicalSpace X] (Ψ : X → List (Ptc B) → ℂ) (b : ℝ) : Prop :=
  ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
    (Continuous fun q : X × HeightBoxPoint W c i m => Ψ q.1 (configOnLine π (W.ι i) q.2.1)) ∧
    ∀ (x : X) (t : HeightBoxPoint W c i m), ‖Ψ x (configOnLine π (W.ι i) t.1)‖ ≤ b

def clamp (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {m : ℕ} (h : 0 ≤ W.H c i) (t : Fin m → ℝ) : HeightBoxPoint W c i m :=
  ⟨fun a => max (-(3 * W.H c i)) (min (3 * W.H c i) (t a)), fun a => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

variable {e₂ Kn Kw : ℝ}

lemma Cx.H0 (hx : Cx W c i e₂ Kn Kw) : 0 ≤ W.H c i := by linarith [H_one (i := i) hx.ax]

lemma Cx.line (hx : Cx W c i e₂ Kn Kw) : 0 < W.ι i ∧ W.ι i ≤ 2 * c.y :=
  ⟨hx.he.hi, by linarith [hx.he.hy, y_pos (c := c)]⟩

lemma continuous_dens_mul_configOnLine (hx : Cx W c i e₂ Kn Kw) {X : Type} [TopologicalSpace X] {Ψ : X → List (Ptc B) → ℂ} {b : ℝ}
    (hΨ : AdN W c i Ψ b) {m : ℕ} {π : Fin m → B.Form} (hπ : π ∈ ArtinGaloisProofs.ConfigMeasureFubini.tup W c i m) :
    Continuous fun q : X × (Fin m → ℝ) => ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π q.2 *
      Ψ q.1 (configOnLine π (W.ι i) (clamp W c i hx.H0 q.2).1) := by
  refine ((ArtinGaloisProofs.ConfigMeasureFubini.dens_cont hx.ax i hx.line.1 hx.line.2 π hπ.1).comp continuous_snd).mul ?_
  have hcl : Continuous (clamp W c i hx.H0 : (Fin m → ℝ) → HeightBoxPoint W c i m) :=
    Continuous.subtype_mk (continuous_pi fun a => continuous_const.max (continuous_const.min (continuous_apply a))) _
  exact (hΨ m π hπ.1 hπ.2).1.comp (continuous_fst.prodMk (hcl.comp continuous_snd))

lemma nu_ext (hx : Cx W c i e₂ Kn Kw) (Φ : List (Ptc B) → ℂ) :
    W.nu c i (W.ι i) Φ = ∑ k ∈ Finset.range (c.R + 1), ((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹ *
      ∑ π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup hx.ax i k).toFinset, ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k,
        ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π t * Φ (configOnLine π (W.ι i) (clamp W c i hx.H0 t).1) := by
  rw [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq hx.ax]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  refine setIntegral_congr_fun (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i k).measurableSet fun t ht => ?_
  have : (clamp W c i hx.H0 t).1 = t := funext fun a => by
    obtain ⟨h1, h2⟩ := ht a (Set.mem_univ a)
    simp only [clamp]
    rw [min_eq_right h2, max_eq_right (by linarith)]
  simp only [this, configOnLine]

lemma nu_ad (hx : Cx W c i e₂ Kn Kw) {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {Ψ : X → List (Ptc B) → ℂ} {b : ℝ} (hb : 0 ≤ b) (hΨ : AdN W c i Ψ b) :
    (Continuous fun x => W.nu c i (W.ι i) (Ψ x)) ∧ ∀ x, ‖W.nu c i (W.ι i) (Ψ x)‖ ≤ Kn * b := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [nu_ext hx]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun π hπ => ?_)
    rw [Set.Finite.mem_toFinset] at hπ
    have hd := ArtinGaloisProofs.ConfigMeasureFubini.dens_cont hx.ax i hx.line.1 hx.line.2 π hπ.1
    have he := continuous_dens_mul_configOnLine hx hΨ hπ
    have hg : Continuous fun t => ‖ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π t‖ * b := hd.norm.mul continuous_const
    have hgi := hg.continuousOn.integrableOn_compact (μ := volume) (ArtinGaloisProofs.ConfigMeasureFubini.box_compact (W := W) (c := c) i k)
    refine continuous_of_dominated (bound := fun t => ‖ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π t‖ * b)
      (fun x => ?_) (fun x => Eventually.of_forall fun t => ?_) hgi (Eventually.of_forall fun t => ?_)
    · have h2 : Continuous fun t : Fin k → ℝ => ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π t * Ψ x (configOnLine π (W.ι i) (clamp W c i hx.H0 t).1) := by
        simpa only [Function.comp_def] using he.comp (Continuous.prodMk_right x)
      exact h2.aestronglyMeasurable
    rotate_left
    · simpa only [Function.comp_def] using he.comp (Continuous.prodMk_left t)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hΨ k π hπ.1 hπ.2).2 x _) (norm_nonneg _)
  · let Φ : List (Ptc B) → ℂ := fun cf =>
      if (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧ |ξ.2.im| ≤ 3 * W.H c i) ∧ rkL cf ≤ c.R then Ψ x cf else 0
    have e : W.nu c i (W.ι i) (Ψ x) = W.nu c i (W.ι i) Φ := by
      simp only [nu_ext hx]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun π hπ => ?_)
      rw [Set.Finite.mem_toFinset] at hπ
      refine setIntegral_congr_fun (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i k).measurableSet fun t _ => ?_
      simp only [Φ]
      rw [if_pos]
      refine ⟨?_, ?_⟩
      · intro ξ hξ
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hξ
        exact ⟨hπ.1 a, by simp, by simpa using (clamp W c i hx.H0 t).2 a⟩
      · simpa [rkL, configOnLine, List.sum_ofFn, Function.comp_def] using hπ.2
    rw [e]
    refine hx.hN Φ b fun cf hcf => ?_
    simp only [Φ]
    split_ifs with h
    · have h1 : ∀ a : Fin cf.length, W.Pool c i (cf.get a).1 := fun a => (hcf _ (List.get_mem cf a)).1
      have h2 : ∑ a : Fin cf.length, B.rank (cf.get a).1 ≤ c.R := by
        refine le_trans (le_of_eq ?_) h.2
        rw [rkL, ← List.sum_ofFn]
        congr 1
        conv_rhs => rw [← List.ofFn_get cf, List.map_ofFn]
        rfl
      have e : configOnLine (fun a => (cf.get a).1) (W.ι i) (fun a => (cf.get a).2.im) = cf := by
        conv_rhs => rw [← List.ofFn_get cf]
        refine congrArg List.ofFn (funext fun a => Prod.ext rfl ?_)
        rw [← (hcf _ (List.get_mem cf a)).2.1, Complex.re_add_im]
      have := (hΨ cf.length (fun a => (cf.get a).1) h1 h2).2 x
        ⟨fun a => (cf.get a).2.im, fun a => (hcf _ (List.get_mem cf a)).2.2⟩
      rwa [e] at this
    · simpa using hb

lemma nu_add (hx : Cx W c i e₂ Kn Kw) {X : Type} [TopologicalSpace X] {Ψ Ψ' : X → List (Ptc B) → ℂ} {b b' : ℝ}
    (h : AdN W c i Ψ b) (h' : AdN W c i Ψ' b') (s : ℂ) (x : X) :
    W.nu c i (W.ι i) (fun cf => s * Ψ x cf + Ψ' x cf) = s * W.nu c i (W.ι i) (Ψ x) + W.nu c i (W.ι i) (Ψ' x) := by
  simp only [nu_ext hx, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun π hπ => ?_
  rw [Set.Finite.mem_toFinset] at hπ
  have int : ∀ {Υ : X → List (Ptc B) → ℂ} {b : ℝ}, AdN W c i Υ b → IntegrableOn (fun t =>
      ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) π t * Υ x (configOnLine π (W.ι i) (clamp W c i hx.H0 t).1)) (ArtinGaloisProofs.ConfigMeasureFubini.box W c i k) :=
    fun hΥ => ((continuous_dens_mul_configOnLine hx hΥ hπ).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i k)
  simp only [mul_add, mul_left_comm _ s]
  rw [integral_add ((int h).const_mul s) (int h'), integral_const_mul]
  ring

def IsContinuousGroupFamily (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {Y : Type} [TopologicalSpace Y] (re : ℝ) (p : Y → Grp B) : Prop :=
  ∃ (α : Y → ℂ) (m : ℕ) (π : Fin m → B.Form) (t : Y → HeightBoxPoint W c i m), Continuous α ∧ (∀ y, (α y).re = re) ∧
    (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R ∧ Continuous t ∧ ∀ y, p y = (α y, configOnLine π (W.ι i) (t y).1)

def BoundedOnAuxiliaryGroups (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {X : Type} [TopologicalSpace X] (k : ℕ)
    (G : X → List (Grp B) → ℂ) (b : ℝ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (x : Y → X), Continuous x → ∀ ps : List (Y → Grp B), ps.length = k →
    (∀ p ∈ ps, IsContinuousGroupFamily W c i (4 * W.ι i) p) →
    (Continuous fun y => G (x y) (ps.map fun p => p y)) ∧ ∀ y, ‖G (x y) (ps.map fun p => p y)‖ ≤ b

def peel (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {X : Type} (G : X → List (Grp B) → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (q : (X × ℝ) × HeightBoxPoint W c i m) (gs : List (Grp B)) : ℂ :=
  G q.1.1 ((((4 * W.ι i : ℝ) : ℂ) + q.1.2 * I, configOnLine π (W.ι i) q.2.1) :: gs)

lemma BoundedOnAuxiliaryGroups.peel {X : Type} [TopologicalSpace X] {k : ℕ} {G : X → List (Grp B) → ℂ} {b : ℝ} (h : BoundedOnAuxiliaryGroups W c i (k + 1) G b)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hr : ∑ a, B.rank (π a) ≤ c.R) :
    BoundedOnAuxiliaryGroups W c i k (ArtinGaloisProofs.A6Legs.peel W c i G π) b := by
  intro Y _ x hx ps hl hp
  have := h Y (fun y => (x y).1.1) (by fun_prop)
    ((fun y => (((4 * W.ι i : ℝ) : ℂ) + (x y).1.2 * I, configOnLine π (W.ι i) (x y).2.1)) :: ps) (by simp [hl]) ?_
  · simpa [ArtinGaloisProofs.A6Legs.peel] using this
  · intro p hp'
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact ⟨_, m, π, fun y => (x y).2, by fun_prop, fun y => by simp, hπ, hr, by fun_prop, fun y => rfl⟩
    · exact hp p hp'

lemma aux_ad (hx : Cx W c i e₂ Kn Kw) : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {G : X → List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → BoundedOnAuxiliaryGroups W c i k G b →
    (Continuous fun x => aux W c i e₂ k (G x)) ∧ ∀ x, ‖aux W c i e₂ k (G x)‖ ≤ (Kw * Kn) ^ k * b := by
  intro k
  induction k with
  | zero =>
    intro X _ _ G b hb h
    simpa [aux] using h X id continuous_id [] rfl (by simp)
  | succ k ih =>
    intro X _ _ G b hb h
    have hKw : 0 ≤ Kw := le_trans (mul_nonneg (norm_nonneg _) (integral_nonneg fun t => norm_nonneg _)) hx.wb
    have hb' : 0 ≤ (Kw * Kn) ^ k * b := mul_nonneg (pow_nonneg (mul_nonneg hKw hx.Kn0) _) hb
    let Ψ : X × ℝ → List (Ptc B) → ℂ := fun q cf =>
      aux W c i e₂ k fun gs => G q.1 ((((4 * W.ι i : ℝ) : ℂ) + q.2 * I, cf) :: gs)
    have hΨ : AdN W c i Ψ ((Kw * Kn) ^ k * b) := by
      intro m π hπ hr
      have := ih hb (h.peel hπ hr)
      exact ⟨this.1, fun q t => this.2 (q, t)⟩
    obtain ⟨hc, hn⟩ := nu_ad hx hb' hΨ
    have hb2 : 0 ≤ Kn * ((Kw * Kn) ^ k * b) := mul_nonneg hx.Kn0 hb'
    have e : ∀ x, aux W c i e₂ (k + 1) (G x) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t, wt2 W i e₂ t * W.nu c i (W.ι i) (Ψ (x, t)) := fun x => rfl
    refine ⟨?_, fun x => ?_⟩
    · simp only [e]
      refine continuous_const.mul (continuous_of_dominated (bound := fun t => ‖wt2 W i e₂ t‖ * (Kn * ((Kw * Kn) ^ k * b)))
        (fun x => ?_) (fun x => Eventually.of_forall fun t => ?_) (hx.wi.norm.mul_const _) (Eventually.of_forall fun t => ?_))
      · exact (hx.wc.mul (hc.comp (by fun_prop))).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
      · exact continuous_const.mul (hc.comp (by fun_prop))
    · rw [e, norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hx.wi.norm.mul_const (Kn * ((Kw * Kn) ^ k * b)))
        (Eventually.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)))
        (norm_nonneg _)).trans ?_
      rw [integral_mul_const, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hx.wb hb2).trans_eq ?_
      ring

lemma BoundedOnAuxiliaryGroups.lin {X : Type} [TopologicalSpace X] {k : ℕ} {G G' : X → List (Grp B) → ℂ} {b b' : ℝ} (h : BoundedOnAuxiliaryGroups W c i k G b)
    (h' : BoundedOnAuxiliaryGroups W c i k G' b') (s : ℂ) : BoundedOnAuxiliaryGroups W c i k (fun x gs => s * G x gs + G' x gs) (‖s‖ * b + b') := by
  intro Y _ x hx ps hl hp
  obtain ⟨c1, b1⟩ := h Y x hx ps hl hp
  obtain ⟨c2, b2⟩ := h' Y x hx ps hl hp
  refine ⟨(continuous_const.mul c1).add c2, fun y => (norm_add_le _ _).trans (add_le_add ?_ (b2 y))⟩
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b1 y) (norm_nonneg _)

lemma aux_lin (hx : Cx W c i e₂ Kn Kw) : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {G G' : X → List (Grp B) → ℂ} {b b' : ℝ}, 0 ≤ b → 0 ≤ b' → BoundedOnAuxiliaryGroups W c i k G b → BoundedOnAuxiliaryGroups W c i k G' b' → ∀ (s : ℂ) (x : X),
    aux W c i e₂ k (fun gs => s * G x gs + G' x gs) = s * aux W c i e₂ k (G x) + aux W c i e₂ k (G' x) := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro X _ _ G G' b b' hb hb' h h' s x
    let Ψ : ∀ G : X → List (Grp B) → ℂ, X × ℝ → List (Ptc B) → ℂ := fun G q cf =>
      aux W c i e₂ k fun gs => G q.1 ((((4 * W.ι i : ℝ) : ℂ) + q.2 * I, cf) :: gs)
    have hKw : 0 ≤ Kw := le_trans (mul_nonneg (norm_nonneg _) (integral_nonneg fun t => norm_nonneg _)) hx.wb
    have ad : ∀ {G : X → List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → BoundedOnAuxiliaryGroups W c i (k + 1) G b →
        AdN W c i (Ψ G) ((Kw * Kn) ^ k * b) ∧ Integrable fun t => wt2 W i e₂ t * W.nu c i (W.ι i) (Ψ G (x, t)) := by
      intro G b hb hG
      have hA : AdN W c i (Ψ G) ((Kw * Kn) ^ k * b) := fun m π hπ hr =>
        ⟨(aux_ad hx k hb (hG.peel hπ hr)).1, fun q t => (aux_ad hx k hb (hG.peel hπ hr)).2 (q, t)⟩
      obtain ⟨hc, hn⟩ := nu_ad hx (mul_nonneg (pow_nonneg (mul_nonneg hKw hx.Kn0) _) hb) hA
      refine ⟨hA, (hx.wi.norm.mul_const (Kn * ((Kw * Kn) ^ k * b))).mono'
        (hx.wc.mul (hc.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun t => ?_)⟩
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
    obtain ⟨hA, iA⟩ := ad hb h
    obtain ⟨hA', iA'⟩ := ad hb' h'
    have e : ∀ t : ℝ, W.nu c i (W.ι i) (Ψ (fun x gs => s * G x gs + G' x gs) (x, t)) =
        s * W.nu c i (W.ι i) (Ψ G (x, t)) + W.nu c i (W.ι i) (Ψ G' (x, t)) := by
      intro t
      rw [← nu_add hx hA hA' s (x, t), nu_ext hx, nu_ext hx]
      refine Finset.sum_congr rfl fun k' _ => congrArg _ (Finset.sum_congr rfl fun π hπ => ?_)
      rw [Set.Finite.mem_toFinset] at hπ
      refine integral_congr_ae (Eventually.of_forall fun u => congrArg _ ?_)
      exact ih hb hb' (h.peel hπ.1 hπ.2) (h'.peel hπ.1 hπ.2) s ((x, t), clamp W c i hx.H0 u)
    show (2 * Real.pi : ℂ)⁻¹ * ∫ t, wt2 W i e₂ t * W.nu c i (W.ι i) (Ψ (fun x gs => s * G x gs + G' x gs) (x, t)) = _
    simp only [e, mul_add, mul_left_comm _ s]
    rw [integral_add (iA.const_mul s) iA', integral_const_mul, mul_add, mul_left_comm]
    rfl

def BoundedOnMainAndAuxiliaryGroups (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {X : Type} [TopologicalSpace X] (k : ℕ)
    (G : X → List (Grp B) → ℂ) (b : ℝ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (x : Y → X), Continuous x → ∀ (p₀ : Y → Grp B) (ps : List (Y → Grp B)),
    IsContinuousGroupFamily W c i 0 p₀ → (∀ y, (p₀ y).1 = 0) → ps.length = k → (∀ p ∈ ps, IsContinuousGroupFamily W c i (4 * W.ι i) p) →
    (Continuous fun y => G (x y) (p₀ y :: ps.map fun p => p y)) ∧ ∀ y, ‖G (x y) (p₀ y :: ps.map fun p => p y)‖ ≤ b

def tot (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (k : ℕ) (G : List (Grp B) → ℂ) : ℂ :=
  W.nu c i (W.ι i) fun cf => aux W c i e₂ k fun gs => G ((0, cf) :: gs)

lemma BoundedOnMainAndAuxiliaryGroups.head {X : Type} [TopologicalSpace X] {k : ℕ} {G : X → List (Grp B) → ℂ} {b : ℝ} (h : BoundedOnMainAndAuxiliaryGroups W c i k G b)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hr : ∑ a, B.rank (π a) ≤ c.R) :
    BoundedOnAuxiliaryGroups W c i k (fun (q : X × HeightBoxPoint W c i m) gs => G q.1 (((0 : ℂ), configOnLine π (W.ι i) q.2.1) :: gs)) b :=
  fun Y _ x hx ps hl hp => h Y (fun y => (x y).1) (by fun_prop) (fun y => (0, configOnLine π (W.ι i) (x y).2.1)) ps
    ⟨fun _ => 0, m, π, fun y => (x y).2, continuous_const, fun _ => by simp, hπ, hr, by fun_prop, fun _ => rfl⟩
    (fun _ => rfl) hl hp

lemma tot_ad (hx : Cx W c i e₂ Kn Kw) {k : ℕ} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {G : X → List (Grp B) → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : BoundedOnMainAndAuxiliaryGroups W c i k G b) :
    (Continuous fun x => tot W c i e₂ k (G x)) ∧ ∀ x, ‖tot W c i e₂ k (G x)‖ ≤ Kn * ((Kw * Kn) ^ k * b) := by
  have hKw : 0 ≤ Kw := le_trans (mul_nonneg (norm_nonneg _) (integral_nonneg fun t => norm_nonneg _)) hx.wb
  exact nu_ad hx (mul_nonneg (pow_nonneg (mul_nonneg hKw hx.Kn0) _) hb) fun m π hπ hr =>
    ⟨(aux_ad hx k hb (h.head hπ hr)).1, fun q t => (aux_ad hx k hb (h.head hπ hr)).2 (q, t)⟩

lemma tot_lin (hx : Cx W c i e₂ Kn Kw) {k : ℕ} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {G G' : X → List (Grp B) → ℂ} {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (h : BoundedOnMainAndAuxiliaryGroups W c i k G b) (h' : BoundedOnMainAndAuxiliaryGroups W c i k G' b')
    (s : ℂ) (x : X) :
    tot W c i e₂ k (fun gs => s * G x gs + G' x gs) = s * tot W c i e₂ k (G x) + tot W c i e₂ k (G' x) := by
  have ad : ∀ {G : X → List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → BoundedOnMainAndAuxiliaryGroups W c i k G b →
      AdN W c i (fun x cf => aux W c i e₂ k fun gs => G x ((0, cf) :: gs)) ((Kw * Kn) ^ k * b) := fun hb hG m π hπ hr =>
    ⟨(aux_ad hx k hb (hG.head hπ hr)).1, fun q t => (aux_ad hx k hb (hG.head hπ hr)).2 (q, t)⟩
  simp only [tot]
  rw [← nu_add hx (ad hb h) (ad hb' h') s x, nu_ext hx, nu_ext hx]
  refine Finset.sum_congr rfl fun k' _ => congrArg _ (Finset.sum_congr rfl fun π hπ => ?_)
  rw [Set.Finite.mem_toFinset] at hπ
  refine integral_congr_ae (Eventually.of_forall fun u => congrArg _ ?_)
  exact aux_lin hx k hb hb' (h.head hπ.1 hπ.2) (h'.head hπ.1 hπ.2) s (x, clamp W c i hx.H0 u)

end ArtinGaloisProofs.A6Legs
