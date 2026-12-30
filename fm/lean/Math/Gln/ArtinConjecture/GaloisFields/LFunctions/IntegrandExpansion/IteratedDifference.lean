import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.HolomorphicOperators
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def al (θ : ℝ) : ℂ := ((4 * W.ι i : ℝ) : ℂ) + θ * I

def it (O : (List (Ptc B) → ℂ) → ℂ) (w : ℝ → ℂ) : ℕ → (List (Grp B) → ℂ) → ℂ
  | 0, Φ => Φ []
  | k + 1, Φ => (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, w θ * O fun cf => it O w k fun gs => Φ ((al W i θ, cf) :: gs)

def IteratedDifferenceContinuity : ℕ → ∀ {Z : Type} [TopologicalSpace Z], Set Z → (Z → List (Grp B) → ℂ) → ℝ → Prop
  | 0, Z, _, U, G, b => ContinuousOn (fun z => G z []) U ∧ ∀ z ∈ U, ‖G z []‖ ≤ b
  | k + 1, Z, _, U, G, b => ∀ (Y : Type) [TopologicalSpace Y] [FirstCountableTopology Y] (V : Set Y) (p : Y → Z)
      (θ : Y → ℝ) (L : List (B.Form × (Y → ℂ))), ContinuousOn p V → Set.MapsTo p V U → ContinuousOn θ V →
      IsContinuousStripList W c i V L → IteratedDifferenceContinuity k V (fun y gs => G (p y) ((al W i (θ y), ev y L) :: gs)) b

def Hol : ℕ → Set ℂ → (ℂ → List (Grp B) → ℂ) → Prop
  | 0, U, G => DifferentiableOn ℂ (fun z => G z []) U
  | k + 1, U, G => ∀ (θ : ℝ) cf, Nar W c i cf → Hol k U fun z gs => G z ((al W i θ, cf) :: gs)

def Head (k : ℕ) (G : List (Ptc B) → List (Grp B) → ℂ) (b : ℝ) : Prop :=
  (∀ cf cf' gs, cf.Perm cf' → G cf gs = G cf' gs) ∧
  (∀ cf, Wide W c i cf → IteratedDifferenceContinuity W c i k (Set.univ : Set Unit) (fun _ => G cf) b) ∧
  ∀ (l : List (Ptc B)) (π : B.Form), Strip W c i l → W.Pool c i π → B.rank π + rkL l ≤ c.R →
    Hol W c i k {s : ℂ | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i} fun s => G ((π, s) :: l)

def Adm : ℕ → (List (Grp B) → ℂ) → ℝ → Prop
  | 0, _, _ => True
  | k + 1, G, b => ∀ θ : ℝ, Head W c i k (fun cf gs => G ((al W i θ, cf) :: gs)) b ∧
      ∀ cf, Nar W c i cf → Adm k (fun gs => G ((al W i θ, cf) :: gs)) b

def PreservesConfigurationForm (O O' : (List (Ptc B) → ℂ) → ℂ) (ε : ℝ) : Prop :=
  ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ), 0 ≤ b → (∀ l l', l.Perm l' → Φ l = Φ l') → (∀ cf, Wide W c i cf → ‖Φ cf‖ ≤ b) →
    (∀ (l : List (Ptc B)) (π : B.Form), Strip W c i l → W.Pool c i π → B.rank π + rkL l ≤ c.R →
      DifferentiableOn ℂ (fun s => Φ ((π, s) :: l)) {s : ℂ | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i}) →
    ‖O Φ - O' Φ‖ ≤ ε * b

variable {W c i} {O O' : (List (Ptc B) → ℂ) → ℂ} {w : ℝ → ℂ} {M N ε : ℝ}

theorem continuousOn_it_and_norm_le (hO : IsOp W c i O M) (hw : Integrable w)
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N) (hN0 : 0 ≤ N) : ∀ (k : ℕ) {Z : Type} [TopologicalSpace Z]
    [FirstCountableTopology Z] {U : Set Z} {G : Z → List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → IteratedDifferenceContinuity W c i k U G b →
    ContinuousOn (fun z => it W i O w k (G z)) U ∧ ∀ z ∈ U, ‖it W i O w k (G z)‖ ≤ N ^ k * b := by
  intro k
  induction k with
  | zero => intro Z _ _ U G b hb h; simpa [it, IteratedDifferenceContinuity] using h
  | succ k ih =>
    intro Z _ _ U G b hb h
    have hb' : 0 ≤ N ^ k * b := mul_nonneg (pow_nonneg hN0 _) hb
    have F := continuousOn_operator_and_norm_le hO (U := U ×ˢ (Set.univ : Set ℝ))
      (F := fun x cf => it W i O w k fun gs => G x.1 ((al W i x.2, cf) :: gs)) hb'
      fun Y _ _ V p L hp hm hL => ih hb (h Y V (fun y => (p y).1) (fun y => (p y).2) L
        (continuous_fst.comp_continuousOn hp) (fun y hy => (hm hy).1) (continuous_snd.comp_continuousOn hp) hL)
    simp only [it]
    refine ⟨continuousOn_const.mul (continuousOn_of_dominated (bound := fun θ => ‖w θ‖ * (M * (N ^ k * b)))
      (fun z hz => ?_) (fun z hz => ?_) (hw.norm.mul_const _) ?_), fun z hz => ?_⟩
    · exact hw.aestronglyMeasurable.mul (F.1.comp_continuous (by fun_prop : Continuous fun θ : ℝ => (z, θ))
        fun θ => ⟨hz, trivial⟩).aestronglyMeasurable
    · exact Eventually.of_forall fun θ => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (F.2 (z, θ) ⟨hz, trivial⟩) (norm_nonneg _))
    · exact Eventually.of_forall fun θ => continuousOn_const.mul
        (F.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, trivial⟩)
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hw.norm.mul_const (M * (N ^ k * b)))
        (Eventually.of_forall fun θ => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (F.2 (z, θ) ⟨hz, trivial⟩) (norm_nonneg _)))) (norm_nonneg _)).trans ?_
      rw [integral_mul_const, pow_succ', mul_assoc N, ← mul_assoc (∫ θ, ‖w θ‖), ← mul_assoc ‖_‖, ← mul_assoc ‖_‖]
      exact mul_le_mul_of_nonneg_right hN hb'

theorem FC_it_cons (hO : IsOp W c i O M) (hw : Integrable w)
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N) (hN0 : 0 ≤ N) {k : ℕ} {Z : Type} [TopologicalSpace Z]
    [FirstCountableTopology Z] {U : Set Z} {G : Z → List (Grp B) → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : IteratedDifferenceContinuity W c i (k + 1) U G b) :
    IsNarrowContinuousBoundedFamily W c i (U ×ˢ (Set.univ : Set ℝ)) (fun x cf => it W i O w k fun gs => G x.1 ((al W i x.2, cf) :: gs)) (N ^ k * b) :=
  fun Y _ _ V p L hp hm hL => continuousOn_it_and_norm_le hO hw hN hN0 k hb (h Y V (fun y => (p y).1) (fun y => (p y).2) L
    (continuous_fst.comp_continuousOn hp) (fun y hy => (hm hy).1) (continuous_snd.comp_continuousOn hp) hL)

theorem differentiableOn_it (hO : IsOp W c i O M) (hw : Integrable w)
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N) (hN0 : 0 ≤ N) : ∀ (k : ℕ) {U : Set ℂ}, IsOpen U →
    ∀ {G : ℂ → List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → (∀ z ∈ U, IteratedDifferenceContinuity W c i k (Set.univ : Set Unit) (fun _ => G z) b) →
    Hol W c i k U G → DifferentiableOn ℂ (fun z => it W i O w k (G z)) U := by
  intro k
  induction k with
  | zero => intro U _ G b _ _ hH; simpa [it, Hol] using hH
  | succ k ih =>
    intro U hU G b hb hC hH
    have hb' : 0 ≤ N ^ k * b := mul_nonneg (pow_nonneg hN0 _) hb
    have hF := fun z hz => FC_it_cons hO hw hN hN0 hb (hC z hz)
    have hS := fun z hz => continuousOn_operator_and_norm_le hO hb' (hF z hz)
    simp only [it]
    refine (hol_int volume hU _ (fun θ => ‖w θ‖ * (M * (N ^ k * b))) (fun z hz => ?_) (fun θ => ?_)
      (fun z hz θ => ?_) (hw.norm.mul_const _)).const_mul _
    · exact hw.aestronglyMeasurable.mul ((hS z hz).1.comp_continuous
        (by fun_prop : Continuous fun θ : ℝ => ((), θ)) fun θ => ⟨trivial, trivial⟩).aestronglyMeasurable
    · refine (op_hol hO hU (b := N ^ k * b) (fun z hz => (hF z hz).fix (z := ((), θ)) ⟨trivial, trivial⟩)
        fun cf hc => ih hU hb (fun z hz => ?_) (hH θ cf hc)).const_mul _
      have := hC z hz Unit Set.univ (fun _ => ()) (fun _ => θ) _ continuousOn_const (fun _ _ => trivial)
        continuousOn_const (isContinuousStripList_const hc)
      simpa only [ev_const] using this
    · exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((hS z hz).2 ((), θ) ⟨trivial, trivial⟩) (norm_nonneg _))

variable {M' : ℝ}

theorem op_diff (hO : IsOp W c i O M) (hO' : IsOp W c i O' M') (hw : Integrable w)
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N) (hN0 : 0 ≤ N) (hK : PreservesConfigurationForm W c i O O' ε)
    {k : ℕ} {G : List (Ptc B) → List (Grp B) → ℂ} {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hG : Head W c i k G b)
    (hF : ∃ a, IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ cf => it W i O w k (G cf)) a)
    (hF' : ∃ a, IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ cf => it W i O' w k (G cf)) a)
    (hd : ∀ cf, Nar W c i cf → ‖it W i O w k (G cf) - it W i O' w k (G cf)‖ ≤ δ) :
    ‖O (fun cf => it W i O w k (G cf)) - O' (fun cf => it W i O' w k (G cf))‖ ≤ ε * (N ^ k * b) + M' * δ := by
  obtain ⟨hp, hC, hH⟩ := hG
  obtain ⟨a, ha⟩ := hF
  obtain ⟨a', ha'⟩ := hF'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (O' fun cf => it W i O w k (G cf)) _).trans (add_le_add ?_ ?_)
  · refine hK _ _ (mul_nonneg (pow_nonneg hN0 _) hb) (fun l l' h => ?_)
      (fun cf hc => (continuousOn_it_and_norm_le hO hw hN hN0 k hb (hC cf hc)).2 () trivial) fun l π hl hπ hr => ?_
    · simp only [show G l = G l' from funext fun gs => hp _ _ gs h]
    · refine differentiableOn_it hO hw hN hN0 k ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)) hb (fun s hs => hC _ ⟨fun ξ hξ => ?_, ?_⟩) (hH l π hl hπ hr)
      · rcases List.mem_cons.1 hξ with rfl | h
        · exact ⟨hπ, hs⟩
        · exact hl ξ h
      · simpa [rkL] using hr
  · rw [← op_sub hO' ha ha']
    obtain ⟨J, _, m, box, P, L, hj, hO₁, hB⟩ := hO'
    exact hB _ δ hδ hd

theorem norm_it_sub_it_le (hO : IsOp W c i O M) (hO' : IsOp W c i O' M') (hw : Integrable w)
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N) (hN' : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M' ≤ N)
    (hA : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) ≤ N) (hN0 : 0 ≤ N) (hε : 0 ≤ ε) (hK : PreservesConfigurationForm W c i O O' ε) :
    ∀ (k : ℕ) {G : List (Grp B) → ℂ} {b : ℝ}, 0 ≤ b → Adm W c i k G b → IteratedDifferenceContinuity W c i k (Set.univ : Set Unit) (fun _ => G) b →
      ‖it W i O w k G - it W i O' w k G‖ ≤ k * (ε * (N ^ k * b)) := by
  intro k
  induction k with
  | zero => intro G b _ _ _; simp [it]
  | succ k ih =>
    intro G b hb hG hC
    have hb' : 0 ≤ N ^ k * b := mul_nonneg (pow_nonneg hN0 _) hb
    set δ : ℝ := k * (ε * (N ^ k * b)) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hF := FC_it_cons hO hw hN hN0 hb hC
    have hF' := FC_it_cons hO' hw hN' hN0 hb hC
    have hS := continuousOn_operator_and_norm_le hO hb' hF
    have hS' := continuousOn_operator_and_norm_le hO' hb' hF'
    have key : ∀ θ, ‖O (fun cf => it W i O w k fun gs => G ((al W i θ, cf) :: gs)) -
        O' (fun cf => it W i O' w k fun gs => G ((al W i θ, cf) :: gs))‖ ≤ ε * (N ^ k * b) + M' * δ := fun θ =>
      op_diff hO hO' hw hN hN0 hK hb hδ0 (hG θ).1 ⟨_, hF.fix (z := ((), θ)) ⟨trivial, trivial⟩⟩
        ⟨_, hF'.fix (z := ((), θ)) ⟨trivial, trivial⟩⟩ fun cf hc => ih hb ((hG θ).2 cf hc) (by
          have := hC Unit Set.univ (fun _ => ()) (fun _ => θ) _ continuousOn_const (fun _ _ => trivial)
            continuousOn_const (isContinuousStripList_const hc)
          simpa only [ev_const] using this)
    have int : ∀ {O : (List (Ptc B) → ℂ) → ℂ} {M : ℝ}, ContinuousOn (fun x : Unit × ℝ => O fun cf => it W i O w k fun gs =>
        G ((al W i x.2, cf) :: gs)) (Set.univ ×ˢ Set.univ) ∧ (∀ x ∈ Set.univ ×ˢ Set.univ,
        ‖O fun cf => it W i O w k fun gs => G ((al W i x.2, cf) :: gs)‖ ≤ M) →
        Integrable fun θ : ℝ => w θ * O fun cf => it W i O w k fun gs => G ((al W i θ, cf) :: gs) := fun {O M} h =>
      Integrable.mul_bdd hw (h.1.comp_continuous (by fun_prop : Continuous fun θ : ℝ => ((), θ))
        fun θ => ⟨trivial, trivial⟩).aestronglyMeasurable (Eventually.of_forall fun θ => h.2 ((), θ) ⟨trivial, trivial⟩)
    simp only [it]
    rw [← mul_sub, ← integral_sub (int hS) (int hS'), norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hw.norm.mul_const (ε * (N ^ k * b) + M' * δ))
      (Eventually.of_forall fun θ => by
        rw [← mul_sub]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (key θ) (norm_nonneg _)))) (norm_nonneg _)).trans ?_
    rw [integral_mul_const, ← mul_assoc, mul_add, ← mul_assoc _ M']
    refine (add_le_add (mul_le_mul_of_nonneg_right hA (mul_nonneg hε hb'))
      (mul_le_mul_of_nonneg_right hN' hδ0)).trans (le_of_eq ?_)
    rw [hδ]; push_cast; ring

end ArtinGaloisProofs.GroupExpansionBounds
