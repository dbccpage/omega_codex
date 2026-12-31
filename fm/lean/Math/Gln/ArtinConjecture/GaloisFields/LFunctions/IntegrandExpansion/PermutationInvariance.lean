import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.Admissibility
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Reg (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {Y : Type} (V : Set Y) (P : (Y → ℂ) → Prop) : Prop where
  const : ∀ z, P fun _ => z
  add : ∀ f g, P f → P g → P fun y => f y + g y
  mul : ∀ f g, P f → P g → P fun y => f y * g y
  comp : ∀ (φ : ℂ × ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ × ℂ)), DifferentiableOn ℂ φ S → ∀ f g h, P f → P g → P h →
    (∀ y ∈ V, (f y, g y, h y) ∈ S) → P fun y => φ (f y, g y, h y)
  mean : ∀ (a : Y → B.P → ℂ) (M : ℝ), (∀ p, P fun y => a y p) →
    (∀ y ∈ V, ∀ p, ‖a y p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → P fun y => W.placewiseMean i 1 (a y)

structure Ctx (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (legs : List (B.P → ℂ)) (a₀ : B.P → ℂ) (L M₀ : ℝ) : Prop where
  L1 : 1 ≤ L
  ι0 : 0 < W.ι i
  nm0 : ∀ p : B.P, nm p ≠ 0 ∧ nm (bar p) = nm p
  point : ∃ o₀ : W.Ω i, (∀ α cf o, W.Γs i α cf o = 1) ∧ ∀ f : W.Ω i → ℂ, ∫ o, f o ∂W.μΩ i = f o₀
  rank : ∀ π, W.Pool c i π → 1 ≤ B.rank π
  pfD : ∀ κ κ₁ : Kind B, DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
    {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re}
  pair : ∀ (γ : ℂ) ξ ξ₁ x x₁, FactorConvergenceClaims.MembersInStrip W c i x ξ → FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re → ‖pfG W γ ξ ξ₁‖ ≤ L
  fin : ∀ a ∈ a₀ :: legs, (Function.support a).Finite
  leg : ∀ a ∈ a₀ :: legs, ∀ (α : ℂ) ξ, FactorConvergenceClaims.MembersInStrip W c i (2 * W.ι i) ξ → 0 ≤ α.re →
    ‖pr a (sh (chG W ξ) α)‖ ≤ L ∧ ‖src W a α ξ‖ ≤ L
  ball : ∀ (m : ℕ) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ), m ≤ c.R →
    (∀ k, FactorConvergenceClaims.MembersInStrip W c i (2 * W.ι i) (ξ k) ∧ 0 ≤ (α k).re) →
    ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)
  meanB : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ L

theorem norm_prod_le_pow {α : Type} (l : List α) (f : α → ℂ) (e : α → ℕ) {L : ℝ} (h : ∀ a ∈ l, ‖f a‖ ≤ L ^ e a)
    (hL : 0 ≤ L) : ‖(l.map f).prod‖ ≤ L ^ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, pow_add, norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb])) (norm_nonneg _) (by positivity)

theorem P_prod {Y α : Type} {V : Set Y} {P : (Y → ℂ) → Prop} (hR : Reg W c i V P) (l : List α) (f : α → Y → ℂ)
    (h : ∀ a ∈ l, P (f a)) : P fun y => (l.map fun a => f a y).prod := by
  induction l with
  | nil => simpa using hR.const 1
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact hR.mul _ _ (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem P_sum {Y α : Type} {V : Set Y} {P : (Y → ℂ) → Prop} (hR : Reg W c i V P) (l : List α) (f : α → Y → ℂ)
    (h : ∀ a ∈ l, P (f a)) : P fun y => (l.map fun a => f a y).sum := by
  induction l with
  | nil => simpa using hR.const 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hR.add _ _ (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem pred_finset_sum_of_reg {Y α : Type} {V : Set Y} {P : (Y → ℂ) → Prop} (hR : Reg W c i V P) (F : Finset α) (f : α → Y → ℂ)
    (h : ∀ a ∈ F, P (f a)) : P fun y => ∑ a ∈ F, f a y := by
  simpa [Finset.sum_map_toList] using P_sum hR F.toList f fun a ha => h a (Finset.mem_toList.1 ha)

def flat (gs : List (Grp B)) : List (ℂ × Ptc B) := gs.flatMap fun g => g.2.map fun ξ => (g.1, ξ)

theorem sh_sum (l : List (Ptc B)) (α : ℂ) : sh (W.J l) α = (l.map fun ξ => sh (W.chg ξ) α).sum := by
  induction l with
  | nil => funext p; simp [TowerWithFamilies.J, sh]
  | cons a l ih =>
    funext p
    have := congrFun ih p
    simp only [sh, TowerWithFamilies.J, List.map_cons, List.sum_cons, Pi.add_apply, add_mul] at this ⊢
    rw [this]

theorem totalGroupData_flat (gs : List (Grp B)) : TotalGroupData W gs = ((flat gs).map fun x => sh (W.chg x.2) x.1).sum := by
  induction gs with
  | nil => simp [TotalGroupData, flat]
  | cons g gs ih =>
    simp only [TotalGroupData, flat, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map] at ih ⊢
    rw [ih, sh_sum]
    rfl

theorem chG_inl (ξ : Ptc B) : chG W (Sum.inl ξ.1, ξ.2) = W.chg ξ := by
  simp [chG, kindPointMembers, TowerWithFamilies.J]

theorem pr_eq_sum_toFinset_support {a : B.P → ℂ} (h : (Function.support a).Finite) (b : B.P → ℂ) :
    pr a b = ∑ p ∈ h.toFinset, a p * b (bar p) :=
  tsum_eq_sum fun p hp => by simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp; simp [hp]

theorem pr_list_sum₂ {a : B.P → ℂ} (h : (Function.support a).Finite) {α : Type} (l : List α) (f : α → B.P → ℂ) :
    pr a (l.map f).sum = (l.map fun x => pr a (f x)).sum := by
  induction l with
  | nil => simp [pr_eq_sum_toFinset_support h]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [pr_eq_sum_toFinset_support h, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cross_perm : ∀ {gs gs' : List (Grp B)}, List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) gs gs' →
    cross W gs = cross W gs' := by
  intro gs gs' h
  induction h with
  | nil => rfl
  | @cons g g' l l' hg hl ih =>
    simp only [cross, ih]
    congr 1
    clear ih
    induction hl with
    | nil => rfl
    | @cons x x' t t' hx ht ih2 =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih2, hg.1, hx.1]
      congr 1
      rw [(hg.2.map _).prod_eq]
      exact congrArg List.prod (List.map_congr_left fun ξ _ => (hx.2.map _).prod_eq)

theorem perm_mid (pre : List (Grp B)) (α : ℂ) {cf cf' : List (Ptc B)} (h : cf.Perm cf') (gs : List (Grp B)) :
    List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) (pre ++ (α, cf) :: gs) (pre ++ (α, cf') :: gs) := by
  have r : ∀ l : List (Grp B), List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) l l := fun l => by
    induction l with
    | nil => exact List.Forall₂.nil
    | cons g l ih => exact List.Forall₂.cons ⟨rfl, List.Perm.refl _⟩ ih
  induction pre with
  | nil => exact List.Forall₂.cons ⟨rfl, h⟩ (r gs)
  | cons g pre ih => exact List.Forall₂.cons ⟨rfl, List.Perm.refl _⟩ ih

theorem totalGroupData_perm {gs gs' : List (Grp B)} (h : List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) gs gs') :
    TotalGroupData W gs = TotalGroupData W gs' := by
  induction h with
  | nil => rfl
  | @cons g g' l l' hg hl ih =>
    simp only [TotalGroupData, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hg.1]
    simp only [TowerWithFamilies.J, (hg.2.map W.chg).sum_eq]

def RankTruncatedIntegrand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (gs : List (Grp B)) : ℂ :=
  if rkG gs ≤ c.R then integrand W i a₀ la lo gs else 0

theorem zip_perm (la : List (B.P → ℂ)) {gs gs' : List (Grp B)}
    (h : List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) gs gs') :
    (la.zip gs).map (fun x => pr x.1 (W.J x.2.2)) = (la.zip gs').map fun x => pr x.1 (W.J x.2.2) := by
  induction h generalizing la with
  | nil => rfl
  | cons hg hl ih =>
    cases la with
    | nil => rfl
    | cons a la =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ih la]
      simp only [TowerWithFamilies.J, (hg.2.map W.chg).sum_eq]

theorem HI_perm {legs : List (B.P → ℂ)} {a₀ : B.P → ℂ} {L M₀ : ℝ} (X : Ctx W c i legs a₀ L M₀) (la lo : List (B.P → ℂ))
    (pre : List (Grp B)) (α : ℂ) (cf cf' : List (Ptc B)) (gs : List (Grp B)) (h : cf.Perm cf') :
    RankTruncatedIntegrand W c i a₀ la lo (pre ++ (α, cf) :: gs) = RankTruncatedIntegrand W c i a₀ la lo (pre ++ (α, cf') :: gs) := by
  have hh := perm_mid pre α h gs
  have e : rkG (pre ++ (α, cf) :: gs) = rkG (pre ++ (α, cf') :: gs) := by
    simp [rkG, rkL, (h.map fun ξ => B.rank ξ.1).sum_eq]
  obtain ⟨o₀, hΓ, hint⟩ := X.point
  have ht : List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2.Perm g'.2) (pre ++ (α, cf) :: gs).tail
      (pre ++ (α, cf') :: gs).tail := by
    generalize pre ++ (α, cf) :: gs = l at hh ⊢
    generalize pre ++ (α, cf') :: gs = l' at hh ⊢
    cases hh with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h
  simp only [RankTruncatedIntegrand, e, integrand, cross_perm hh, totalGroupData_perm hh, zip_perm la ht, hΓ, hint]
  simp

end ArtinGaloisProofs.GroupExpansionBounds
