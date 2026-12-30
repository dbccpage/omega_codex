import Gln.GaussianModel.FiniteCovers.Square.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs Filter MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {w : ℕ} {x : ℝ} {φ ψ : Z → ℝ} {J J' J'' : L.Place → ℝ} {B X : L.Sub Unit}

def Coprime (J J' : L.Place → ℝ) : Prop := ∀ᵐ v, J v = 0 ∨ J' v = 0

namespace Coprime

theorem symm (h : Coprime J J') : Coprime J' J := h.mono fun _ => Or.symm

theorem zero (J : L.Place → ℝ) : Coprime J 0 := .of_forall fun _ => .inr rfl

theorem add (h : Coprime J J') (k : Coprime J J'') : Coprime J (J' + J'') := by
  filter_upwards [h, k] with v a b; rcases a with a | a <;> rcases b with b | b <;> simp [a, b]

theorem smul (h : Coprime J J') (t : ℝ) : Coprime J (t • J') := h.mono fun _ a => a.imp_right fun a => by simp [a]

theorem sum {ι : Type*} {s : Finset ι} {E : ι → L.Place → ℝ} (h : ∀ i ∈ s, Coprime J (E i)) : Coprime J (∑ i ∈ s, E i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero J) h

theorem add_eq (h : Coprime J J') (a : 0 ≤ᵐ[volume] J) (b : 0 ≤ᵐ[volume] J') : J + J' =ᵐ[volume] J ⊔ J' := by
  filter_upwards [h, a, b] with v h (a : 0 ≤ J v) (b : 0 ≤ J' v); rcases h with h | h <;> simp [h, a, b]

end Coprime

namespace Plane
variable (P : Plane L Z)

abbrev Fin (ψ : Z → ℝ) : Prop := P.c.square.Fin ψ

abbrev E (ψ : Z → ℝ) : ℝ := P.c.square.E ψ

abbrev Γ (w : ℕ) (B : L.Sub Unit) : L.Sub Unit := (P.F w).Γ B

theorem energy_ne_top : P.energy ψ ≠ ⊤ ↔ P.Fin ψ := Crossings.energy_ne_top _

theorem energy_eq (h : P.Fin ψ) : P.energy ψ = .ofReal (P.E ψ) := by simp [GaussianFoundations.Curve.energy, show P.c.square.Fin ψ from h]

theorem fin_of_energy_le (n : 0 ≤ x) (h : P.energy ψ ≤ .ofReal x) : P.Fin ψ ∧ P.E ψ ≤ x :=
  have f := P.energy_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  ⟨f, (ENNReal.ofReal_le_ofReal_iff n).1 (P.energy_eq f ▸ h)⟩

theorem rat_of_const {ι : Type} [Finite ι] {X : L.Sub ι} (h : P.Const X) : P.Rat X := P.c.alg_of_const h
theorem neutral_of_const {ι : Type} [Finite ι] {X : L.Sub ι} (h : P.Const X) : Neutral X := P.c.C.neutral h
theorem rat_step {Y' Y : L.Sub Unit} (y' : P.Rat Y') (y : P.Rat Y) (h : IsSubbundlePair Y' Y) (a : ℝ) : P.Rat (step Y' Y a) := P.c.square.alg_step y' y h a

theorem off (w) (r : P.Rat B) (o : On P.sitesᶜ B) : (P.F w).Off B := ⟨P.c.reg_of_alg r, On.mono o (compl_subset_compl.2 (P.sites_le w))⟩

@[simp] theorem rat_K (w ψ) : P.Rat (P.K w ψ) := (P.F w).alg_K ψ
@[simp] theorem on_K (w ψ) : On P.sites (P.K w ψ) := P.M.on_K w ψ
@[simp] theorem const_T (w x) : P.Const (P.T w x) := (P.F w).const_T x
@[simp] theorem on_T (w x) : On P.sites (P.T w x) := (P.F w).on_T' (P.sites_le w)
@[simp] theorem const_Γ (w B) : P.Const (P.Γ w B) := (P.F w).const_Γ B
@[simp] theorem const_van (w J) : P.Const (P.van w J) := Class.pack _ (P.frame w).const (P.c.σ.vanLaws.const ..)
theorem on_van' (w J) : On (P.F w).sites (P.van w J) := (P.frame w).on_pack (P.c.σ.vanLaws.on ..)
@[simp] theorem on_van (w J) : On P.sites (P.van w J) := On.mono (P.on_van' w J) (P.sites_le w)

theorem van_eq (w) (r : P.c.Regular J) : P.van w J = (P.F w).van ⟨J, r⟩ := rfl

@[simp] theorem K_zero (w) : P.K w 0 = ⊤ := (P.F w).K_zero
theorem K_sup (w) (p : IsProfile φ) (q : IsProfile ψ) : P.K w (φ ⊔ ψ) = P.K w φ ⊓ P.K w ψ := (P.F w).K_sup p q
theorem K_anti (w) (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : P.K w ψ ≤ P.K w φ := (P.F w).K_anti p q l
theorem tr_K (w) (p : IsProfile φ) (u) : P.c.tr u (P.K w φ) = P.K w (Z.shift u φ) := (P.F w).tr_K p u

theorem K_add (w) (p : IsProfile φ) (q : IsProfile ψ) (d : φ ⊓ ψ = 0) : P.K w (φ + ψ) = P.K w φ ⊓ P.K w ψ := by
  rw [← P.K_sup w p q, ← inf_add_sup, d, zero_add]

theorem T_mono (w) : Monotone (P.T w) := (P.F w).T_mono

@[simp] theorem van_zero (w) : P.van w 0 = ⊤ := (P.F w).van_zero

theorem van_congr (w) (h : J =ᵐ[volume] J') : P.van w J = P.van w J' := congrArg (pack _) (P.c.σ.vanLaws.congr h _)

theorem van_sup (w) (r : P.c.Regular J) (r' : P.c.Regular J') : P.van w (J ⊔ J') = P.van w J ⊓ P.van w J' :=
  (congrArg (pack _) (P.c.σ.vanLaws.sup r r' _)).trans ((P.frame w).packing.packs.pack_inf ..)

theorem van_add (w) (r : P.c.Regular J) (r' : P.c.Regular J') (h : Coprime J J') : P.van w (J + J') = P.van w J ⊓ P.van w J' :=
  (P.van_congr w (h.add_eq r.nonneg r'.nonneg)).trans (P.van_sup w r r')

theorem van_anti (w) (r : P.c.Regular J) (r' : P.c.Regular J') (l : J ≤ᵐ[volume] J') : P.van w J' ≤ P.van w J :=
  pack_mono (P.c.σ.van_anti r r' l _)

theorem Γ_const (w) (c : P.Const X) (o : On P.sitesᶜ X) : P.Γ w X = X := (P.F w).Γ_const c (P.off w (P.rat_of_const c) o).on

theorem isBundle_K (w) (h : P.Fin ψ) : Bdl (P.K w ψ) := (P.F w).bundle_kernel_of_finite h

theorem comass_mul_le (o : IsOpenProfile ψ) (b : Bdl X) (l : X ≤ P.K w ψ) : comass ψ * rk X ≤ ht X := (P.F w).comass_mul_le o b l

variable (n : 0 < w)
include n

theorem le_width (l : x ≤ w) : x ≤ (P.F w).width := l.trans (P.width n).ge

theorem T_width : P.T w w = ⊤ := P.width n ▸ (P.F w).T_width

theorem rk_T (l : x ≤ w) : w * rk (P.T w x) = max x 0 := P.width n ▸ (P.F w).rk_T (P.le_width n l)

theorem rk_K_T (p : IsProfile ψ) (l : x ≤ w) : w * rk (P.K w ψ ⊓ P.T w x) = max (x - mass ψ) 0 := P.width n ▸ (P.F w).rk_K_T p (P.le_width n l)

theorem mul_rk_K (p : IsProfile ψ) (m : mass ψ ≤ w) : w * rk (P.K w ψ) = w - mass ψ := by simpa [P.T_width n, m] using P.rk_K_T n p le_rfl

theorem rk_K (p : IsProfile ψ) (m : mass ψ ≤ w) : rk (P.K w ψ) = 1 - mass ψ / w := by
  have := P.mul_rk_K n p m; field_simp; linarith

theorem K_inf (p : IsProfile φ) (q : IsProfile ψ) (m : mass (φ ⊔ ψ) ≤ w) : P.K w (φ ⊓ ψ) = P.K w φ ⊔ P.K w ψ := (P.F w).K_inf p q (P.le_width n m)

theorem dist_K_le (p : IsProfile φ) (q : IsProfile ψ) : w * dist (P.K w φ) (P.K w ψ) ≤ Z.dist₁ φ ψ := P.width n ▸ (P.F w).dist_K_le p q

theorem K_sup_T (p : IsProfile ψ) (m : mass ψ ≤ x) (l : x ≤ w) : P.K w ψ ⊔ P.T w x = ⊤ := by
  refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 n))
  have a := P.rk_K_T n p l; have b := P.rk_T n l
  rw [max_eq_left (sub_nonneg.2 m)] at a; rw [max_eq_left ((mass_nonneg p).trans m)] at b
  simp only [rk_top, Nat.card_unique, Nat.cast_one]
  linarith [congrArg ((w : ℝ) * ·) (rk_sup_add_inf (P.K w ψ) (P.T w x)), P.mul_rk_K n p (m.trans l)]

theorem rk_van_K (r : P.c.Regular J) (p : IsProfile ψ) (l : x ≤ w) : w * rk (P.van w J ⊓ P.K w ψ ⊓ P.T w x) = max (x - (∫ v, J v) - mass ψ) 0 :=
  P.width n ▸ (P.F w).rk_van_K ⟨J, r⟩ p (P.le_width n l)

theorem rk_van (r : P.c.Regular J) : w * rk (P.van w J) = max (w - ∫ v, J v) 0 := P.width n ▸ (P.F w).rk_van ⟨J, r⟩

theorem ht_K_T (h : P.Fin ψ) (m : mass ψ < x) (l : x ≤ w) : w * ht (P.K w ψ ⊓ P.T w x) = (x - mass ψ) * comass ψ + P.E ψ :=
  P.width n ▸ (P.F w).ht_K_T h m (P.le_width n l)

theorem ht_K (h : P.Fin ψ) (m : mass ψ < w) : w * ht (P.K w ψ) = (w - mass ψ) * comass ψ + P.E ψ := by
  simpa [P.T_width n] using P.ht_K_T n h m le_rfl

theorem rk_sections (b : P.Rat B) (o : On P.sitesᶜ B) (r : P.c.Regular J) (p : IsProfile ψ) (l : x ≤ w) :
    w * rk (P.Γ w B ⊓ P.van w J ⊓ P.K w ψ ⊓ P.T w x) = h0 ⊥ B (x - (∫ v, J v) - mass ψ) :=
  P.width n ▸ (P.F w).rk_sections_K B ⟨J, r⟩ p (P.le_width n l) (P.off w b o)

theorem rk_Γ (b : P.Rat B) (o : On P.sitesᶜ B) : w * rk (P.Γ w B) = h0 ⊥ B w := P.width n ▸ (P.F w).rk_Γ B (P.off w b o)

end Plane
end FiniteCoverTheory
