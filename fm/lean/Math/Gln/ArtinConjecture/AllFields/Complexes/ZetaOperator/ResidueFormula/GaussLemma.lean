import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.InvariantCochains
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.AlternatingForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open ArtinSoluble.Z.K (cob cob_sum)
open Finset
variable {G Y R : Type} [CommRing R] [AddCommGroup G] [AddCommGroup Y] [Fintype Y] {q r : ℕ} [NeZero q]

def prim (f : ℤ → R) (m : ℤ) : R := ∑ i ∈ range m.toNat, f i - ∑ i ∈ range (-m).toNat, f (-1 - i)

theorem prim_succ (f : ℤ → R) (m) : prim f (m + 1) - prim f m = f m := by
  unfold prim
  by_cases h : 0 ≤ m
  · rw [show (m + 1).toNat = m.toNat + 1 by omega, show (-(m + 1)).toNat = (-m).toNat by omega, sum_range_succ, Int.toNat_of_nonneg h]; ring
  · rw [show (m + 1).toNat = m.toNat by omega, show (-m).toNat = (-(m + 1)).toNat + 1 by omega, sum_range_succ,
      show -1 - ((-(m + 1)).toNat : ℤ) = m by omega]; ring

theorem prim_eq (P Q : ℤ → R) (h : ∀ m, P (m + 1) - P m = Q (m + 1) - Q m) (u v) : P v - P u = Q v - Q u := by
  have : Function.Periodic (fun m => P m - Q m) 1 := fun m => by linear_combination h m
  have k m : P m - Q m = P 0 - Q 0 := by simpa using this.int_mul_eq m
  linear_combination k v - k u

theorem prim_shift {f f' : ℤ → R} {a} (h : ∀ m, f' (a + m) = f m) (u v) : prim f' (a + v) - prim f' (a + u) = prim f v - prim f u :=
  prim_eq (fun m => prim f' (a + m)) _ (fun m => by rw [← add_assoc, prim_succ, prim_succ, h]) u v

variable (t : G →+ ZMod q) (κ : G →+ Y)

structure Residue (A : (Y → List G → R) →ₗ[R] R) (Z : (ZMod q → List G → R) →ₗ[R] R) : Prop where
  cycle : ∀ f, IsInvariantCoboundary₂ t f → Z f = 0
  rel : ∀ f, IsInvariantCocycle (κ.prod t) f → A (fun y => ∑ i, f (y, i)) = Z fun i => ∑ y, f (y, i)

structure Chart (ι : ZMod q →+ Y) (ν : Y → ZMod q) (γ : Y) (e : G →+ ℤ) : Prop where
  add : ∀ y i, ν (y + ι i) = ν y + i
  act : ∀ g y, ν (κ g + y) = t g + ν (y + e g • γ)

def carry (u v w : G) : R := -((((t (v - u)).val + (t (w - v)).val) / q : ℕ) : R)

def toR (ρ : ZMod q →+* R) : G →+ R := ρ.toAddMonoidHom.comp t
variable (R) in
def intCastComp (e : G →+ ℤ) : G →+ R := (Int.castAddHom R).comp e

def word (ρ : ZMod q →+* R) (σ : Fin (r + 1)) (τ : Fin (r + 1) → G →+ ZMod q) : List (CyclicPatchedModules.Cap r) → List G → R
  | [] => one
  | some a :: η => mulCoboundary (toR (τ a) ρ) (word ρ σ τ η)
  | none :: η => cupTwoCochain (carry (τ σ)) (word ρ σ τ η)

variable {t κ} {A : (Y → List G → R) →ₗ[R] R} {Z : (ZMod q → List G → R) →ₗ[R] R} {ι : ZMod q →+ Y} {ν : Y → ZMod q} {γ : Y} {e : G →+ ℤ}
  (ρ : ZMod q →+* R)

theorem Residue.left (h : Residue t κ A Z) (f) : IsInvariantCoboundary₂ κ f → A f = 0 := by
  rintro ⟨b, c, k⟩
  obtain ⟨b', c', k'⟩ : ∃ b' : Y × ZMod q → List G → R, IsC (κ.prod t) b' ∧ ∀ y s, ∑ i, b' (y, i) s = b y s := by
    refine ⟨_, IsC.isInvariantCochain_cupZeroCochain (κ := κ.prod t) (f := fun z => b z.1) ⟨fun _ => c.nil _, fun g z => c.inv g z.1⟩ fun z => if z.2 = 0 then 1 else 0, ?_⟩
    rintro y (_ | ⟨v, s⟩) <;> simp [cupZeroCochain, c.nil, sub_eq_zero]
  refine Eq.trans (congrArg A ?_) ((h.rel _ (IsInvariantCoboundary₂.isZ ⟨b', c', fun _ => rfl⟩)).trans (h.cycle _ ⟨fun i s => ∑ y, b' (y, i) s,
    ⟨by simp [c'.nil], fun g i s => ?_⟩, fun i => funext fun s => by simp [cob_sum]⟩))
  · ext y s; simp only [Finset.sum_apply, ← cob_sum, k', ← k]
  · rw [← Equiv.sum_comp (Equiv.addLeft (κ g))]; exact sum_congr rfl fun y _ => c'.inv g (y, i) s

namespace Chart
variable (c : Chart t κ ι ν γ e)
include c

theorem core (h : Residue t κ A Z) {θ : List G → R} (hθ : IsInvariantCocycle κ fun _ => θ) (w : Y → R) (w1 : ∀ y i, w (y + ι i) = w y)
    (w2 : ∀ g y, w (κ g + y) = w (y + e g • γ)) (P : Y → ℤ → R) (hP : ∀ y m, P y (m + 1) - P y m = w (y - m • γ)) :
    A (fun y => mulCoboundary (fun v => P y (e v)) θ) = (∑ y with ν y = 0, w y) * Z fun _ => mulCoboundary (intCastComp R e) θ := by
  let F (z : Y × ZMod q) (m : ℤ) : R := if ν (z.1 - m • γ) = z.2 then w (z.1 - m • γ) else 0
  have := h.rel _ ((hθ.const (κ.prod t)).mulCoboundary_isInvariantCocycle (fun z v => prim (F z) (e v)) fun g z u v => by
    simp only [map_add]
    refine prim_shift (fun m => ?_) _ _
    have : z.1 - (e g + m) • γ + e g • γ = z.1 - m • γ := by module
    simp only [F, Prod.fst_add, Prod.snd_add, AddMonoidHom.prod_apply, add_sub_assoc, c.act, w2, this, add_right_inj])
  rw [← smul_eq_mul, ← map_smul]
  refine Eq.trans (congrArg A (funext fun y => ?_)) (this.trans (congrArg Z (funext fun i => ?_)))
  · rw [← LinearMap.sum_apply, ← map_sum]
    refine muld_congr_of_sub_eq (fun u v => ?_) θ
    simp only [Finset.sum_apply]
    exact prim_eq (P y) (fun m => ∑ i, prim (F (y, i)) m) (fun m => by simp only [← sum_sub_distrib, prim_succ, hP]; simp [F]) _ _
  · rw [← LinearMap.sum_apply, ← map_sum, Pi.smul_apply, ← LinearMap.smul_apply, ← map_smul]
    refine muld_congr_of_sub_eq (fun u v => ?_) θ
    simp only [Finset.sum_apply]
    refine prim_eq (fun m => ∑ y, prim (F (y, i)) m) (fun m => (∑ y with ν y = 0, w y) * m) (fun m => ?_) (e u) (e v)
    simp only [← sum_sub_distrib, prim_succ]
    rw [← Equiv.sum_comp (Equiv.addRight (ι i + m • γ))]
    simp [F, ← add_assoc, c.add, w1, mul_add, sum_filter]

theorem sub (y v) : ν (y - κ v) = ν (y - e v • γ) - t v := by
  rw [sub_eq_neg_add, ← map_neg, c.act]; simp [sub_eq_add_neg, add_comm]

theorem step_act (g y) : ν (κ g + y - γ) - ν (κ g + y) = ν (y + e g • γ - γ) - ν (y + e g • γ) := by
  rw [add_sub_assoc, c.act, c.act, sub_add_eq_add_sub, add_sub_add_left_eq_sub]

theorem core_e (h : Residue t κ A Z) {θ : List G → R} (hθ : IsInvariantCocycle κ fun _ => θ) :
    A (fun _ => mulCoboundary (intCastComp R e) θ) = #{y | ν y = 0} * Z fun _ => mulCoboundary (intCastComp R e) θ :=
  (c.core h hθ (fun _ => 1) (by simp) (by simp) (fun _ m => m) (by simp)).trans (by simp)

theorem core_t (h : Residue t κ A Z) {θ : List G → R} (hθ : IsInvariantCocycle κ fun _ => θ) :
    A (fun _ => mulCoboundary (toR t ρ) θ) = ρ (∑ y with ν y = 0, ν (y - γ)) * Z fun _ => mulCoboundary (intCastComp R e) θ := by
  have := c.core h hθ (fun y => ρ (ν (y - γ) - ν y)) (fun y i => by rw [add_sub_right_comm, c.add, c.add]; simp)
    (fun g y => by rw [c.step_act]) (fun y m => ρ (ν (y - m • γ))) (by simp [add_smul, sub_sub])
  rw [← map_sum, sum_congr rfl fun y hy => show ν (y - γ) - ν y = ν (y - γ) by simpa using hy] at this
  rw [← this, ← add_zero (A _), ← h.left _ (hθ.isInvariantCoboundary_mulCoboundary fun y => ρ (ν y)), ← map_add]
  refine congrArg A (funext fun y => ?_)
  rw [Pi.add_apply, ← LinearMap.add_apply, ← map_add]
  exact muld_congr_of_sub_eq (by simp [c.sub, toR]) θ

theorem isInvariantCoboundary_cupTwoCochain_carry {f : Y → List G → R} (hf : IsInvariantCocycle κ f) : IsInvariantCoboundary₂ κ fun y => cupTwoCochain (carry t) (f y) := by
  obtain ⟨T, h1, h2⟩ : ∃ T : Y → G → ℤ, (∀ g y u v, T (κ g + y) (g + v) - T (κ g + y) (g + u) = T y v - T y u) ∧
      ∀ y u v, t (v - u) = (T y v - T y u : ℤ) := by
    let F (y : Y) (m : ℤ) : ℤ := (ν (y - m • γ - γ) - ν (y - m • γ)).val
    refine ⟨fun y v => prim (F y) (e v) - (ν (y - κ v)).val, fun g y u v => ?_, fun y u v => ?_⟩
    · have := prim_shift (f' := F (κ g + y)) (f := F y) (a := e g) (fun m => by
        simp only [F]
        rw [add_sub_assoc, c.step_act, show y - (e g + m) • γ + e g • γ = y - m • γ by module]) (e u) (e v)
      simp only [map_add, add_sub_add_left_eq_sub]; linear_combination this
    · have := prim_eq (fun m => ((prim (F y) m : ℤ) : ZMod q)) (fun m => ν (y - m • γ)) (fun m => by
        rw [← Int.cast_sub, prim_succ]; simp [F, add_smul, sub_sub]) (e u) (e v)
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, c.sub, map_sub]; linear_combination -this
  refine hf.isInvariantCoboundary_cupTwoCochain _ (fun y u v => (((T y v - T y u) / q : ℤ) : R)) (by simp [h1]) fun y u v w => ?_
  rw [carry, h2 y, h2 y, ← sub_add_sub_cancel' (T y v) (T y u) (T y w)]
  generalize T y v - T y u = a; generalize T y w - T y v = b
  have : (a + b) / q = (a % q + b % q) / q + (a / q + b / q) := by
    rw [← Int.add_mul_ediv_left _ _ (NeZero.natCast_ne q ℤ), Int.emod_def, Int.emod_def]; congr 1; ring
  rw [← Int.cast_natCast (R := R), Int.natCast_div, Nat.cast_add, ZMod.val_intCast, ZMod.val_intCast, this]
  simp only [Int.cast_add]; ring

theorem card : Fintype.card Y = q * #{y | ν y = 0} := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := ν) (t := univ) (by simp [Set.MapsTo]),
    sum_congr rfl fun i _ => (card_equiv (s := {y | ν y = 0}) (Equiv.addRight (ι i)) (by simp [c.add])).symm]
  simp

theorem transfer (x : Y) : ι (∑ y with ν y = 0, ν (y + x)) = #{y | ν y = 0} • x := by
  let f (x y : Y) := y + x + ι (-ν (y + x))
  have h0 x y : ν (f x y) = 0 := by simp only [f, c.add, add_neg_cancel]
  have h1 x y (h : ν y = 0) : f (-x) (f x y) = y := by
    simp only [f]; rw [add_right_comm (y + x) _ (-x), add_neg_cancel_right, c.add, h]; simp
  have : ∑ y with ν y = 0, f x y = ∑ y with ν y = 0, y := sum_nbij' (f x) (f (-x)) (by simp [h0]) (by simp [h0])
    (by simpa using h1 x) (by simpa using h1 (-x)) fun _ _ => rfl
  simp only [f, sum_add_distrib, map_neg, sum_neg_distrib, sum_const, add_assoc, add_eq_left, add_neg_eq_zero] at this
  rw [this, map_sum]

theorem symbol (g : G) : ι (#{y | ν y = 0} • t g - e g • ∑ y with ν y = 0, ν (y - γ)) = #{y | ν y = 0} • κ g := by
  have h1 := c.transfer (κ g)
  simp only [add_comm _ (κ g), c.act, sum_add_distrib, map_add, c.transfer, sum_const] at h1
  simp only [map_sub, map_zsmul, sub_eq_add_neg _ γ, c.transfer, ← h1]
  module

end Chart

variable {σ : Fin (r + 1)} {τ : Fin (r + 1) → G →+ ZMod q}

theorem word_cases (c : Chart (τ σ) κ ι ν γ e) (η : List (CyclicPatchedModules.Cap r)) : ((IsInvariantCoboundary₂ κ fun _ => word ρ σ τ η) ∧ η.length < CyclicPatchedModules.deg η) ∨
    ∃ l : List (Fin (r + 1)), η = l.map some ∧ l.length = CyclicPatchedModules.deg η ∧ IsInvariantCocycle κ fun _ => word ρ σ τ η := by
  induction η with
  | nil => exact .inr ⟨[], rfl, rfl, isInvariantCocycle_one κ⟩
  | cons a η ih =>
    have hd : CyclicPatchedModules.deg (a :: η) = (if a = none then 2 else 1) + CyclicPatchedModules.deg η := by simp [CyclicPatchedModules.deg, CyclicPatchedModules.capDeg]
    obtain ⟨b, l⟩ | ⟨l, rfl, k, z⟩ := ih <;> obtain _ | a := a
    · exact .inl ⟨c.isInvariantCoboundary_cupTwoCochain_carry b.isZ, by simp [hd]; omega⟩
    · exact .inl ⟨b.hom _, by simp [hd]; omega⟩
    · exact .inl ⟨c.isInvariantCoboundary_cupTwoCochain_carry z, by simp [hd]; omega⟩
    · exact .inr ⟨a :: l, rfl, by simp [hd]; omega, z.hom _⟩

theorem word_ofFn {m : ℕ} (v : Fin m → Fin (r + 1)) : word ρ σ τ (.ofFn (some ∘ v)) = wedge (.ofFn fun i => toR (τ (v i)) ρ) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.ofFn_succ]; exact congrArg (mulCoboundary _) (ih fun i => v i.succ)

theorem gauss_chart (two : IsUnit (2 : R)) (c : Chart (τ σ) κ ι ν γ e) (h : Residue (τ σ) κ A Z) (u : Fin (r + 1) → G)
    (dl : ∀ a, τ σ (u a) = if σ = a then 1 else 0) (span : ∀ g, (e g : R) = ∑ a, e (u a) * ρ (τ a g)) (he : ∃ a ≠ σ, IsUnit (e (u a) : R)) :
    ∃ (k : ℕ) (ψ : G → ZMod q), Fintype.card Y = q * k ∧ (∀ g, ι (ψ g) = k • κ g) ∧ ∀ η, CyclicPatchedModules.deg η = r → A (fun _ => word ρ σ τ η) =
      (-1) ^ σ.1 * Z (fun _ => word ρ σ τ (.ofFn (some ∘ σ.succAbove))) * ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * ρ (ψ (u i)) := by
  refine ⟨_, _, c.card, c.symbol, fun η hη => ?_⟩
  obtain ⟨b, l⟩ | ⟨l, rfl, k, -⟩ := word_cases ρ c η
  · have this i : CyclicPatchedModules.alt (some i :: η) = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun j => by
      rw [Matrix.of_apply, List.getElem?_eq_none (by simp; omega)]; simp
    simp [h.left _ b, this]
  obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn (d := r) (s := l) (by omega)
  have alt (x : Fin (r + 1) → R) : ∑ i, (CyclicPatchedModules.alt (some i :: .ofFn (some ∘ v)) : R) * x i = dual R r x fun i => Pi.single (v i) 1 := by
    induction x using Pi.single_induction with
    | zero => simp
    | add x y hx hy => simp [mul_add, sum_add_distrib, hx, hy]
    | single i x =>
      rw [sum_eq_single i (fun _ _ h => by simp [h]) (by simp), Pi.single_eq_same,
        show (Pi.single i x : Fin (r + 1) → R) = x • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, AlternatingMap.smul_apply,
        dual_apply, CyclicPatchedModules.alt, Int.cast_det, mul_comm, smul_eq_mul]
      congr 2
      ext j a
      cases j using Fin.cases <;> simp [Pi.single_apply, eq_comm]
  rw [List.map_ofFn, alt, word_ofFn, word_ofFn]
  obtain _ | r := r
  · obtain ⟨a, ha, -⟩ := he; exact (ha (by omega)).elim
  obtain ⟨L, hL⟩ := exists_alternating κ two A h.left (r + 1)
  obtain ⟨T, hT⟩ := exists_alternating (τ σ) two Z h.cycle (r + 1)
  obtain ⟨m, m1, m2⟩ : ∃ m : (Fin (r + 2) → R) →ₗ[R] G →+ R, (∀ a, m (Pi.single a 1) = toR (τ a) ρ) ∧ m (fun a => e (u a)) = intCastComp R e :=
    ⟨Fintype.linearCombination R fun a => toR (τ a) ρ, by simp, by ext g; simp [Fintype.linearCombination_apply, intCastComp, toR, ← span]⟩
  have := form_solve σ (L.compLinearMap m) (T.compLinearMap m) (fun a => e (u a)) #{y | ν y = 0} (ρ (∑ y with ν y = 0, ν (y - γ))) he ?_ ?_ ?_
  · have := DFunLike.congr_fun this fun i => Pi.single (v i) 1
    simp only [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, others, m1, hL, hT, smul_eq_mul] at this
    rw [this]
    congr 3
    ext a
    by_cases k : σ = a <;> simp [dl a, Pi.single_apply, eq_comm (a := a), mul_comm] <;> simp [k]
  all_goals
    refine AlternatingMap.ext fun w => ?_
    simp only [AlternatingMap.smul_apply, AlternatingMap.curryLeft_apply_apply, AlternatingMap.compLinearMap_apply, hL, hT, List.ofFn_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, m1, m2, wedge]
  · refine Eq.trans (congrArg Z (funext fun i => muld_congr_of_sub_eq ?_ _)) (h.cycle _ ((isInvariantCocycle_wedge (τ σ) (.ofFn fun i => m (w i))).isInvariantCoboundary_mulCoboundary fun i => -ρ i))
    simp [toR]
  · exact c.core_e h (isInvariantCocycle_wedge _ _)
  · exact c.core_t ρ h (isInvariantCocycle_wedge _ _)

end ArtinAllFields.Zeta.ResidueFormula
