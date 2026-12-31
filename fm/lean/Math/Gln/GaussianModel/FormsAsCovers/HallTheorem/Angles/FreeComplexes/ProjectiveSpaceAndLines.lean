import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Defs
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.TwistedConstantComplexes

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial Signs

theorem good_free {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] {r : ℕ}
    (𝔸 : Axes (Deg ω) r) {R : Type} [Ring R] {a b : G} (W : ModuleCat.{0} R)
    (H : ∀ q, (∀ d, ¬ Has (ω := ω) ⟨∅, q, a⟩ b d) ∧ (∀ c, ∃ n : ℕ, ∀ d, ¬ Has (ω := ω) ⟨∅, q, a⟩ (n • 𝔸.h + c) d) ∨
      ∃ m, (∀ s ∈ q, m s = 0) ∧ monomial m 1 ∈ (Ideal.span (.range 𝔸.x)).radical) : 𝔸.Good ((Fr ω a).obj W) b := by
  suffices ∀ p q W, 𝔸.Saturated ((((mk (ω := ω) p q a).functor (ModuleCat.{0} R)).mapHomologicalComplex _).obj W) b from
    (this _ _ _).of_iso ((HomologicalComplex.singleMapHomologicalComplex (Fr ω a) (.up ℤ) 0).app W)
  intro p q W
  induction p using Finset.induction generalizing q with
  | insert s p _ ih =>
    let S := split (ModuleCat.{0} R) (mk (ω := ω) p q a) s
    exact saturated₁ (S := .mk ((S.f.mapHomologicalComplex _).app W) ((S.g.mapHomologicalComplex _).app W)
      (HomologicalComplex.hom_ext _ _ fun n => congr_app S.zero (W.X n)))
      (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => split_exact _ s (W.X n)) (ih _) (ih _)
  | empty =>
    obtain ⟨no, h⟩ | ⟨m, z, h⟩ := H q
    · refine fun j => IsZero.isIso (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_part no))
        (𝔸.isZero_H (fun n k c m => (h c).imp fun l no b => ?_) b j) _
      suffices ((mk (ω := ω) ∅ q a).obj (W.X n)).act c b (𝔸.x k ^ l) = 0 from congr($this m)
      by_cases e : l • 𝔸.h + c = b
      · exact (isZero_part (e ▸ no)).eq_of_tgt ..
      · exact GrMod.act_of_ne _ (SetLike.pow_mem_graded _ (𝔸.mem k)) e
    · exact 𝔸.saturated_of_inverts ⟨monomial m 1, by simp [Subring.center_eq_top]⟩ (isWeightedHomogeneous_monomial _ m 1 (weight_exponent m)) h
        (fun n _ _ => isIso_act (by simpa)) b

theorem induction_from {G : Type} [PartialOrder G] [LocallyFiniteOrder G] {c : G} {P : G → Prop} (h : ∀ b ≥ c, (∀ a ≥ c, a < b → P a) → P b) :
    ∀ b ≥ c, P b := fun _ l => (bddBelow_Ici (a := c)).wellFoundedOn_lt.induction l h

variable {r : ℕ} {R : Type} [Ring R] [BigLength R]

instance : Height fun _ : Fin (r + 1) => (1 : ℤ) := ⟨.id _, fun _ => rfl⟩

instance : Height fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ) := ⟨.mk' (∑ i, · i) fun _ _ => Finset.sum_add_distrib, by simp⟩

theorem cohomologyLength_eq_zero_of_vanishing {n} {E : (space r).Large R} (h : VanishesAfterDifferences n E) {b j : ℤ} (z : ∀ c < b, b ≤ c + n → ∀ k, c + k + 1 = b + j → E.hl c k = 0) :
    E.hl b j = 0 := by
  induction n generalizing E b with
  | zero => exact isZero_iff.1 h ..
  | succ n ih =>
    obtain ⟨K, t, h⟩ := h
    have : K.hl (b - 1) j = 0 := ih h fun c _ _ k _ => by
      simpa [z (c + 1) (by omega) (by omega) k (by omega), z c (by omega) (by omega) (k + 1) (by omega)] using cohomologyLength_le_add t.rot c k
    simpa [this, z (b - 1) (by omega) (by omega) j (by omega)] using cohomologyLength_le_add t (b - 1) j

instance : Cells (space r) where
  ρ := r
  ρ_nonneg := by simp
  h_nonneg := by simp
  good W a b l := good_free _ W fun q => by
    by_cases! h : ∀ s, s ∈ q
    · have no {b} (l : a ≤ b + r) (d) : ¬ Has (ω := fun _ : Fin (r + 1) => (1 : ℤ)) ⟨∅, q, a⟩ b d := by
        rintro ⟨⟨-, k⟩, rfl⟩
        have := Finset.sum_le_card_nsmul .univ (d ·) (-1 : ℤ) fun s _ => by have := k s (h s); omega
        simp [wt] at l this; omega
      exact .inl ⟨no l, fun c => ⟨(a - c).toNat, no (by simp; omega)⟩⟩
    · obtain ⟨s, h⟩ := h
      exact .inr ⟨.single s 1, by grind, Ideal.le_radical (Ideal.subset_span ⟨s, rfl⟩)⟩
  generate {R _ _ Y d} h z := induction_from fun b l ih => by
    obtain rfl | l := l.eq_or_lt; exact z
    refine cohomologyLength_eq_zero_of_vanishing (vanishesAfterDifferences_succ Y) fun c p _ k _ => ?_
    obtain rfl | n := eq_or_ne k 0
    exacts [ih c (by omega) p, h c k (by omega) (by omega) (by simp; omega)]
  spread {R _ _ Y d} h := by
    simp only [← sub_le_iff_le_add] at h ⊢
    exact induction_from fun b l ih j p => (le_or_gt b d).elim (h b l · j p) fun _ =>
      cohomologyLength_eq_zero_of_vanishing (vanishesAfterDifferences_succ Y) fun c p _ k _ => ih c (by omega) p k (by omega)

@[simp] theorem ρ_space : Cells.ρ (space r) = r := rfl

instance : Spans (space r) X := ⟨fun m h => by
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).1 (by simpa [Finsupp.weight_apply, ← Nat.cast_inj (R := ℤ)] using h)
  exact ⟨i, rfl⟩⟩

theorem cohomologyLength_eq_zero_of_sub_single {Y : (lines r).Large R} {b : Fin r → ℤ} {j : ℤ} (i : Fin r) (h : Y.hl (b - Pi.single i 1) j = 0) (k : Y.hl (b - Pi.single i 1 - Pi.single i 1) (j + 1) = 0) :
    Y.hl b j = 0 := by
  have := Lines.Box.cohomologyLength_add_single_le Y i (b - Pi.single i 1) j
  rw [sub_add_cancel, h, k] at this
  simpa using this

instance : Cells (lines r) where
  ρ := 1
  ρ_nonneg := zero_le_one
  h_nonneg := zero_le_one
  good W a b l := good_free _ W fun q => by
    by_cases! h : ∃ i, ∀ e, (i, e) ∈ q
    · obtain ⟨i, h⟩ := h
      have no {b : Fin r → ℤ} (l : a i ≤ b i + 1) (d) : ¬ Has (ω := fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) ⟨∅, q, a⟩ b d := by
        rintro ⟨⟨-, k⟩, rfl⟩
        have := k _ (h 0); have := k _ (h 1); simp [wt, Fintype.sum_prod_type_right, Pi.single_apply] at l; omega
      exact .inl ⟨no (l i), fun c => ⟨(a i - c i).toNat, no (by simp; omega)⟩⟩
    · choose e h using h
      refine .inr ⟨∑ i, .single (i, e i) 1, fun s k => ?_, ?_⟩
      · simp [Finsupp.single_apply]; grind
      · simp only [monomial_sum_one]; exact Lines.Box.prod_mem_radical e
  generate {R _ _ Y d} h z := induction_from fun b l ih => by
    obtain rfl | p := l.eq_or_lt; exact z
    obtain ⟨-, i, p⟩ := Pi.lt_def.1 p
    have k : d ≤ b - Pi.single i 1 - Pi.single i 1 + 1 := fun k => by have := l k; simp [Pi.single_apply]; grind
    exact cohomologyLength_eq_zero_of_sub_single i (ih _ (fun k => by have := l k; simp [Pi.single_apply]; grind) (by simp)) (h _ _ (by simp) k (by simpa))
  spread {R _ _ Y d} h := by
    simp only [← sub_le_iff_le_add] at h ⊢
    refine induction_from fun b l ih j p => ?_
    by_cases! m : ∀ i, b i ≤ d i; exact h b l m j p
    obtain ⟨i, m⟩ := m
    refine cohomologyLength_eq_zero_of_sub_single i (ih _ (fun k => ?_) (by simp) j p) (ih _ (fun k => ?_) ((sub_lt_self _ (by simp)).trans (by simp)) _ (by omega)) <;>
    · have := l k; simp [Pi.single_apply] at this ⊢; grind

@[simp] theorem ρ_lines : Cells.ρ (lines r) = 1 := rfl

def corner (e : Fin r → Fin 2) : MvPolynomial (Fin r × Fin 2) ℤ := ∏ i, X (i, e i)

instance : Spans (lines r) corner := ⟨fun m h => by
  refine ⟨fun i => if m (i, 0) = 1 then 0 else 1, (monomial_sum_one ..).symm.trans (congrArg (monomial · 1) ?_)⟩
  ext ⟨i, k⟩
  have := congr_fun h i
  simp [weight_exponent, wt, Fintype.sum_prod_type_right, Pi.single_apply] at this
  simp [Finsupp.single_apply, ite_and, -Finset.sum_boole]
  fin_cases k <;> simp <;> grind⟩

end FormsAsCovers.Hall.Angles.Free
