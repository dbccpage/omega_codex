import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.OrderProperties
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.TotalSpacePlaces

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Grand Grand.Place Grand.Toric FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Powers.Bands FormsAsCovers.Period.Over Hartogs

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}

local notation "𝔽" => CoverField.of N

theorem AreEquations.orders {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) (𝓜 : (𝔽).Moderate) (𝓣 : (𝔽).Two) :
    ∀ᶠ p in R.ext.copies, ∀ U cauchy ⦃n : ℕ⦄ [HasField n] [NeZero n] [Subsingleton (NumberField.InfinitePlace (Fld n))] ⦃𝓖 : Setting L n⦄ ⦃𝓗 : Setting L (base n)⦄
      (J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..)) ⦃P : Type⦄ [Meets (2 * frank n - 1) P] ⦃x : P → _⦄ ⦃S⦄, Realises x J.numbers S →
      ∀ o : Triple L' Z →ₗ[ℝ] P → ℝ, (∀ E ∈ D.range, ∃ χ, D χ = E ∧ ∀ q, o E q = extra (x q).2 χ) → Orders R.curve (almost P) D.range o := by
  obtain ⟨e, h⟩ := h
  have count := Set.countable_range e
  filter_upwards [ae_nonneg rich count, most_member rich count, eventually_countable_forall.2 fun k : ℕ × ℕ => eventually_imp_distrib_left.2
    fun (⟨_, h⟩ : ∃ E, (e k.1).Has E (1 / (k.2 + 1))) => (e k.1).tied.choose_spec.1.nearIso (Eventually.mono h fun _ => And.left)]
    with p nonneg member iso U cauchy n _ _ _ 𝓖 𝓗 J P _ x T r o name
  let ord (S : SquarePlaces N) (χ) := S.order (((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy).u (0, χ))
  have knows (S χ) : Knows (Set.range e) p S (D χ) (ord S χ) := fun t ε pos => by
    have V := (𝓜.sqFactor 𝓣).isUnits
    obtain ⟨i, low, small⟩ := ((eventually_low S (scalarlike U (t • χ)) (fun b => cauchy _ (listed_mem b) _) (half_pos pos)).and
      (Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (show 0 < ε / 10 by positivity)))).exists
    obtain ⟨j, has, c⟩ := h (t • χ) i
    obtain ⟨a, eq, near⟩ := (c p).near (iso (j, i) ⟨_, has⟩)
    refine ⟨_, ⟨j, rfl⟩, has_mono (map_rat_smul D t χ ▸ has) (by linarith), (low a eq).move (by linarith) ?_⟩
    filter_upwards [order_smul U S t χ, order_smul V S 0 0, S.order_mul (scalarlike V 0) (scalarlike U χ)] with y a b c
    rw [zero_smul, zero_smul] at b
    exact (a.trans (congrArg (t • ·) (c.trans (add_eq_right.2 b)).symm)).ge
  choose! χ is value using name
  replace knows (S) {E} (m : E ∈ D.range) := is E m ▸ knows S (χ E)
  have lin (E) := (isPolytope_lin ((0, χ E) : Wide n)).toric
  constructor
  · intro E X Y m a b pos lX lY
    refine (almost_of_moderate r (ι := Unit) (t := {χ E, χ (0, X, 0), χ (0, 0, Y)}) (fun _ => (((lin (0, X, 0)).inf .zero).add ((lin (0, 0, Y)).inf .zero)).sub (lin E))
      (by simp) fun S => (nonneg S (knows S m) (knows S a) (knows S b) pos lX lY).mono fun y l G eq ε p => ⟨(), ?_⟩).mono fun q l => ?_
    · change min (G _) 0 + min (G _) 0 - G _ ≤ _
      rw [eq _ (by simp), eq _ (by simp), eq _ (by simp)]; exact (sub_nonpos.2 l).trans p.le
    · rw [value _ m, value _ a, value _ b, ← sub_nonpos]
      exact le_of_forall_gt_imp_ge_of_dense fun ε p => by simpa [Period.Over.val] using l ε p
  intro X E E₁ E₂ a b m mem
  refine (almost_of_moderate r (ι := ℕ × ℕ) (t := {χ (0, X, 0), χ (0, 0, X)} ∪ ⋃ k, {χ (E k), χ (E₁ k), χ (E₂ k)})
    (fun k => (((lin (E₁ k.1)).inf (lin (E₂ k.1))).sub (lin (E k.1))).add ((((lin (0, X, 0)).inf .zero).add ((lin (0, 0, X)).inf .zero)).nsmul k.2)) (by simp)
    fun S => ?_).mono fun q l p₁ p₂ ε pos => ?_
  · have ae (j : ℕ) : ∀ᵐ y ∂S.μ, ∃ k, 0 ≤ ord S (χ (0, X, 0)) y → 0 ≤ ord S (χ (0, 0, X)) y →
        min (ord S (χ (E₁ k)) y) (ord S (χ (E₂ k)) y) ≤ ord S (χ (E k)) y + 1 / (j + 1) := ae_of_most fun σ pos => by
      obtain ⟨δ, p, most⟩ := member S _ (lt_min pos (Nat.one_div_pos_of_nat (n := j)))
      obtain ⟨k, mem⟩ := mem δ p
      exact (most (knows S a) (knows S b) (knows S (m k).1) (knows S (m k).2.1) (knows S (m k).2.2) mem).mono (by simp)
        (.of_forall fun _ l => ⟨k, fun a b => (l a b).trans (by simp)⟩)
    filter_upwards [MeasureTheory.ae_all_iff.2 ae] with y l G (eq : ∀ χ ∈ _, G (0, χ) = ord S χ y) ε pos
    obtain ⟨j, small⟩ := exists_nat_one_div_lt pos
    obtain ⟨k, l⟩ := l j
    suffices ∃ i : ℕ, min (G (0, χ (E₁ k))) (G (0, χ (E₂ k))) - G (0, χ (E k)) + i • (min (G (0, χ (0, X, 0))) 0 + min (G (0, χ (0, 0, X))) 0) ≤ ε from
      this.elim fun i h => ⟨(k, i), h⟩
    iterate 3 rw [eq _ (.inr (Set.mem_iUnion.2 ⟨k, by simp⟩))]
    iterate 2 rw [eq _ (.inl (by simp))]
    generalize ord S (χ (0, X, 0)) y = s, ord S (χ (0, 0, X)) y = t at l ⊢
    by_cases c : 0 ≤ s ∧ 0 ≤ t
    · exact ⟨0, by rw [zero_smul]; linarith [l c.1 c.2]⟩
    exact (exists_lt_nsmul (a := -(min s 0 + min t 0)) (by clear * - c; grind) (min (ord S (χ (E₁ k)) y) (ord S (χ (E₂ k)) y) - ord S (χ (E k)) y)).imp fun _ l => by
      rw [smul_neg] at l; linarith
  obtain ⟨k, l⟩ := l ε pos
  rw [value _ ‹_›] at p₁ p₂
  exact ⟨k.1, by rw [value _ (m _).1, value _ (m _).2.1, value _ (m _).2.2, ← sub_le_iff_le_add']; simpa [Period.Over.val, p₁, p₂] using l⟩

end FormsAsCovers.Cover
