import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ChartsAbsorbPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PencilFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ContractedCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ContractedChart

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface Pencils)
open FormsAsCovers.Tests.Hecke (Good)
attribute [-simp] Grand.Chain.val_apply

variable {P Q K J : Type} [Meets 1 P] {n N : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (G : Good n N) {M : Summit.Model P 2} {Y : M.Over}
  {f g : P → ℝ}

structure Joins (c : P → Chain (base n)) (R : Cross (surface Y ⊤) f) (X : Cross (surface Y ⊤) g) : Prop where
  shares : R.Shares X
  cap : R.A ∈ Scales.capped c
  node : ∃ k : ℝ, ∀ p, 0 < R.U p → 0 < R.z p → R.z p ≤ k * (c p).zFin G.v ∧ R.z p ≤ k * (c p).fieldMirror.zFin G.v
  other : ∃ k : ℝ, ∀ p, 0 < X.U p → 0 < X.z p → IsFinite (c p) ∨ IsQuaternion (c p) ∧ (c p).z + (c p).mirror.z ≤ k * X.z p

variable {G} in
theorem Joins.double {c} {R : Cross (surface Y ⊤) f} {X : Cross (surface Y ⊤) g} (h : Joins G c R X) : Joins G c R.double X :=
  ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4.elim fun c l => ⟨c + c, (add_le_add l l).trans (add_smul ..).ge⟩⟩, add_mem h.2 h.2, h.3, h.4⟩

variable {G} in
theorem Joins.exists_holds {c} {R : Cross (surface Y ⊤) f} {X : Cross (surface Y ⊤) g} (h : Joins G c R X) (fixed : ∀ p, (c p).IsFixed) {π : Pencils Y}
    (above : π.Over (Wild.Base.finites c)) (legs : π.u = -Wild.orders c (Wild.fast G).exponentFieldMirror ∧ π.v = -Wild.orders c (Wild.fast G)) (fast : ∃ t : ℕ, f ≤ t • (π.u⁺ + π.v⁺))
    (mild : ∃ M, ∀ p, IsQuaternion (c p) → π.A p ≤ M * ((c p).z + (c p).mirror.z)) :
    ∃ R' X', R.Within R' ∧ X.Within X' ∧ R'.Shares X' ∧ ∃ D x y, (above.wider (D := D) x y).Holds R' := by
  obtain ⟨⟨a, node⟩, ⟨b, other⟩, m, mild⟩ := And.intro h.node (And.intro h.other mild)
  obtain ⟨D, x, y, A, mA, A0, zA, E, mE, E0, zE, holds, shares⟩ := h.shares.exists_holds (c := c) above (by simp) h.cap fast (by
    obtain ⟨k, big⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (GraphBandOrders.step_pos (v := G.v))).eventually_ge_atTop a).exists
    refine ⟨k, fun p x y => ?_⟩
    have sharp {c : Chain (base n)} (l : R.z p ≤ a * c.zFin G.v) : c.z = 0 ∧ R.z p + k * -(c.zFin G.v * Graph.step G.v) ≤ 0 :=
      ⟨c.z_nonneg.eq_of_not_lt' fun z => y.not_ge (by simpa [c.zFin_of_z_pos z] using l), by have := c.zFin_nonneg G.v; linear_combination l + c.zFin G.v * big⟩
    obtain ⟨u, v⟩ := (node p x y).imp sharp sharp
    obtain ⟨first, second⟩ := Wild.val_legs G ⟨fixed p, u.1, by simpa using v.1⟩
    obtain e | e := max_choice (π.u p) (π.v p) <;> rw [e]
    exacts [by rw [legs.1]; rw [← second] at v; exact v.2, by rw [legs.2]; rw [← first] at u; exact u.2])
    ⟨|m| * b ⊔ b, fun p x y => (other p x y).imp_right fun ⟨q, le⟩ => ⟨q, (mild p q).trans ((mul_le_mul (le_abs_self m) le (add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _))
      (abs_nonneg m)).trans (by grw [← le_sup_left, mul_assoc])), by grw [← le_sup_right, le]⟩⟩
  exact ⟨R.more mA A0 zA, X.more mE E0 zE, ⟨rfl, rfl, le_add_of_nonneg_right A0⟩, ⟨rfl, rfl, le_add_of_nonneg_right E0⟩, shares, D, x, y, holds⟩

structure Marks (n : ℕ) [HasField n] where
  {I : Bool → Type}
  [fintype : ∀ e, Fintype (I e)]
  [nonempty : ∀ e, Nonempty (I e)]
  φ (e : Bool) : I e → Exponent n
  (aux first last : Exponent n)
  fast : IsFast aux ∧ IsFast first
  {J : Type}
  [finite : Fintype J]
  j₀ : J
  u : ℕ → J → Exponent n
  v : ℕ → Exponent n
  fixed : ∃ s : Set (Exponent n), s.Finite ∧ ∀ j i, u j i ∈ AddSubgroup.closure s

attribute [instance] Marks.fintype Marks.nonempty Marks.finite

abbrev Marks.all (m : Marks (base n)) (ψ : K → Exponent (base n)) (e : Bool) : m.I e ⊕ Bool ⊕ K → Exponent (base n) :=
  Sum.elim (m.φ e) (Sum.elim (cond · (-m.aux) (-m.aux.exponentFieldMirror)) (cond e 0 ψ))

abbrev Marks.cuts (m : Marks (base n)) (K) (e : Bool) : Finset (m.I e ⊕ Bool ⊕ K) := Finset.univ.map .inl

abbrev Marks.core (m : Marks (base n)) (c : Q → Chain (base n)) (e : Bool) : Q → ℝ := Finset.univ.inf' Finset.univ_nonempty (Wild.orders c <| m.φ e ·)

structure Trail (c : Q → Chain (base n)) (ι : P → Q) (V inner : Q → ℝ) extends Marks (base n) where
  regular (e : Bool) (p : Q) : 0 < toMarks.core c e p → (c p).val aux ≤ 0 ∧ (c p).val aux.exponentFieldMirror ≤ 0
  node : ∃ k : ℝ, ∀ p, letI C := toMarks.core c false p; 0 < C → C ≤ V p ∧ C ≤ k * (c p).zFin G.v ∧ C ≤ k * (c p).fieldMirror.zFin G.v
  on (j : ℕ) (p : Q) : (∀ i, 0 < (c p).val (u j i)) → (c p).val (u j j₀) ≤ V p
  crosses {M : Summit.Model P 2} (Y : M.Over) {K : Type} [Fintype K] (ψ : K → Exponent (base n)) (A : P → ℝ) : letI val := Wild.orders (c ∘ ι)
    (∀ k, (∀ p, IsFinite (c p) → 0 ≤ (c p).val (ψ k)) ∧ ∃ C, ∀ p, IsQuaternion (c (ι p)) → -val (ψ k) p ≤ C * ((c (ι p)).z + (c (ι p)).mirror.z)) →
    IsConvex A ∧ 0 ≤ A ∧ (∀ p, 0 < toMarks.core c true (ι p) → A p = 0) → ∃ f g W, ((-val first)⁺ = f ∧ (-val last)⁺ = g) ∧
    ∀ j, ∃ (R : Cross (surface Y ⊤) f) (X : Cross (surface Y ⊤) g), Joins G (c ∘ ι) R X ∧ ((-val first)⁻ = R.z ∧ (-val last)⁻ = X.z) ∧ X.width ∈ Set.Icc 0 W ∧
      R.Takes (val <| toMarks.all ψ false ·) (toMarks.cuts K false) (val <| u j ·) (val (v j)) (val (-aux)) ∧
      X.Takes (val <| toMarks.all ψ true ·) (toMarks.cuts K true) (val <| u j ·) (val (v j)) (val (-aux)) ∧ A ≤ X.A ∧ inner ∘ ι ≤ X.U ⊓ X.z

end FormsAsCovers.Summit.Far.Boxes
