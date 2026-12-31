import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Theta.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main

namespace FormsAsCovers.Summit
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter NumberField FormsAsCovers.Period GaussianTensorProducts.Product.Transfer
open Square (Major Converges total side paired)
open _root_.FormsAsCovers.Summit.Boundary (moduli baseUnits)

namespace Model
variable {P E : Type} [Divisors P] [AddCommGroup E] [Module ℝ E] {m d : ℕ}

theorem exhausts_of_livesOn (X : Model P (d + 1)) {Y : Numbers E m} {val : P → Val E} {S φ} (dim : m = d + 1) (big : ∃ A, IsFree A ∧ 0 < top Y A)
    (mem : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) (linear : ∀ G ∈ S ∪ .range val, ∀ (c : ℝ) ψ, G (c • ψ) = c * G ψ) (major : Major Y d φ) (lives : LivesOn Y S)
    (vol : ∀ {Q}, IsPolytope Q → top Y (.of Q) = X.vol (Q ∘ val) * (d + 1).factorial)
    (closed : ∀ G ∈ S, ∀ D, IsToric D → (∀ p, D (val p) ≤ X.weak p) → D G ≤ total φ G) : X.Exhausts ((2 : ℝ) • fun k => partialSum φ k ∘ val) := by
  have cv {Q} : IsPolytope Q → IsConvex (Q ∘ val) := fun ⟨s, n, e⟩ => e ▸ IsConvex.sup' n fun ψ _ => .of_unit ((mem _).2 ⟨ψ, rfl⟩)
  let W : Square.Spread Y d := ⟨dim, big, S, φ, major, fun m => linear _ (.inl m), fun ψ => by
    obtain ⟨M, pos, l⟩ := X.exists_le_weak (cv (isPolytope_unit ψ))
    have e {G : Val E} (m) {x} := show |G (M⁻¹ • ψ)| ≤ x ↔ |G ψ| ≤ M * x by rw [linear G m, abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]
    exact ⟨M, fun G m => (e (.inl m)).1 (closed G m (fun G => |G (M⁻¹ • ψ)|) (by fun_prop) fun p => (e (.inr ⟨p, rfl⟩)).2 (l p))⟩, lives⟩
  refine exhausts_of_gap (Q := fun K => ∃ Q, IsPolytope Q ∧ Q ∘ val = K) (fun ⟨_, q, e⟩ => e ▸ cv q) (fun c ε z => ?_) (fun k => cv (isPolytope_partialSum φ k))
    (fun _ _ l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) fun _ _ _ => abs_nonneg _) ?_
  · obtain ⟨n, _, ⟨s, ne, rfl⟩, l⟩ := X.dense c ε z
    choose f e using fun ψ => (mem _).1 (X.unit n ψ)
    exact ⟨_, ⟨fun G => s.sup' ne (G <| f ·), .fun_finsetSup' _ fun _ _ => by fun_prop, rfl⟩, fun p => by simpa [fun ψ => congrFun (e ψ) p] using l p⟩
  rintro _ _ _ ⟨V, v, rfl⟩ ⟨B, b, rfl⟩ ⟨U, u, rfl⟩ le ε z
  obtain ⟨j, k, lt⟩ := W.exists_gap b v u (ψ := 0) (fun G m _ => sub_le_iff_le_add'.1 (closed G m _ (v.toric.sub b.toric) fun p => sub_le_iff_le_add'.2 (le p)))
    (ε := ε * (d + 1).factorial) (by positivity)
  replace b := b.add (isPolytope_partialSum W.φ k)
  rw [show (j • fun G : Val E => max (G 0) 0) = 0 from funext (by simp), add_zero, vol ((b.sup v).add u), vol (b.add u), ← add_mul, sup_comm] at lt
  exact ⟨k, lt_of_mul_lt_mul_right lt (by positivity)⟩

theorem negligible_moduli {X : Model P d} {Z b : P → ℝ} {B} (z : 0 ≤ Z) (h : ∀ u ∈ B, X.Negligible Z |u|) (m : b ∈ moduli B) : 0 ≤ b ∧ X.Negligible Z b := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨u, m, rfl⟩ := m; exact ⟨abs_nonneg _, h u m⟩
  | zero => exact ⟨le_rfl, .zero z⟩
  | add _ _ _ _ x y => exact ⟨add_nonneg x.1 y.1, x.2.add y.2⟩
  | smul c _ _ x => exact ⟨smul_nonneg c.2 x.1, x.2.smul z x.1 c⟩

end Model

namespace Total
open GaussianFoundations (Lin World)
open Twin (π)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} {A : T.counted.Atlas} {Z : T.P → ℝ}
  (z : 0 ≤ Z) (neg : ∀ u ∈ baseUnits T.place, A.model.Negligible Z |u|)
include z neg

theorem hasTheta_of_base : A.model.HasTheta Z := by
  obtain ⟨φ, major, le, C, pos, h⟩ := Boundary.exists_theta T.places.toCarries
  choose θ unit eff b mem sum using fun k => h (.range k)
  have s := T.variety.sized S.steady
  have base k := Model.negligible_moduli z neg ((moduli _).smul_mem zero_le_two (mem k))
  refine ⟨2 * C, (2 : ℝ) • θ, (2 : ℝ) • b, by positivity, fun k => ⟨Submodule.smul_mem _ _ (unit k), fun p => ?_, base k⟩,
    (A.model.exhausts_of_livesOn (val := fun p => Over.val (T.place p)) s.1 ⟨_, free_of s.2, s.3⟩ T.places.mem_units ?_ ⟨_, major⟩
      (Major.livesOn ⟨_, major⟩ s.1 (T.places.lives (T := .range T.place) (.of_forall Set.mem_range_self))) (fun {Q} q => ?_) ?_).mono fun k p => ?_⟩
  · have := eff k p; dsimp at *; linarith
  · rintro _ (⟨⟨q, -, rfl⟩, -⟩ | ⟨p, rfl⟩) <;> exact Over.val_smul _
  · have := T.places.computes (j := 2 * frank n) fun _ => q.toric
    simp only [Fin.prod_const] at this
    exact this.symm.trans (.trans (by rw [← s.1]; rfl) (div_mul_cancel₀ _ (by positivity)).symm)
  · rintro _ ⟨⟨_, ⟨p, rfl⟩, rfl⟩, c⟩ D - l; exact (l p).trans (le p _ c.hasSum)
  · have := sum k p; dsimp [partialSum] at *; linarith

theorem HasSquare.Above.hasTheta_of_base {h : T.HasSquare} {B} (k : h.Above A B) : k.model.HasTheta (Z ∘ π 0 + Z ∘ π 1) := by
  obtain ⟨φ, major, le, C, pos, theta⟩ := Boundary.exists_theta T.places.toCarries
  choose θ unit eff b mem sum using fun k => theta (.range k)
  have s := T.variety.sized S.steady
  let Φ (j : ℕ) := side (Fin.ofNat 2 j) (φ (j / 2))
  have even j : Φ (2 * j) = side 0 (φ j) := by simp [Φ, Fin.ofNat]
  have odd j : Φ (2 * j + 1) = side 1 (φ j) := by simp [Φ, Fin.ofNat, Nat.mul_add_div]
  have both : Major (Square.numbers h.full) (2 * frank n - 1 + (2 * frank n - 2)) Φ := by
    choose Q j using fun i => (Square.transfers_side h.full i).major ⟨_, free_of s.2, s.3⟩ s.1 ⟨_, major⟩
    obtain ⟨⟨N, -, a, x⟩, N', -, c, y⟩ := And.intro (Square.exists_sizes (j 0) (j 1).1) (Square.exists_sizes (j 1) (j 0).1)
    refine ⟨_, (j 0).1.add (j 1).1, fun j => ![N, N'] (.ofNat 2 j) (j / 2), .even_add_odd (by simpa [Fin.ofNat]) (by simpa [Fin.ofNat, Nat.mul_add_div]), fun j => ?_⟩
    obtain ⟨j, rfl | rfl⟩ := j.even_or_odd'
    exacts [by simpa [even, Fin.ofNat] using x j, by simpa [odd, Fin.ofNat, Nat.mul_add_div, add_comm (Q 1)] using y j]
  have base j := Model.negligible_moduli z neg ((moduli _).smul_mem zero_le_two (mem j))
  have up i j : k.model.Negligible (Z ∘ π 0 + Z ∘ π 1) (((2 : ℝ) • b j) ∘ π i) :=
    have p : 0 ≤ Z ∘ π (b := T.under) 0 + Z ∘ π 1 := fun _ => add_nonneg (z _) (z _)
    ((base j).2.pull (k.over.hom i)).trans (.of_le (c := 1) p (.of_nonneg fun x => by fin_cases i <;> simpa using z _)) (fun _ => z _) p
  refine ⟨2 * C, fun j => (2 : ℝ) • (θ j ∘ π 0 + θ j ∘ π 1), _, by positivity, fun j => ⟨Submodule.smul_mem _ _ (Twin.mem_units.2 ⟨_, unit j, _, unit j, rfl⟩),
      fun x => ?_, fun _ => add_nonneg ((base j).1 _) ((base j).1 _), (up 0 j).add (up 1 j)⟩,
    (k.model.exhausts_of_livesOn h.dense.dim h.dense.big (Square.mem_units_paired T.places.mem_units) (fun G m c ψ => ?_) both
      (h.livesOn ⟨_, major⟩ fun p c => le p _ c.hasSum) (fun {Q} q => ?_) fun G m D t l => (m.2.2 D t l).trans_eq ?_).mono fun j x => ?_⟩
  · have := eff j (π 0 x); have := eff j (π 1 x); dsimp at *; rw [Twin.majorant_eq]; linarith
  · have e i : ∃ q, Over.val q = G.comp (side i) := by
      obtain m | ⟨x, rfl⟩ := m
      exacts [(m.1 i).1.imp fun _ => And.right, ⟨_, (Square.paired_side (val := (Over.val <| T.place ·)) x i).symm⟩]
    choose q e using e
    have f (ψ : Fin 2 → _) : G ψ = ∑ i, Over.val (q i) (ψ i) := by simp only [e]; exact (congrArg G (Finset.univ_sum_single ψ).symm).trans (map_sum ..)
    simp only [f, Pi.smul_apply, Over.val_smul, Finset.mul_sum]
  · exact (h.dense.top_eq q.toric).trans (congrArg (Tests.volume · * _) (h.dense.extends_toric q.toric).eq.symm)
  · exact (HasSum.even_add_odd (by simpa only [even] using! (m.2.1 0).hasSum) (by simpa only [odd] using! (m.2.1 1).hasSum)).tsum_eq.symm
  have e (G) : partialSum Φ (2 * j) G = partialSum φ j (G.comp (side 0)) + partialSum φ j (G.comp (side 1)) := by
    induction j with
    | zero => simp [partialSum]
    | succ j ih => simp only [partialSum, mul_add_one, Finset.sum_range_succ, even, odd, AddMonoidHom.comp_apply] at *; linarith
  have l : partialSum Φ j (paired (Over.val <| T.place ·) x) ≤ _ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _).trans_eq (e _)
  simp only [Square.paired_side] at l
  replace l := l.trans (add_le_add (sum j _) (sum j _))
  dsimp; rw [Twin.majorant_eq]; linarith

end Total
end FormsAsCovers.Summit
