import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Subquotients
import Gln.GaussianModel.AllRanks.Descent.GenericLine

noncomputable section
namespace Grand.Tangent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {w : Pos} {Z Z' : FarPoint n → L.Sub Unit} {Λ : Type}

abbrev _root_.Grand.GenericPoint.lim (x : GenericPoint W n) (Z : FarPoint n → L.Sub Unit) : x.field.Sub Unit := ulim x.𝒰 fun i => Z (x.pt i)

theorem exists_turn_off {Ω : Lin} [Tensor Ω] {S A : Set Site} (c : S.Countable) (a : A.Countable) (d : Disjoint A S) {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) :
    ∃ Ψ, IsPacking Ψ ∧ On Aᶜ Ψ ∧ ∀ X Y : Ω.Sub Unit, On S X → On S Y → dist (turn Ψ X) Y = dist (turn Θ X) Y := by
  obtain ⟨T, t, o⟩ := exists_on Θ
  obtain ⟨g, k, e⟩ := exists_copies Unit c (t.mono Set.sdiff_subset) a (T := T \ S) Set.disjoint_sdiff_right
  refine ⟨perm (g ()) Θ, p.hom _, On.compl (On.image (On.mono o (show T ⊆ S ∪ T \ S by simp)) _) ?_, fun X Y x y => ?_⟩
  · rw [Set.image_union, Set.EqOn.image_eq_self (k.1 ())]; exact d.union_right (e ())
  · rw [← (perm (g ())).dist_eq (turn Θ X), map_turn, On.fixed x (k.1 ()), On.fixed y (k.1 ())]

variable (W n) in
structure Matching where
  x : GenericPoint W n
  Φ : Emb x.field x.field
  alike {Λ : Type} (Z : Λ → x.field.Sub Unit) : Alike (Φ <| Z ·) Z

variable [NeZero n] [HasCopies L] [Motives.HasReadings L]

variable (W n w) in
theorem exists_second : ∃ (π : Equiv.Perm Site) (S : Set Site), S.Countable ∧ Disjoint S (π '' S) ∧ (levels W).sites ⊆ S ∧ ∀ l, On S (Sht.model W n w l) := by
  have c := (countable_levels W).union ((Sht.isGeneric W n).frame w).countable
  obtain ⟨π, d⟩ := Site.exists_disjoint c c
  refine ⟨π, _, c, d, by simp, fun ⟨ψ, v⟩ => On.inr ?_⟩
  rw [(Sht.isGeneric W n).model_eq]; exact Class.inf _ (Frame.on_K ..) (Curve.on_kernelAtInfty ((Sht.isGeneric W n).frame_mem w) _)

variable (W n w) in
def second : Equiv.Perm Site := (exists_second W n w).choose

variable (W n w) in
def matchings : Filter (Matching W n) := comap (fun q l => max (dist (q.Φ (q.x.model w l)) (q.x.emb (Sht.model W n w l)))
  (dist (q.Φ (perm (second W n w) (q.x.model w l))) (q.x.emb (perm (second W n w) (Sht.model W n w l))))) (𝓝 0)

theorem exists_matching {P : Matching W n → Prop} (h : ∀ᶠ q in matchings W n w, P q) (x) : ∃ (Φ : _) (a : ∀ {Λ : Type} (Z : Λ → _), _), P ⟨x, Φ, a⟩ := by
  rw [matchings, nhds_pi] at h
  obtain ⟨⟨s, ε⟩, ⟨f, p⟩, h⟩ := ((hasBasis_pi_same_index (fun _ : Cond n => Metric.nhds_basis_closedBall (x := (0 : ℝ))) fun s ε f p =>
    (eventually_mem_nhdsWithin.and (f.eventually_all.2 fun l m => (eventually_le_nhds (p l m)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0)))).exists.imp
      fun _ h => ⟨h.1, fun l m => Metric.closedBall_subset_closedBall (h.2 l m)⟩).comap _).eventually_iff.1 h
  obtain ⟨S, c, d, sub, o⟩ : ∃ S : Set Site, _ ∧ Disjoint S (second W n w '' S) ∧ _ := (exists_second W n w).choose_spec
  have o' (l) : On S (x.model w l) := on_ultralimit <| .of_forall fun i => On.mono ((x.pt i).on_model ..) sub
  obtain ⟨Θ, q, near⟩ := x.isGeneric.exists_turn_model w f.toFinset p
  obtain ⟨Θ₁, q₁, o₁, e₁⟩ := exists_turn_off c (c.image _) d.symm q
  obtain ⟨T, l, t, o₁⟩ := On.exists_countable o₁
  obtain ⟨Θ₂, q₂, o₂, e₂⟩ := exists_turn_off (c.image _) (c.union t) (d.union_left (Set.subset_compl_iff_disjoint_right.1 l)) (q.hom (perm (second W n w)).toHom)
  refine ⟨(turnEmb q₂).comp (turnEmb q₁), fun Z => by simpa [turnEmb_apply] using (Alike.turn q₂ _).trans (.turn q₁ Z), h fun k m => ?_⟩
  refine mem_closedBall_zero_iff.2 ((Real.norm_of_nonneg (by positivity)).trans_le (max_le ?_ ?_)) <;> simp only [Emb.comp_apply]
  · have a : On (S ∪ T) Θ₁ := On.inr o₁
    have b : On (S ∪ T) (x.model w k) := On.inl (o' k)
    rw [turnEmb_apply q₁, turnEmb_of_indep q₂ (On.indep_compl (by unfold turn pack packAlong; in_class) o₂), e₁ _ _ (o' k) (x.emb.on (o k))]
    exact near k (by simpa)
  · rw [turnEmb_of_indep q₁ (On.indep_compl (On.image (o' k) _) (On.mono o₁ l)), turnEmb_apply, e₂ _ _ (On.image (o' k) _) (x.emb.on (On.image (o k) _)),
      ← map_turn, x.emb.map_perm, Emb.dist_eq]
    exact near k (by simpa)

variable (W w Z) in
def Rational : Prop := ∀ δ > 0, ∃ Y, ∀ᶠ q in matchings W n w, dist (q.Φ (q.x.lim Z)) (q.x.emb Y) ≤ δ

namespace Rational

theorem left (l) : Rational W w fun x : FarPoint n => x.model W w l := fun _ p =>
  ⟨_, ((tendsto_pi_nhds.1 (tendsto_comap (x := 𝓝 (0 : Cond n → ℝ))) l).eventually_le_const p).mono fun _ => le_of_max_le_left⟩

theorem right (l) : Rational W w fun x : FarPoint n => perm (second W n w) (x.model W w l) := fun _ p =>
  ⟨perm (second W n w) (Sht.model W n w l), ((tendsto_pi_nhds.1 (tendsto_comap (x := 𝓝 (0 : Cond n → ℝ))) l).eventually_le_const p).mono fun _ h => by
    simpa [GenericPoint.model, GenericPoint.lim] using le_of_max_le_right h⟩

theorem inf (h : Rational W w Z) (h' : Rational W w Z') : Rational W w fun x => Z x ⊓ Z' x := fun δ p =>
  let ⟨Y, a⟩ := h _ (half_pos p); let ⟨Y', b⟩ := h' _ (half_pos p)
  ⟨Y ⊓ Y', (a.and b).mono fun _ h => by simpa [GenericPoint.lim] using (dist_inf_inf ..).trans (add_le_add h.1 h.2)⟩

theorem sup (h : Rational W w Z) (h' : Rational W w Z') : Rational W w fun x => Z x ⊔ Z' x := fun δ p =>
  let ⟨Y, a⟩ := h _ (half_pos p); let ⟨Y', b⟩ := h' _ (half_pos p)
  ⟨Y ⊔ Y', (a.and b).mono fun _ h => by simpa [GenericPoint.lim] using (dist_sup_sup ..).trans (add_le_add h.1 h.2)⟩

theorem finsetInf {Z : Λ → FarPoint n → L.Sub Unit} (s : Finset Λ) (h : ∀ l, Rational W w (Z l)) : Rational W w fun x => s.inf (Z · x) := by
  induction s using Finset.cons_induction with
  | empty => exact fun _ p => ⟨⊤, by simp [GenericPoint.lim, p.le]⟩
  | cons l s _ ih => simpa using (h l).inf ih

theorem finsetSup {Z : Λ → FarPoint n → L.Sub Unit} (s : Finset Λ) (h : ∀ l, Rational W w (Z l)) : Rational W w fun x => s.sup (Z · x) := by
  induction s using Finset.cons_induction with
  | empty => exact fun _ p => ⟨⊥, by simp [GenericPoint.lim, p.le]⟩
  | cons l s _ ih => simpa using (h l).sup ih

theorem of_near (h : ∀ δ > 0, ∃ Z', Rational W w Z' ∧ ∀ x : GenericPoint W n, dist (x.lim Z) (x.lim Z') ≤ δ) : Rational W w Z := fun δ p =>
  let ⟨Z', r, d⟩ := h _ (half_pos p)
  (r _ (half_pos p)).imp fun Y a => a.mono fun q a => by grw [dist_triangle _ (q.Φ (q.x.lim Z')), q.Φ.dist_eq, d, a, add_halves]

theorem of_eventually (h : ∀ δ > 0, ∃ Z', Rational W w Z' ∧ ∀ᶠ x in generic W n, dist (Z x) (Z' x) ≤ δ) : Rational W w Z :=
  of_near fun δ p => (h δ p).imp fun _ => .imp_right fun d x => le_of_tendsto (tendsto_dist_ultralimit x.𝒰 _ _) (x.tendsto.eventually d)

theorem rk_le (h : Rational W w Z) (x x' : GenericPoint W n) : rk (x.lim Z) ≤ rk (x'.lim Z) := le_of_forall_pos_le_add fun δ p => by
  obtain ⟨Y, a⟩ := h _ (half_pos p)
  have (x : GenericPoint W n) : |rk (x.lim Z) - rk Y| ≤ δ / 2 := by
    obtain ⟨Φ, _, d⟩ := exists_matching a x; simpa only [Emb.rk_eq] using (abs_rk_sub_le ..).trans d
  linarith [abs_le.1 (this x), abs_le.1 (this x')]

end Rational

variable (W) in
def NearlyOver (K : FarPoint n → Λ → L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ K₀ : Λ → (Sht W n).Sub Unit, ∀ x : GenericPoint W n, Akin ε (x.emb <| K₀ ·) fun l => x.lim (K · l)

theorem nearlyOver_of [Finite Λ] {K : FarPoint n → Λ → L.Sub Unit} (h : ∀ ε > 0, ∃ (w : Pos) (E' E : _) (D : Λ → _),
    Rational W w E' ∧ Rational W w E ∧ (∀ l, Rational W w (D l)) ∧ ∃ ρ > 0, ∀ᶠ x in generic W n,
      HasNearCounts (ε * exc (E x) (E' x)) (E' x) (E x) (D · x) (K x) ∧ ρ ≤ exc (E x) (E' x)) : NearlyOver W K := fun ε p => by
  obtain ⟨w, E', E, D, a, b, c, ρ, r, h⟩ := h (ε / 4) (by positivity)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (lt_min r (mul_pos p r)) 24
  obtain ⟨Y', a⟩ := a δ d; obtain ⟨Y, b⟩ := b δ d
  choose G c using (c · δ d)
  refine (exists_emulated Y' Y G).imp fun K₀ e x => ?_
  obtain ⟨Φ, alike, a, b, c⟩ := exists_matching (a.and (b.and (eventually_all.2 c))) x
  obtain ⟨h, l⟩ := eventually_and.1 (x.tendsto.eventually h)
  replace l : ρ ≤ exc (x.lim E) (x.lim E') := ge_of_tendsto (tendsto_exc_ultralimit x.𝒰 _ _) l
  have := le_of_abs_le ((abs_excess_sub_le₂ ..).trans (add_le_add b a))
  simp only [Emb.excess_hom_eq, lt_min_iff] at this small
  have z : 0 < exc Y Y' := by linarith
  refine (((HasNearCounts.ulim h).emb alike).near a b c).akin (e z x.emb) (by rwa [Emb.excess_hom_eq]) ?_
  rw [Emb.excess_hom_eq]; change _ * exc (x.lim E) (x.lim E') + _ ≤ _; nlinarith

end Grand.Tangent
