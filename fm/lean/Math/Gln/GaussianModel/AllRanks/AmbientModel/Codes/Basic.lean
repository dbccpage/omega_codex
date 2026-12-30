import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Defs
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Reduction Maass RankTwoForms.Planes Filter Topology Real
open GaussianFoundations.Integers (weight_pos prime_pos log_prime_pos)
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {P P' : Set Nat.Primes} {A B : ℝ → L.Sub ι}
  {h ε : ℝ}

theorem eventually_mostPrimes {Q : Nat.Primes → Prop} :
    (∀ᶠ p in mostPrimes, Q p) ↔ ∃ C : ℝ, ∀ S : Finset Nat.Primes, (∀ p ∈ S, ¬Q p) → ∑ p ∈ S, log (p : ℕ) / (p : ℕ) ≤ C := .rfl

theorem mostPrimes_le : mostPrimes ≤ cofinite := fun _ f =>
  ⟨_, fun _ l => Finset.sum_le_sum_of_subset_of_nonneg (f.subset_toFinset.2 l) fun p _ _ => (weight_pos p).le⟩

abbrev crossDiv (W : AllFields τ L) (h ξ : ℝ) (p : Nat.Primes) : L.Div := (h * exp ξ * (log (p : ℕ) / (p : ℕ))) • W.splitting.div p

theorem posDiv_cross (z : 0 < h) (ξ p) : PosDiv (crossDiv W h ξ p) := posDiv_prime (primeDivisorsOfAllFields W) p (mul_pos (by positivity) (weight_pos p))

namespace Precode

theorem eventually_crosses (a : Precode W P A) (e : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∀ ξ, ∀ᶠ p in mostPrimes, p ∈ P → dist (red (crossDiv W h ξ p) (A ξ)) (red _ (A (ξ - log (p : ℕ)))) ≤ ε := by
  obtain ⟨h, z, k⟩ := a.crosses ε e
  filter_upwards [Ioc_mem_nhdsGT z] with h' ⟨z', l⟩ ξ
  refine (k ξ).mono fun p k m => le_trans ?_ (k m)
  have := weight_pos p
  rw [← distAt_eq (posDiv_cross z' ξ p)]; exact distAt_smul_mono _ _ (W.splitting.div_nonneg p) (by positivity) (by gcongr)

theorem mono (h : Precode W P A) (l : ∀ᶠ p in cofinite, p ∈ P' → p ∈ P) : Precode W P' A :=
  ⟨h.cheap, fun ε e => (h.crosses ε e).imp fun _ => .imp_right fun k ξ => ((k ξ).and (l.filter_mono mostPrimes_le)).mono fun _ k => k.1 ∘ k.2⟩

theorem const {X : L.Sub ι} (h : Neutral X) : Precode W P fun _ => X :=
  ⟨fun _ e => ⟨0, fun _ => ⟨X, h.1, by simp [h.2, e.le]⟩⟩, fun _ e => ⟨1, one_pos, fun ξ => .of_forall fun p _ => by
    rw [distAt_eq (posDiv_cross one_pos ξ p), dist_self]; exact e.le⟩⟩

theorem shift (h : Precode W P A) (t : ℝ) : Precode W P fun ξ => A (ξ + t) :=
  ⟨fun ε e => let ⟨C, k⟩ := h.cheap ε e; ⟨C * exp t, fun ξ => by simpa only [mul_assoc, ← exp_add, add_comm t] using k (ξ + t)⟩, fun ε e =>
    let ⟨c, z, k⟩ := h.crosses ε e
    ⟨c * exp t, by positivity, fun ξ => by simpa only [mul_assoc c, ← exp_add, add_comm t, sub_add_eq_add_sub] using k (ξ + t)⟩⟩

protected theorem perm (h : Precode W P A) (g) : Precode W P fun ξ => perm g (A ξ) :=
  ⟨fun ε e => (h.cheap ε e).imp fun _ k ξ => let ⟨X, x, k⟩ := k ξ; ⟨perm g X, (subbundle_perm_iff g).2 x, by simpa [ht_perm g x]⟩, by simpa only [distAt_perm] using h.crosses⟩

theorem of_near (h : ∀ ε > 0, ∃ B, Precode W P B ∧ ∀ ξ, dist (A ξ) (B ξ) ≤ ε) : Precode W P A := by
  refine ⟨fun ε e => ?_, fun ε e => ?_⟩ <;> obtain ⟨B, b, d⟩ := h (ε / 3) (by positivity)
  · exact (b.cheap (ε / 3) (by positivity)).imp fun _ k ξ => (k ξ).imp fun X k => ⟨k.1, by linarith [dist_triangle_right X (A ξ) (B ξ), d ξ], k.2.2⟩
  obtain ⟨c, z, k⟩ := b.crosses (ε / 3) (by positivity)
  refine ⟨c, z, fun ξ => (k ξ).mono fun p k m => ?_⟩
  rw [distAt_eq (posDiv_cross z ξ p)] at k ⊢
  grw [dist_triangle4_right _ _ (red _ (B ξ)) (red _ (B (ξ - log (p : ℕ)))), k m, Spec.dist_le, Spec.dist_le, d, d]; linarith

theorem binary {B : ℝ → L.Sub κ} (a : Precode W P A) (b : Precode W P B) (F : ∀ {L : Lin}, L.Sub ι → L.Sub κ → L.Sub μ)
    (lip : ∀ {L : Lin} [Ranked L] (X X' : L.Sub ι) (Y Y'), dist (F X Y) (F X' Y') ≤ dist X X' + dist Y Y')
    (low : ∀ {X : L.Sub ι} {Y}, Bdl X → Bdl Y → Bdl (F X Y) ∧ ht (F X Y) ≤ ht X + ht Y)
    (loss : ∀ {X : L.Sub ι} {Y}, Bdl X → Bdl Y → ∀ (S : Finset Nat.Primes) (V : _ → L.Div), (∀ p, 0 ≤ V p) → Pairwise (fun p q => V p ⊓ V q = 0) →
      ∑ p ∈ S, ddeg (V p) * dist (red (V p) (F X Y)) (F (red _ X) (red _ Y)) ≤ 2 * (ht X + ht Y)) : Precode W P fun ξ => F (A ξ) (B ξ) := by
  refine ⟨fun ε e => ?_, fun ε e => ?_⟩
  all_goals
    have z : 0 < ε / 12 := by positivity
    choose C X x near le using a.cheap _ z
    choose D Y y near' le' using b.cheap _ z
  · exact ⟨C + D, fun ξ => ⟨_, (low (x ξ) (y ξ)).1, by grw [lip, near, near']; linarith, by grw [(low (x ξ) (y ξ)).2, le, le', add_mul]⟩⟩
  obtain ⟨h, ⟨k, k'⟩, (pos : 0 < h)⟩ := (((a.eventually_crosses z).and (b.eventually_crosses z)).and self_mem_nhdsWithin).exists
  refine ⟨h, pos, fun ξ => ?_⟩
  let V := crossDiv W h ξ
  let E (p η) := dist (red (V p) (F (X η) (Y η))) (F (red _ (X η)) (red _ (Y η)))
  have sum (η) (S : Finset Nat.Primes) (bad : ∀ p ∈ S, ¬E p η ≤ ε / 12) : h * exp ξ * (ε / 12) * ∑ p ∈ S, log (p : ℕ) / (p : ℕ) ≤ 2 * (C + D) * exp η := by
    have o (p) := (mul_pos (mul_pos pos (exp_pos ξ)) (weight_pos p)).le
    refine le_trans ?_ ((loss (x η) (y η) S V (fun p => (posDiv_cross pos ξ p).nonneg) fun p q => prime_inf (primeDivisorsOfAllFields W) (o p) (o q)).trans (by linarith [le η, le' η]))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p m => ?_
    rw [map_smul, W.splitting.divisorDegree_div, smul_eq_mul, mul_one, mul_right_comm]; exact mul_le_mul_of_nonneg_left (le_of_not_ge (bad p m)) (o p)
  have first : ∀ᶠ p in mostPrimes, E p ξ ≤ ε / 12 := eventually_mostPrimes.2 ⟨_, fun S bad => (le_div_iff₀' (by positivity)).2 (sum ξ S bad)⟩
  have second : ∀ᶠ p in cofinite, E p (ξ - log (p : ℕ)) ≤ ε / 12 := by
    filter_upwards [(Integers.tendsto_log_prime.const_mul_atTop (mul_pos pos z)).eventually_gt_atTop (2 * (C + D))] with p l
    by_contra n
    have := sum (ξ - log (p : ℕ)) {p} (by simpa using n)
    rw [Finset.sum_singleton, exp_sub, exp_log (prime_pos p)] at this
    exact (mul_lt_mul_of_pos_right l (div_pos (exp_pos ξ) (prime_pos p))).not_ge (le_of_eq_of_le (by ring) this)
  filter_upwards [k ξ, k' ξ, first, mostPrimes_le second] with p k k' first second m
  have key {η} (l : E p η ≤ ε / 12) : dist (red (V p) (F (A η) (B η))) (F (red _ (A η)) (red _ (B η))) ≤ 5 * (ε / 12) := by
    grw [dist_triangle4 _ (red (V p) (F (X η) (Y η))) (F (red _ (X η)) (red _ (Y η))), Spec.dist_le, lip, lip, Spec.dist_le, Spec.dist_le]
    linarith [near η, near' η, dist_comm (X η) (A η), dist_comm (Y η) (B η)]
  grw [distAt_eq (posDiv_cross pos ξ p), dist_triangle4_right _ _ (F (red _ (A ξ)) (red _ (B ξ))) (F (red _ (A (ξ - log (p : ℕ)))) (red _ (B (ξ - log (p : ℕ))))),
    key first, key second, lip, k m, k' m]
  linarith

theorem prod {B : ℝ → L.Sub κ} (h : Precode W P A) (k : Precode W P B) : Precode W P fun ξ => (A ξ).prod (B ξ) :=
  h.binary k Lin.Sub.prod (by simp) (fun x y => ⟨Bdl.prod x y, (Degrees.ht_prod x y).le⟩) fun x y => by simp [add_nonneg (ht_nonneg x) (ht_nonneg y)]

theorem relImage {R : ℝ → L.Sub (ι ⊕ κ)} (k : Precode W P R) (h : Precode W P A) : Precode W P fun ξ => (R ξ).relImage (A ξ) :=
  k.binary h Lin.Sub.relImage dist_relImage (fun r x => ⟨Bdl.relImage r x, by linarith [ht_relImage_le r x]⟩)
    fun r x _ _ p d => (sum_relLoss_le (fun j _ => p j) (d.set_pairwise _) r x).trans_eq (by ring)

theorem map (h : Precode W P A) (f : Mat ι κ) : Precode W P fun ξ => (A ξ).map f := by simpa using (const (Neutral.relOfMat (f := f))).relImage h
theorem comap (h : Precode W P A) (f : Mat κ ι) : Precode W P fun ξ => (A ξ).comap f := by
  simpa using (const (Neutral.relSymm (Neutral.relOfMat (f := f)))).relImage h
theorem inf (h : Precode W P A) (k : Precode W P B) : Precode W P fun ξ => A ξ ⊓ B ξ := by convert (h.prod k).comap (Mat.pair 1 1 : Mat ι (ι ⊕ ι)) using 2; ext; simp
theorem sup (h : Precode W P A) (k : Precode W P B) : Precode W P fun ξ => A ξ ⊔ B ξ := by simpa only [Lin.Sub.sup_eq_map] using (h.prod k).map (.fst + .snd)

theorem finsetInf {J : Type*} {S : Finset J} {A : J → ℝ → L.Sub ι} (h : ∀ a ∈ S, Precode W P (A a)) : Precode W P fun ξ => S.inf (A · ξ) := by
  simpa only [← Finset.inf_apply] using Finset.inf_induction (p := Precode W P) (const Neutral.top) (fun _ a _ => a.inf) h

theorem finsetSup {J : Type*} {S : Finset J} {A : J → ℝ → L.Sub ι} (h : ∀ a ∈ S, Precode W P (A a)) : Precode W P fun ξ => S.sup (A · ξ) := by
  simpa only [← Finset.sup_apply] using Finset.sup_induction (p := Precode W P) (const Neutral.bot) (fun _ a _ => a.sup) h

theorem inter {A : κ → ℝ → L.Sub ι} (h : ∀ a, Precode W P (A a)) : Precode W P fun ξ => Lin.Sub.inter fun a => A a ξ := by
  have := Fintype.ofFinite κ
  convert finsetInf (S := .univ) fun a _ => h a using 2; ext; simp

theorem pi {A : κ → ℝ → L.Sub ι} (h : ∀ a, Precode W P (A a)) : Precode W P fun ξ => Lin.Sub.pi fun a => A a ξ := inter fun a => (h a).comap _

theorem model (Λ : Levels W) {l : ℝ} (pos : 0 < l) (w) (S : Finset α) {s} (ψ) {Z : Set Qbar} (h : ∀ t ∈ S, s t ∈ Z) :
    Precode W (splitPrimes W Z) fun ξ => (Λ.frame (exp ξ * l)).model w S s ψ := by
  refine ⟨fun ε e => ⟨l * ∑ t ∈ S, max (ψ t) 0 * ddeg (taylorSize W (s t)), fun ξ => ⟨_, Frame.bdl_monomialModel _, (dist_self _).trans_le e.le, ?_⟩⟩, fun ε e => ?_⟩
  · grw [(Frame.bdl_model_and_ht_le_scale_mul ..).2, Λ.scale_width (by positivity)]; linarith
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt e (2 * S.card)
  refine ⟨θ * l, by positivity, fun ξ => .of_forall fun p m => ?_⟩
  have := prime_pos p
  have := log_prime_pos p
  have e : W.Integral (crossDiv W (θ * l) ξ p) = W.Integral (W.splitting.div p) := by
    refine congrArg (W.SizeOn · 0) (Set.ext fun _ => ?_); exact mul_ne_zero_iff_left (a := θ * l * exp ξ * (log (p : ℕ) / (p : ℕ))) (by positivity)
  have := Λ.lucas (l := exp ξ / (p : ℕ) * l) (w := w) (ψ := ψ) (by positivity) 1 (posDiv_cross (mul_pos z pos) ξ p) z.le (le_of_eq (congrArg (· • _) (by ring)))
    fun t k => e ▸ m _ (h t k)
  rw [pow_one, ← mul_assoc, mul_div_cancel₀ _ (prime_pos p).ne', distAt_eq (posDiv_cross (mul_pos z pos) ξ p)] at this
  rw [exp_sub, exp_log (prime_pos p), distAt_eq (posDiv_cross (mul_pos z pos) ξ p), dist_comm]; linarith

theorem model_rat (Λ : Levels W) {l : ℝ} (pos : 0 < l) (w) (S : Finset α) (s : α → ℚ) (ψ) :
    Precode W P fun ξ => (Λ.frame (exp ξ * l)).model w S (fun t => s t) ψ := by
  refine (model Λ pos w S ψ (Z := (fun t => (s t : Qbar)) '' S) fun t m => ⟨t, m, rfl⟩).mono ?_
  filter_upwards [S.eventually_all.2 fun t _ => (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually_gt_atTop (s t).den]
  rintro p l - _ ⟨t, m, rfl⟩
  exact .of_den (r := 1) (W.splitting.div_nonneg p) (by simp) (Nat.not_dvd_of_pos_of_lt (s t).pos (l t m))

end Precode
end Grand
