import Gln.GaussianModel.AllRanks.Twisted.DiagonalBoxes
import Gln.GaussianModel.AllRanks.Twisted.EventIsomorphism
import Gln.GaussianModel.AllRanks.Twisted.FarValues

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Values

variable {L Ω : Lin} [World L] [Tame L] [Tensor Ω] [Complete Ω] {R R' : Set Site} {δ δ' θ w s v e : ℝ}

theorem exists_linked {N V V' : L.Sub Unit} (cR : R.Countable) (cR' : R'.Countable) (o : On Rᶜ V) (o' : On R'ᶜ V') (p : 0 < v) (small : 2 * e ≤ 1)
    (a : |rk V - v| ≤ e * v) (a' : |rk V' - v| ≤ e * v) (b : rk (V ⊓ N) ≤ e * v) (c : exc V (V' ⊔ N) ≤ e * v) :
    ∃ τ : Auto L, cost τ.1.graph ≤ 6 * (cost V + cost V' + cost N) / v + 240 * e ∧
      ∀ {X Y : L.Sub Unit}, On R X → On R' Y → exc (X ⊓ V) (V' ⊓ Y ⊔ N) ≤ e * v → exc (τ • X) Y ≤ 40 * e := by
  rw [abs_le] at a a'
  have big : v / 2 ≤ rk V := by linear_combination a.1 + v / 2 * small
  obtain ⟨q, -, -, x⟩ := exists_extends (R := congruenceRel N V V') rich_top trivial Set.countable_empty (by simp)
  rw [relation_inl_eq, relation_inr_eq] at x
  have k : rk (V' ⊓ N) ≤ 4 * e * v := by
    linarith [excess_triangle₄ V (V' ⊔ N) N, excess_eq_rank_sub_rank_inf₂ V N, excess_eq_rank_sub_rank_inf₂ V' N, show exc (V' ⊔ N) N = exc V' N by simp [exc]]
  have d : dist (q • V) V' ≤ 14 * e * v := by rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith [exc_smul_le_add_exc_congruence (K := N) q (le_refl V) (le_refl V')]
  obtain ⟨τ, s, t⟩ := exists_events q (fun z => by rw [z, rk_bot] at big; linarith) cR cR' o o'
  refine ⟨τ, le_of_mul_le_mul_left ?_ p, fun {X Y} oX oY h => le_of_mul_le_mul_left ?_ p⟩
  · have r := rk_map_le .fst (congruenceRel N V V'); rw [map_fst_congruence] at r
    rw [mul_add, mul_div_cancel₀ _ p.ne']
    linarith [cost_sizeBound_part_le_add_exc q (show congruenceRel N V V' ≤ V.comap .fst from inf_le_left.trans inf_le_left), cost_sizeBound_congruence_le N V V', excess_eq_rank_sub_rank_inf₂ V (V' ⊔ N),
      mul_le_mul_of_nonneg_right big (cost_complexity_nonneg τ.1.graph)]
  · have t := t oX oY; simp only [pow_unit, Nat.card_unique, Nat.cast_one] at t
    linarith [exc_smul_le_add_exc_congruence (K := N) q (inf_le_right : X ⊓ V ≤ V) (inf_le_left : V' ⊓ Y ≤ V'), excess_mono₃ (le_refl (q • (X ⊓ V))) (inf_le_right : V' ⊓ Y ≤ Y),
      mul_le_mul_of_nonneg_right big (exc_nonneg (τ • X) Y)]

theorem Values.Follows.abs_rk_le {I : Type*} {l : Filter I} [l.NeBot] {E : Lin} [Tensor E] {x : Values E Ω l} {X : E.Sub Unit} {Y} (h : x.Follows δ X Y)
    (t : Tendsto (fun i => rk (Y i)) l (𝓝 v)) : |rk X - v| ≤ δ := le_of_forall_pos_le_add fun ε p =>
  le_of_tendsto (t.const_sub _).abs ((h ε p).mono fun i k => (x.val i).rk_eq X ▸ (abs_rk_sub_le ..).trans k)

variable {G : HaarGroup} [Points G G] [Waves G] {V : Set G}

instance instNeBotCarrierCocompact : (cocompact G).NeBot := far_self (G := G) ▸ inferInstance

def LinksIf (cond : ∀ {L : Lin} [World L], (PhaseProfile G → L.Sub Unit) → (PhaseProfile G → L.Sub Unit) → Prop) (V : Set G) (S : Finset (PhaseProfile G)) (δ : ℝ)
    (S' : Finset (PhaseProfile G)) (δ' A : ℝ) (𝒢 : Set G) : Prop :=
  ∀ ⦃L Ω : Lin⦄ [World L] [Tame L] [Tensor Ω] [Complete Ω] ⦃C : Curve Ω G G⦄, Plain V C → ∀ (x : Values L Ω (cocompact G)) (w s : ℝ) (X Y) (f : G → G),
    cond X Y → (∀ᶠ i in cocompact G, f i ∈ 𝒢 ∧ Like C w S' δ' (w • ·.profileAtFrequency (f i)) (x.val i <| X ·) ∧ Like C w S' δ' (w • ·.profileAtFrequency (f i)) (x.val i <| Y ·)) →
      (∀ χ ∈ S', cost (X χ) ≤ s ∧ cost (Y χ) ≤ s) → ∃ c : Auto L, cost c.1.graph ≤ A * s + δ ∧ ∀ χ ∈ S, dist (c • X χ) (Y χ) ≤ δ

theorem exists_links_apart (hV : V ∈ 𝓝 1) (S : Finset (PhaseProfile G)) (p : 0 < δ) : ∃ S', ∃ δ' > 0, ∃ A > 0, ∃ 𝒢 ∈ cocompact G,
    LinksIf (fun X Y => ∃ R R' : Set Site, R.Countable ∧ R'.Countable ∧ Disjoint R R' ∧ ∀ χ ∈ S', On R (X χ) ∧ On R' (Y χ)) V S δ S' δ' A 𝒢 := by
  classical
  obtain ⟨θ, θ₀, θ₁⟩ := exists_between (show 0 < min (δ / 20000) (1 / 90) by positivity)
  obtain ⟨θ₂, θ₁⟩ := lt_min_iff.1 θ₁
  obtain ⟨E₁, mE⟩ := exists_profile_mass G zero_le_one
  have sq : 0 < θ ^ 2 := by positivity
  obtain ⟨N, α, ⟨⟨nar, light⟩, sE, sS⟩, pos, wi⟩ := exists_within (((eventually_narrow hV).and (eventually_light sq)).and
    (((PhaseProfile.flat E₁).eventually_slides sq).and (S.eventually_all.2 fun χ _ => χ.eventually_slides sq)))
  obtain ⟨v, v₂, v₁⟩ := exists_between (div_lt_self pos (lt_add_of_pos_right 1 θ₀))
  have v₀ : 0 < v := lt_trans (by positivity) v₂
  rw [div_lt_iff₀ (by positivity)] at v₂
  have v₃ : v ≤ θ := v₁.le.trans ((le_of_tendsto' α.tendsto_mass fun ξ => light (wi ξ)).trans (by nlinarith only [θ₀, θ₁]))
  obtain ⟨E, mE, sE⟩ : ∃ E : Profile G, E.mass = 1 - v ∧ ∀ ξ, Slides (α.profileAtFrequency ξ) (θ ^ 2) E E :=
    ⟨(1 - v) • (1 : G) • E₁, by simp [mE]; linarith, fun ξ => (sE (wi ξ) 1).translate 1 (by linarith) (by linarith)⟩
  obtain ⟨n, γ, χ, cl⟩ := exists_isDisjointBoxFamily α E 1 (mul_pos θ₀ v₀)
  obtain ⟨δ', δ₀, δ₁⟩ := exists_pos_mul_lt (mul_pos θ₀ v₀) (2 * n + 4)
  have nd : 0 ≤ n * δ' := by positivity
  obtain ⟨S', m₀, m₁, m₂⟩ : ∃ S' : Finset (PhaseProfile G), S ⊆ S' ∧ .flat E ∈ S' ∧ ∀ i, γ i ∈ S' ∧ χ i ∈ S' :=
    ⟨S ∪ insert (.flat E) (Finset.univ.image γ ∪ Finset.univ.image χ), Finset.subset_union_left, by simp, by simp⟩
  refine ⟨S', δ', δ₀, 12 * (1 + n) / v, by positivity, _, cl.and (α.tendsto_mass.eventually (Icc_mem_nhds v₁ v₂)), ?_⟩
  rintro L Ω _ _ _ _ C pl x w s X Y f ⟨R, R', cR, cR', dj, o⟩ like co
  obtain ⟨F, h⟩ := (like.mono fun i h => show ∃ F : Frame Ω G G × Frame Ω G G, (Whole C w F.1 ∧ Whole C w F.2 ∧ Disjoint F.1.sites F.2.sites) ∧
      ∀ χ ∈ S', dist (F.1.K (w • χ.profileAtFrequency (f i))) (x.val i (X χ)) ≤ δ' ∧ dist (F.2.K (w • χ.profileAtFrequency (f i))) (x.val i (Y χ)) ≤ δ' by
    obtain ⟨U, u, d, a⟩ := h.2.1.off cR' fun χ m => (x.val i).on (On.compl (o χ m).1 dj.symm)
    obtain ⟨U', u', d', b⟩ := h.2.2.off U.countable fun χ m => (x.val i).on (On.compl (o χ m).2 d.symm)
    exact ⟨(U, U'), ⟨u, u', d'⟩, fun χ m => ⟨a χ m, b χ m⟩⟩).choice
  have fX {χ} (m : χ ∈ S') := follows_of_le (h.mono fun i h => (h.2 χ m).1)
  have fY {χ} (m : χ ∈ S') := follows_of_le (h.mono fun i h => (h.2 χ m).2)
  have rK {U} (u : Whole C w U) (A : Profile G) : rk (U.K (w • A)) = max (1 - A.mass) 0 := by simp [u.rk_K, u.pos.le, u.pos.ne']
  have rE {U} (u : Whole C w U) : v = rk (U.K (w • E)) := by simp [rK u, mE, v₀.le]
  have move : ∀ᶠ i in cocompact G, ∀ A : Profile G, Slides (α.profileAtFrequency (f i)) (θ ^ 2) A A → exc ((F i).1.K (w • A) ⊓ (F i).2.K (w • E))
      ((F i).1.K (w • E) ⊓ (F i).2.K (w • A) ⊔ glue (fun k => (F i).2.K (w • (χ k).profileAtFrequency (f i))) fun k => (F i).1.K (w • (γ k).profileAtFrequency (f i))) ≤ 44 * θ * v := by
    filter_upwards [h, like] with i ⟨⟨u, u', d⟩, _⟩ ⟨⟨⟨c, _⟩, lo, hi⟩, _⟩ A sA
    have z := u.pos
    obtain l | l := le_total 1 (A.mass + v)
    · grw [excess_le_rk₂, (On.indep ((F i).1.on_K _) ((F i).2.on_K _) d).rk_inf, ← rE u', rK u]; gcongr; exact max_le (by linarith) (by linarith)
    have sc {a b : ℝ} (l : a ≤ b) := mul_le_mul_of_nonneg_left l z.le
    have ms (A : Profile G) : (w • A).mass = w * A.mass := by simp [z.le]
    grw [← (c.smul z.le).D_le (F i).1 (F i).2, pl.slide (μ := w * v) u.mem u'.mem d u.width u'.width θ₀ (by linarith) ((nar (wi _)).smul w)
      (by rw [ms, mul_comm _ w]; exact sc (light (wi _))) ((sE _).smul z.le) (sA.smul z.le) ⟨by positivity, ms _ ▸ sc lo⟩
      (by rw [ms, mE]; linarith) (by rw [ms]; linarith [sc l]), u.unit, u'.unit, ms]
    field_simp; nlinarith only [hi, θ₀, θ₁, mul_pos θ₀ v₀]
  have fN := Follows.finsetInf (s := .univ) fun k _ => (fX (m₂ k).1).sup (fY (m₂ k).2)
  simp only [Finset.card_univ, Fintype.card_fin] at fN
  have small : δ' ≤ 45 * θ * v := by linarith
  obtain ⟨τ, a, b⟩ := exists_linked (N := glue (Y <| χ ·) (X <| γ ·)) (e := 45 * θ) cR cR' (On.compl (o _ m₁).2 dj) (On.compl (o _ m₁).1 dj.symm) v₀ (by linarith)
    (((fY m₁).abs_rk_le (tendsto_const_nhds.congr' (h.mono fun i h => rE h.1.2.1))).trans small)
    (((fX m₁).abs_rk_le (tendsto_const_nhds.congr' (h.mono fun i h => rE h.1.1))).trans small)
    ((((fY m₁).inf fN).rk_le (c := θ * v) (by
      filter_upwards [h, like] with i ⟨⟨u, u', d⟩, _⟩ ⟨⟨⟨c, k⟩, lo, _⟩, _⟩
      simpa [u.top, glue] using (c.smul u.pos.le).rk_le (c := θ * v) (F i).1 (by simp [u.width]) (fun j => On.compl ((F i).2.on_K (w • (χ j).profileAtFrequency (f i))) d)
        (On.compl ((F i).2.on_K (w • E)) d) fun j => by
          rw [← Frame.K_add _ (disjoint_smul (k j).symm w w), show w • E + w • (χ j).profileAtFrequency (f i) = w • (E + (χ j).profileAtFrequency (f i)) by ext; simp [mul_add], rK u',
            Divisor.mass_add]
          exact max_le (by linarith [c.mass j]) (by positivity))).trans (by linarith))
    (((fY m₁).excess_le_of_follows (c := 44 * θ * v) ((fX m₁).sup fN) (by
      filter_upwards [h, move] with i ⟨⟨u, u', _⟩, _⟩ k
      simpa [show w • (0 : Profile G) = 0 by ext; simp, u.top, u'.top, glue] using k 0 (sE _).zero)).trans (by linarith))
  refine ⟨τ, a.trans ?_, fun A m => ?_⟩
  · grw [(co _ m₁).1, (co _ m₁).2, glue, cost_sizeBound_finsetInf_le_sum, Finset.sum_le_card_nsmul _ _ (s + s) fun k _ => by grw [cost_complexity_sup_le, (co _ (m₂ k).1).1, (co _ (m₂ k).2).2]]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linear_combination 10800 * θ₂ + 23 / 50 * p
  · have x₁ := b (o _ (m₀ m)).1 (o _ (m₀ m)).2 ((((fX (m₀ m)).inf (fY m₁)).excess_le_of_follows (((fX m₁).inf (fY (m₀ m))).sup fN)
      (move.mono fun i k => k _ (by simpa using sS A m (wi (f i)) 1))).trans (by linarith))
    obtain ⟨i, ⟨u, u', -⟩, k⟩ := h.exists
    have r := (abs_le.1 ((abs_rk_sub_le ..).trans (k A (m₀ m)).1)).2; have r' := (abs_le.1 ((abs_rk_sub_le ..).trans (k A (m₀ m)).2)).1
    rw [rK u, (x.val i).rk_eq] at r; rw [rK u', (x.val i).rk_eq] at r'
    rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith [mul_le_of_le_one_right θ₀.le (show v ≤ 1 by linarith)]

theorem exists_sites_finset {Λ : Type*} (S : Finset Λ) {Ω : Lin} [Tensor Ω] (X : Λ → Ω.Sub Unit) : ∃ R : Set Site, R.Countable ∧ ∀ i ∈ S, On R (X i) :=
  Site.exists_large (S.eventually_all.2 fun i _ => eventually_on (X i))

theorem exists_links (hV : V ∈ 𝓝 1) (S : Finset (PhaseProfile G)) (p : 0 < δ) : ∃ S', ∃ δ' > 0, ∃ A > 0, ∃ 𝒢 ∈ cocompact G,
    LinksIf (fun _ _ => True) V S δ S' δ' A 𝒢 := by
  obtain ⟨S', δ', z, A, z', 𝒢, m, h⟩ := exists_links_apart hV S (half_pos p)
  refine ⟨S', δ', z, 2 * A, by positivity, 𝒢, m, fun L Ω _ _ _ _ C pl x w s X Y f _ like co => ?_⟩
  obtain ⟨R, cR, o⟩ := exists_sites_finset S' X; obtain ⟨R', cR', o'⟩ := exists_sites_finset S' Y
  obtain ⟨g, d⟩ := Site.exists_disjoint cR (cR.union cR')
  rw [Set.disjoint_union_left] at d
  have k {i E} : Like C w S' δ' E (x.val i <| X ·) → Like C w S' δ' E fun χ => x.val i (perm g (X χ)) :=
    fun ⟨U, u, l⟩ => ⟨_, u.move g, by simpa using l⟩
  obtain ⟨a, a₁, a₂⟩ := h pl x w s X (fun χ => perm g (X χ)) f ⟨R, _, cR, cR.image g, d.1, fun χ m => ⟨o χ m, On.image (o χ m) g⟩⟩
    (like.mono fun i h => ⟨h.1, h.2.1, k h.2.1⟩) fun χ m => by simp [co χ m]
  obtain ⟨b, b₁, b₂⟩ := h pl x w s (fun χ => perm g (X χ)) Y f ⟨_, R', cR.image g, cR', d.2.symm, fun χ m => ⟨On.image (o χ m) g, o' χ m⟩⟩
    (like.mono fun i h => ⟨h.1, k h.2.1, h.2.2⟩) fun χ m => by simp [co χ m]
  exact ⟨b * a, by linarith [cost_complexity_graph_mul_le b a], fun χ m => by linarith [Auto.dist_mul_smul b a (X χ) (perm g (X χ)) (Y χ), a₂ χ m, b₂ χ m]⟩

end Grand.Twisted
