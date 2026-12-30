import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F} {W : ValuationSubring F}

theorem d1_st (H : dsW v D L y W) {G : Set F} (sG : G ⊆ chartLocalRing L y W) {σ : RingAut F} {g : padicAbsGaloisGroup p} (k : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ (g c))
    (fG : ∀ a ∈ G, σ a = a ∧ ∃ c : unitBallValuationSubring₂ p, W.valuation (a - algebraMap (Qb p) F c.1) < 1 ∧ g c.1 = c.1) {a : F} (h : a ∈ Algebra.adjoin (unitBallValuationSubring₂ p) G) :
    σ a ∈ Algebra.adjoin (unitBallValuationSubring₂ p) G ∧ ∃ c : unitBallValuationSubring₂ p, W.valuation (a - algebraMap (Qb p) F c.1) < 1 ∧ W.valuation (σ a - algebraMap (Qb p) F (g c.1)) < 1 := by
  have le : Algebra.adjoin (unitBallValuationSubring₂ p) G ≤ chartLocalRing L y W := Algebra.adjoin_le sG
  have cW : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap (Qb p) F c ∈ W := H.pt.2.2.1
  have gO : ∀ c : unitBallValuationSubring₂ p, ‖g c.1‖ ≤ 1 := fun c => (isom_bar g c.1).trans_le c.2
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨e, c, o, gc⟩ := fG a ha
    exact ⟨e.symm ▸ Algebra.subset_adjoin ha, c, o, by rw [e, gc]; exact o⟩
  | algebraMap r =>
    have e : σ (algebraMap (unitBallValuationSubring₂ p) F r) = algebraMap (unitBallValuationSubring₂ p) F ⟨g r.1, gO r⟩ := k r.1
    refine ⟨e ▸ Subalgebra.algebraMap_mem _ _, r, ?_, ?_⟩
    · rw [show algebraMap (unitBallValuationSubring₂ p) F r = algebraMap (Qb p) F r.1 from rfl, sub_self, map_zero]; exact zero_lt_one
    · rw [show algebraMap (unitBallValuationSubring₂ p) F r = algebraMap (Qb p) F r.1 from rfl, k, sub_self, map_zero]; exact zero_lt_one
  | add a b _ _ ia ib =>
    obtain ⟨a1, c, a2, a3⟩ := ia
    obtain ⟨b1, d, b2, b3⟩ := ib
    refine ⟨map_add σ a b ▸ add_mem a1 b1, c + d, ?_, ?_⟩
    · rw [show a + b - algebraMap (Qb p) F (c + d : unitBallValuationSubring₂ p).1 = (a - algebraMap (Qb p) F c.1) + (b - algebraMap (Qb p) F d.1) by
        rw [show (c + d : unitBallValuationSubring₂ p).1 = c.1 + d.1 from rfl, map_add]; ring]
      exact W.valuation.map_add_lt a2 b2
    · rw [show σ (a + b) - algebraMap (Qb p) F (g (c + d : unitBallValuationSubring₂ p).1) = (σ a - algebraMap (Qb p) F (g c.1)) + (σ b - algebraMap (Qb p) F (g d.1)) by
        rw [show (c + d : unitBallValuationSubring₂ p).1 = c.1 + d.1 from rfl, map_add, map_add, map_add]; ring]
      exact W.valuation.map_add_lt a3 b3
  | mul a b _ hb ia ib =>
    obtain ⟨a1, c, a2, a3⟩ := ia
    obtain ⟨b1, d, b2, b3⟩ := ib
    refine ⟨map_mul σ a b ▸ mul_mem a1 b1, c * d, ?_, ?_⟩
    · rw [show a * b - algebraMap (Qb p) F (c * d : unitBallValuationSubring₂ p).1 = (a - algebraMap (Qb p) F c.1) * b + (b - algebraMap (Qb p) F d.1) * algebraMap (Qb p) F c.1 by
        rw [show (c * d : unitBallValuationSubring₂ p).1 = c.1 * d.1 from rfl, map_mul]; ring]
      exact W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem a2 (H.mem_valuationSubring_of_mem_localRing (le hb))) (valuation_mul_lt_one_of_lt_one_of_mem b2 (cW _ c.2))
    · rw [show σ (a * b) - algebraMap (Qb p) F (g (c * d : unitBallValuationSubring₂ p).1) = (σ a - algebraMap (Qb p) F (g c.1)) * σ b + (σ b - algebraMap (Qb p) F (g d.1)) * algebraMap (Qb p) F (g c.1) by
        rw [show (c * d : unitBallValuationSubring₂ p).1 = c.1 * d.1 from rfl, map_mul, map_mul, map_mul]; ring]
      exact W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem a3 (H.mem_valuationSubring_of_mem_localRing (le b1))) (valuation_mul_lt_one_of_lt_one_of_mem b3 (cW _ (gO c)))

theorem exists_finset_fixing_maps_chartLocalRing (H : dsW v D L y W) : ∃ B : Finset F, ∀ (σ : RingAut F) (g : padicAbsGaloisGroup p), (∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ (g c)) → (∀ a ∈ B, σ a = a) →
    ∀ a ∈ chartLocalRing L y W, σ a ∈ chartLocalRing L y W := by
  classical
  obtain ⟨G, Gf, sG, hG⟩ := H.gen
  choose! γ hγ using fun a (h : a ∈ G) => H.val (sG h)
  refine ⟨Gf.toFinset ∪ Gf.toFinset.image (fun a => algebraMap (Qb p) F (γ a).1), fun σ g k fB a ha => ?_⟩
  have fG : ∀ a ∈ G, σ a = a ∧ ∃ c : unitBallValuationSubring₂ p, W.valuation (a - algebraMap (Qb p) F c.1) < 1 ∧ g c.1 = c.1 := fun a h =>
    ⟨fB a (Finset.mem_union_left _ (Gf.mem_toFinset.2 h)), γ a, hγ a h, (algebraMap (Qb p) F).injective ((k _).symm.trans
      (fB _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Gf.mem_toFinset.2 h, rfl⟩))))⟩
  have le : Algebra.adjoin (unitBallValuationSubring₂ p) G ≤ chartLocalRing L y W := Algebra.adjoin_le sG
  obtain ⟨w, hw, w1, aw⟩ := hG a ha
  obtain ⟨sw, c, o1, o2⟩ := d1_st H sG k fG hw
  have e1 : W.valuation (algebraMap (Qb p) F c.1) = 1 := by
    rw [← w1]
    exact W.valuation.map_eq_of_sub_lt (by rw [w1, Valuation.map_sub_swap]; exact o1)
  have c1 : ‖c.1‖ = 1 := c.2.eq_or_lt.resolve_right fun l => (valuation_lt_one_of_abv_lt_one H.pt (by rw [H.hc]; exact l)).ne e1
  have e2 : W.valuation (algebraMap (Qb p) F (g c.1)) = 1 := valuation_algebraMap_eq_one_of_norm_eq_one H.pt.2.2.1 (by rw [isom_bar, c1])
  have u : W.valuation (σ w) = 1 := by
    rw [← e2]
    exact W.valuation.map_eq_of_sub_lt (by rw [e2]; exact o2)
  have := mul_mem (le (d1_st H sG k fG aw).1) (inv_mem_chartLocalRing (le sw) u)
  rwa [map_mul, mul_assoc, mul_inv_cancel₀ (ne_zero_of_valuation_eq_one₂ u), mul_one] at this

theorem map_mem_chartLocalRing_of_trivial_on_residues (H : dsW v D L y W) {σ : RingAut F} (A : d1A p L y σ) (r : ∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1) : ∀ a ∈ chartLocalRing L y W, σ a ∈ chartLocalRing L y W := by
  rintro a ⟨b, mb, o, ma⟩
  refine ⟨σ b, A.B mb, ?_, map_mul σ a b ▸ A.B ma⟩
  rw [show σ b = b + (σ b - b) by ring, ← o]
  exact Valuation.map_add_eq_of_lt_left _ (o.symm ▸ valuation_lt_one_of_abv_lt_one H.pt (r b mb.1 (H.pt.1 b ((W.valuation_le_one_iff b).1 o.le))))

theorem d1_im {S : Set F} {σ τ : RingAut F} (i : ∀ a, σ (τ a) = a) (h : ∀ a ∈ S, σ a ∈ S) (h' : ∀ a ∈ S, τ a ∈ S) : σ '' S = S :=
  Set.Subset.antisymm (Set.image_subset_iff.2 h) fun a o => ⟨_, h' a o, i a⟩

theorem uniformizer_of_abs_sub_lt_one (H : dsW v D L y W) {s t : F} (un : IsParameterAt L W s) (tL : t ∈ L) (h : v (t - s) < 1) : IsParameterAt L W t := by
  have e : W.valuation t = W.valuation s := W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one H.pt h (H.un1 un))
  exact ⟨tL, e ▸ un.2.1, fun a m o => e ▸ un.2.2 a m o⟩

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
