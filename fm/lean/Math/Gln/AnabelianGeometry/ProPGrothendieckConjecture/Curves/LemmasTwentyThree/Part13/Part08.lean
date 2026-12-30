import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ}
theorem max_norm_norm_add_eq_max {ϖ : Qb p} (c : Qb p) : max ‖ϖ‖ ‖ϖ + c‖ = max ‖ϖ‖ ‖c‖ := by
  refine le_antisymm (max_le (le_max_left _ _) (IsUltrametricDist.norm_add_le_max _ _)) (max_le (le_max_left _ _) ?_)
  have := IsUltrametricDist.norm_add_le_max (ϖ + c) (-ϖ)
  rwa [add_neg_cancel_comm, norm_neg, max_comm] at this
theorem abv_circleCoordinate_sub_const_eq_one (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) {σ x : F} {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (e : ϖ • x = σ) (lin : ∀ c : Qb p, w (σ - algebraMap _ F c) = max ‖ϖ‖ ‖c‖) (a : Qb p) (h : ‖a‖ ≤ 1) :
    w (x - algebraMap _ F a) = 1 := by
  have := lin (ϖ * a)
  rw [← e, Algebra.smul_def, map_mul, ← mul_sub, map_mul, vc, norm_mul, max_eq_left (mul_le_of_le_one_right (norm_nonneg _) h)] at this
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 ϖ0) (this.trans (mul_one _).symm)
theorem c1_lin (na : IsNonarchimedean w) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) {σ x : F} {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (e : ϖ • x = σ) (hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ F a) = 1) (c : Qb p) :
    w (σ - algebraMap _ F c) = max ‖ϖ‖ ‖c‖ := by
  have n0 := norm_pos_iff.2 ϖ0
  have k : σ - algebraMap _ F c = algebraMap _ F ϖ * (x - algebraMap _ F (c / ϖ)) := by
    rw [← e, Algebra.smul_def, mul_sub, ← map_mul, mul_div_cancel₀ _ ϖ0]
  rcases le_or_gt ‖c‖ ‖ϖ‖ with l | l
  · rw [k, map_mul, vc, hx _ (by rwa [norm_div, div_le_one n0]), mul_one, max_eq_left l]
  · have ws : w σ = ‖ϖ‖ := by rw [← e, Algebra.smul_def, map_mul, vc, show w x = 1 by simpa using hx 0 (by simp), mul_one]
    rw [max_eq_right l.le]
    refine le_antisymm ((s0_sub na _ _).trans (max_le (ws.le.trans l.le) (vc c).le)) (not_lt.1 fun o => ?_)
    have := s0_sub na σ (σ - algebraMap _ F c)
    rw [sub_sub_cancel, vc] at this
    exact this.not_gt (max_lt (ws.trans_lt l) o)
theorem c1_em {L : IntermediateField (Qb p) F} (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) {A : Subring F} {φ : A →+* (Qb p)⟦X⟧} {σ x : F} {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ ≤ 1) (e : ϖ • x = σ)
    (aL : ∀ a ∈ A, a ∈ L) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ A) (hC : ∀ (a : A) c, a.1 = algebraMap _ _ c → φ a = C c) (hs : σ ∈ A) (hX : φ ⟨σ, hs⟩ = X)
    (fr : ∀ a ∈ L, ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A) (fd : ∀ a : A, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a))))
    (gn : ∀ a : A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a)) : ∃ A' : Subring F, A ≤ A' ∧ B.HasIsometricExpansion w L A' x := by
  have rC : ∀ d : Qb p, rescale ϖ (C d) = C d := fun d => by ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
  let cA : unitBallValuationSubring₂ p → A := fun d => ⟨algebraMap _ F d.1, hc _ d.2⟩
  have cφ : ∀ d, φ (cA d) = C d.1 := fun d => hC _ _ rfl
  let G : Subring (F × (Qb p)⟦X⟧) :=
    { carrier := {z | ∃ (d : unitBallValuationSubring₂ p) (a : A), d ≠ 0 ∧ a.1 = d.1 • z.1 ∧ rescale ϖ (φ a) = C d.1 * z.2}
      mul_mem' := fun {y z} ⟨d, a, o, u, w⟩ ⟨d', a', o', u', w'⟩ => ⟨d * d', a * a', mul_ne_zero o o', by
        simp only [Subring.coe_mul, u, u', Prod.fst_mul, smul_mul_smul_comm]; rfl, by
        simp only [map_mul, w, w', Prod.snd_mul]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp⟩
      add_mem' := fun {y z} ⟨d, a, o, u, w⟩ ⟨d', a', o', u', w'⟩ => ⟨d * d', cA d' * a + cA d * a', mul_ne_zero o o', by
        simp only [Subring.coe_mul, Subring.coe_add, u, u', Prod.fst_add, cA, Algebra.smul_def]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring, by
        simp only [map_mul, map_add, w, w', Prod.snd_add, cφ, rC]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring⟩
      zero_mem' := ⟨1, 0, one_ne_zero, by simp, by simp⟩
      neg_mem' := fun {z} ⟨d, a, o, u, w⟩ => ⟨d, -a, o, by simp [u], by simp [w]⟩ }
  have d0 : ∀ {d : unitBallValuationSubring₂ p}, d ≠ 0 → d.1 ≠ 0 := fun o k => o (Subtype.ext k)
  have fn : ∀ z ∈ G, z.1 = 0 → z.2 = 0 := by
    rintro z ⟨d, a, o, u, q⟩ k
    rw [show a = 0 from Subtype.ext (by rw [u, k, smul_zero]; rfl), map_zero, map_zero] at q
    exact (mul_eq_zero.1 q.symm).resolve_left (by simpa using d0 o)
  have uq : ∀ y ∈ G, ∀ z ∈ G, y.1 = z.1 → y.2 = z.2 := fun y hy z hz k => sub_eq_zero.1 (fn _ (G.sub_mem hy hz) (sub_eq_zero.2 k))
  have ga : ∀ a : A, (a.1, rescale ϖ (φ a)) ∈ G := fun a => ⟨1, a, one_ne_zero, by simp, by simp⟩
  have gc : ∀ c : Qb p, (algebraMap _ F c, C c) ∈ G := fun c => by
    obtain ⟨d, dn, d1, d2⟩ := B.h0_d (p := p) ‖c‖
    refine ⟨⟨d, d1⟩, cA ⟨d * c, by rwa [mem_unitBallValuationSubring_iff, norm_mul]⟩, fun k => dn (congrArg Subtype.val k), by simp [cA, Algebra.smul_def], by rw [cφ, rC, map_mul]⟩
  have gx : (x, (X : (Qb p)⟦X⟧)) ∈ G := ⟨⟨ϖ, ϖ1⟩, ⟨σ, hs⟩, fun k => ϖ0 (congrArg Subtype.val k), e.symm, by rw [hX, rescale_X]⟩
  choose g hg using fun a : G.map (RingHom.fst _ _) => a.2
  have key : ∀ (a : G.map (RingHom.fst F (Qb p)⟦X⟧)) z, z ∈ G → z.1 = a.1 → (g a).2 = z.2 := fun a z hz k => uq _ (hg a).1 _ hz ((hg a).2.trans k.symm)
  let φ' : G.map (RingHom.fst F (Qb p)⟦X⟧) →+* (Qb p)⟦X⟧ :=
    { toFun := fun a => (g a).2
      map_one' := key 1 1 G.one_mem rfl
      map_mul' := fun a b => key _ _ (G.mul_mem (hg a).1 (hg b).1) (congrArg₂ (· * ·) (hg a).2 (hg b).2)
      map_zero' := key 0 0 G.zero_mem rfl
      map_add' := fun a b => key _ _ (G.add_mem (hg a).1 (hg b).1) (congrArg₂ (· + ·) (hg a).2 (hg b).2) }
  refine ⟨G.map (RingHom.fst F (Qb p)⟦X⟧), fun a h => ⟨_, ga ⟨a, h⟩, rfl⟩, ?_, fun c _ => ⟨_, gc c, rfl⟩, fun a h => (fr a h).imp fun b k => ⟨⟨_, ga ⟨b, k.1⟩, rfl⟩, k.2.1, _, ga ⟨_, k.2.2⟩, rfl⟩, ⟨_, gx, rfl⟩, φ', key _ _ gx rfl, fun a => ⟨fun c k => key _ _ (gc c) k.symm, ?_⟩⟩
  · rintro _ ⟨z, ⟨d, a, o, u, -⟩, rfl⟩
    have : z.1 = d.1⁻¹ • a.1 := by rw [u, smul_smul, inv_mul_cancel₀ (d0 o), one_smul]
    change z.1 ∈ L
    rw [this]
    exact L.smul_mem (aL _ a.2)
  · obtain ⟨d, a₀, o, u, q⟩ := (hg a).1
    have dp := norm_pos_iff.2 (d0 o)
    have cf : ∀ n, ‖d.1‖ * ‖coeff n (g a).2‖ = ‖coeff n (φ a₀)‖ * ‖ϖ‖ ^ n := fun n => by
      have := congrArg (fun f => ‖coeff n f‖) q
      simp only [coeff_rescale, coeff_C_mul, norm_mul, norm_pow] at this
      rw [← this, mul_comm]
    have wa : ‖d.1‖ * w a.1 = w a₀ := by rw [u, show (g a).1 = a.1 from (hg a).2, Algebra.smul_def, map_mul, vc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := (gn a₀).1
      exact ⟨n, mul_left_cancel₀ dp.ne' ((cf n).trans (hn.trans wa.symm))⟩
    · rintro _ ⟨n, rfl⟩
      exact le_of_mul_le_mul_left ((cf n).le.trans (((gn a₀).2 ⟨n, rfl⟩).trans wa.ge)) dp
    · have := fd a₀
      have := B.h0_fd d.1
      have := B.h0_fd ϖ
      refine FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 ?_ : _ ≤ adjoin ℚ_[p] (Set.range fun n => coeff n (φ a₀)) ⊔ ℚ_[p]⟮d.1⟯ ⊔ ℚ_[p]⟮ϖ⟯)).toLinearMap (RingHom.injective _)
      rintro _ ⟨n, rfl⟩
      have k := congrArg (coeff n) q
      rw [coeff_rescale, coeff_C_mul] at k
      change coeff n (g a).2 ∈ _
      rw [show coeff n (g a).2 = d.1⁻¹ * (ϖ ^ n * coeff n (φ a₀)) by rw [k, inv_mul_cancel_left₀ (d0 o)]]
      exact mul_mem (inv_mem ((le_sup_right.trans le_sup_left : ℚ_[p]⟮d.1⟯ ≤ _) (mem_adjoin_simple_self _ _))) (mul_mem (pow_mem ((le_sup_right : ℚ_[p]⟮ϖ⟯ ≤ _) (mem_adjoin_simple_self _ _)) n)
        ((le_sup_left.trans le_sup_left : adjoin ℚ_[p] (Set.range fun n => coeff n (φ a₀)) ≤ _) (subset_adjoin _ _ ⟨n, rfl⟩)))
end ProPGrothendieck.CurveTowers.W
