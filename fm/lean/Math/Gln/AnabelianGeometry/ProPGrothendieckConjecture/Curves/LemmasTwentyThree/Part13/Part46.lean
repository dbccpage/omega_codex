import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ} {D D' : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F} {s s' X a : F}
theorem valuation_lt_one_iff_zero_or_inv_notMem (V : ValuationSubring F) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (k : IsDiscParameter₂ v D L W s) (m : a ∈ W.A) : W.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ W.A := by
  obtain ⟨pt, un, e, le, -, hs, φ, -, -, x, y⟩ := k
  rw [ResidueDisc₂.valuation, valuation_lt_one_iff_zero_or_inv_notMem]
  refine or_congr_right' fun a0 => not_congr ⟨fun o => (e _).2 ⟨inv_mem ((e a).1 m).1, pt.1 _ o, fun V z => by_contra fun n => ?_⟩, le _⟩
  obtain ⟨c, c1, c2⟩ := z.2 s hs
  obtain ⟨b, -, b1, b2⟩ := (y V c z c1).2 ⟨a, m⟩
  have := V.valuation.map_sub_lt ((valuation_lt_one_iff_zero_or_inv_notMem V).2 (.inr n)) b1
  rw [sub_sub_cancel, valuation_lt_one_iff_zero_or_inv_notMem, ← map_inv₀, or_iff_left (not_not.2 (z.1.2 _ (isAlgebraic_algebraMap _)))] at this
  rw [this, sub_zero] at b2
  have q : W.W.valuation (s - algebraMap _ _ c) < 1 := W.W.valuation.map_sub_lt un.2.1 ((valuation_lt_one_iff_zero_or_inv_notMem _).2 (or_iff_not_imp_left.2 fun c0 o => by
    have := pt.1 _ o
    rw [map_inv₀, inv_le_one₀ (v.pos c0), cv] at this
    exact this.not_gt (c2 un.2.1)))
  refine ((valuation_lt_one_iff_zero_or_inv_notMem _).1 q).elim (fun t => ?_) (· (by convert mul_mem (le _ b2) o using 1; field_simp))
  have := (y V c z c1).1.2.2 a ((e a).1 m).1 ((valuation_lt_one_iff_zero_or_inv_notMem V).2 (.inr n))
  exact a0 (by simpa [t] using this)
theorem image_discRing_eq_of_fix_disc_and_circle (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (k : IsDiscParameter₂ v D L W s) (k' : IsDiscParameter₂ w D' L' W' s') (z : ∀ V, PlaceLiesInLocalDisc p W' V ↔ PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (X - algebraMap _ _ c) < 1) (Γ : Subgroup (RingAut F))
    (h : ∀ σ ∈ Γ, (∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ (∀ a ∈ L', σ a ∈ L' ∧ w (σ a) = w a) ∧ σ '' W.A = W.A) : ∀ σ ∈ Γ, σ X = X → σ '' W'.A = W'.A := by
  have : ∀ σ ∈ Γ, σ X = X → ∀ a ∈ W'.A, σ a ∈ W'.A := fun σ m x a o => by
    obtain ⟨⟨g, e⟩, b, c⟩ := h σ m
    have n : ∀ c, ‖g c‖ = ‖c‖ := fun c => (PadicComplex.norm_extends p _).symm.trans ((congrArg norm (padicAbsGalois_smul_coe g c).symm).trans ((norm_padicAbsGalois_smul g _).trans (PadicComplex.norm_extends p c)))
    have i : ∀ a, σ a ∈ W.A ↔ a ∈ W.A := fun a => (Set.ext_iff.1 c _).symm.trans σ.injective.mem_set_image
    rw [k'.2.2.1] at o ⊢
    refine ⟨(b a o.1).1, (b a o.1).2 ▸ o.2.1, fun V u => o.2.2 (V.comap σ.toRingHom) ?_⟩
    have t : ∀ y (c : Qb p), (V.comap σ.toRingHom).valuation (y - algebraMap _ _ (g.symm c)) < 1 ↔ V.valuation (σ y - algebraMap _ _ c) < 1 := fun y c => by
      rw [valuation_lt_one_iff_zero_or_inv_notMem, valuation_lt_one_iff_zero_or_inv_notMem, ← g.apply_symm_apply c, ← e, ← map_sub, map_eq_zero, ← map_inv₀, g.symm_apply_apply]; rfl
    obtain ⟨⟨pl, u⟩, d, d1, d2⟩ := (z V).1 u
    refine (z _).2 ⟨⟨⟨fun q => pl.1 (top_unique (σ.surjective.forall.2 fun y _ => q.ge trivial)), fun y q => ?_⟩, fun y q => (u _ ((i y).2 q)).elim fun c r => ⟨_, (t y c).2 r.1, fun l => ?_⟩⟩, _, ?_, (t X d).2 (x.symm ▸ d2)⟩
    · obtain ⟨c, rfl⟩ := q.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := Qb p) (IsAlgClosed.splits _)
      exact show σ _ ∈ V from (e c).symm ▸ pl.2 _ (isAlgebraic_algebraMap _)
    · rw [← n, g.apply_symm_apply]
      exact r.2 (by rwa [valuation_lt_one_iff_eq_zero_or_inv_not_mem cv k ((i y).2 q), map_eq_zero, ← map_inv₀, i, ← valuation_lt_one_iff_eq_zero_or_inv_not_mem cv k q])
    · rwa [← n, map_sub, g.apply_symm_apply, map_one]
  exact fun σ m x => Set.Subset.antisymm (by rintro _ ⟨a, o, rfl⟩; exact this σ m x a o) fun a o => ⟨_, this σ⁻¹ (inv_mem m) (σ.symm_apply_eq.2 x.symm) a o, σ.apply_symm_apply a⟩
end ProPGrothendieck.CurveTowers.W
