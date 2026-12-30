import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (eq_ring eq_par eq_S eq_P eq_t eq_lip norm_deriv_div_deriv_eq_one hasSum_taylorSeries_change_of_parameter eq_Z eq_lr eq_vlt eq_vle eq_d1 eq_d2)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F} {σ : F ≃+* F}
theorem eq_sz {g} (Z : eq_Z v L σ g) (hV : ∀ a, σ a ∈ W'.W ↔ a ∈ W.W) (hA : ∀ a, σ a ∈ W'.A ↔ a ∈ W.A) {U U' : ValuationSubring F} (hU : ∀ a, σ a ∈ U' ↔ a ∈ U) (h : PlaceLiesInLocalDisc p W' U') : PlaceLiesInLocalDisc p W U := by
  refine ⟨⟨fun o => h.1.1 (top_unique (σ.surjective.forall.2 fun a _ => (hU a).2 (o ▸ ValuationSubring.mem_top a))),
    fun a o => (hU a).1 (h.1.2 (σ a) (o.ringHom_of_comp_eq g.toRingHom σ.toRingHom g.injective (RingHom.ext fun c => (Z.cst c).symm)))⟩, fun a m => ?_⟩
  obtain ⟨c, c1, c2⟩ := h.2 _ ((hA a).2 m)
  obtain ⟨c, rfl⟩ := g.surjective c
  exact ⟨c, by rwa [← eq_vlt hU, map_sub, Z.cst], fun o => (Z.nrm c).symm.trans_lt (c2 ((eq_vlt hV a).2 o))⟩
theorem isParameterAt_map {g} (Z : eq_Z v L σ g) {U U' : ValuationSubring F} (hU : ∀ a, σ a ∈ U' ↔ a ∈ U) {s} (h : IsParameterAt L U s) : IsParameterAt L U' (σ s) :=
  ⟨(Z.mem s).2 h.1, (eq_vlt hU s).2 h.2.1, σ.surjective.forall.2 fun a => by rw [Z.mem, eq_vlt hU, eq_vle hU]; exact h.2.2 a⟩
theorem isDiscParameter_map {g : Qb p ≃ₐ[ℚ_[p]] Qb p} (Z : eq_Z v L σ g.toRingEquiv) (hV : ∀ a, σ a ∈ W'.W ↔ a ∈ W.W) (hA : ∀ a, σ a ∈ W'.A ↔ a ∈ W.A) {w s} (d1 : ∀ a, D (σ a) = w * σ (D a)) (h : IsDiscParameter₂ v D L W s) : IsDiscParameter₂ v D L W' (σ s) := by
  obtain ⟨h1, h2, h3, h4, h5, ms, φ, k1, k2, k3, k4⟩ := h
  have cs : ∀ c, σ (algebraMap _ F c) = algebraMap _ F (g c) := Z.cst
  have nr : ∀ c, ‖g c‖ = ‖c‖ := Z.nrm
  have up : ∀ U, PlaceLiesInLocalDisc p W U → ∃ U', PlaceLiesInLocalDisc p W' U' ∧ ∀ a, σ a ∈ U' ↔ a ∈ U := fun U o =>
    ⟨U.comap σ.symm.toRingHom, eq_sz Z.symm (fun a => by simp [← hV]) (fun a => by simp [← hA]) (fun _ => .rfl) o, fun a => by simp⟩
  have dn : ∀ U', PlaceLiesInLocalDisc p W' U' → ∃ U, PlaceLiesInLocalDisc p W U ∧ ∀ a, σ a ∈ U' ↔ a ∈ U := fun U' o => ⟨U'.comap σ.toRingHom, eq_sz Z hV hA (fun _ => .rfl) o, fun _ => .rfl⟩
  let e : W'.A →+* W.A := σ.symm.toRingHom.restrict _ _ fun a m => (hA _).1 (by simpa using m)
  have ee : ∀ a : W'.A, σ (e a) = a := fun a => σ.apply_symm_apply a
  have e2 : ∀ (a : W.A), e ⟨σ a, (hA _).2 a.2⟩ = a := fun a => Subtype.ext (σ.symm_apply_apply a)
  refine ⟨Z.pt hV h1, isParameterAt_map Z hV h2, σ.surjective.forall.2 fun a => ?_, σ.surjective.forall.2 fun a m => (hV a).2 (h4 a ((hA a).1 m)), σ.surjective.forall.2 fun a m => ?_, (hA s).2 ms,
    (PowerSeries.map (g : Qb p →+* Qb p)).comp (φ.comp e), ?_, fun a => ?_, g.surjective.forall.2 fun c l => ?_, fun U' => g.surjective.forall.2 fun c o l => ?_⟩
  · rw [hA, h3, Z.mem, Z.abs]
    exact and_congr_right' (and_congr_right' ⟨fun k U' o => (dn U' o).elim fun U q => (q.2 a).2 (k U q.1), fun k U o => (up U o).elim fun U' q => (q.2 a).1 (k U' q.1)⟩)
  · obtain ⟨⟨b, b1, b2, b3⟩, q⟩ := h5 a ((Z.mem a).1 m)
    refine ⟨⟨σ b, (hA b).2 b1, by simpa using b2, map_mul σ a b ▸ (hA _).2 b3⟩, fun o => ?_⟩
    obtain ⟨b, b1, b2⟩ := q ((hV a).1 o)
    exact ⟨σ b, (hA b).2 b1, by rwa [← map_sub, Z.abs]⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, e2 ⟨s, ms⟩, k1, map_X]
  · obtain ⟨q1, q2, q3, a', q4, q5⟩ := k2 (e a)
    simp only [RingHom.comp_apply, coeff_map, RingHom.coe_coe, nr]
    refine ⟨g.surjective.forall.2 fun c o => by rw [q1 c (σ.injective (by rw [ee, o, cs])), map_C]; rfl, by rwa [← ee, Z.abs], ?_, ⟨σ a', (hA _).2 a'.2⟩, ?_, ?_⟩
    · have := (equivMap (adjoin ℚ_[p] (Set.range fun n => coeff n (φ (e a)))) g.toAlgHom).toLinearEquiv.finiteDimensional
      rw [adjoin_map, ← Set.range_comp] at this
      exact this
    · rw [← ee a, d1, d1, ← q4, map_mul]; ring
    · rw [e2, q5]; ext n; simp [coeff_derivative]
  · obtain ⟨U, o, q⟩ := k3 c (nr c ▸ l)
    obtain ⟨U', o', q'⟩ := up U o
    exact ⟨U', o', by rwa [← cs, ← map_sub, eq_vlt q']⟩
  · obtain ⟨U, o', q⟩ := dn U' o
    rw [← cs, ← map_sub] at l ⊢
    obtain ⟨q1, q2⟩ := k4 U c o' ((eq_vlt q _).1 l)
    refine ⟨isParameterAt_map Z q q1, fun a => ?_⟩
    obtain ⟨b, b1, b2, b3⟩ := q2 (e a)
    refine ⟨g b, ?_, by rwa [← ee a, ← cs, ← map_sub, eq_vlt q], by rwa [← ee a, ← cs, ← map_sub, ← map_div₀, hA]⟩
    simpa [Function.comp_def] using b1.map g (AddMonoidHomClass.isometry_of_norm g nr).continuous
end
end ProPGrothendieck.CurveTowers.T.L
