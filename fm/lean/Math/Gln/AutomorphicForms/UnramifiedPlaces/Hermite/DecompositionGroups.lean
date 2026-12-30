import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups
import Gln.GaussianModel.QuaternionForms.WeilGroup.HasseArf
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.Krasner

namespace UnramifiedPlaces
open Set Function Filter MeasureTheory QuaternionForms QuaternionForms.Weil QuaternionForms.Spin
open QuaternionForms.WeilGroup (deg)

section
variable {F F' G G' : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [Scaled G'] {S : Scaling F G} {S' : Scaling F' G'} {Δ : Disc S}
  {p : ℕ} [Fact p.Prime] {w : G ≃ₜ* WeilGroup p}

theorem over_of_usual (h : Usual Δ w) (Δ' : Disc S') (b : Weil.Balanced G') (π : ScaledHom G' G) (s : Surjective π)
    (m : Δ.crossing = (Δ'.crossing.map π).restrict {1}ᶜ) [TotallyDisconnectedSpace G'] :
    Over Δ'.ram ((w : G →* WeilGroup p).comp (π : G' →* G)) := by
  have lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have c : Scaled.Cyclic G (Real.log p) :=
    ⟨Real.log_pos lt, by rw [funext h.pos]; exact (Local.deg_surjective.comp w.surjective).range_comp fun n : ℤ => n * Real.log p⟩
  have := ((π.cyclic_iff s).2 c).discrete
  have plain := Δ'.plain_of_profinite
  have d (σ) : QuaternionForms.pos σ = deg (w (π σ)) * Real.log p := π.pos_map σ ▸ h.pos _
  refine ⟨plain.isFiltration, b, w.continuous.comp π.continuous, w.surjective.comp s, fun σ (z : w (π σ) = 1) => ?_, fun r => ?_, ?_, plain.square⟩
  · rw [Δ'.ram_zero, mem_inertia, ← π.pos_map, show π σ = 1 by simpa using z, pos_one]
  · rw [← Subgroup.map_map, (plain.quotient π s m).2, h.ram]
  have st : Weil.Stepanov Δ'.ram expo := fun _ l L _ _ _ _ _ _ big => (stepanov_subquotient L l big).imp fun _ => .imp_right fun h => h Δ' plain
  convert st using 1
  refine funext fun σ => ?_
  rw [expo, d, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_intCast]; rfl

theorem ker_le_of_usual (h : Usual Δ w) (Δ' : Disc S') (b : Weil.Balanced G') (π : ScaledHom G' G) (s : Surjective π)
    (m : Δ.crossing = (Δ'.crossing.map π).restrict {1}ᶜ) {K : Subgroup G'} [K.Normal] (o : IsOpen (K : Set G')) : (π : G' →* G).ker ≤ K := by
  let N := K ⊓ (π : G' →* G).ker
  have : TotallyDisconnectedSpace G := w.symm.toHomeomorph.totallyDisconnectedSpace
  have cl : IsClosed (N : Set G') := (K.isClosed_of_isOpen o).inter (isClosed_singleton.preimage π.continuous)
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isCompact_inertia.of_isClosed_subset cl fun σ z =>
    mem_inertia.2 (by rw [← π.pos_map, show π σ = 1 from z.2, pos_one]))
  let r : ScaledHom (G' ⧸ N) G := ⟨⟨QuotientGroup.lift N (π : G' →* G) inf_le_right,
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 π.continuous⟩, QuotientGroup.forall_mk.2 fun σ => π.pos_map σ⟩
  have := QuotientGroup.discreteTopology o
  let f : G' ⧸ N →* (G' ⧸ K) × G := (QuotientGroup.lift N (QuotientGroup.mk' K) (by simp [N])).prod (r : G' ⧸ N →* G)
  have cf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.prodMk π.continuous)
  have inj : Injective f := (injective_iff_map_eq_one f).2 (QuotientGroup.forall_mk.2 fun σ e =>
    (QuotientGroup.eq_one_iff σ).2 ⟨(QuotientGroup.eq_one_iff σ).1 congr(($e).1), congr(($e).2)⟩)
  have : TotallyDisconnectedSpace (G' ⧸ N) :=
    ⟨isTotallyDisconnected_of_image cf.continuousOn inj (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨_, _, _, _, _, quot, const⟩ := Δ'.exists_quot (ScaledHom.surjective_quotient N)
  obtain ⟨Γ, -⟩ := Δ'.exists_disc quot fun a => (const a).1
  have e : Δ.crossing = (Γ.crossing.map r).restrict {1}ᶜ := by
    rw [m, Γ.crossing_covers Δ' quot.nearQuot, Measure.restrict_map r.continuous.measurable (.compl (.singleton _)),
      Measure.restrict_restrict_of_subset (by simp), ← Measure.restrict_map r.continuous.measurable (.compl (.singleton _)),
      Measure.map_map r.continuous.measurable (ScaledHom.continuous _).measurable]; rfl
  have ov := over_of_usual h Γ (b.map (π := QuotientGroup.mk' _) QuotientGroup.isOpenQuotientMap_mk) r (.of_comp (g := QuotientGroup.mk) s) e
  intro σ z
  have k := ov.ker_le (K := K.map (QuotientGroup.mk' N)) (QuotientGroup.isOpenMap_coe _ o) (x := QuotientGroup.mk' N σ)
    (show w (π σ) = 1 by rw [show π σ = 1 from z, map_one])
  exact (Subgroup.comap_map_eq_self (f := QuotientGroup.mk' N) (by simp [N])).le k

theorem finite_open_normal_subgroups_of_crossing_eq (h : Usual Δ w) (Δ' : Disc S') (b : Weil.Balanced G') (π : ScaledHom G' G) (s : Surjective π)
    (m : Δ.crossing = (Δ'.crossing.map π).restrict {1}ᶜ) : FinitelyManyOpenNormalSubgroups₂ G' :=
  ((krasner_finiteness_weilGroup p).of_surjective (w.symm : WeilGroup p →* G) w.symm.continuous w.symm.surjective).of_ker (π : G' →* G)
    (MonoidHom.isOpenMap_of_sigmaCompact _ s π.continuous) s fun _ _ o _ => ker_le_of_usual h Δ' b π s m o

theorem exists_pow_of_circle {Y} (y : Δ.Obeys Y) (l : Scaled.Line G) (im : Y.image (inertia G) = pin) {n : ℕ} (ne : n ≠ 0) {σ : G} {z}
    (i : σ ∈ inertia G) (m : (σ, ofCircle z) ∈ Y.graph) : ∃ τ, τ ^ n = σ := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨τ, j, k⟩ := Y.mem_image.1 (im.ge (circle_le_pin ⟨Circle.exp (t / n), rfl⟩))
  have e : ofCircle (Circle.exp (t / n)) ^ n = ofCircle (Circle.exp t) := by
    rw [← map_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ne)]
  have g : (τ ^ n * σ⁻¹, 1) ∈ Y.graph := by simpa [e] using mul_mem (pow_mem k n) (inv_mem m)
  exact ⟨τ, mul_inv_eq_one.1 (y.eq_one l (im ▸ pin_ne_top) (mem_inertia.1 (mul_mem (pow_mem j n) (inv_mem i)))
    (Y.H.inv_mem_iff.1 (mul_one (Y.rot _)⁻¹ ▸ Y.mem_graph.1 g)))⟩

theorem finite_open_normal_subgroups_at_infinity {Y} (y : Δ.Obeys Y) (l : Scaled.Line G) (im : Y.image (inertia G) = pin) : FinitelyManyOpenNormalSubgroups₂ G := fun n ne => by
  let P := Subgroup.closure (range fun τ : G => τ ^ n)
  obtain ⟨g, j, k⟩ := Y.mem_image.1 (im.ge J_mem)
  have two (σ) : σ ∈ P ∨ g⁻¹ * σ ∈ P := by
    obtain ⟨τ, e⟩ := l (-pos σ / n)
    have t : τ ^ n ∈ P := Subgroup.subset_closure ⟨τ, rfl⟩
    have i : σ * τ ^ n ∈ inertia G := mem_inertia.2 (by
      rw [pos_mul, pos_pow, e, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ne), add_neg_cancel])
    have m := Y.rot_mem (σ * τ ^ n)
    obtain ⟨z, a | a⟩ := mem_pin'.1 (im.le (Y.rot_mem_image i)) <;> rw [a] at m
    · exact .inl ((P.mul_mem_cancel_right t).1 (Subgroup.subset_closure (exists_pow_of_circle y l im ne i m)))
    · refine .inr ((P.mul_mem_cancel_right t).1 (Subgroup.subset_closure (exists_pow_of_circle (z := z) y l im ne ?_ ?_))) <;> rw [mul_assoc]
      · exact mul_mem (inv_mem j) i
      · simpa only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel_left] using mul_mem (inv_mem k) m
  refine (toFinite {P, ⊤}).subset fun K ⟨_, _, d, e⟩ => ?_
  have le : P ≤ K := (Subgroup.closure_le K).2 (range_subset_iff.2 fun τ => by rw [e, pow_mul]; exact pow_mem (K.pow_index_mem τ) d)
  by_cases a : g ∈ K
  · exact .inr (top_unique fun σ _ => (two σ).elim (le ·) fun m => (K.mul_mem_cancel_left (inv_mem a)).1 (le m))
  · exact .inl (le.antisymm' fun σ m => (two σ).resolve_right fun c => a (K.inv_mem_iff.1 ((K.mul_mem_cancel_right m).1 (le c))))

end

open GaussianFoundations.Laurent QuaternionForms.Cone QuaternionForms.Translations
open GaussianFoundations (Flow)
open GaussianFoundations.Motives (GalQ)

theorem exists_place_finite_open_normal_subgroups {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} [α.Integral] {T : α.Extension (.prod GalQ)} {κ}
    (A : Arithmetic T.β κ) (tower : ∀ D μ, Splits κ D μ → Weil.IsTower (Flow.snd GalQ) D μ) (X : α.Extension Z) (v : Spot) :
    ∃ o : X.β.Place, o.IsOver v ∧ FinitelyManyOpenNormalSubgroups₂ o.D := by
  obtain ⟨o₀, h⟩ := α.arithmetic.choose_spec.exists_place v
  obtain ⟨C⟩ := α.arithmetic.choose_spec.nonempty_completion o₀
  obtain ⟨M, ⟨k⟩, ⟨l⟩, per, im⟩ := ((eventually_localisation C X).and ((eventually_localisation C T).and (eventually_image C h))).exists
  obtain ⟨Δ, Y, y⟩ := exists_obeys M
  refine ⟨k.o, k.above.isOver.2 h, FinitelyManyOpenNormalSubgroups₂.of_surjective ?_ (k.r : M.G →* k.o.D) k.r.continuous k.surjective⟩
  obtain _ | p := v
  · obtain ⟨g, e⟩ := im Δ Y y
    exact finite_open_normal_subgroups_at_infinity (y.conj g⁻¹) (Spot.line per) (by simp [e])
  obtain ⟨D, μ, S, d, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨j, id⟩ : ∃ j : l.o.D ≃ₜ* D p, ∀ σ, (j σ).1 = σ := by rw [d]; exact ⟨.refl _, fun _ => rfl⟩
  obtain ⟨-, w, usual, -⟩ := (tower D μ S).exists_usual l.B.disc j (fun σ => congrArg _ (id σ)) (by simp only [id]; exact e)
  refine finite_open_normal_subgroups_of_crossing_eq usual Δ (fun V n => ?_) l.r l.surjective (l.crossing Δ)
  filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun g => ∀ σ : M.G, σ * g * σ⁻¹ ∈ V).1 (M.covers.small n)),
    (Spot.cyclic per).isOpen_inertia.mem_nhds (one_mem _)] with g a m
  exact a (o₀.pos_injective (by simpa using m))

end UnramifiedPlaces
