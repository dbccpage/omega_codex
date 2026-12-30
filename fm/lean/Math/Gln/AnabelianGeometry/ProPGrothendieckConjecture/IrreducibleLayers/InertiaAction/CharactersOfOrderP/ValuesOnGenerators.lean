import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part01

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} (x : FreeGeneratorIndex h → V) (χ : V →* FreePowerSeriesRing p h)
def f2P (z y : V) (α : FreeGeneratorIndex h → FreePowerSeriesRing p h) (β : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) (MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p])) : Prop :=
  ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (e : _ →+* R) (e₁ e₂ e₃ : FreePowerSeriesRing p h →+* R) (v c b : V → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
  c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) →
  b 1 = 0 → b z - b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j)
end
theorem f2_holds : F2 := by
  intro p _ Q _ _ _ _ _ _ g a G h2 hQ h3 h4 h5 O h x χ h6 h7 y
  have fx := (foxVectorStatement_holds p Q g a G h2 hQ h3 h4 h5 O h x χ h6 h7).1
  obtain ⟨o, sf, cχ, hχ⟩ := h7
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace (FreePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : CompactSpace (MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => mk_dense hO sf D c m
  obtain ⟨s₁, c1, k1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, true)) fun i => constantCoeff_X _
  obtain ⟨s₂, c2, k2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, false)) fun i => constantCoeff_X _
  have key : ∀ s t α β, f2P x χ t 1 α β → ∃ α' β', f2P x χ (s * t) s α' β' := fun s t α β H => by
    obtain ⟨γ, hγ, -⟩ := fx s
    obtain ⟨δ, hδ, -⟩ := fx t
    refine ⟨χ s • α, Matrix.of fun i j => s₁ (χ s) * s₂ (χ s) * β i j + s₂ (γ i) * s₁ (χ s) * s₁ (δ j), ?_⟩
    intro R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
    have q1 : ∀ f, e (s₁ f) = e₁ f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp s₁) (ce.comp c1) d1 fun i => by rw [RingHom.comp_apply, k1, (he i).1])
    have q2 : ∀ f, e (s₂ f) = e₂ f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp s₂) (ce.comp c2) d2 fun i => by rw [RingHom.comp_apply, k2, (he i).2.1])
    have q3 : e₃ (χ s) = e₁ (χ s) * e₂ (χ s) := dn ((e₃.toMonoidHom.comp χ).eqLocus (e₁.toMonoidHom.comp χ * e₂.toMonoidHom.comp χ))
      (isClosed_eq (d3.comp cχ) ((d1.comp cχ).mul (d2.comp cχ))) (fun i => show e₃ (χ (x i)) = e₁ (χ (x i)) * e₂ (χ (x i)) by rw [hχ, (he i).2.2]) s
    have q4 := H R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
    rw [b1, sub_zero] at q4
    rw [hb, add_assoc, add_sub_cancel_left, q4, hγ R e₂ d2 v hv, hδ R e₁ d1 c hc, Finset.sum_mul, Finset.sum_mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply, map_add, map_mul, q1, q2, q3]
      ring
  let D : Subgroup O :=
    { carrier := Prod.fst '' {z : O × (_ → FreePowerSeriesRing p h) × (_ → _ → MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]) | f2P x χ z.1 1 z.2.1 z.2.2}
      one_mem' := ⟨(1, 0, 0), fun R _ _ _ _ e e₁ e₂ e₃ v c b _ _ _ _ _ _ _ _ _ _ => by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨⟨u, α, β⟩, h1, rfl⟩ ⟨⟨w, α', β'⟩, h2, rfl⟩
        obtain ⟨γ, δ, h3⟩ := key u w α' β' h2
        exact ⟨(u * w, α + γ, fun i j => β i j + δ i j), fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 => by
          have m := h1 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          have n := h3 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at m n ⊢
          linear_combination m + n, rfl⟩
      inv_mem' := by
        rintro _ ⟨⟨u, α, β⟩, h1, rfl⟩
        obtain ⟨γ, δ, h3⟩ := key u⁻¹ u α β h1
        exact ⟨(u⁻¹, -γ, fun i j => -δ i j), fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 => by
          have n := h3 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, inv_mul_cancel] at n ⊢
          linear_combination -n, rfl⟩ }
  obtain ⟨⟨y, α, β⟩, hα, rfl⟩ := dn D (isClosedMap_fst_of_compactSpace _ (isClosed_of_closure_subset fun z hz R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 =>
    closure_minimal (t := {z : O × (_ → FreePowerSeriesRing p h) × (_ → _ → MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]) | b z.1 - b 1 = ∑ i, e₃ (z.2.1 i) * b (x i) + ∑ i, ∑ j, e (z.2.2 i j) * v (x i) * c (x j)})
      (fun z (n : f2P x χ z.1 1 z.2.1 z.2.2) => n R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1) (isClosed_eq (by fun_prop) (by fun_prop)) hz))
    (fun i => ⟨(x i, Pi.single i 1, 0), fun R _ _ _ _ e e₁ e₂ e₃ v c b _ _ _ _ _ _ _ _ _ b1 => by simp [Pi.single_apply, apply_ite e₃, b1], rfl⟩) y
  refine ⟨α, β, fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb => ?_⟩
  have b1 : b 1 = 0 := by simpa [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ hv).2] using hb 1 1
  simpa only [b1, sub_zero] using hα R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {A : AddSubgroup R} {z : V → V → A}
  (hA : (∀ v, ∀ a ∈ A, ψ v * a ∈ A) ∧ (∀ a, z 1 a = 0) ∧ ∀ a b c, (z a b).1 + z (a * b) c = ψ a * z b c + z a (b * c))
variable [TopologicalSpace V] [TopologicalSpace R]
variable [IsTopologicalRing R] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [CompactSpace A] [TotallyDisconnectedSpace A]
theorem f3_ex {p g : ℕ} [Fact p.Prime] (cψ : Continuous ψ) (cz : Continuous fun u : V × V => z u.1 u.2) (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (hV : ProP p V) {x : FreeGeneratorIndex g → V}
    (hs : IsFreeProPRankAtLeastThree p x) (w : FreeGeneratorIndex g → cocycleExtensionType hA) (hx : ∀ i, (w i).2 = x i) :
    ∃ b : V → R, Continuous b ∧ (∀ s t, b (s * t) = b s + ψ s * b t + z s t) ∧ b ∘ x = fun i => (w i).1.1 := by
  have c1 : Continuous fun a : cocycleExtensionType hA => a.1 := continuous_fst
  have c2 : Continuous fun a : cocycleExtensionType hA => a.2 := continuous_snd
  have : IsTopologicalGroup (cocycleExtensionType hA) :=
    { continuous_mul := (((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).add
        (cz.comp ((c2.comp continuous_fst).prodMk (c2.comp continuous_snd)))).prodMk ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := ((((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).add (cz.comp (c2.inv.prodMk c2))).neg.prodMk c2.inv }
  have : CompactSpace (cocycleExtensionType hA) := inferInstanceAs (CompactSpace (A × V))
  have : TotallyDisconnectedSpace (cocycleExtensionType hA) := inferInstanceAs (TotallyDisconnectedSpace (A × V))
  let π : cocycleExtensionType hA →* V := .mk' (·.2) fun _ _ => rfl
  let κ : Multiplicative A →* cocycleExtensionType hA := .mk' (fun a => (a.toAdd, 1)) fun u v =>
    Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 + z 1 1 by simp [hA.2.1])) (mul_one _).symm
  have hG : ProP p (cocycleExtensionType hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    have := n.map π fun u => ⟨(0, u), rfl⟩
    obtain ⟨e, he⟩ := hV (N.map π) (isOpenMap_snd (X := A) _ o) inferInstance
    obtain ⟨y, a, hy⟩ : π (q ^ p ^ e) ∈ N.map π := map_pow π q _ ▸ he ▸ (N.map π).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * y := ⟨.ofAdd (q ^ p ^ e * y⁻¹).1, eq_mul_of_mul_inv_eq (Prod.ext rfl (show π (_ * y⁻¹) = 1 by rw [map_mul, map_inv, hy, mul_inv_cancel]))⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using hp.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N y = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  obtain rfl : x = π ∘ w := funext fun i => (hx i).symm
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := existsUnique_continuous_hom_of_freeProP hG hs w
  have s3 : ∀ i, s (π (w i)) = w i := congrFun s2
  have s4 : π.comp s = .id V := (existsUnique_continuous_hom_of_freeProP hV hs _).unique ⟨c2.comp s1, funext fun i => congrArg π (s3 i)⟩ ⟨continuous_id, rfl⟩
  have s5 : ∀ u, π (s u) = u := DFunLike.congr_fun s4
  exact ⟨fun v => (s v).1.1, continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have : (s u * s v).1.1 = (s u).1.1 + ψ (π (s u)) * (s v).1.1 + z (π (s u)) (π (s v)) := rfl
    rwa [← map_mul, s5, s5] at this, funext fun i => congrArg (·.1.1) (s3 i)⟩
end
theorem f3_holds : F3 := by
  intro p _ Q _ _ _ _ _ _ g a G p2 hQ h1 h2 h3 O h x χ cr uv R _ _ _ _ e e₁ e₂ v c w ce c1 c2 he hc hv
  have fx := (foxVectorStatement_holds p Q g a G p2 hQ h1 h2 h3 O h x χ cr uv).1
  obtain ⟨o, sf, cχ, -⟩ := uv
  classical
  set L := MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace L := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace L := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  obtain ⟨f₁, d1, g1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, true)) fun i => by simp
  obtain ⟨f₂, d2, g2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, false)) fun i => by simp
  obtain rfl : e.comp f₁ = e₁ := continuous_eval_mvPowerSeries_ext (ce.comp d1) c1 fun i => by rw [RingHom.comp_apply, g1, (he i).1]
  obtain rfl : e.comp f₂ = e₂ := continuous_eval_mvPowerSeries_ext (ce.comp d2) c2 fun i => by rw [RingHom.comp_apply, g2, (he i).2]
  let u : (FreeGeneratorIndex h) ⊕ (FreeGeneratorIndex h) × (FreeGeneratorIndex h) → R := Sum.elim w fun i => v (x i.1) * c (x i.2)
  let T : (_ → L) →+ R := .mk' (fun α => ∑ i, e (α i) * u i) fun α β => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]
  have cT : Continuous T := by show Continuous fun α : _ → L => ∑ i, e (α i) * u i; fun_prop
  have cR : Continuous T.rangeRestrict := cT.subtype_mk _
  have : CompactSpace T.range := isCompact_iff_compactSpace.1 (isCompact_range cT)
  have : T2Space (Multiplicative T.range) := inferInstanceAs (T2Space T.range)
  have td : TotallyDisconnectedSpace (Multiplicative T.range) := MarkedSurfaceGroups.totallyDisconnectedSpace_of_isOpenMap (AddMonoidHom.toMultiplicative T.rangeRestrict)
    (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (IsQuotientMap.of_surjective_continuous T.rangeRestrict_surjective cR)).isOpenMap cR
  have : TotallyDisconnectedSpace T.range := td
  have m1 : ∀ r, ∀ a ∈ T.range, e r * a ∈ T.range := by
    rintro r _ ⟨α, rfl⟩
    exact ⟨r • α, by simp [T, Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type]⟩
  have m2 : ∀ i, u i ∈ T.range := fun i => ⟨Pi.single i 1, by simp [T, Pi.single_apply, apply_ite e, -Fintype.sum_sum_type]⟩
  set ψ₁ := (e.comp f₁).toMonoidHom.comp χ
  set ψ₂ := (e.comp f₂).toMonoidHom.comp χ
  have m3 : ∀ s t, v s * ψ₁ s * c t ∈ T.range := fun s t => by
    obtain ⟨α, hα, -⟩ := fx s
    obtain ⟨β, hβ, -⟩ := fx t
    rw [hα R _ c2 v hv, hβ R _ c1 c hc, mul_right_comm, mul_comm, Finset.sum_mul_sum]
    refine m1 _ _ (sum_mem fun i _ => sum_mem fun j _ => ?_)
    rw [mul_mul_mul_comm, mul_assoc]
    exact m1 _ _ (m1 _ _ (m2 (.inr (i, j))))
  have hA : (∀ s, ∀ a ∈ T.range, (ψ₂ * ψ₁) s * a ∈ T.range) ∧ (∀ a, (⟨_, m3 1 a⟩ : T.range) = 0) ∧
      ∀ r s t, v r * ψ₁ r * c s + v (r * s) * ψ₁ (r * s) * c t = (ψ₂ * ψ₁) r * (v s * ψ₁ s * c t) + v r * ψ₁ r * c (s * t) :=
    ⟨fun s a m => by rw [MonoidHom.mul_apply, mul_assoc]; exact m1 _ _ (m1 _ _ m), fun a => Subtype.ext (by simp [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ hv).2]),
      fun r s t => by rw [(continuous_and_cocycle_of_mem_Zc₂ hv).2, (continuous_and_cocycle_of_mem_Zc₂ hc).2, map_mul, MonoidHom.mul_apply]; ring⟩
  have k1 : Continuous ψ₁ := c1.comp cχ
  have k2 : Continuous ψ₂ := c2.comp cχ
  let y : _ → cocycleExtensionType (z := fun s t => ⟨_, m3 s t⟩) hA := fun i => (⟨w i, m2 (.inl i)⟩, x i)
  refine f3_ex (z := fun s t => ⟨_, m3 s t⟩) hA (k2.mul k1) (((((continuous_and_cocycle_of_mem_Zc₂ hv).1.mul k1).comp continuous_fst).mul ((continuous_and_cocycle_of_mem_Zc₂ hc).1.comp continuous_snd)).subtype_mk _) ?_ hO sf y (fun _ => rfl)
  · simpa [Function.comp_def] using ((ce.comp WithPiTopology.continuous_C).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem exists_cocycles_eq_sum_generator_values {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {h : ℕ} {x : FreeGeneratorIndex h → V} {χ : V →* R} {γ : V → _ → R}
    (γ1 : ∀ y, ∀ c ∈ ContinuousTwistedCocycles χ, c y = ∑ i, γ y i * c (x i)) (fz : ∀ w, ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w) : ∃ z : _ → ContinuousTwistedCocycles χ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ y, ∑ a, c (x a) * (z a).1 y = 1 * c y := by
  choose z z1 z2 using fun a => fz (Pi.single a 1)
  refine ⟨fun a => ⟨_, z1 a⟩, fun c m y => ?_⟩
  simp [γ1 y c m, fun a => γ1 y _ (z1 a), show ∀ a i, z a (x i) = _ from fun a => congrFun (z2 a), Pi.single_apply, mul_comm]
theorem y2_of (f2 : F2) (f3 : F3) : Y2 := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf hi hG O h x χ hO hx χ₁ χ₂ c₁ c₂ hχ n
  classical
  obtain ⟨f1, fz, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf hi hG O h x χ hO hx
  obtain ⟨-, kb, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a G hp pp sf hi hG O h x χ hO hx
  choose γ γ1 _ using f1
  choose α β F using f2 p Q g a G hp pp sf hi hG O h x χ hO hx
  replace f3 := f3 p Q g a G hp pp sf hi hG O h x χ hO hx
  obtain ⟨o, s, cχ, hx⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have eq : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] (φ ψ : O →* R), Continuous φ → Continuous ψ → (∀ i, φ (x i) = ψ (x i)) → φ = ψ := fun φ ψ c d e =>
    MonoidHom.ext (mk_dense (proP_of_isOpen_subgroup₅ pp o) s (φ.eqLocus ψ) (isClosed_eq c d) e)
  obtain ⟨r₁, a₁, b₁⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, true)) (by simp)
  obtain ⟨r₂, a₂, b₂⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, false)) (by simp)
  obtain ⟨r₃, a₃, b₃⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => (1 + X (i, true)) * (1 + X (i, false)) - 1) (by simp)
  obtain rfl : r₁.toMonoidHom.comp χ = χ₁ := eq _ _ (a₁.comp cχ) c₁ fun i => by simp [hx, b₁, hχ]
  obtain rfl : r₂.toMonoidHom.comp χ = χ₂ := eq _ _ (a₂.comp cχ) c₂ fun i => by simp [hx, b₂, (hχ i).2]
  have e3 : ∀ y, r₃ (χ y) = r₂ (χ y) * r₁ (χ y) := DFunLike.congr_fun (eq (r₃.toMonoidHom.comp χ) (r₂.toMonoidHom.comp χ * r₁.toMonoidHom.comp χ) (a₃.comp cχ) (c₂.mul c₁) fun i => by
    simp [hx, b₁, b₂, b₃, mul_comm])
  obtain ⟨z₁, h₁⟩ := exists_cocycles_eq_sum_generator_values (γ1 · _ r₁ a₁) (fz _ r₁ a₁)
  obtain ⟨z₂, h₂⟩ := exists_cocycles_eq_sum_generator_values (γ1 · _ r₂ a₂) (fz _ r₂ a₂)
  have F1 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : _ →+* R), Continuous e → ∀ y,
      y2F x ((e.comp r₁).toMonoidHom.comp χ) ((e.comp r₂).toMonoidHom.comp χ) e y (r₃ ∘ α y) (β y) := fun R _ _ _ _ e ce y v m c m' b cb hb =>
    F y R e (e.comp r₁) (e.comp r₂) (e.comp r₃) v c b ce (ce.comp a₁) (ce.comp a₂) (ce.comp a₃) (fun i => by simp [b₁, b₂, b₃]) m' m cb fun s t => by simp [hb, e3]
  have F2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : _ →+* R), Continuous e →
      y2F x ((e.comp r₁).toMonoidHom.comp χ) ((e.comp r₂).toMonoidHom.comp χ) e 1 0 0 := fun R _ _ _ _ e _ v m c m' b _ hb => by
    simpa [secondFoxExpression, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2] using hb 1 1
  refine (y2_core x _ _ _ z₁ z₂ _ _ one_ne_zero one_ne_zero h₁ h₂ c₁ ?_ (fun y => r₃ ∘ α y) β 0 0 (F1 _ (.id _) continuous_id) ?_ n).elim fun f ⟨f0, hf⟩ => ?_
  · rintro k ⟨⟨_, ⟨c, hc, rfl⟩, k1⟩, k2⟩
    have ck : Continuous k := continuous_induced_rng.2 (((hG c hc).comp continuous_subtype_val).congr fun y => (k1 y).symm)
    have mk : ∀ u v, k (u * v) = k u * k v := fun u v => Subtype.ext (by simp [k1])
    have ek : ∀ y, χ (k y) = χ y := fun y => by
      rw [← inv_mul_cancel_right (k y) y, map_mul, (kb _).2.1.2 fun l cl => by simp [k2 l cl], one_mul]
    exact ⟨fun c => comp_mem_continuousTwistedCocycles₂ ck mk fun y => congrArg r₁ (ek y), fun c => comp_mem_continuousTwistedCocycles₂ ck mk fun y => congrArg r₂ (ek y)⟩
  · exact fun v m c m' w _ => f3 _ (.id _) r₁ r₂ v c w continuous_id a₁ a₂ (fun i => by simp [b₁, b₂]) m' m
  obtain ⟨g, g0, hg⟩ := y2_pt f f0
  refine ⟨g, g0, fun ev ψ' χ' ψ n ce e0 c' t' t u' u y => ?_⟩
  have k : ∀ y, ‖ψ' y - 1‖ < 1 := fun y => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := n) (by simp [show ψ' y ^ p ^ n = 1 from DFunLike.congr_fun t' y])
  obtain ⟨e, e1, e2, e4⟩ := hg ev (fun i => ψ' (x i)) (fun i => ψ' (x i)⁻¹) ce e0 fun i => ⟨by rw [← map_mul, mul_inv_cancel, map_one], k _, k _, by
    have := congrArg constantCoeff (show ψ (x i) ^ p ^ n = 1 from DFunLike.congr_fun t (x i))
    rw [map_pow, u, constantCoeff_C, map_one] at this
    simpa [hx] using HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (a := ev (χ (x i))) (e := n) (by simp [this])⟩
  obtain rfl : (e.comp r₁).toMonoidHom.comp χ = χ' := eq _ _ (e1.comp c₁) c' fun i => by simp [hx, b₁, e2, u']
  obtain rfl : (e.comp r₂).toMonoidHom.comp χ = ψ := eq _ _ (e1.comp c₂) (funext u ▸ WithPiTopology.continuous_C.comp (ce.comp cχ)) fun i => by simp [hx, b₂, e2, u]
  have : IsDomain (MvPowerSeries (FreeGeneratorIndex h) ℂ_[p]) := NoZeroDivisors.to_isDomain _
  exact e4 (hf _ e _ _ e1 (fun _ => rfl) (fun _ => rfl) (F1 _ e e1) (F2 _ e e1) y)
end ProPGrothendieck.IR.LogKillsPowerClasses
