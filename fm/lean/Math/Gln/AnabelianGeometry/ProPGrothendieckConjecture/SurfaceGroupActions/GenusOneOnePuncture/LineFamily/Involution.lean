import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.InvolutionLevel

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem involutionInvertsCharacters_holds : InvolutionInvertsCharacters := by
  intro k Q _ _ _ _ _ _ _ _ _ T p _ x ι κ hp pro hT hx h2 ov hy l q
  have ga := towerGaloisCorrespondence_holds k _ T
  have ⟨⟨o1, o2, o3⟩, y, y1, y2⟩ := And.intro ov hy
  have tx : Transcendental k x := fun a => by
    have := adjoin.finiteDimensional a.isIntegral
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯, relfinrank_bot_left] at h2
    have := Module.finite_of_finrank_pos (h2 ▸ two_pos)
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (fx k T.af ⊤)] at y1
    obtain ⟨c, rfl⟩ := y1
    exact y2 (o1 c)
  obtain ⟨d, hd⟩ : ∃ d, ∀ e, κ (κ e) = d * e * d⁻¹ := by
    obtain ⟨M, i, hi, ix, hd, -⟩ := exists_level_deg_eq_index_mul_relfinrank T hx tx ⊤ (inferInstanceAs (⊤ : Subgroup Q).Normal) fun _ _ _ => trivial
    rw [h2] at hd
    obtain ⟨-, φ, s, hφ, hs, hk, -, i2, -⟩ := exists_punctured_level_over_line_index_two T hp pro hx ov hy ⊤ (inferInstanceAs (⊤ : Subgroup Q).Normal) (fun _ _ => trivial) M i hi ix hd
    obtain ⟨c, hc⟩ := Subgroup.mul_self_mem_of_index_two i2 s
    obtain ⟨d, -, hd⟩ := (ga.2.1 ⊤ isOpen_univ).2.2 (ι * ι) fun z hz => by
      have := (tower_mem_fixedField_top_iff T z).1 hz c
      obtain ⟨z, rfl⟩ : z ∈ i.fieldRange := hi ▸ hz
      change T.af c (i z) = i z at this
      change ι (ι (i z)) = i z
      rw [← hs, ← hs, ← this, ← hφ, hc]; rfl
    refine ⟨d, fun e => eq_mul_inv_of_mul_eq (T.inj (RingEquiv.ext fun z => ?_))⟩
    rw [map_mul, map_mul, ← hd]
    change T.af _ (ι (ι z)) = ι (ι (T.af e z))
    rw [o2, o2]
  let μ : ContinuousPadicCharacter p Q := ⟨l.1 * l.1.comp κ.toMonoidHom, l.2.mul (l.2.comp (ga.2.2.1 _ _ _ _ ov))⟩
  have hμ : ∀ e, μ.1 (κ e) = μ.1 e := fun e => by
    change l.1 (κ e) * l.1 (κ (κ e)) = l.1 e * l.1 (κ e)
    rw [hd, map_mul, map_mul, map_inv, mul_inv_cancel_comm, mul_comm]
  refine eq_inv_of_mul_eq_one_right (toAdd_eq_zero.1 (padicInt_eq_zero_of_forall_prime_pow_dvd (μ.1 q).toAdd fun n => ?_))
  let N := characterKerModPow μ n
  have hN := mem_characterKerModPow_iff μ n
  have hn : N.toSubgroup.Normal := ⟨fun a ha g => (hN _).2 (by rw [map_mul μ.1, map_mul μ.1, map_inv, mul_inv_cancel_comm]; exact (hN a).1 ha)⟩
  obtain ⟨M, i, hi, ix, hd, -⟩ := exists_level_deg_eq_index_mul_relfinrank T hx tx N hn fun O d h => mem_characterKerModPow_of_eq_one (hT O d μ h)
  rw [h2] at hd
  obtain ⟨gal, φ, s, hφ, hs, hk, ns, i2, od⟩ := exists_punctured_level_over_line_index_two T hp pro hx ov hy N hn (fun d h => (hN _).2 (hμ d ▸ (hN _).1 h)) M i hi ix hd
  have inj : Function.Injective i := i.toRingHom.injective
  have e1 : ∀ a b, μ.1 a = μ.1 b → φ a = φ b := fun a b h => by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk]
    exact (hN _).2 (by rw [map_mul, map_inv, h, inv_mul_cancel]; exact dvd_zero _)
  have c1 : ∀ a b, Commute (φ a) (φ b) := fun a b => by
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    exact e1 _ _ (by rw [map_mul, map_mul, mul_comm])
  have c2 : ∀ a, Commute s (φ a) := fun a => AlgEquiv.ext fun z => inj (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hφ, o2, ← e1 _ _ (hμ a), hφ, hs])
  have c3 : ∀ g, ∃ a, g = φ a ∨ g = φ a * s := fun g => by
    by_cases h : g ∈ φ.range
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, .inl rfl⟩
    · obtain ⟨a, ha⟩ := (Subgroup.mul_mem_iff_of_index_two i2).2 (iff_of_false h (mt inv_mem_iff.1 ns))
      exact ⟨a, .inr (by rw [ha, inv_mul_cancel_right])⟩
  have c4 : ∀ g h : M.F ≃ₐ[RatFunc k] M.F, Commute g h := fun g h => by
    have : ∀ a, Commute (φ a) h ∧ Commute s h := fun a => by
      obtain ⟨b, rfl | rfl⟩ := c3 h
      exacts [⟨c1 a b, c2 b⟩, ⟨(c1 a b).mul_right (c2 a).symm, (c2 b).mul_right (.refl s)⟩]
    obtain ⟨a, rfl | rfl⟩ := c3 g
    exacts [(this a).1, (this a).1.mul_left (this a).2]
  let U : Subgroup (M.F ≃ₐ[RatFunc k] M.F) :=
    { carrier := {g | g * g = 1}
      one_mem' := mul_one _
      mul_mem' := fun {a b} (ha : a * a = 1) (hb : b * b = 1) => show a * b * (a * b) = 1 by
        rw [(c4 b a).mul_mul_mul_comm, ha, hb, mul_one]
      inv_mem' := fun {a} (ha : a * a = 1) => show a⁻¹ * a⁻¹ = 1 by rw [← mul_inv_rev, ha, inv_one] }
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  obtain ⟨up, -, orb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M.F N.toSubgroup T.KK (T.af.comp N.toSubgroup.subtype) i
    ⟨fun f => T.lin.1 f, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩ fun z =>
      Subtype.forall.trans ((tower_mem_fixedField_iff T _ z).symm.trans (by rw [← hi]; rfl))
  have hU := eq_top_of_place_stabilizers_le M U ⟨fun a ha g => by rw [(c4 g a).eq, mul_inv_cancel_right]; exact ha⟩ fun P f hf => by
    obtain ⟨c, hc⟩ := Subgroup.mul_self_mem_of_index_two i2 f
    obtain ⟨O, hO⟩ := up P
    let O' : Place k T.KK := ⟨O.1.comap (T.af c : T.KK →+* T.KK), fun a => show T.af c _ ∈ O.1 by rw [T.lin.1]; exact O.2.1 a, fun h => O.2.2 (eq_top_iff.2 fun z _ => by
      obtain ⟨z, rfl⟩ := (T.af c).surjective z
      exact h.ge (ValuationSubring.mem_top z))⟩
    obtain ⟨e, he⟩ := (orb O O').1 (by
      ext z
      change _ ↔ T.af c (i z) ∈ O.1
      rw [hO, ← hφ, hf, hf, hc, ← hO]; rfl)
    have : c * e ∈ N := mem_characterKerModPow_of_eq_one (hT O (c * e) μ fun z => by rw [map_mul]; exact he z)
    change f * f = 1
    rw [← hc, ← MonoidHom.mem_ker, hk]
    exact (mul_mem_cancel_right e.2).1 this
  exact (hN q).1 (show q ∈ N.toSubgroup from hk ▸ od _ ⟨q, rfl⟩ (hU ▸ Subgroup.mem_top (φ q) : φ q ∈ U))
end ProPGrothendieck.SurfaceActionWeightCriterion
