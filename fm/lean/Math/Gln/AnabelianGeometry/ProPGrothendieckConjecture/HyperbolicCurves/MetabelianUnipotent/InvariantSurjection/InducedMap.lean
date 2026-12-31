import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A : Cu X Q} {r : ℕ} {x : Fin (r + 1) → Q} {ψ : Q →* Q} {τ : X.Au}
theorem continuous_of_proj_eq_comp_invariant {A₁ : Cu X Q} (t0 : A.IsProPGroupOfCurve₂) (h : A₁.π = ψ ∘ A.π) : Continuous ψ := by
  obtain ⟨M, C, k, g, eJ, id⟩ := t0
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  refine (g.2.1.isClosedMap.isQuotientMap g.2.1 g.2.2.1).continuous_iff.2 (continuous_of_continuousAt_one (ψ.comp k) ?_)
  rw [ContinuousAt, map_one]
  refine ((tendsto_nhds_of_tendsto_nhdsWithin (co_tend A₁.mp ⊤)).comp tι).congr fun u => ?_
  obtain ⟨v, a, b⟩ := id (ι u) (eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩))
  rw [h, show u = v from Subtype.ext (AlgEquiv.ext fun x => (hι u x).symm.trans (a x))] at *
  exact congrArg ψ b.symm
omit [Fact p.Prime] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_open_fullyInvariant_le (f : Fr p ⊤ x) (U : OpenNormalSubgroup Q) : ∃ O : Subgroup Q, O.Normal ∧ IsOpen (O : Set Q) ∧ O ≤ U.toSubgroup ∧ ∀ ψ : Q →* Q, Continuous ψ → O ≤ O.comap ψ := by
  obtain ⟨-, i, z, e, h⟩ := f
  obtain ⟨n, hn⟩ := i U.toOpenSubgroup
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := QuotientGroup.discreteTopology U.isOpen
  let H := {t : Q →* Q ⧸ U.toSubgroup // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => (t.1.comp (Subgroup.subtype ⊤)) ∘ z) fun t t' e => Subtype.ext (MonoidHom.ext fun u =>
    DFunLike.congr_fun ((h _ (.of_card hn) _).unique ⟨t.2.comp_continuous continuous_subtype_val, e⟩ ⟨t'.2.comp_continuous continuous_subtype_val, rfl⟩) ⟨u, trivial⟩)
  refine ⟨⨅ t : H, t.1.ker, Subgroup.normal_iInf_normal fun _ => inferInstance, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun u m => (QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩), fun κ c u m =>
    Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ, t.2.comp_continuous c⟩⟩
variable (A) in
def autInducesMap (τ : X.Au) (f : Q → Q) : Prop := τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ∀ s ∈ A.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = f (A.π s)
theorem exists_algEquiv_eq_of_fixes_constants (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, ∀ z, θ z = τ z := ⟨.ofRingEquiv (f := τ.toRingEquiv) fun a => mem_Fx_iff_forall_apply_eq.1 c _ ⟨a, rfl⟩, fun _ => rfl⟩
variable (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) (r1 : 1 ≤ r) (f : Fr p ⊤ x)
include hp tg r1 f
theorem curveMapAuxCondition_inducedMap : A.CurveMapAuxCondition := by
  classical
  obtain ⟨q1, -, -, q3, -⟩ := exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 f
  obtain ⟨ψ, e⟩ := (q1 fun _ => 1 + zC p p).1 fun k => by
    rw [add_sub_cancel_left]
    exact (padicComplex_norm_algebraMap _).trans_lt ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
  obtain ⟨z, e', -⟩ := q3 ψ.1 (Pi.single 0 1) ψ.2.1
  choose s s1 s2 using (galoisActionAndLayers_holds p X hp Q A tg).1
  refine ⟨_, s1 (x 0), _, s1 (x (.last r)), fun o => ?_⟩
  generalize ec ⊤ x ψ.1 (Pi.single 0 1) = c at z e'
  have := congrArg c o
  rw [s2, s2, (z.2.2.2 _ trivial _ trivial).2, (z.2.2.2 _ trivial _ trivial).2, show ψ.1 (x (.last r)) = _ from congrFun e _, show c (x 0) = _ from congrFun e' _,
    show c (x (.last r)) = _ from congrFun e' _, Pi.single_eq_of_ne (show Fin.last r ≠ 0 by simp; omega)] at this
  simp [(Fact.out : p.Prime).ne_zero] at this
theorem z6_key (U : OpenNormalSubgroup Q) (c : Continuous ψ) (h : autInducesMap A τ ψ) : ∃ O : Subgroup Q, O.Normal ∧ IsOpen (O : Set Q) ∧ O ≤ U.toSubgroup ∧ O ≤ O.comap ψ ∧
    ∀ s, τ⁻¹ * s * τ ∈ A.LayerAutomorphismSet O → s ∈ A.LayerAutomorphismSet O := by
  obtain ⟨_, -, _, -, ab⟩ := curveMapAuxCondition_inducedMap hp tg r1 f
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M C Q k G ⟨_, _, ab⟩
  obtain ⟨V, L₀, Y, k', _, le, ⟨-, gq, -, hV⟩, -⟩ := lf U.toOpenSubgroup
  obtain ⟨O, n, o, l, i⟩ := exists_open_fullyInvariant_le f V
  obtain ⟨L, -, cL, -, hL, eL⟩ := mk_fld hJ hI G o
  obtain ⟨g, gn⟩ := exists_genus_of_curve cL
  have := gq.1.2.2.2.1
  have l0 : L₀ ≤ L := fun w m => eL.ge fun s hs => by
    obtain ⟨u, h1, h2⟩ := hI s hs.1
    exact (h1 w).trans ((hV u).1.1 (h2 ▸ l hs.2) w m)
  have g2 : 2 ≤ g := (mk_gen l0 (gn_of_gq gq) gn Y.sf.1).elim (by omega) fun a => by
    obtain rfl := le_antisymm l0 a
    exact genus_unique₂ gn (gn_of_gq gq) ▸ Y.sf.1
  obtain ⟨θ, hθ⟩ := exists_algEquiv_eq_of_fixes_constants h.1
  have m : ∀ z : L, (θ.toAlgHom.comp L.val) z ∈ L := fun z => eL.ge fun s hs => by
    have := eL.le z.2 (τ⁻¹ * s * τ) ⟨(h.2 s hs.1).1, (h.2 s hs.1).2 ▸ i ψ c hs.2⟩
    change s (θ z) = θ z
    rw [hθ]
    exact τ.symm_apply_eq.1 this
  have t : A.t ∈ L := eL.ge fun s hs => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft hs.1) _ rfl
  obtain ⟨g', -, a, b⟩ := (genusBasicProperties_holds (Qb p) L L g gn).2 ((θ.toAlgHom.comp L.val).codRestrict L.toSubalgebra m) fun e => by
    obtain ⟨a, ha⟩ := mem_bot.1 (e.le ⟨⟨_, t⟩, rfl⟩)
    have : algebraMap (Qb p) X.Ω a = A.t := θ.injective ((θ.commutes a).trans (congrArg Subtype.val ha))
    exact A.mp.rc.1 (this ▸ isAlgebraic_algebraMap a)
  obtain rfl := genus_unique₂ gn a
  refine ⟨O, n, o, l.trans le, i ψ c, fun s hs => (hL s).2 (mem_Fx_iff_forall_apply_eq.2 fun z hz => ?_)⟩
  obtain ⟨w, e⟩ := b g2 rfl ⟨z, hz⟩
  obtain rfl : τ w = z := (hθ _).symm.trans (congrArg Subtype.val e)
  exact τ.symm_apply_eq.1 (eL.le w.2 _ hs)
theorem bijective_of_autInducesMap (c : Continuous ψ) (h : autInducesMap A τ ψ) : Function.Bijective ψ ∧ ∀ s ∈ A.J, τ * s * τ⁻¹ ∈ A.J := by
  have su := (galoisActionAndLayers_holds p X hp Q A tg).1
  have k : ∀ {O : Subgroup Q}, (∀ s, τ⁻¹ * s * τ ∈ A.LayerAutomorphismSet O → s ∈ A.LayerAutomorphismSet O) → ∀ u, ψ u ∈ O → u ∈ O := fun a u m => by
    obtain ⟨s, s1, rfl⟩ := su u
    exact (a s ⟨(h.2 s s1).1, (h.2 s s1).2 ▸ m⟩).2
  have j : ∀ s ∈ A.J, τ * s * τ⁻¹ ∈ A.J := fun s m => by
    obtain ⟨O, n, o, -, i, a⟩ := z6_key hp tg r1 f ⟨⊤, Subgroup.normal_top⟩ c h
    have := O.quotient_finite_of_isOpen o
    obtain ⟨u, e⟩ := Finite.surjective_of_injective (f := QuotientGroup.map O O ψ i) ((injective_iff_map_eq_one _).2 (QuotientGroup.mk_surjective.forall.2 fun u e =>
      (QuotientGroup.eq_one_iff u).2 (k a u ((QuotientGroup.eq_one_iff _).1 e)))) (A.π s)
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨t, t1, rfl⟩ := su u
    have := a (t⁻¹ * (τ * s * τ⁻¹)) (by
      rw [show τ⁻¹ * (t⁻¹ * (τ * s * τ⁻¹)) * τ = (τ⁻¹ * t * τ)⁻¹ * s by group]
      refine ⟨mul_mem (inv_mem (h.2 t t1).1) m, ?_⟩
      rw [A.mp.mul _ (inv_mem (h.2 t t1).1) _ m, mk_inv (h.2 t t1).1, (h.2 t t1).2]
      exact QuotientGroup.eq.1 e)
    exact (mul_mem_cancel_left (inv_mem t1)).1 this.1
  refine ⟨⟨(injective_iff_map_eq_one _).2 fun u e => by_contra fun n => ?_, fun u => ?_⟩, j⟩
  · obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := u)) (Ne.symm n)
    obtain ⟨O, -, -, l, -, a⟩ := z6_key hp tg r1 f U c h
    exact hU (l (k a u (e ▸ O.one_mem))) rfl
  · obtain ⟨s, m, rfl⟩ := su u
    exact ⟨_, (h.2 _ (j s m)).2.symm.trans (congrArg _ (by group))⟩
theorem finite_values_autInducesMap {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (u : Q) : {b | ∃ (ψ : Q →* Q) (τ : _), Continuous ψ ∧ autInducesMap A τ ψ ∧ b = l (ψ u)}.Finite := by
  let N : Subgroup (MulAut Q) := {
    carrier := {n | Continuous n ∧ ∃ τ, autInducesMap A τ n}
    one_mem' := ⟨continuous_id, 1, one_mem _, fun s m => by simpa using m⟩
    mul_mem' := fun {a b} ⟨c, τ, h⟩ ⟨c', τ', h'⟩ => ⟨c.comp c', τ' * τ, mul_mem h'.1 h.1, fun s m => by
      rw [show (τ' * τ)⁻¹ * s * (τ' * τ) = τ⁻¹ * (τ'⁻¹ * s * τ') * τ by group]
      exact ⟨(h.2 _ (h'.2 s m).1).1, (h.2 _ (h'.2 s m).1).2.trans (congrArg a (h'.2 s m).2)⟩⟩
    inv_mem' := fun {a} ⟨c, τ, h⟩ => ⟨c.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv), τ⁻¹, inv_mem h.1, fun s m => by
      have j := (bijective_of_autInducesMap (ψ := a.toMonoidHom) hp tg r1 f c h).2 s m
      rw [inv_inv]
      exact ⟨j, a.eq_symm_apply.2 ((h.2 _ j).2.symm.trans (congrArg _ (by group)))⟩⟩ }
  have : (MulAut.conj.range.subgroupOf N).FiniteIndex := ⟨automorphismSubgroupStatement_holds p X hp Q A tg (curveMapAuxCondition_inducedMap hp tg r1 f) N fun n ⟨c, τ, h⟩ => ⟨c, fun A₁ ⟨_, _, cJ, cπ⟩ => by
    obtain ⟨θ, hθ⟩ := exists_algEquiv_eq_of_fixes_constants h.1
    refine ⟨θ, fun s m => ⟨_, (h.2 s (cJ ▸ m)).1, fun z => ?_, by rw [cπ]; exact (h.2 s (cJ ▸ m)).2⟩⟩
    rw [hθ, hθ]
    exact (τ.apply_symm_apply _).symm⟩⟩
  refine (Set.finite_range fun c : N ⧸ MulAut.conj.range.subgroupOf N => l (c.out.1 u)).subset ?_
  rintro _ ⟨ψ, τ, c, h, rfl⟩
  let n : N := ⟨.ofBijective ψ (bijective_of_autInducesMap hp tg r1 f c h).1, c, τ, h⟩
  obtain ⟨⟨w, q, hq⟩, e⟩ := QuotientGroup.mk_out_eq_mul (MulAut.conj.range.subgroupOf N) n
  refine ⟨n, ?_⟩
  change l ((QuotientGroup.mk n : N ⧸ _).out.1 u) = _
  rw [e]
  change l (ψ (w.1 u)) = _
  rw [show w.1 = _ from hq.symm]
  simpa using d1_conj z (q := (ψ q)⁻¹) (u := ψ u) trivial trivial rfl
end
theorem z6_of (z4 : ProPGrothendieck.HyperbolicCurves.Z4) (z5 : ProPGrothendieck.HyperbolicCurves.Z5) : ProPGrothendieck.HyperbolicCurves.Z6 := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 f rfl tg r5 inj bad
  obtain ⟨l, u, w, n⟩ : ∃ l u, A.HasWeight₂ ⊤ 1 l ∧ l u ≠ 0 := by
    by_contra! o
    obtain ⟨m, n, e, l, G, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, Subgroup.normal_top⟩
    obtain ⟨z, e', -⟩ := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 f).2.2.2.1 1 1 (d1_zero _)
    obtain ⟨a, ha, -⟩ := un _ z
    have := (congrFun e' 0).symm.trans (ha (x 0) trivial)
    simp [fun i => inj _ (he i).1.1 (he i).2, fun i u => o _ u (hl i).1] at this
  have F := (finite_values_autInducesMap hp tg r1 f w.1 u).sdiff (t := {l u})
  have c : Continuous fun v => l (u * v) := (continuousOn_univ.1 w.1.2.1).comp (by fun_prop)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (F.isClosed.isOpen_compl.preimage c) (by simp)
  refine n (eq_zero_of_smul_eq_char_zpow_mul hp A.mp.rc.1 tt_holds (i := -1) (by decide) (nearOne_mono (nearOne_and (nearOne_and ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 U.toOpenSubgroup).1 w.2)
    (z4 p X hp Q A ⊤ r x r1 f rfl tg r5 inj bad)) fun s ⟨⟨⟨κ, g, a⟩, b⟩, d⟩ _ => ?_))
  obtain ⟨ψ, A₁, θ, ⟨-, -, cJ, cπ⟩, im, e⟩ := z5 p X hp Q A ⊤ r x r1 f rfl tg r5 inj Q A x _ tg f (d κ g).1 (d κ g).2
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have h : autInducesMap A τ ψ := ⟨mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ θ.commutes a, fun s m => by
    obtain ⟨s', a, b, d⟩ := im s (cJ ▸ m)
    rw [show τ⁻¹ * s * τ = s' from AlgEquiv.ext fun z => τ.symm_apply_eq.2 (b z), d, cπ]
    exact ⟨a, rfl⟩⟩
  have k : l (κ u) = l u := by_contra fun o => hU (a u) (by
    beta_reduce
    rw [mul_inv_cancel_left]
    exact ⟨⟨ψ, τ, continuous_of_proj_eq_comp_invariant tg cπ, h, congrFun (e l w.1) u⟩, o⟩)
  rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ ((X.χ s).isUnit.map (zC p)).ne_zero, ← pow_one (zC p _), ← b κ g u trivial, k]
end ProPGrothendieck.HyperbolicCurves
