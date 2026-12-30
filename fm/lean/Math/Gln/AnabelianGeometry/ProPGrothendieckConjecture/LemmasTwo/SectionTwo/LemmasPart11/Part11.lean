import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.MonicFamily

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Pointwise
theorem crossedHom_commutator_eq_zero_relation {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {f : V → R} (h : ∀ u v, f (u * v) = f u + ψ u * f v) {r y : V} (z : f (r * y * r⁻¹ * y⁻¹) = 0) : (ψ r - 1) * f y = (ψ y - 1) * f r := by
  have a := h (r * y * r⁻¹ * y⁻¹) (y * r)
  rw [z, show ψ (r * y * r⁻¹ * y⁻¹) = 1 by rw [map_mul, map_mul, map_mul, mul_right_comm (ψ r), ← map_mul, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one], show r * y * r⁻¹ * y⁻¹ * (y * r) = r * y by group, h, h] at a
  linear_combination a
theorem crossedHom_conj_of_mem_ker {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {f : V → R} (h : ∀ u v, f (u * v) = f u + ψ u * f v) (g : V) {y} (z : ψ y = 1) : f (g * y * g⁻¹) = ψ g * f y := by
  have a := h (g * y * g⁻¹) g
  rw [inv_mul_cancel_right, h g, map_mul, map_mul, z, mul_one, ← map_mul, mul_inv_cancel, map_one] at a
  linear_combination -a
def crossedHomZeroSubgroup {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {f : V → R} (h : ∀ u v, f (u * v) = f u + ψ u * f v) : Subgroup V :=
  ⟨⟨⟨{y | f y = 0}, fun (a : f _ = 0) (b : f _ = 0) => by simp [h, a, b]⟩, twistedCocycle_one h⟩, fun {y} (a : f y = 0) => by simpa [a, twistedCocycle_one h] using (h y⁻¹ y).symm⟩
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] {x : I → V}
variable (p x) in
def ThirdAuxCondition : Prop := ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ v : I → D, ∃! t : V →* D, IsLocallyConstant t ∧ ∀ i, t (x i) = v i
omit [Fact p.Prime] in
theorem fv_of_fe {O : Subgroup V} (h : AbsoluteGenusZero.IsFreeProPOn p O x) : ThirdAuxCondition p fun i => (⟨x i, h.1 i⟩ : O) := fun D _ _ d v => (existsUnique_congr fun _ => and_congr_right' (forall_congr' fun i =>
  ⟨fun o => o _ rfl, fun o y e => (congrArg _ (Subtype.ext e)).trans o⟩)).1 (h.2 D d v)
omit [Fact p.Prime] in
theorem free_basis_of_isFreeProPOn_top (h : AbsoluteGenusZero.IsFreeProPOn p ⊤ x) : ThirdAuxCondition p x := fun D _ _ d v => let ⟨t, ⟨a, b⟩, c⟩ := fv_of_fe h D d v
  ⟨t.comp ((MonoidHom.id V).codRestrict ⊤ fun _ => trivial), ⟨a.comp_continuous (continuous_id.subtype_mk _), b⟩, fun s o => MonoidHom.ext fun y => DFunLike.congr_fun (c (s.comp (Subgroup.subtype _)) ⟨o.1.comp_continuous continuous_subtype_val, o.2⟩) ⟨y, trivial⟩⟩
theorem exists_character_ub (h : ℕ) : ∃ χ : PadicCoordinateGroup p h →* _, VirtuallySolubleAction.IsUniversalCharacterBasis (p := p) (fun i => ofAdd (Pi.single i 1)) χ := by
  obtain ⟨f, uz⟩ := SO.U.monicFamily_exists_ub (p := p)
  obtain ⟨χ, u⟩ := VirtuallySolubleAction.exists_isUniversalCharacterBasis_pi uz (Fin h)
  obtain ⟨e, c, k⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Unit × Fin h => MvPowerSeries.X i.2) fun _ => by simp
  have q (i : Fin h) : @Eq (Fin h → Multiplicative ℤ_[p]) (ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p])) (@Pi.mulSingle _ (fun _ => Multiplicative ℤ_[p]) _ (Classical.decEq _) i (ofAdd 1)) := funext fun j => by
    change ofAdd ((Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) j) = _
    by_cases o : j = i <;> simp [o]
  exact ⟨e.toMonoidHom.comp χ, u.1, u.2.1, u.2.2.1, c.comp u.2.2.2.1, fun i => (congrArg e ((congrArg χ (q i)).trans (u.2.2.2.2.1 ((), i)))).trans (by simp [k]),
    u.2.2.2.2.2.mono (Subgroup.closure_mono (G := Fin h → Multiplicative ℤ_[p]) (by rintro _ ⟨i, rfl⟩; exact ⟨i.2, q i.2⟩))⟩
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] (hV : ProP p V)
include hV
omit [TotallyDisconnectedSpace V] in
theorem quotient_finite_isPGroup_locallyConstant (N : OpenNormalSubgroup V) : Finite (V ⧸ N.toSubgroup) ∧ IsPGroup p (V ⧸ N.toSubgroup) ∧ IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) :=
  have : DiscreteTopology (V ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  ⟨inferInstance, (hV _ N.isOpen inferInstance).elim fun _ => .of_card, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩
variable (fv : ThirdAuxCondition p x)
include fv
theorem mem_closed_subgroup_of_basis_mem₂ (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := c.closure_subset (mem_closure_iff.2 fun W o w => by
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul y)) (by simpa using w)
  obtain ⟨_, g, l⟩ := quotient_finite_isPGroup_locallyConstant hV N
  obtain ⟨t, ⟨a, b⟩, -⟩ := fv (D.map (QuotientGroup.mk' N.toSubgroup)) (g.to_subgroup _) fun i => ⟨_, _, m i, rfl⟩
  obtain ⟨d, k, e⟩ := (t y).2
  have := DFunLike.congr_fun ((fv _ g _).unique (y₂ := (Subgroup.subtype _).comp t) ⟨l, fun _ => rfl⟩ ⟨a.comp Subtype.val, fun i => congrArg Subtype.val (b i)⟩) y
  exact ⟨d, by simpa using n (QuotientGroup.eq.1 (this.trans e.symm)), k⟩)
theorem exists_continuous_lift_of_free_basis {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : ProP p G) (v : I → G) : ∃ t : V →* G, Continuous t ∧ ∀ i, t (x i) = v i := by
  choose t a b using fun N : OpenNormalSubgroup G => (have := (quotient_finite_isPGroup_locallyConstant hG N).1; (fv _ (quotient_finite_isPGroup_locallyConstant hG N).2.1 fun i => QuotientGroup.mk' N.toSubgroup (v i)).exists)
  let H : Subgroup (V × G) := ⨅ N, MonoidHom.eqLocus (G := V × G) ((t N).comp (.fst V G)) ((QuotientGroup.mk' N.toSubgroup).comp (.snd V G))
  have : CompactSpace H := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun N => have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen; isClosed_eq ((a N).continuous.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd)))
  have c : Continuous ((MonoidHom.fst V G).comp H.subtype) := continuous_fst.comp continuous_subtype_val
  let e := MulEquiv.ofBijective ((MonoidHom.fst V G).comp H.subtype) ⟨(injective_iff_map_eq_one _).2 fun z (o : z.1.1 = 1) => Subtype.ext (Prod.ext o (by_contra fun n => by
    obtain ⟨N, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Ne.symm n)
    exact k ((QuotientGroup.eq_one_iff _).1 ((Subgroup.mem_iInf.1 z.2 N).symm.trans ((congrArg (t N) o).trans (map_one _)))) rfl)),
    mem_closed_subgroup_of_basis_mem₂ hV fv (MonoidHom.range _) (isCompact_range c).isClosed fun i => ⟨⟨(x i, v i), Subgroup.mem_iInf.2 (b · i)⟩, rfl⟩⟩
  exact ⟨((MonoidHom.snd ..).comp H.subtype).comp e.symm.toMonoidHom, continuous_snd.comp (continuous_subtype_val.comp (c.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))),
    fun i => congrArg (·.1.2) (e.symm_apply_apply ⟨(x i, v i), Subgroup.mem_iInf.2 (b · i)⟩)⟩
theorem exists_crossedHom_with_values_in_sub {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {A : AddSubgroup R} [CompactSpace A] [TotallyDisconnectedSpace A] (hA : ∀ v, ∀ a ∈ A, ψ v * a ∈ A) (cψ : Continuous ψ)
    (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (w : I → A) : ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = fun i => (w i).1 := by
  have c1 : Continuous fun a : fxA hA => a.1 := continuous_fst
  have c2 : Continuous fun a : fxA hA => a.2 := continuous_snd
  have : IsTopologicalGroup (fxA hA) :=
    { continuous_mul := ((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).neg.prodMk c2.inv }
  have : CompactSpace (fxA hA) := inferInstanceAs (CompactSpace (A × V))
  have : TotallyDisconnectedSpace (fxA hA) := inferInstanceAs (TotallyDisconnectedSpace (A × V))
  let π : fxA hA →* V := .mk' (·.2) fun _ _ => rfl
  let ι : V →* fxA hA := .mk' (fun v => (0, v)) fun u v => Prod.ext (Subtype.ext (show 0 = 0 + ψ u * 0 by simp)) rfl
  let κ : Multiplicative A →* fxA hA := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 by simp)) (mul_one _).symm
  have hG : ProP p (fxA hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ := hV (N.comap ι) (o.preimage (continuous_const.prodMk continuous_id)) inferInstance
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) :=
      ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (Subtype.ext (show _ = (q ^ p ^ e).1.1 + ψ 1 * 0 by simp)) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using hp.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  have co : ∀ u v : fxA hA, (u * v).1.1 = u.1.1 + ψ.comp π u * v.1.1 := fun _ _ => rfl
  obtain ⟨s, s1, s3⟩ := exists_continuous_lift_of_free_basis hV fv hG fun i => (w i, x i)
  have s4 : π.comp s = .id V := MonoidHom.ext (mem_closed_subgroup_of_basis_mem₂ hV fv ((π.comp s).eqLocus (.id V)) (isClosed_eq (c2.comp s1) continuous_id) fun i => congrArg π (s3 i))
  exact ⟨fun v => (s v).1.1, Submodule.subset_span ⟨continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, MonoidHom.comp_apply, show π (s u) = u from DFunLike.congr_fun s4 u] at this⟩, funext fun i => congrArg (·.1.1) (s3 i)⟩
theorem exists_crossedHom_mvPowerSeries_with_values {J : Type} {ψ : V →* MvPowerSeries J ℤ_[p]} (c : Continuous ψ) (w : I → _) : ∃ f ∈ ContinuousTwistedCocycles ψ, f ∘ x = w :=
  have : CompactSpace (MvPowerSeries J ℤ_[p]) := Pi.compactSpace
  have : TotallyDisconnectedSpace (MvPowerSeries J ℤ_[p]) := Pi.totallyDisconnectedSpace
  have : CompactSpace (⊤ : AddSubgroup (MvPowerSeries J ℤ_[p])) := isCompact_iff_compactSpace.1 isCompact_univ
  exists_crossedHom_with_values_in_sub hV fv (A := ⊤) (fun _ _ _ => trivial) c (by
    simpa [Function.comp_def] using (MvPowerSeries.WithPiTopology.continuous_C.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))) (⟨w ·, trivial⟩)
end ProPGrothendieck.MotivicMarkedExtensions.G
