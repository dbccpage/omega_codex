import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Field
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
open scoped NumberField Pointwise
noncomputable section
namespace ArtinSoluble.C.Zeta.ArtinReciprocity
open Filter Topology WithZero
open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
variable {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]

section
variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] {i : X →* Y}
theorem cont {f : Y →* A} (h : ∀ᶠ y in 𝓝 1, f y = 1) : Continuous f := continuous_of_continuousAt_one f (EventuallyEq.continuousAt h)
theorem open_ker {f : Y →* A} (h : Continuous f) : IsOpen (f.ker : Set Y) := (isOpen_discrete {1}).preimage h
theorem approx (d : DenseRange i) {U : Subgroup Y} (o : IsOpen (U : Set Y)) (y : Y) : ∃ x, ∃ u ∈ U, i x = y * u :=
  (d.exists_mem_open (o.preimage (continuous_const_mul y⁻¹)) ⟨y, by simp⟩).imp fun _ h => ⟨_, h, by simp⟩
theorem extend (d : DenseRange i) {U : Subgroup Y} (o : IsOpen (U : Set Y)) (r : X →* A) (h : ∀ x, i x ∈ U → r x = 1) :
    ∃ f : Y →* A, Continuous f ∧ ∀ x, f (i x) = r x := by
  choose s u hu e using approx d o
  have k : ∀ y x, y⁻¹ * i x ∈ U → r (s y) = r x := fun y x m => inv_mul_eq_one.1 (by
    rw [← map_inv, ← map_mul]; exact h _ (by simpa [e, mul_assoc] using mul_mem (inv_mem (hu y)) m))
  have c : Continuous fun y => r (s y) := continuous_iff_continuousAt.2 fun y => EventuallyEq.continuousAt (y := r (s y))
    (mem_of_superset ((o.preimage (f := (·⁻¹ * i (s y))) (by fun_prop)).mem_nhds (by simp [e, hu])) fun z => k z _)
  have k1 := fun x => k (i x) x (by simp)
  exact ⟨.mk' (fun y => r (s y)) (d.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd')) fun a b => by
    rw [← map_mul i, k1, k1, k1, map_mul]), c, k1⟩
end

theorem bundle {H : Subgroup GQ} {S l} (h : Z.IsChar H S l) : ∃ f : H →* A, Continuous f ∧ ∀ g, f g = l g :=
  ⟨.mk' (l ·) fun a b => h.mul a a.2 b b.2, h.cont.restrict, fun _ => rfl⟩
theorem unbundle {H : Subgroup GQ} {S : Set QPlace} {f : H →* A} (c : Continuous f) (u : ∀ v ∉ S, ∀ g : H, g.1 ∈ v.I → f g = 1) :
    ∃ l, Z.IsChar H S l ∧ ∀ g : H, l g = f g := by
  obtain ⟨l, e⟩ : ∃ l : GQ → A, ∀ g : H, l g = f g := ⟨_, Subtype.val_injective.extend_apply f 1⟩
  exact ⟨l, ⟨continuousOn_iff_continuous_restrict.2 (c.congr fun g => (e g).symm), (e 1).trans f.map_one,
    fun a x b y => (e (⟨a, x⟩ * ⟨b, y⟩)).trans (by rw [map_mul, ← e, ← e]), fun v n g a b => (e ⟨g, a⟩).trans (u v n _ b)⟩, e⟩

theorem exists_fld {H : Subgroup GQ} {s : Set H} (h : s ∈ 𝓝 1) : ∃ N : IntermediateField ℚ Qb, FiniteDimensional ℚ N ∧ ∀ g : H, g.1 ∈ grp N → g ∈ s := by
  obtain ⟨t, ht, k⟩ := (mem_nhds_induced _ _ _).1 h
  exact ((krullTopology_mem_nhds_one_iff ℚ Qb _).1 ht).imp fun N h => ⟨h.1, fun g m => k (h.2 m)⟩
theorem dense_W (x : WeilDeligneTheory.Pt) : DenseRange (weilGroupInclusion x) := fun g => mem_closure_iff.2 fun O o m => by
  obtain ⟨N, hN, k⟩ := exists_fld ((o.preimage (continuous_const_mul g)).mem_nhds (by simpa using m))
  obtain ⟨w, hw, e⟩ := WeilDeligneTheory.weil.dense x N hN g g.2
  exact ⟨weilGroupInclusion x ⟨w, hw⟩, by simpa using k ((weilGroupInclusion x ⟨w, hw⟩)⁻¹ * g)⁻¹ (inv_mem e), _, rfl⟩
theorem toK (x : WeilDeligneTheory.Pt) {ψ : x.D →* A} (h : Continuous ψ) : ∃ f : x.Kˣ →* A, Continuous f ∧ ∀ w, f (weilReciprocityMap x w) = ψ (weilGroupInclusion x w) := by
  obtain ⟨Φ, -, e⟩ := ab_lift ψ h
  refine ⟨(Φ.comp (localArtinMap₂ x))⁻¹, cont ?_, fun w => by rw [MonoidHom.inv_apply, MonoidHom.comp_apply, localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, e, map_inv, inv_inv]⟩
  obtain ⟨N, hN, k⟩ := exists_fld ((open_ker h).mem_nhds ψ.map_one)
  obtain ⟨y, hy, ey⟩ := WeilDeligneTheory.F.exists_pt x (V := ψ.ker.map x.D.subtype) (N := N) (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, k ⟨g, hg.1⟩ hg.2, rfl⟩
  have ab : x.Ab y := ⟨hy, fun a ha b hb => by
    rw [ey]
    lift a to x.D using ha
    lift b to x.D using hb
    exact Subgroup.mem_map_of_mem x.D.subtype (x := a * b * a⁻¹ * b⁻¹) (by simp)⟩
  obtain ⟨U, u1, u2⟩ := exists_isOpen_normGroup ClassFieldsTheory.classFieldTheory_of_reciprocity.le ab
  filter_upwards [u2.mem_nhds (one_mem U)] with a ha
  obtain ⟨g, eg⟩ := toAb_surj (localArtinMap₂ x a)
  obtain ⟨g', m, e'⟩ := ey.le ((((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y ab).1 a g eg).2 (by rw [← u1]; exact ha))
  obtain rfl : g' = g := Subtype.ext e'
  simpa [eg, e] using m
theorem ofK (x : WeilDeligneTheory.Pt) {f : x.Kˣ →* A} (h : Continuous f) : ∃ ψ : x.D →* A, Continuous ψ ∧ ∀ w, ψ (weilGroupInclusion x w) = f (weilReciprocityMap x w) := by
  obtain ⟨y, ab, e⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le x f.ker).2 ⟨open_ker h, inferInstance⟩
  refine extend (dense_W x) (U := (grp y.k).subgroupOf x.D) ((isOpen_Gal y.k).preimage continuous_subtype_val) (f.comp (weilReciprocityMap x)) fun w m => ?_
  exact e.ge ((((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y ab).1 _ _ (localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w)).1 (inv_mem ((WeilDeligneTheory.weil.le y).2 ((WeilDeligneTheory.weil.sub x y ab.1).1.ge ⟨w.2, m⟩))))

section
variable {K : Type} [Field K] [NumberField K] (u : Pl K)
def inc : Kˣ →* (u.adicCompletion K)ˣ := Units.map (algebraMap K (u.adicCompletion K)).toMonoidHom
theorem od_inc_eq_ord (x : Kˣ) : od (inc u x) = ord u x := congrArg (-log ·) (val_alg u x.1)
theorem inc_sub (x : Kˣ) : Valued.v ((inc u x).1 - 1) = u.valuation K (x - 1) := by rw [← val_alg, RingHom.map_sub, RingHom.map_one]; rfl
theorem dense_inc : DenseRange (inc u) := dense_iff_inter_open.2 fun O o n => by
  obtain ⟨x, y, m, e⟩ := (u.denseRange_algebraMap K).exists_mem_open (Units.isOpenMap_val _ o) (n.image _)
  exact ⟨y, m, .mk0 x fun z => y.ne_zero (by rw [e, z, map_zero]), Units.ext e.symm⟩
variable {u} {f : (u.adicCompletion K)ˣ →* A}
theorem exists_inc (h : Continuous f) (y) : ∃ x : Kˣ, f (inc u x) = f y ∧ ord u x = od y := by
  obtain ⟨x, z, ⟨a : f z = 1, b : od z = 0⟩, e⟩ := approx (dense_inc u) (U := f.ker ⊓ CompletionUnits u) ((open_ker h).inter (isOpen_completionUnits u)) y
  exact ⟨x, by simp [e, a], by rw [← od_inc_eq_ord, e, completion_ord_mul, b, add_zero]⟩
theorem smooth (h : Continuous f) : SmoothAt u (f.comp (inc u)) := by
  obtain ⟨n, hn⟩ := exists_principalUnits_subset ((open_ker h).mem_nhds f.map_one)
  obtain ⟨q, q0, lt⟩ : ∃ q : ℕ, q ≠ 0 ∧ u.valuation K q < 1 := ⟨_, mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot, by
    simpa using (u.valuation_lt_one_iff_mem (K := K) _).2 u.asIdeal.absNorm_mem⟩
  refine ⟨q ^ (n.natAbs + 1), by positivity, fun x k => ?_⟩
  specialize k u rfl
  rw [← inc_sub, Nat.cast_pow, map_pow] at k
  refine hn ⟨by simpa using Valued.v.map_one_add_of_lt (k.trans_lt (pow_lt_one₀ zero_le' lt (by omega))), k.trans ?_⟩
  rw [HeckeSeries₂.val_eq u (Nat.cast_ne_zero.2 q0)] at lt ⊢
  rw [← exp_zero, exp_lt_exp] at lt
  rw [← WithZero.exp_nsmul, exp_le_exp, nsmul_eq_mul]; push_cast; nlinarith [neg_abs_le n, abs_nonneg n]
theorem of_smooth {r : Kˣ →* A} (h : SmoothAt u r) : ∃ f : (u.adicCompletion K)ˣ →* A, Continuous f ∧ ∀ x, f (inc u x) = r x := by
  obtain ⟨M, M0, h⟩ := h
  refine extend (dense_inc u) (isOpen_principalUnits₃ u (-ord u M)) r fun x k => h x ?_
  rintro _ rfl
  rw [← inc_sub, HeckeSeries₂.val_eq _ (Nat.cast_ne_zero.2 M0.ne')]; exact k.2
end

variable (F : IntermediateField ℚ Qb) [NumberField F] (v : QPlace)
def lift (x : Fˣ) : (pt F v).W := Function.invFun (weilReciprocityMap (pt F v)) (inc (pl F v) x)
theorem coe_lift (x : Fˣ) : (lift F v x).1 = art F v x := rfl
theorem localReciprocity_lift (x : Fˣ) : weilReciprocityMap (pt F v) (lift F v x) = inc (pl F v) x := Function.invFun_eq (rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _ _)
theorem D_eq : v.D ⊓ grp F = (pt F v).D := by rw [v.D_eq]; rfl
theorem isDeg (x : Fˣ) : WeilDeligneTheory.IsDeg F v.ideal (art F v x) (-ord (pl F v) x) := by
  rw [← od_inc_eq_ord, ← localReciprocity_lift, ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (pt F v), neg_neg]; exact isDeg_deg (lift F v x).2
theorem place_surjective₂ : Function.Surjective (pl F) := fun u =>
  let ⟨P, hP, ho⟩ := exists_over F u; ⟨⟨P, hP⟩, IsDedekindDomain.HeightOneSpectrum.ext ho⟩
theorem finite_place_image_of_finite_char {S : Set QPlace} (h : (QPlace.char '' S).Finite) : (pl F '' S).Finite := by
  refine (h.biUnion (t := fun n => {u : Pl F | u.asIdeal ∣ .span {(n : 𝓞 F)}}) ?_).subset ?_ <;> rintro _ ⟨v, hv, rfl⟩
  · exact Ideal.finite_factors (by simp [v.char_prime.ne_zero])
  · exact Set.mem_biUnion ⟨v, hv, rfl⟩ (Ideal.dvd_span_singleton.2 (Ideal.mem_comap.2 (by simpa using v.char_mem)))

variable {F v} in
theorem isFrob {g : GQ} (h : WeilDeligneTheory.IsDeg F v.ideal g (-1)) : Z.IsFrob (grp F) v g := by
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have dg := fun g n => isDeg_iff (k := ⊥) (P := v.ideal) (φ := φ⁻¹) (g := g) (n := n) (QPlace.isFrob_iff_isFrob_ideal_inv.1 hφ)
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ (bot_le (a := F)) v.ideal
  have m : (φ ^ f)⁻¹ * g ∈ v.I := by
    have : _ ∈ v.I := ((dg _ _).1 (isDeg_sub bot_le hf h)).1
    simpa using this
  suffices Z.resDeg (grp F) v = f from ⟨h.1, φ, hφ, this ▸ m⟩
  let H := (v.D ⊓ grp F ⊔ v.I).subgroupOf v.D
  let a : v.D := ⟨φ, hφ.mem_D⟩
  have top : a ^ f ∈ H := show φ ^ f ∈ v.D ⊓ grp F ⊔ v.I by
    simpa using Subgroup.mul_mem_sup ((D_eq F v).ge (weilGroup_le_loc (mem_weilGroup_iff_exists_isDeg.2 ⟨_, h⟩))) (inv_mem m)
  refine (Nat.card_eq_of_bijective (fun i : Fin f => (QuotientGroup.mk (a ^ i.1) : _ ⧸ H)) ⟨.of_lt_imp_ne fun i j lt e => ?_,
    QuotientGroup.forall_mk.2 fun d => ?_⟩).symm.trans (Nat.card_fin f)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le lt.le
    rw [QuotientGroup.eq, hr, pow_add, inv_mul_cancel_left] at e
    replace e : φ ^ r ∈ ((v.D ⊓ grp F ⊔ v.I : Subgroup GQ) : Set GQ) := e
    rw [Subgroup.coe_mul_of_left_le_normalizer_right (v.D ⊓ grp F) v.I (Subgroup.le_normalizer_iff.2 fun _ a _ b => QPlace.conj_mem_I a.1 b)] at e
    obtain ⟨x, hx, y, hy, e⟩ := e
    have := small_deg (r := r) hf (by omega) ((dg x⁻¹ _).2 ⟨show _ ∈ v.I by simpa [← e] using QPlace.conj_mem_I hx.1 hy, FrobeniusInertiaGalois₂.Gal_bot _⟩) ((grp F).inv_mem hx.2)
    omega
  · obtain ⟨w, hw : w ∈ WW ⊥ v.ideal, e⟩ := WeilDeligneTheory.weil.dense (ptP ⊥ inferInstance v.ideal v.isMaximal) F inferInstance d ⟨v.D_eq.le d.2, FrobeniusInertiaGalois₂.Gal_bot _⟩
    obtain ⟨n, hn⟩ := mem_weilGroup_iff_exists_isDeg.1 hw
    have : (a ^ (-n))⁻¹ * d ∈ H := show (φ ^ (-n))⁻¹ * d ∈ v.D ⊓ grp F ⊔ v.I by
      simpa [mul_assoc, sup_comm] using Subgroup.mul_mem_sup (S := v.I) (T := v.D ⊓ grp F) ((dg _ _).1 hn).1
        ⟨v.D.mul_mem (inv_mem (v.D_eq.ge (weilGroup_le_loc hw).1)) d.2, e⟩
    refine ⟨⟨(-n).natMod f, Int.natMod_lt f0.ne'⟩, QuotientGroup.eq.2 ?_⟩
    convert mul_mem (zpow_mem top (-n / f)) this using 1
    dsimp only [Int.natMod]
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; group

theorem loc {l : GQ → A} (h : Z.IsChar (v.D ⊓ grp F) .univ l) :
    ∃ f : (pt F v).Kˣ →* A, Continuous f ∧ (∀ x, l (art F v x) = f (inc _ x)) ∧ ∀ g ∈ v.D ⊓ grp F, ∃ y, f y = l g ∧ (g ∈ v.I → od y = 0) := by
  rw [D_eq] at h ⊢
  obtain ⟨ψ, c, e⟩ := bundle h
  obtain ⟨f, hf, k⟩ := toK _ c
  refine ⟨f, hf, fun x => by rw [← localReciprocity_lift, k, e]; rfl, fun g hg => ?_⟩
  by_cases i : g ∈ v.I
  · exact ⟨_, (k _).trans (e _), fun _ => (CFT.recI (pl F v) v.ideal v.isMaximal rfl ⟨g, hg.2⟩ i).2⟩
  obtain ⟨w, z, hz : ψ z = 1, m⟩ := approx (dense_W _) (open_ker c) ⟨g, hg⟩
  exact ⟨weilReciprocityMap _ w, by rw [k, m, map_mul, hz, mul_one, e], (absurd · i)⟩

variable {F} in
theorem hecke_localReciprocity {θ : grp F →* A} (c : Continuous θ) (w : (pt F v).W) : WeilDeligneTheory.hecke F θ (atF (pl F v) (weilReciprocityMap _ w)) = θ ⟨w, (weilGroup_le_loc w.2).2⟩ :=
  hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity c (pl F v) v.ideal v.isMaximal rfl w _ _ rfl (localIdele_spec _ _)

theorem glob [NumberField.IsTotallyComplex F] (S) (χ : GQ → A) (hS : Z.IsFinitePlaceSet (grp F) S) (h : Z.IsChar (grp F) S χ) :
    ∃ r : Ray (pl F '' S) A, ∀ v x, χ (art F v x) = r.loc (pl F v) x := by
  obtain ⟨θ, c, e⟩ := bundle h
  let r := fun u : Pl F => ((WeilDeligneTheory.hecke F θ).comp (atF u)).comp (inc u)
  have key : ∀ v x, χ (art F v x) = r (pl F v) x := fun v x => by
    have := hecke_localReciprocity v c (lift F v x); rw [localReciprocity_lift, e] at this; exact this.symm
  choose π hπ using fun u : Pl F => HeckeSeries₂.ord_surj u 1
  have unr : ∀ u ∉ pl F '' S, ∀ x, r u x = r u (π u) ^ ord u x := (place_surjective₂ F).forall.2 fun v n x => by
    rw [← mul_inv_eq_one, ← zpow_neg, ← map_zpow, ← map_mul, ← key]
    have := isDeg F v (x * π (pl F v) ^ (-ord (pl F v) x))
    rw [← od_inc_eq_ord _ (_ * _), map_mul, map_zpow, completion_ord_mul, completion_ord_zpow, od_inc_eq_ord, od_inc_eq_ord, show ord _ (π _).1 = 1 from hπ (pl F v), mul_one, add_neg_cancel, neg_zero, isDeg_zero] at this
    exact h.unr v (fun m => n ⟨v, m, rfl⟩) _ this.2 this.1
  refine ⟨⟨r, _, (place_surjective₂ F).forall.2 fun v => smooth ?_, unr, fun x => ?_⟩, key⟩
  · obtain ⟨f, hf, k⟩ := toK (pt F v) (ψ := θ.comp (Subgroup.inclusion inf_le_right)) (c.comp (continuous_subtype_val.subtype_mk _))
    exact hf.congr ((rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (pt F v)).forall.2 fun w => (k w).trans (hecke_localReciprocity v c w).symm)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl F), ∀ u ∉ T, r u x = 1 := ⟨((finite_place_image_of_finite_char F hS.2).union (HeckeSeries₂.finite_ord x.ne_zero)).toFinset, fun u n => by
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at n; rw [unr u n.1, not_not.1 n.2, zpow_zero]⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ (Function.mulSupport_subset_iff'.2 hT)]
  obtain ⟨Φ, hΦ, -, k⟩ := hecke_lift c
  have sp := globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F
  have : WeilDeligneTheory.hecke F θ ((∏ u ∈ T, atF u (inc u x)) / principalIdele₄ F x) = 1 := by
    refine mem_of_loc (Z := (WeilDeligneTheory.hecke F θ).ker) (isClosed_eq ((hΦ.comp sp.1).inv.congr fun a => (k a).symm) continuous_const) ?_ fun u => ?_
    · obtain ⟨⟨a, b⟩, _⟩ := (∏ u ∈ T, atF u (inc u x)) / principalIdele₄ F x
      obtain rfl : a = 1 := funext fun w => (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w.1) w.2).elim
      simp [k, sp.2.2.2]
    rw [map_div, map_prod, show evI u (principalIdele₄ F x) = inc u x from Units.ext rfl]
    by_cases m : u ∈ T
    · rw [Finset.prod_eq_single_of_mem u m fun w _ n => (localIdele_spec w _).ne n.symm, (localIdele_spec u _).self]; simp
    · rw [Finset.prod_eq_one fun w a => (localIdele_spec w _).ne (ne_of_mem_of_not_mem a m).symm, one_div, map_inv]; exact Subgroup.inv_mem _ (hT u m)
  rwa [map_div, k (principalIdele₄ F x), (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F).2.1, map_one, inv_one, div_one, map_prod] at this

theorem exists_glob (S) (r : Ray (pl F '' S) A) (hS : Z.IsFinitePlaceSet (grp F) S) :
    ∃ χ, Z.IsChar (grp F) S χ ∧ ∀ v x, χ (art F v x) = r.loc (pl F v) x := by
  choose f c e using fun u => of_smooth (r.smooth u)
  have fin := finite_place_image_of_finite_char F hS.2
  have unr : ∀ u ∉ pl F '' S, ∀ y ∈ CompletionUnits u, f u y = 1 := fun u n y (m : od y = 0) => by
    obtain ⟨x, a, b⟩ := exists_inc (c u) y
    rw [← a, e, r.unr u n, b, m, zpow_zero]
  have sup : ∀ a : IdeleGroup₄ F, (Function.mulSupport fun u => f u (evI u a)).Finite := fun a => by
    show ∀ᶠ u in cofinite, f u (evI u a) = 1
    filter_upwards [fin.eventually_cofinite_notMem, (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2] with u n k
    exact unr u n _ (mem_completionUnits_iff_valued.2 k)
  obtain ⟨μ, hμ⟩ : ∃ μ : IdeleGroup₄ F →* A, ∀ a, μ a = ∏ᶠ u, f u (evI u a) :=
    ⟨.mk' (fun a => ∏ᶠ u, f u (evI u a)) fun a b => by simp only [map_mul]; exact finprod_mul_distrib (sup a) (sup b), fun _ => rfl⟩
  obtain ⟨θ, hθ, k⟩ := CFT.exists_hecke μ (cont (by
    have : ∀ᶠ a : IdeleGroup₄ F in 𝓝 1, ∀ u ∈ pl F '' S, f u (evI u a) = 1 :=
      fin.eventually_all.2 fun u _ => ((open_ker (c u)).preimage (continuous_ideleComponent₄ u)).mem_nhds (by simp)
    filter_upwards [this, (isOpen_idelesUnitOutside (k := F) ∅).mem_nhds (Subgroup.one_mem _)] with a x y
    rw [hμ]; exact finprod_eq_one_of_forall_eq_one fun u => (em _).elim (x u) fun n => unr u n _ (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 y u id))))
    fun x => by rw [hμ, ← r.prod x]; exact finprod_congr fun u => (congrArg _ (Units.ext rfl)).trans (e u x)
  have at' : ∀ u y, WeilDeligneTheory.hecke F θ (atF u y) = f u y := fun u y => by
    rw [k, hμ, finprod_eq_single _ u fun w n => by rw [(localIdele_spec u y).ne n, map_one], (localIdele_spec u y).self]
  obtain ⟨χ, h, eq⟩ := unbundle (S := S) hθ fun v n g i => by
    rw [← CFT.hecke_inertiaReciprocity hθ (pl F v) v.ideal v.isMaximal rfl g i, at']
    refine unr _ (fun ⟨w, m, e⟩ => n ?_) _ (Subtype.prop _)
    obtain ⟨a, b⟩ := WeilDeligneTheory.weil.mv (pt F w) (pt F v) le_rfl (congrArg (·.asIdeal) e.symm)
    convert hS.1 _ a w m; exact QPlace.ext b
  exact ⟨χ, h, fun v x => by rw [← e, ← at', ← localReciprocity_lift, hecke_localReciprocity v hθ]; exact eq ⟨_, _⟩⟩

theorem isArt : IsArt F (art F) where
  mem v x := (D_eq F v).ge (weilGroup_le_loc (lift F v x).2)
  inertia v x h := by have := isDeg F v x; rw [h, neg_zero, isDeg_zero] at this; exact this.1
  frob v x h := isFrob (h ▸ isDeg F v x)
  recip A _ _ _ _ :=
    { loc := fun v _ h => let ⟨_, c, e, _⟩ := loc F v h; ⟨_, smooth c, e⟩
      exists_loc := fun v r h => by
        obtain ⟨f, c, e⟩ := of_smooth h
        obtain ⟨ψ, c, k⟩ := ofK (pt F v) c
        obtain ⟨l, h, m⟩ := unbundle (S := .univ) c (by simp)
        exact ⟨l, D_eq F v ▸ h, fun x => by rw [← e, ← localReciprocity_lift, ← k, ← m]; rfl⟩
      dense := fun v l h g hg => by
        obtain ⟨f, c, e, k⟩ := loc F v h
        obtain ⟨y, a, b⟩ := k g hg
        exact (exists_inc c y).imp fun x h => ⟨(e x).trans (h.1.trans a), fun i => h.2.trans (b i)⟩
      glob := glob F
      exists_glob := exists_glob F }
end ArtinSoluble.C.Zeta.ArtinReciprocity
