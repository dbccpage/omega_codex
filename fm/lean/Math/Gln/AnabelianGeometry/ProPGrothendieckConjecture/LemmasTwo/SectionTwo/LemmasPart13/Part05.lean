import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p h : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 V)
abbrev kc (k : Fin 2) : V := T.c k.castSucc (ofAdd 1)
theorem third_mark_eq_inv_mul : T.c 2 (ofAdd 1) = (kc T 0 * kc T 1)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [CuspidalExtension.rel, mul_assoc, kc] using T.one)
theorem mem_closed_subgroup_of_tripod_marks_mem (A : Subgroup V) (c : IsClosed (A : Set V)) (m : ∀ k, kc T k ∈ A) (y) : y ∈ A := c.closure_subset_iff.2 ((Subgroup.closure_le A).2 (by
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
  exacts [i.elim0, i.elim0, by fin_cases i; exacts [m 0, m 1, Set.mem_of_eq_of_mem (third_mark_eq_inv_mul T) (inv_mem (mul_mem (m 0) (m 1)))]])) (T.dense y)
theorem continuous_hom_ext_kc {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] {s t : V →* M} (a : Continuous s) (b : Continuous t) (e : ∀ k, s (kc T k) = t (kc T k)) : s = t := MonoidHom.ext (mem_closed_subgroup_of_tripod_marks_mem T (s.eqLocus t) (isClosed_eq a b) e)
theorem exists_continuous_hom_tripod_marks {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : ProP p G) (w : Fin 2 → G) : ∃ s : V →* G, Continuous s ∧ ∀ k, s (kc T k) = w k :=
  (HyperbolicCurves.em_up (fun i => T.c i (ofAdd 1)) ![w 0, w 1, (w 0 * w 1)⁻¹] fun N => by
    have := (MarkedLine.finite_and_isPGroup_quotient_openNormal (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) N).1
    simpa only [funext_iff, IsEmpty.forall_iff, true_and, comp] using T.univ _ (MarkedLine.finite_and_isPGroup_quotient_openNormal (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) N).2 Fin.elim0 Fin.elim0 (QuotientGroup.mk' N.toSubgroup ∘ ![w 0, w 1, (w 0 * w 1)⁻¹]) (by simp [CuspidalExtension.rel])).exists.imp fun s o =>
    ⟨o.1, fun k => by fin_cases k; exacts [congrFun o.2 0, congrFun o.2 1]⟩
theorem crossedHom_ext_kc {ψ : V →* ℂ_[p]} {f f'} (a : f ∈ ContinuousTwistedCocycles ψ) (b : f' ∈ ContinuousTwistedCocycles ψ) (e : ∀ k, f (kc T k) = f' (kc T k)) : f = f' := funext (mem_closed_subgroup_of_tripod_marks_mem T ⟨⟨⟨{y | f y = f' y}, fun u v => by
  rw [Set.mem_setOf_eq, (continuous_and_cocycle_of_mem_Zc₂ a).2, (continuous_and_cocycle_of_mem_Zc₂ b).2, u, v]⟩, (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ a).2).trans (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ b).2).symm⟩, fun u => by rw [Set.mem_setOf_eq, twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ a).2, twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ b).2, u]⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ a).1 (continuous_and_cocycle_of_mem_Zc₂ b).1) e)
theorem exists_crossedHom_tripod_marks {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {A : AddSubgroup R} (hA : ∀ v, ∀ a ∈ A, ψ v * a ∈ A) [CompactSpace A] [TotallyDisconnectedSpace A] (cψ : Continuous ψ)
    (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (w : Fin 2 → A) : ∃ c ∈ ContinuousTwistedCocycles ψ, ∀ k, c (kc T k) = w k := by
  have hV : ProP p V := fun N o _ => T.pro ⟨N, o⟩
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
  obtain ⟨s, s1, s3⟩ := exists_continuous_hom_tripod_marks T hG fun k => (w k, kc T k)
  have s4 : π.comp s = .id V := continuous_hom_ext_kc T (c2.comp s1) continuous_id fun k => congrArg π (s3 k)
  exact ⟨fun v => (s v).1.1, Submodule.subset_span ⟨continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, MonoidHom.comp_apply, show π (s u) = u from DFunLike.congr_fun s4 u] at this⟩, fun i => congrArg (·.1.1) (s3 i)⟩
theorem proP_vv : ProP p (PadicCoordinateGroup p h) := fun N o _ => by
  have := N.quotient_finite_of_isOpen o
  refine IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun y => ?_)
  have : Tendsto (fun n => y ^ p ^ n) atTop (𝓝 1) := tendsto_pi_nhds.2 fun i => show Tendsto (fun n => p ^ n • y.toAdd i) _ (𝓝 0) by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl)).mul_const (y.toAdd i)
  exact (this.eventually (o.mem_nhds N.one_mem)).exists.imp fun n m => (QuotientGroup.eq_one_iff _).2 m
theorem exists_ringHom_comp_universal_character {χ} (u : IsUniversalCharacter₃ χ) {ω : PadicCoordinateGroup p h →* ℂ_[p]} (c : Continuous ω) : ∃ e : _ →+* ℂ_[p], Continuous e ∧ e.toMonoidHom.comp χ = ω := by
  obtain ⟨E, H⟩ := VirtuallySolubleAction.exists_evaluation_universalCharacter (x := fun i => ofAdd (Pi.single i 1)) (χ := χ) ⟨inferInstance, inferInstanceAs (TotallyDisconnectedSpace (Fin h → ℤ_[p])), proP_vv, u.1, u.2, (DenseRange.piMap fun _ : Fin h => PadicInt.denseRange_natCast (p := p)).mono (by
    rintro _ ⟨n, rfl⟩
    rw [show Pi.map (fun _ => Nat.cast) n = toAdd (∏ i, ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) ^ n i) by ext j; simp [toAdd_prod, Pi.single_apply]]
    exact show ∏ i, ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) ^ n i ∈ Subgroup.closure (Set.range fun i => ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p])) from prod_mem fun i _ => pow_mem (Subgroup.subset_closure (Set.mem_range_self (f := fun i => ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p])) i)) _)⟩
  exact ⟨_, (H ω c).1, MonoidHom.ext (H ω c).2⟩
theorem exists_pow_eq_one_of_isLocallyConstant {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] {ω : W →* ℂ_[p]} (c : IsLocallyConstant ω) : ∃ M ≠ 0, ∀ y, ω y ^ M = 1 :=
  have := ω.ker.quotient_finite_of_isOpen (c.isOpen_fiber 1); ⟨_, ω.ker.index_ne_zero_of_finite, fun y => (map_pow ω y _).symm.trans (ω.ker.pow_index_mem y)⟩
theorem eventually_not_prime_pow_succ_dvd {x : ℤ_[p]} (o : x ≠ 0) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ (m + 1) ∣ x := (eventually_ge_atTop x.valuation).mono fun m l d => by
  have := (PadicInt.mem_span_pow_iff_le_valuation x o _).1 (Ideal.mem_span_singleton.2 d); omega
theorem exists_mem_ch_of_gw {R : (PadicCoordinateGroup p 2 →* ℂ_[p]) → Prop} (w : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 R) : ∃ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, R ω := by
  obtain ⟨S, s1, s2⟩ := w
  obtain ⟨t, ht⟩ := ((eventually_all_finset S).2 fun y m => show ∀ᶠ t : ℤ_[p] in cofinite, y.toAdd 0 + t * y.toAdd 1 ≠ 0 from Set.Subsingleton.finite fun a u b v => by
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at u v
    refine mul_right_cancel₀ (fun o => s1 y m (toAdd.injective (funext fun i => ?_))) (add_left_cancel (u.trans v.symm))
    fin_cases i; exacts [by simpa [o] using u, o]).exists
  obtain ⟨m, hm⟩ := ((eventually_all_finset S).2 fun y m => eventually_not_prime_pow_succ_dvd (ht y m)).exists
  obtain ⟨θ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (m + 1))
  have o : ∀ x : ℤ_[p], θ ^ x.appr (m + 1) = 1 ↔ (p : ℤ_[p]) ^ (m + 1) ∣ x := fun x => by simpa using k2_tw z x 0
  let ω : PadicCoordinateGroup p 2 →* ℂ_[p] := ⟨⟨fun y => θ ^ (y.toAdd 0 + t * y.toAdd 1).appr (m + 1), (o _).2 (by simp)⟩, fun a b => by rw [← k2_add z]; congr 2; simp; ring⟩
  have c : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _ := by
    convert ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ (m + 1)).comp_continuous (f := fun y : PadicCoordinateGroup p 2 => y.toAdd 0 + t * y.toAdd 1) (by fun_prop)).comp fun a => θ ^ a.val using 1
    exact iff_of_eq (congrArg IsLocallyConstant (funext fun y : PadicCoordinateGroup p 2 => congrArg (θ ^ ·) (ZMod.val_cast_of_lt (PadicInt.appr_lt (y.toAdd 0 + t * y.toAdd 1) _)).symm))
  exact ⟨ω, c, s2 ω c (by simp) fun y q => mt (o _).1 (hm y q)⟩
variable (d : V)
def IsCrossedMapValue (ψ : V →* ℂ_[p]) (v : ℂ_[p]) : Prop := ∃ f ∈ ContinuousTwistedCocycles ψ, f (kc T 0) = 0 ∧ f (kc T 1) = 1 ∧ f d = v
variable {T d}
theorem IsCrossedMapValue.uq {ψ v v'} (a : IsCrossedMapValue T d ψ v) (b : IsCrossedMapValue T d ψ v') : v = v' := let ⟨_, a, a0, a1, e⟩ := a; let ⟨_, b, b0, b1, e'⟩ := b
  e.symm.trans ((congrFun (crossedHom_ext_kc T a b (Fin.forall_fin_two.2 ⟨a0.trans b0.symm, a1.trans b1.symm⟩)) d).trans e')
theorem IsCrossedMapValue.mo {ψ v} (a : IsCrossedMapValue T d ψ v) (c : Continuous ψ) (j : IsConj (kc T 1) d) {k} (o : ψ (kc T k) = 1) : ∃ q, v = ψ q := by
  obtain ⟨q, rfl⟩ := isConj_iff.1 j
  have e : ψ (q * kc T 1 * q⁻¹) = ψ (kc T 1) := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  by_cases n : ψ (kc T 1) = 1
  · obtain ⟨f, m, -, f1, rfl⟩ := a
    have := (continuous_and_cocycle_of_mem_Zc₂ m).2 (q * kc T 1 * q⁻¹) q
    rw [inv_mul_cancel_right, (continuous_and_cocycle_of_mem_Zc₂ m).2, e, n, f1] at this
    exact ⟨q, by linear_combination -this⟩
  obtain rfl : k = 0 := by fin_cases k; exacts [rfl, (n o).elim]
  exact ⟨1, a.uq ⟨fun y => (ψ y - 1) / (ψ (kc T 1) - 1), Submodule.subset_span ⟨by fun_prop, fun u v => by simp only [map_mul]; ring⟩, by simp [o], div_self (sub_ne_zero.2 n), by simp only [e, div_self (sub_ne_zero.2 n), map_one]⟩⟩
variable (T)
theorem exists_universal_ratio_tripod {χ} (u : IsUniversalCharacter₃ χ) (ρ : Fin 2 → Fin h) : ∃ (l : V →* PadicCoordinateGroup p h) (F : _), Continuous l ∧ (∀ k, l (kc T k) = ofAdd (Pi.single (ρ k) 1)) ∧ F ∈ ContinuousTwistedCocycles (χ.comp l) ∧ F (kc T 0) = 0 ∧ F (kc T 1) = 1 ∧
    ∀ (e : _ →+* ℂ_[p]) ω (ψ : V →* ℂ_[p]) d, Continuous e → e.toMonoidHom.comp χ = ω → Continuous ψ → (∀ k, ψ (kc T k) = ω (ofAdd (Pi.single (ρ k) 1))) → IsCrossedMapValue T d ψ (e (F d)) := by
  have : TotallyDisconnectedSpace (PadicCoordinateGroup p h) := inferInstanceAs (TotallyDisconnectedSpace (Fin h → ℤ_[p]))
  obtain ⟨l, c, hl⟩ := exists_continuous_hom_tripod_marks T (proP_vv (h := h)) fun k => ofAdd (Pi.single (ρ k) 1)
  have : CompactSpace (MvPowerSeries (Fin h) ℤ_[p]) := inferInstanceAs (CompactSpace (_ → _))
  have : TotallyDisconnectedSpace (MvPowerSeries (Fin h) ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace (_ → _))
  have : CompactSpace (⊤ : AddSubgroup (MvPowerSeries (Fin h) ℤ_[p])) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨F, m, w⟩ := exists_crossedHom_tripod_marks T (ψ := χ.comp l) (A := ⊤) (fun _ _ _ => trivial) (u.1.comp c) (by
    simpa [comp_def] using (MvPowerSeries.WithPiTopology.continuous_C.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl))) ![0, ⟨1, trivial⟩]
  refine ⟨l, F, c, hl, m, w 0, w 1, ?_⟩
  rintro e _ ψ d ce rfl cψ k
  obtain rfl : ψ = (e.toMonoidHom.comp χ).comp l := continuous_hom_ext_kc T cψ ((ce.comp u.1).comp c) fun j => by rw [k, MonoidHom.comp_apply _ l, hl]
  exact ⟨e ∘ F, Submodule.subset_span ⟨ce.comp (continuous_and_cocycle_of_mem_Zc₂ m).1, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2]⟩, by simp [w], by simp [w], rfl⟩
variable {T}
theorem two_points_of_line_of_tu (tu : RatioOftenRootOfUnity) (j : IsConj (kc T 1) d) {χ} (u : IsUniversalCharacter₃ (p := p) (h := 2) χ) {x} (n : ∀ n ≠ 0, ∀ y, x ^ n ≠ χ y) (hx : ∀ (e : _ →+* ℂ_[p]) ω (ψ : V →* ℂ_[p]), Continuous e → e.toMonoidHom.comp χ = ω → Continuous ψ → (∀ k, ψ (kc T k) = ω (ofAdd (Pi.single k 1))) → IsCrossedMapValue T d ψ (e x)) (κ : Fin 2) :
    VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ω : PadicCoordinateGroup p 3 →* ℂ_[p] => Continuous ω → ∀ (ψ ψ' : V →* ℂ_[p]) v v', Continuous ψ → Continuous ψ' → (∀ k, ψ (kc T k) = ω (ofAdd (Pi.single k.castSucc 1))) → (∀ k, ψ' (kc T k) = ω (ofAdd (Pi.single (update Fin.castSucc κ 2 k) 1))) →
      IsCrossedMapValue T d ψ v → IsCrossedMapValue T d ψ' v' → ∀ n ≠ 0, v ^ n ≠ v' ^ n := by
  obtain ⟨χ', u'⟩ : ∃ χ', IsUniversalCharacter₃ (p := p) (h := 3) χ' := by unfold IsUniversalCharacter₃; convert VirtuallySolubleAction.exists_character_single_eq_one_add_X (p := p) (I := Fin 3)
  obtain ⟨l, F, c, hl, -, -, -, H⟩ := exists_universal_ratio_tripod T u' Fin.castSucc
  obtain ⟨l', F', c', hl', -, -, -, H'⟩ := exists_universal_ratio_tripod T u' (update Fin.castSucc κ 2)
  obtain ⟨S, s1, s2⟩ := tu p 3 χ' (F d) (F' d) u' fun m m0 y q => by
    obtain ⟨ω, o, w⟩ := exists_mem_ch_of_gw (tu p 2 χ x 1 u (by simpa using n))
    let π : PadicCoordinateGroup p 3 →* PadicCoordinateGroup p 2 := AddMonoidHom.toMultiplicative (LinearMap.funLeft ℤ ℤ_[p] Fin.castSucc).toAddMonoidHom
    have lc : IsLocallyConstant (ω.comp π) := IsLocallyConstant.comp_continuous (g := ω) o (continuous_pi fun _ => continuous_apply _)
    obtain ⟨e, ce, he⟩ := exists_ringHom_comp_universal_character u (IsLocallyConstant.continuous o)
    obtain ⟨e', ce', he'⟩ := exists_ringHom_comp_universal_character u' lc.continuous
    obtain ⟨M, M0, hM⟩ := exists_pow_eq_one_of_isLocallyConstant lc
    have a := (hx e _ ((ω.comp π).comp l) ce he (lc.continuous.comp c) fun k => congrArg ω ((congrArg π (hl k)).trans (funext fun i => show (Pi.single k.castSucc 1 : Fin 3 → ℤ_[p]) i.castSucc = (Pi.single k 1 : Fin 2 → ℤ_[p]) i by simp [Pi.single_apply]))).uq (H e' _ _ d ce' he' (lc.continuous.comp c) fun k => congrArg (ω.comp π) (hl k))
    obtain ⟨r, b⟩ := (H' e' _ ((ω.comp π).comp l') d ce' he' (lc.continuous.comp c') fun k => congrArg (ω.comp π) (hl' k)).mo (lc.continuous.comp c') j (k := κ)
      ((congrArg ω ((congrArg π (hl' κ)).trans (funext fun i => show (Pi.single (update Fin.castSucc κ 2 κ) 1 : Fin 3 → ℤ_[p]) i.castSucc = 0 by rw [update_self]; exact Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _))).trans ω.map_one)
    refine w e ce he (m * M) (mul_ne_zero m0 M0) ?_
    rw [a, pow_mul, ← map_pow, q, map_mul, map_pow, b, show e' (χ' y) = _ from DFunLike.congr_fun he' y, mul_pow, pow_right_comm, MonoidHom.comp_apply _ l', hM, hM]; simp
  refine ⟨S, s1, fun ω a b o cω ψ ψ' v v' q q' k k' f f' => ?_⟩
  obtain ⟨e, ce, he⟩ := exists_ringHom_comp_universal_character u' cω
  rw [f.uq (H e _ _ d ce he q k), f'.uq (H' e _ _ d ce he q' k')]
  exact s2 ω a b o e ce he
end ProPGrothendieck.MotivicMarkedExtensions.G
