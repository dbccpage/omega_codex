import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CharactersOfOrderP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Module MvPowerSeries Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
section
variable {p g : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {x : FreeGeneratorIndex g → V}
omit [Fact p.Prime] in
theorem existsUnique_continuous_hom_of_freeProP {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : ProP p G) (h : IsFreeProPRankAtLeastThree p x) (α : FreeGeneratorIndex g → G) : ∃! s : V →* G, Continuous s ∧ s ∘ x = α :=
  HyperbolicCurves.em_up _ _ fun N => have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen; have := N.isNormal'; h.2 _ ((hG _ N.isOpen N.isNormal').elim fun _ => .of_card) _
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V]
theorem mk_dense (hP : ProP p V) (h : IsFreeProPRankAtLeastThree p x) (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, x i ∈ D) (y) : y ∈ D :=
  closure_minimal ((Subgroup.closure_le D).2 (Set.range_subset_iff.2 m)) c (HyperbolicCurves.dense_closure_range_of_proP h.2 (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hP) y)
theorem continuous_hom_ext_generators₃ (hP : ProP p V) (h : IsFreeProPRankAtLeastThree p x) {G : Type} [Group G] [TopologicalSpace G] [T2Space G] (f f' : V →* G) (hf : Continuous f) (hf' : Continuous f') (e : ∀ i, f (x i) = f' (x i)) : f = f' :=
  MonoidHom.ext fun y => mk_dense hP h (f.eqLocus f') (isClosed_eq hf hf') e y
variable (l : FreeGeneratorIndex g → V →* Multiplicative ℤ_[p]) (lc : ∀ i, Continuous (l i)) (lz : ∀ i k, (l i (x k)).toAdd = if i = k then 1 else 0)
include lc lz
theorem map_eq_one_of_coordinates_mod_pow_eq_zero (hP : ProP p V) (h : IsFreeProPRankAtLeastThree p x) {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (π : V →* A) (hπ : Continuous π) (E : ℕ) (hE : 1 ≤ E) (hA : ∀ u : A, u ^ p ^ E = 1) (q : V)
    (hq : ∀ i, PadicInt.toZModPow E (l i q).toAdd = 0) : π q = 1 := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p ^ E) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have hm : ∀ (u : A) (m : ℕ), u ^ (m % p ^ E) = u ^ m := fun u m => by
    conv_rhs => rw [← Nat.div_add_mod m (p ^ E), pow_add, pow_mul, hA, one_pow, one_mul]
  let K : V → (FreeGeneratorIndex g → ZMod (p ^ E)) := fun x i => PadicInt.toZModPow E (l i x).toAdd
  have Kc : Continuous K := continuous_pi fun i => (SurfaceGroupOuterActions.A.continuous_toZModPow_reduction E).comp (continuous_toAdd.comp (lc i))
  let τ : V →* A := {
    toFun := fun y => ∏ i, π (x i) ^ (K y i).val
    map_one' := by simp [K]
    map_mul' := fun x y => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [K, map_mul, toAdd_mul, map_add, ZMod.val_add, hm, pow_add] }
  have e := continuous_hom_ext_generators₃ hP h τ π ((continuous_of_discreteTopology (f := fun v : FreeGeneratorIndex g → ZMod (p ^ E) => ∏ i, π (x i) ^ (v i).val)).comp Kc) hπ fun k => by
    show ∏ i, π (x i) ^ (PadicInt.toZModPow E (l i (x k)).toAdd).val = π (x k)
    rw [Finset.prod_eq_single k (fun i _ hi => by rw [lz, if_neg hi, map_zero, ZMod.val_zero, pow_zero]) (by simp), lz, if_pos rfl,
      map_one, ZMod.val_one, pow_one]
  rw [← DFunLike.congr_fun e q]
  show ∏ i, _ ^ (K q i).val = 1
  simp [K, hq]
theorem mem_closed_of_coordinates_vanish (hP : ProP p V) (h : IsFreeProPRankAtLeastThree p x) (D : Subgroup V) (hD : IsClosed (D : Set V)) (hc : ∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D)
    (q : V) (hq : (∀ i, (l i q).toAdd = 0) ∨ (∀ x : V, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) : q ∈ D := by
  by_contra nq
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => q * n) ⁻¹' (D : Set V)ᶜ)
    (hD.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using nq)
  have Dn : D.Normal := ⟨fun d hd x => by simpa [mul_assoc] using D.mul_mem (hc x d) hd⟩
  have := N.isNormal'
  let W := D ⊔ N.toSubgroup
  have Wo : IsOpen (W : Set V) := Subgroup.isOpen_mono le_sup_right N.isOpen
  have qW : q ∉ W := fun m => by
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at m
    obtain ⟨d, hd, n, hn, rfl⟩ := m
    exact hN (N.toSubgroup.inv_mem hn) (by simpa using hd)
  obtain ⟨n, hn⟩ := hP W Wo inferInstance
  have Wc : ∀ u v : V ⧸ W, u * v = v * u := by
    intro u v
    induction u using QuotientGroup.induction_on
    induction v using QuotientGroup.induction_on
    rename_i x y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    exact Subgroup.mem_sup_left (by simpa [mul_assoc] using hc y⁻¹ x⁻¹)
  let _ : CommGroup (V ⧸ W) := { (inferInstance : Group (V ⧸ W)) with mul_comm := Wc }
  have := QuotientGroup.discreteTopology Wo
  apply qW
  rw [← QuotientGroup.eq_one_iff]
  obtain ⟨E, hE, hA, hk⟩ : ∃ E, 1 ≤ E ∧ (∀ u : V ⧸ W, u ^ p ^ E = 1) ∧ ∀ i, PadicInt.toZModPow E (l i q).toAdd = 0 := by
    rcases hq with hq | ⟨hx, hd⟩
    · refine ⟨n + 1, by omega, fun u => ?_, fun i => by rw [hq, map_zero]⟩
      have : u ^ W.index = 1 := pow_card_eq_one'
      rw [hn] at this
      rw [pow_succ, pow_mul, this, one_pow]
    · refine ⟨1, le_rfl, fun u => ?_, fun i => RingHom.mem_ker.1 (by
        rw [PadicInt.ker_toZModPow, pow_one]; exact Ideal.mem_span_singleton.2 (hd i))⟩
      induction u using QuotientGroup.induction_on
      rename_i x
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (hx x)
  exact map_eq_one_of_coordinates_mod_pow_eq_zero l lc lz hP h (QuotientGroup.mk' W) QuotientGroup.continuous_mk E hE hA q hk
end
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {A : AddSubgroup R} (hA : ∀ v, ∀ a ∈ A, ψ v * a ∈ A) [TopologicalSpace V] [TopologicalSpace R] [IsTopologicalRing R]
  [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [CompactSpace A] [TotallyDisconnectedSpace A]
include hA in
theorem exists_twistedCocycle_on_free_generators {p g : ℕ} [Fact p.Prime] (cψ : Continuous ψ) (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (hV : ProP p V) {x : FreeGeneratorIndex g → V} (hs : IsFreeProPRankAtLeastThree p x) (w : FreeGeneratorIndex g → A) : ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = fun i => (w i).1 := by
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
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := existsUnique_continuous_hom_of_freeProP hG hs fun i => (w i, x i)
  have s3 : ∀ i, s (x i) = (w i, x i) := congrFun s2
  have s4 : π.comp s = .id V := (existsUnique_continuous_hom_of_freeProP hV hs _).unique ⟨c2.comp s1, funext fun i => congrArg π (s3 i)⟩ ⟨continuous_id, rfl⟩
  exact ⟨fun v => (s v).1.1, Submodule.subset_span ⟨continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, MonoidHom.comp_apply, show π (s u) = u from DFunLike.congr_fun s4 u] at this⟩, funext fun i => congrArg (·.1.1) (s3 i)⟩
theorem exists_padic_coordinate_hom {p g : ℕ} [Fact p.Prime] (hV : ProP p V) {x : FreeGeneratorIndex g → V} (hs : IsFreeProPRankAtLeastThree p x) (w : FreeGeneratorIndex g → ℤ_[p]) : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ k, (l (x k)).toAdd = w k := by
  have : CompactSpace (⊤ : AddSubgroup ℤ_[p]) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨c, m, e⟩ := exists_twistedCocycle_on_free_generators (R := ℤ_[p]) (p := p) (ψ := 1) (A := ⊤) (fun _ _ _ => trivial) continuous_const (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p]))
    (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))) hV hs fun k => ⟨w k, trivial⟩
  exact ⟨.mk' (fun y => .ofAdd (c y)) fun y z => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2], continuous_ofAdd.comp (continuous_and_cocycle_of_mem_Zc₂ m).1, congrFun e⟩
end
theorem universalStatement_holds : UV := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf _ _ O hO
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  have pg : ∀ (G : Type) [Group G] [Finite G], IsPGroup p G ↔ ∀ q, q.Prime → q ∣ Nat.card G → q ∈ ({p} : Set ℕ) := fun G _ _ =>
    ⟨fun h q a b => (IsPGroup.iff_card.1 h).elim fun _ e => (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (e ▸ b)),
      fun h => .of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => h _ a b)⟩
  obtain ⟨z, -, s⟩ := (OpenImageReduction.sf p {p} Q ⟨hp, rfl, fun U q c d => by
    obtain ⟨e, k⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp U.toOpenSubgroup
    exact (Nat.prime_dvd_prime_iff_eq c Fact.out).1 (c.dvd_of_dvd_pow (k ▸ d))⟩ O hO).2 _ a ⟨by have := sf.1; omega, fun G _ _ k => sf.2 G ((pg G).2 k)⟩
  have n : 3 ≤ FreeGroupTowers.rk O (g + 1) := by
    have := O.quotient_finite_of_isOpen hO
    have := Nat.mul_le_mul (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := O))) sf.1
    simp only [FreeGroupTowers.rk, Nat.add_sub_cancel]
    omega
  generalize FreeGroupTowers.rk O (g + 1) = m at z n s
  obtain ⟨h, rfl⟩ : ∃ h, m = h + 1 := ⟨m - 1, by omega⟩
  replace s : IsFreeProPRankAtLeastThree p z := ⟨by omega, fun G _ _ k => s G ((pg G).1 k)⟩
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := FreeGeneratorIndex h)
  choose l cl hl using fun i : FreeGeneratorIndex h => exists_padic_coordinate_hom (proP_of_isOpen_subgroup₅ pp hO) s fun k => if i = k then 1 else 0
  replace hl : ∀ i k, l i (z k) = .ofAdd (if i = k then 1 else 0) := hl
  refine ⟨h, z, ∏ i, (f i).comp (l i), hO, s, ?_, fun k => ?_⟩
  · refine Continuous.congr ?_ fun y => (MonoidHom.finsetProd_apply _ _ y).symm
    exact continuous_finsetProd _ fun i _ => (cf i).comp (cl i)
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]
    simp [hl, hf]
theorem foxVectorStatement_holds : FX := by
  intro p _ Q _ _ _ _ _ _ g a G _ hQ _ _ _ O h x χ _ ⟨o, sf, cχ, hχ⟩
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace (FreePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (FreePowerSeriesRing p h) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => mk_dense hO sf D c m
  have hX : ∀ {R : Type} [CommRing R] (ev : FreePowerSeriesRing p h →+* R) i, ev.toMonoidHom.comp χ (x i) - 1 = ev (X i) := fun ev i => by simp [hχ]
  have eq : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R) (ψ : O →* R), Continuous ev → Continuous ψ → (∀ i, ev (X i) = ψ (x i) - 1) → ev.toMonoidHom.comp χ = ψ :=
    fun ev ψ c d e => MonoidHom.ext (dn ((ev.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (c.comp cχ) d) fun i => sub_left_injective ((hX ev i).trans (e i)))
  refine ⟨fun y => ?_, fun R _ _ _ _ ev c w => ?_, fun ψ c => ?_, fun I _ ψ c k => ?_⟩
  · let D : Subgroup O :=
      { carrier := Prod.fst '' {z : O × (_ → FreePowerSeriesRing p h) | IsFreeFoxVector x χ z.1 z.2}
        one_mem' := ⟨(1, 0), fun R _ _ _ _ ev _ c m => by simp [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2], rfl⟩
        mul_mem' := by
          rintro _ _ ⟨⟨u, α⟩, h1, rfl⟩ ⟨⟨v, β⟩, h2, rfl⟩
          exact ⟨(u * v, α + χ u • β), fun R _ _ _ _ ev k c m => by
            rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, h1 R ev k c m, h2 R ev k c m]; simp [Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc], rfl⟩
        inv_mem' := by
          rintro _ ⟨⟨u, α⟩, h1, rfl⟩
          exact ⟨(u⁻¹, -(χ u⁻¹ • α)), fun R _ _ _ _ ev k c m => by rw [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m).2, h1 R ev k c m]; simp [Finset.mul_sum, mul_assoc], rfl⟩ }
    obtain ⟨⟨y, α⟩, hα, rfl⟩ := dn D (isClosedMap_fst_of_compactSpace _ (isClosed_of_closure_subset fun z hz R _ _ _ _ ev k c m =>
      closure_minimal (t := {z : O × (_ → FreePowerSeriesRing p h) | c z.1 = ∑ i, ev (z.2 i) * c (x i)}) (fun z (n : IsFreeFoxVector x χ z.1 z.2) => n R ev k c m) (isClosed_eq ((continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_fst) (by fun_prop)) hz))
      (fun i => ⟨(x i, Pi.single i 1), fun R _ _ _ _ ev _ c _ => by simp [Pi.single_apply, apply_ite ev], rfl⟩) y
    refine ⟨α, hα, ?_⟩
    simpa [hχ] using (hα _ (.id _) continuous_id (fun u => χ u - 1) (Submodule.subset_span ⟨cχ.sub continuous_const, fun u v => by simp; ring⟩)).symm
  · let L : (_ → FreePowerSeriesRing p h) →+ R := .mk' (fun α => ∑ i, ev (α i) * w i) fun α β => by simp [add_mul, Finset.sum_add_distrib]
    have cL : Continuous L := by show Continuous fun α : _ → FreePowerSeriesRing p h => ∑ i, ev (α i) * w i; fun_prop
    have cR : Continuous L.rangeRestrict := cL.subtype_mk _
    have : CompactSpace L.range := isCompact_iff_compactSpace.1 (isCompact_range cL)
    have : T2Space (Multiplicative L.range) := inferInstanceAs (T2Space L.range)
    have td : TotallyDisconnectedSpace (Multiplicative L.range) := MarkedSurfaceGroups.totallyDisconnectedSpace_of_isOpenMap (AddMonoidHom.toMultiplicative L.rangeRestrict)
      (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (IsQuotientMap.of_surjective_continuous L.rangeRestrict_surjective cR)).isOpenMap cR
    have : TotallyDisconnectedSpace L.range := td
    refine exists_twistedCocycle_on_free_generators (A := L.range) ?_ (c.comp cχ) ?_ hO sf (fun i => ⟨w i, Pi.single i 1, by simp [L, Pi.single_apply, apply_ite ev]⟩)
    · rintro v _ ⟨α, rfl⟩
      exact ⟨χ v • α, by simp [L, Finset.mul_sum, mul_assoc]⟩
    · simpa [Function.comp_def] using ((c.comp WithPiTopology.continuous_C).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
  · obtain ⟨ev, d, e⟩ := exists_continuous_eval_dualNumber (fun i => ψ (x i) - 1) fun i => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun y => (ψ y).fst) ⁻¹' Metric.ball 1 1)
        (Metric.isOpen_ball.preimage (TrivSqZeroExt.continuous_fst.comp c)) (by simp)
      obtain ⟨e, he⟩ := hO N.toSubgroup N.isOpen N.isNormal'
      have := N.isNormal'
      have := hN (N.toSubgroup.pow_index_mem (x i))
      rw [he, Set.mem_preimage, map_pow, TrivSqZeroExt.fst_pow, mem_ball_iff_norm] at this
      exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ this
    exact ⟨ev, d, eq ev ψ d c e⟩
  · obtain ⟨ev, d, e⟩ := exists_continuous_eval_mvPowerSeries (fun i => ψ (x i) - 1) fun i => by simp [k]
    exact ⟨ev, ⟨d, eq ev ψ d c e⟩, fun f ⟨f1, f2⟩ => continuous_eval_mvPowerSeries_ext f1 d fun i => by rw [e, ← hX, f2]⟩
theorem freeFoxMatrixProducts_of (fx : FX) : FreeFoxMatrixProducts := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf hi hG O h x χ hO hx
  obtain ⟨f1, f2, -⟩ := fx p Q g a G hp pp sf hi hG O h x χ hO hx
  obtain ⟨o, s, cχ, hχ⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  choose L L1 L2 using fun i : FreeGeneratorIndex h => exists_padic_coordinate_hom (proP_of_isOpen_subgroup₅ pp o) s fun k => if i = k then 1 else 0
  have L5 := mem_closed_of_coordinates_vanish L L1 L2 (proP_of_isOpen_subgroup₅ pp o) s
  have c0 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  have a1 : ∀ y : O, (∀ i, (L i y).toAdd = 0) → y ∈ closure (commutator O : Set O) := fun y hy =>
    L5 (commutator O).topologicalClosure (Subgroup.isClosed_topologicalClosure _) (fun u v => Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator trivial trivial)) y (.inl hy)
  have a2 : ∀ y : O, χ y = 1 → y ∈ closure (commutator O : Set O) := fun y hy => a1 y fun i => by
    classical
    have := continuous_hom_ext_generators₃ (proP_of_isOpen_subgroup₅ pp o) s (L i) (.mk' (fun y => .ofAdd (coeff (.single i 1) (χ y))) fun u v => by rw [map_mul, mvPowerSeries_coeff_single_one_mul, c0, c0, one_mul, mul_one, add_comm, ofAdd_add])
      (L1 i) (continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp cχ)) fun k => (L2 i k).trans (by simp [hχ, coeff_one, coeff_index_single_X]; rfl)
    simp [this, hy, coeff_one]
  have a3 : ∀ y : O, χ y = 1 ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = 1 := fun y =>
    ⟨fun e l c => map_eq_one_of_mem_closure_commutator l c (a2 y e), fun e => map_eq_one_of_mem_closure_commutator χ cχ (a1 y fun i => e _ (L1 i))⟩
  refine ⟨s.1, fun y => ⟨⟨a2 y, map_eq_one_of_mem_closure_commutator χ cχ⟩, a3 y, fun e l c => ?_, fun e => (a3 y).2 fun l c => ?_⟩, ?_⟩
  · have : T2Space (Multiplicative ℂ_[p]) := inferInstanceAs (T2Space ℂ_[p])
    exact map_eq_one_of_mem_closure_commutator (M := Multiplicative ℂ_[p]) (.mk' (fun y : O => .ofAdd (l y)) fun u v => c.2.2 _ u.2 _ v.2) (c.1.comp continuous_subtype_val) (a2 y e)
  · obtain ⟨m, m1, m2⟩ := exists_extension_of_continuous_additive₂ o (f := fun y => zC p (l y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp c)) fun u v => by simp
    have := (m2 y).symm.trans (e m m1)
    exact PadicInt.coe_eq_zero.1 ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 this)
  rintro k ⟨⟨_, ⟨c, hc, rfl⟩, k1⟩, k2⟩ k' ⟨⟨_, ⟨c', hc', rfl⟩, k1'⟩, k2'⟩
  refine ⟨⟨⟨_, ⟨c * c', mul_mem hc hc', rfl⟩, fun y => by rw [Function.comp_apply, k1, k1']; rfl⟩, fun l cl y => by rw [Function.comp_apply, k2 l cl, k2' l cl]⟩, ?_⟩
  rintro J - - J' - - J'' - - ⟨j, -⟩ ⟨j', -⟩ ⟨j'', -⟩
  have ck : Continuous k := continuous_induced_rng.2 (((hG c hc).comp continuous_subtype_val).congr fun y => (k1 y).symm)
  have mk : ∀ u v, k (u * v) = k u * k v := fun u v => Subtype.ext (by simp [k1])
  have ek : ∀ y, χ (k y) = χ y := fun y => by
    rw [← inv_mul_cancel_right (k y) y, map_mul, (a3 _).2 fun l cl => by simp [k2 l cl], one_mul]
  have F : ∀ {y α}, IsFreeFoxVector x χ y α → ∀ z ∈ ContinuousTwistedCocycles χ, z y = α ⬝ᵥ (z ∘ x) := fun H => H _ (.id _) continuous_id
  refine ⟨funext fun i => ?_, ext_of_mulVec_single fun n => funext fun i => ?_⟩
  · have := F (j i) (fun y => χ y - 1) (Submodule.subset_span ⟨cχ.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩)
    simp only [ek, hχ, Function.comp_def, add_sub_cancel_left] at this
    exact this.symm
  · obtain ⟨z, hz, e'⟩ := f2 _ (.id _) continuous_id (Pi.single n 1)
    have e : J *ᵥ (z ∘ x) = (z ∘ k) ∘ x := funext fun n => (F (j n) z hz).symm
    rw [← e']
    exact (F (j'' i) z hz).symm.trans ((F (j' i) _ (comp_mem_continuousTwistedCocycles₂ ck mk ek hz)).trans (by rw [← e]; exact congrFun (mulVec_mulVec _ J' J) i))
abbrev QuotientBySpanVector {R : Type} [CommRing R] {h : ℕ} (ξ : FreeGeneratorIndex h → R) : Type := (FreeGeneratorIndex h → R) ⧸ Submodule.span R {ξ}
theorem exists_quotient_map_trace_det (R : Type) [CommRing R] (h : ℕ) (ξ : FreeGeneratorIndex h → R) (n : ∃ i, IsUnit (ξ i)) : Nonempty (Basis (Fin h) R (QuotientBySpanVector ξ)) ∧ ∀ J : Matrix _ _ R, J *ᵥ ξ = ξ →
    ∃ A : End R (QuotientBySpanVector ξ), (∀ w, A (Submodule.Quotient.mk w) = Submodule.Quotient.mk (J *ᵥ w)) ∧ LinearMap.trace _ _ A = J.trace - 1 ∧ LinearMap.det A = J.det := by
  obtain ⟨i, hi⟩ := n
  obtain ⟨a, ha⟩ := hi.exists_left_inv
  let ψ : (FreeGeneratorIndex h → R) →ₗ[R] Fin h → R :=
    { toFun := fun w k => w (i.succAbove k) - w i * a * ξ (i.succAbove k)
      map_add' := fun v w => by ext k; simp; ring
      map_smul' := fun c w => by ext k; simp; ring }
  have hk : LinearMap.ker ψ = Submodule.span R {ξ} := by
    ext w
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    refine ⟨fun o => ⟨w i * a, funext fun k => ?_⟩, fun ⟨c, e⟩ => e ▸ funext fun k => show c * _ - c * _ * a * _ = 0 by linear_combination (-c * ξ (i.succAbove k)) * ha⟩
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    exacts [by simp [mul_assoc, ha], (sub_eq_zero.1 (congrFun o k)).symm]
  have bH := (Pi.basisFun R _).map ((Submodule.quotEquivOfEq _ _ hk.symm).trans (ψ.quotKerEquivOfSurjective fun t => ⟨i.insertNth 0 t, funext fun k => by simp [ψ]⟩)).symm
  refine ⟨⟨bH⟩, fun J h1 => ?_⟩
  let E : Submodule.span R {ξ} ≃ₗ[R] R := .ofBijective (LinearMap.proj i ∘ₗ Submodule.subtype _) ⟨(injective_iff_map_eq_zero _).2 fun ⟨w, m⟩ o => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    replace o : c * ξ i = 0 := o
    obtain rfl : c = 0 := by linear_combination a * o - c * ha
    exact Subtype.ext (zero_smul _ _), fun c => ⟨⟨(c * a) • ξ, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩, show c * a * ξ i = c by rw [mul_assoc, ha, mul_one]⟩⟩
  have := Module.Free.of_basis bH
  have := Module.Free.of_equiv E.symm
  have hid : ∀ w ∈ Submodule.span R {ξ}, toLin' J w = w := fun w m => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    rw [map_smul, toLin'_apply, h1]
  have hL : Submodule.span R {ξ} ≤ (Submodule.span R {ξ}).comap (toLin' J) := fun w m => by rwa [Submodule.mem_comap, hid w m]
  have k := trace_det_eq_of_rank_one_smul E ((toLin' J).restrict hL) 1 fun w => by rw [one_smul]; exact Subtype.ext (hid w.1 w.2)
  refine ⟨Submodule.mapQ _ _ _ hL, fun _ => rfl, ?_, ?_⟩
  · rw [← trace_toLin'_eq, trace_eq_restrict_add_quotient _ _ hL, k.1]; ring
  · rw [← LinearMap.det_toLin', LinearMap.det_eq_det_mul_det _ _ hL, k.2, one_mul]
theorem foxMatrixStatement_of_foxVector (fx : FX) : FreeFoxMatrixStatement := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf hi hG O h x χ cr u k ⟨⟨_, ⟨κ, hκ, rfl⟩, hk⟩, hl⟩
  obtain ⟨f1, f2, -⟩ := fx p Q g a G hp pp sf hi hG O h x χ cr u
  have kc : Continuous k := continuous_induced_rng.2 (((hG κ hκ).comp continuous_subtype_val).congr fun y => (hk y).symm)
  have km : ∀ y z, k (y * z) = k y * k z := fun y z => Subtype.ext (by simp [hk])
  have kχ : ∀ y, χ (k y) = χ y := fun y => by
    rw [← inv_mul_cancel_right (k y) y, map_mul, (((freeFoxMatrixProducts_of fx p Q g a G hp pp sf hi hG O h x χ cr u).2.1 _).2.1.2 fun l c => by simp [hl l c]), one_mul]
  have kz : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ev : FreePowerSeriesRing p h →+* R} {c}, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → c ∘ k ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
    fun m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp kc, fun y z => by simp [km, (mem_Zc_iff_continuous_cocycle.1 m).2, kχ]⟩
  choose α a1 a2 using f1
  constructor
  · have c0 : (of fun i => α (k (x i))).map constantCoeff = 1 := by
      ext i j
      have cc := WithPiTopology.continuous_constantCoeff (σ := FreeGeneratorIndex h) ℤ_[p]
      obtain ⟨c, m, e⟩ := f2 _ _ cc (Pi.single j 1)
      have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => by simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff (a2 y)
      have e1 : c (k (x i)) = c (x i) := hl (MonoidHom.mk' (fun y => .ofAdd (c y)) fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, c1]) (continuous_ofAdd.comp (mem_Zc_iff_continuous_cocycle.1 m).1) (x i)
      have e2 : ∀ i, c (x i) = (Pi.single j 1 : _ → ℤ_[p]) i := congrFun e
      rw [a1 _ _ _ cc c m] at e1
      simpa [e2, Pi.single_apply, one_apply] using e1
    exact ⟨_, _, _, fun i => a1 _, c0, rfl, rfl⟩
  rintro J _ _ ⟨j1, -, rfl, rfl⟩ R _ _ _ _ _ ev _ ce rfl hu
  have vx : ((fun y => (ev.toMonoidHom.comp χ) y - 1) ∘ x) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  have jk : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c ∘ k) ∘ x = J.map ev *ᵥ (c ∘ x) := fun c m => funext fun i => j1 i _ _ ce c m
  have mb := character_sub_one_mem_Zc (ψ := ev.toMonoidHom.comp χ) (ce.comp u.2.2.1)
  obtain ⟨⟨B⟩, hA⟩ := exists_quotient_map_trace_det R h (ev ∘ X) hu
  obtain ⟨A, A1, A2, A3⟩ := hA (J.map ev) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ])
  let r : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[R] FreeGeneratorIndex h → R := (LinearMap.funLeft R R x).domRestrict _
  have ri : Function.Injective r := fun c c' e => Subtype.ext (funext fun y => by
    have : ∀ i, c.1 (x i) = c'.1 (x i) := congrFun e
    simp only [a1 y _ _ ce _ c.2, a1 y _ _ ce _ c'.2, this])
  let E := LinearEquiv.ofBijective r ⟨ri, fun w => by
    obtain ⟨c, m, e⟩ := f2 _ _ ce w
    exact ⟨⟨c, m⟩, e⟩⟩
  let F : TwistedFirstCohomology (ev.toMonoidHom.comp χ) ≃ₗ[R] QuotientBySpanVector (ev ∘ X) := Submodule.Quotient.equiv _ _ E (by
    ext w
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, TwistedCoboundaries, Submodule.mem_span_singleton, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, ⟨s, e⟩, rfl⟩
      exact ⟨s, (congrArg (s • ·) vx).symm.trans (congrArg (· ∘ x) e)⟩
    · rintro ⟨s, e⟩
      exact ⟨s • ⟨_, mb⟩, ⟨s, rfl⟩, (congrArg (s • ·) vx).trans e⟩)
  refine ⟨⟨B.map F.symm⟩, F.symm.conj A, fun c => ⟨⟨_, kz c.2⟩, rfl, ?_⟩, ?_, ?_⟩
  · exact F.symm_apply_eq.2 ((A1 (r c)).trans (congrArg Submodule.Quotient.mk (jk _ c.2).symm))
  · rw [LinearMap.trace_conj', A2, map_sub, map_one, AddMonoidHom.map_trace ev]
  · rw [ev.map_det, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, A3]
    rfl
theorem quotient_coordinates_trace_det {K : Type} [Field K] {h : ℕ} (ξ : FreeGeneratorIndex h → K) (n : ∃ i, IsUnit (ξ i)) : ∃ π : (FreeGeneratorIndex h → K) →ₗ[K] (Fin h → K), (∀ v, ∃ w, π w = v) ∧ π ξ = 0 ∧
    (∀ (τ : K →+* K) (J : Matrix _ _ K), J *ᵥ (τ ∘ ξ) = ξ → ∃ M : Matrix _ _ K, ∀ w, π (J *ᵥ (τ ∘ w)) = (τ ∘ π w) ᵥ* M) ∧
    ∀ (J : Matrix _ _ K) (M : Matrix _ _ K), J *ᵥ ξ = ξ → (∀ w, π (J *ᵥ w) = π w ᵥ* M) → M.trace = J.trace - 1 ∧ M.det = J.det := by
  obtain ⟨⟨b⟩, H⟩ := exists_quotient_map_trace_det K h ξ n
  obtain ⟨π, e⟩ : ∃ π : (FreeGeneratorIndex h → K) →ₗ[K] (Fin h → K), ∀ w, π w = b.equivFun (Submodule.Quotient.mk w) := ⟨b.equivFun.toLinearMap ∘ₗ Submodule.mkQ _, fun _ => rfl⟩
  have s : ∀ v, ∃ w, π w = v := fun v => (Submodule.Quotient.mk_surjective _ (b.equivFun.symm v)).imp fun w k => by rw [e, k, b.equivFun.apply_symm_apply]
  have k : ∀ w, π w = 0 ↔ ∃ a : K, a • ξ = w := fun w => by
    rw [e, map_eq_zero_iff _ b.equivFun.injective, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  have z := (k ξ).2 ⟨1, one_smul _ _⟩
  refine ⟨π, s, z, fun τ J f => ?_, fun J M f u => ?_⟩
  · choose y y2 using fun j => s (Pi.single j 1)
    refine ⟨.of fun j => π (J *ᵥ (τ ∘ y j)), fun w => ?_⟩
    obtain ⟨a, ha⟩ := (k (w - ∑ j, π w j • y j)).1 (by
      simp only [map_sub, map_sum, map_smul, y2]; ext j; simp [Pi.single_apply])
    have : τ ∘ w = τ a • τ ∘ ξ + ∑ j, τ (π w j) • τ ∘ y j := by
      generalize π w = c at ha
      rw [← eq_sub_iff_add_eq.1 ha]; ext j; simp
    rw [this, mulVec_add, mulVec_smul, f, map_add, map_smul, z, smul_zero, zero_add, mulVec_sum, map_sum, vecMul_eq_sum]
    simp only [mulVec_smul, map_smul]
    rfl
  · obtain ⟨A, a, t, d⟩ := H J f
    have : LinearMap.toMatrix b b A = Mᵀ := by
      ext i j
      obtain ⟨w, k⟩ := Submodule.Quotient.mk_surjective _ (b j)
      have := u w
      rw [e, e, ← a, k] at this
      simpa [LinearMap.toMatrix_apply, vecMul, dotProduct, Finsupp.single_apply] using congrFun this i
    rw [← t, ← d, LinearMap.trace_eq_matrix_trace K b, ← LinearMap.det_toMatrix b, this, trace_transpose, det_transpose]
    exact ⟨rfl, rfl⟩
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
theorem tt_pi {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalFreeCharacter x χ)
    (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) {ev : FreePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n : ∃ i, ev (X i) ≠ 0) :
    ∃ π : (O → R) → Fin h → K, (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧
      (∀ (g : O → O) (σ : R →+* R) (τ : K →+* K), (∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → ∃ M, ∀ c ∈ ContinuousTwistedCocycles ψ, π (σ ∘ c ∘ g) = ttT τ M (π c)) ∧
      (∀ k J t δ M, IsFreeFoxMatrix x χ k J t δ → (∀ y, ψ (k y) = ψ y) → (∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k) = π c ᵥ* M) → M.trace = algebraMap R K (ev t) ∧ M.det = algebraMap R K (ev δ)) ∧
      ∀ c c' a b, (∀ y, c' y = a * c y + b * (ψ y - 1)) → π c' = algebraMap R K a • π c := by
  subst eψ
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, z, a, tt⟩ := quotient_coordinates_trace_det (ι ∘ ev ∘ X) (n.imp fun i m => ((map_ne_zero_iff _ inj).2 m).isUnit)
  have s' : ∀ w, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := f2 y
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  have fj : ∀ (g : O → O) (σ : R →+* R) (τ : K →+* K) (J : Matrix _ _ _), (∀ a, τ (ι a) = ι (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → (∀ i, IsFreeFoxVector x χ (g (x i)) (J i)) →
      (∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x)) ∧ J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ ev ∘ X) = ι ∘ ev ∘ X := fun g σ τ J e k f => by
    have a : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, f i R ev ce c m, ← e, map_sum, map_mul]
      rfl
    refine ⟨a, ?_⟩
    rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a _ bz]
    ext i
    simp only [Function.comp_apply, map_sub, k, map_one]
  refine ⟨fun c => π (ι ∘ c ∘ x), fun v => ?_, fun g σ τ e k => ?_, fun k J t δ M ⟨j1, _, m3, m4⟩ e H => ?_, fun c c' a b e => ?_⟩
  · obtain ⟨w, rfl⟩ := s v
    obtain ⟨s, c, k, rfl⟩ := s' w
    exact ⟨s, c, k, map_smul ..⟩
  · choose J hJ using fun i => f1 (g (x i))
    obtain ⟨a1, a2⟩ := fj g σ τ (of J) e k hJ
    obtain ⟨M, hM⟩ := a τ _ a2
    exact ⟨M, fun c m => (congrArg π (a1 c m)).trans (hM _)⟩
  · obtain ⟨a1, a2⟩ := fj k (.id _) (.id _) J (fun _ => rfl) e j1
    let E := ι.comp ev
    obtain ⟨t1, t2⟩ := tt (J.map E) M a2 fun w => by
      obtain ⟨s, c, k, rfl⟩ := s' w
      rw [mulVec_smul, map_smul, map_smul, smul_vecMul, ← H c k]
      exact congrArg (s • π ·) (a1 c k).symm
    refine ⟨t1.trans ?_, t2.trans ?_⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4]; rfl
  · beta_reduce
    rw [show ι ∘ c' ∘ x = ι a • ι ∘ c ∘ x + ι b • ι ∘ ev ∘ X from funext fun i => by simp [e, ex], map_add, map_smul, map_smul, z, smul_zero, add_zero]
end ProPGrothendieck.IR.LogKillsPowerClasses
