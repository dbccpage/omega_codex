import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter WithZero
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
theorem exists_character_extension_of_ker_le {A B : Type} [CommGroup A] [CommGroup B] (f : B →* A) (g : B →* ℂˣ) (h : f.ker ≤ g.ker) :
    ∃ χ : A →* ℂˣ, ∀ b, χ (f b) = g b := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have : z ≠ 0 := by rintro rfl; exact a.toMul.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Additive.ofMul (Units.mk0 z this), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f)
    (QuotientGroup.lift f.ker g h).toAdditive
  exact ⟨χ.toMultiplicativeRight.comp (MonoidHom.id _), fun b => DFunLike.congr_fun e (Additive.ofMul (b : B ⧸ f.ker))⟩
lemma ex_lam (x : Pt) (c : ℕ) : ∃ (l : x.Kˣ →* ℂˣ) (n : ℕ), 0 < n ∧ IsOpen (l.ker : Set x.Kˣ) ∧
    (∀ a, l a ^ n = 1) ∧ ∃ u ∈ PrincipalUnits₅ x.v (-(c : ℤ)), l u ≠ 1 := by
  obtain ⟨U, o, _, hU⟩ := exists_isOpen_finiteIndex_inf_units_le (isOpen_principalUnits₃ x.v (-(c + 2 : ℤ)))
  obtain ⟨π, hπ⟩ := ex_pi x.v
  have e : Valued.v ((π ^ (c + 1 : ℤ) : x.Kˣ) : x.K) = exp (-(c + 1 : ℤ)) := completion_ord_eq_iff.1 (by rw [completion_ord_zpow, hπ, mul_one])
  obtain ⟨u, hu, eu⟩ := exists_principalUnit_sub_one_eq (by omega) e.le
  have : (u : x.Kˣ ⧸ U) ≠ 1 := fun h => by
    have := (hU u ((QuotientGroup.eq_one_iff u).1 h) (mem_completionUnits_iff_valued.2 hu.1)).2
    rw [eu, e, exp_le_exp] at this; omega
  have _ : NeZero (Monoid.exponent (x.Kˣ ⧸ U) : ℂ) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite (G := x.Kˣ ⧸ U))⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (x.Kˣ ⧸ U) ℂ this
  refine ⟨φ.comp (QuotientGroup.mk' U), U.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    Subgroup.isOpen_mono (fun a ha => ?_) o, fun a => ?_, u, principalUnits_mono (by omega) hu, hφ⟩
  · show φ a = 1
    rw [(QuotientGroup.eq_one_iff a).2 ha, map_one]
  · rw [← map_pow]
    show φ (a ^ U.index : x.Kˣ) = 1
    rw [(QuotientGroup.eq_one_iff _).2 (U.pow_index_mem a), map_one]
variable {k : Fld} [NumberField k]
theorem ex_alpha (hc : CFT) (hC : Chevalley) (hO : T.OpenSub) (v₀ : Pl k) (S : Finset (Pl k)) (h0 : v₀ ∉ S) (c : ℕ) :
    ∃ a : Gal k →* ℂˣ, HasFiniteLevel₄ a ∧ (∀ b, lc (ptV k v₀) a b = 1) ∧ (∀ v ∈ S, c ≤ cond (ptV k v) (lc (ptV k v) a)) ∧
      ∀ v ∉ S, cond (ptV k v) (lc (ptV k v) a) ≤ 1 := by
  choose l n n0 lo ln u hu lu using fun v => ex_lam (ptV k v) c
  obtain ⟨T, hT, H⟩ := hC k {v₀} (insert v₀ S) (∏ v ∈ S, n v) (prod_pos fun v _ => n0 v)
  let V : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ {v₀} ⊓ ⨅ t ∈ T, (PrincipalUnits₅ t (-1)).comap (evI t)
  have mV : ∀ a, a ∈ V ↔ (∀ v, v ≠ v₀ → Valued.v (evI v a : FinitePlaceCompletion v) = 1) ∧ ∀ t ∈ T, evI t a ∈ PrincipalUnits₅ t (-1) := fun a => by
    simp [V, mem_idelesUnitOutside₂, Subgroup.mem_iInf]
  let Λ : IdeleGroup₄ k →* ℂˣ := ∏ v ∈ S, (l v).comp (evI v)
  have eΛ : ∀ a, Λ a = ∏ v ∈ S, l v (evI v a) := fun a => MonoidHom.finsetProd_apply ..
  obtain ⟨μ, hμ⟩ := exists_character_extension_of_ker_le (V.subtype.coprod (principalIdele₄ k)) ((Λ.comp V.subtype).coprod 1) fun p hp => by
    have e : principalIdele₄ k p.2⁻¹ = p.1 := by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left hp).symm
    obtain ⟨a1, a2⟩ := (mV _).1 (e ▸ p.1.2)
    obtain ⟨b, -, hb⟩ := H p.2⁻¹ (fun v hv => (val_alg v _).symm.trans (a1 v (by simpa using hv))) fun t ht => by
      rw [← val_alg, map_sub, map_one]; exact (a2 t ht).2.trans_lt (exp_lt_exp.2 (by omega))
    show Λ p.1 * 1 = 1
    rw [← e, hb, map_pow, eΛ, mul_one]
    refine prod_eq_one fun v hv => ?_
    obtain ⟨j, hj⟩ := dvd_prod_of_mem n hv
    rw [map_pow, map_pow, hj, pow_mul, ln, one_pow]
  have m1 : ∀ a ∈ V, μ a = ∏ v ∈ S, l v (evI v a) := fun a ha => by simpa [eΛ] using hμ (⟨a, ha⟩, 1)
  have m2 : ∀ u, μ (principalIdele₄ k u) = 1 := fun u => by simpa using hμ (1, u)
  have o : IsOpen (μ.ker : Set (IdeleGroup₄ k)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [(isOpen_idelesUnitOutside {v₀}).mem_nhds (one_mem _), (eventually_all_finset T).2 fun w _ =>
      ((isOpen_principalUnits₃ w (-1)).preimage (continuous_ideleComponent₄ w)).mem_nhds (x := 1) (by simp), (eventually_all_finset S).2 fun w _ =>
      ((lo w).preimage (continuous_ideleComponent₄ w)).mem_nhds (x := 1) (by simp only [Set.mem_preimage, map_one]; exact one_mem _)]
      with a b1 b2 b3
    exact (m1 a ((mV a).2 ⟨mem_idelesUnitOutside₂.1 b1, b2⟩)).trans (prod_eq_one b3)
  obtain ⟨a, N, fd, h1, rfl⟩ := hecke_surj hc μ o ((hO k _ o).2.2.1 (by rintro _ ⟨u, rfl⟩; exact m2 u)) m2
  have fa : HasFiniteLevel₄ a := ⟨N, fd, h1⟩
  have K : ∀ v b, (v ≠ v₀ → b ∈ CompletionUnits v) → (v ∈ T → b ∈ PrincipalUnits₅ v (-1)) →
      lc (ptV k v) a b = if v ∈ S then l v b else 1 := fun v b b1 b2 => by
    refine (m1 (atI v b) ((mV _).2 ⟨fun w hw => ?_, fun w hw => ?_⟩)).trans ?_
    · rw [finiteComponent_localIdele_eq_dite]; split_ifs with e
      · subst e; exact mem_completionUnits_iff_valued.1 (b1 hw)
      · simp
    · rw [finiteComponent_localIdele_eq_dite]; split_ifs with e
      · subst e; exact b2 hw
      · exact one_mem _
    · split_ifs with e
      · rw [prod_eq_single_of_mem v e fun w _ ne => by rw [(isLocalIdeleAtFinitePlace_localIdele v b).ne ne]; exact map_one _, (isLocalIdeleAtFinitePlace_localIdele v b).self]
      · exact prod_eq_one fun w hw => by rw [(isLocalIdeleAtFinitePlace_localIdele v b).ne fun e' : w = v => e (e' ▸ hw)]; exact map_one _
  have nT : ∀ v ∈ insert v₀ S, v ∉ T := fun v hv => disjoint_right.1 hT hv
  refine ⟨a, fa, fun b => (K v₀ b (fun h => (h rfl).elim) fun h => (nT _ (mem_insert_self ..) h).elim).trans
    (if_neg h0), fun v hv => not_lt.1 fun lt => lu v ?_, fun v hv => cond_le fun b hb =>
      (K v b (fun _ => mem_completionUnits_iff_valued.2 hb.1) fun _ => hb).trans (if_neg hv)⟩
  exact ((K v _ (fun _ => mem_completionUnits_iff_valued.2 (hu v).1) fun h => (nT _ (mem_insert_of_mem hv) h).elim).trans
    (if_pos hv)).symm.trans (cond_spec (lc_cont hc (ptV k v) fa) _ (principalUnits_mono (by omega) (hu v)))

structure Dat (k N : Fld) where
  L : Fld
  le : k ≤ L
  n : Gal N ≤ Gal L
  fd : FiniteDimensional ℚ L
  χ : Gal L →* ℂˣ
  triv : ∀ g : Gal L, (g : G) ∈ Gal N → χ g = 1
instance {k N : Fld} (d : Dat k N) : NumberField d.L := { to_finiteDimensional := d.fd }
lemma Dat.fl {k N : Fld} [FiniteDimensional ℚ N] (d : Dat k N) : HasFiniteLevel₄ d.χ := ⟨N, inferInstance, d.triv⟩
lemma fin_dat (k N : Fld) [FiniteDimensional ℚ N] [(Gal N).Normal] : Finite (Dat k N) := by
  have := gal_fi (N := N) inferInstance
  have f : {z : ℂ | z ^ ((Gal N).index + 1) = z}.Finite := by
    refine ((Polynomial.nthRoots (Gal N).index (1 : ℂ)).finite_toSet.insert 0).subset fun z hz => ?_
    by_cases h : z = 0
    · exact .inl h
    · exact .inr ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero this.1)).2
        (mul_right_cancel₀ h ((pow_succ ..).symm.trans (hz.trans (one_mul z).symm))))
  have := f.to_subtype
  have e : ∀ (d : Dat k N) (g : G), th d.χ (g : G ⧸ Gal N).out = th d.χ g := fun d g => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Gal N) g
    rw [hu]
    by_cases h : g ∈ Gal d.L
    · rw [th_mem _ h, th_mem _ (mul_mem h (d.n u.2)),
        show (⟨g * u, _⟩ : Gal d.L) = ⟨g, h⟩ * ⟨u, d.n u.2⟩ from rfl, map_mul, d.triv ⟨u, _⟩ u.2, mul_one]
    · rw [th_not _ h, th_not _ fun a => h ((Subgroup.mul_mem_cancel_right _ (d.n u.2)).1 a)]
  refine Finite.of_injective (β := G ⧸ Gal N → {z : ℂ | z ^ ((Gal N).index + 1) = z})
    (fun d q => ⟨th d.χ q.out, ?_⟩) fun d d' h => ?_
  · by_cases h : q.out ∈ Gal d.L
    · rw [th_mem _ h, Set.mem_ofPred_eq, pow_succ, ← Units.val_pow_eq_pow_val, ← map_pow,
        d.triv _ ((Gal N).pow_index_mem _), Units.val_one, one_mul]
    · rw [th_not _ h]; simp
  · have h' : ∀ g, th d.χ g = th d'.χ g := fun g => by
      rw [← e d, ← e d']; exact congrArg Subtype.val (congrFun h _)
    have a : ∀ {d d' : Dat k N}, (∀ g, th d.χ g = th d'.χ g) → d'.L ≤ d.L := fun {d d'} h => le_of_Gal fun g hg =>
      by_contra fun hn => (d.χ ⟨g, hg⟩).ne_zero ((th_mem _ hg).symm.trans ((h g).trans (th_not _ hn)))
    obtain ⟨L, _, _, _, χ, _⟩ := d
    obtain ⟨L', _, _, _, χ', _⟩ := d'
    obtain rfl : L = L' := le_antisymm (a fun g => (h' g).symm) (a h')
    obtain rfl : χ = χ' := MonoidHom.ext fun g => Units.ext
      ((th_mem _ g.2).symm.trans ((h' g).trans (th_mem _ g.2)))
    rfl
end ClassFieldsTheory.D
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
variable {k : Fld} [NumberField k]
section
variable {L : Fld} [NumberField L] (h : k ≤ L)
lemma hc_le (hc' : CFT) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) (w) : ‖hc (hecke L χ) w‖ ≤ 1 := by
  by_cases u : UnrAt (hecke L χ) w
  · exact ((congrArg norm (irr_phi hc' (ptV L w) hχ u)).symm.trans
      (((irr_unr hc' (ptV L w) hχ).2 u).norm weil _)).le
  · rw [hc, if_neg u]; simp
lemma sum_fib {c : Pl L → ℂ} {s : ℂ} (H : Summable (lt c s)) :
    HasSum (fun v : Pl k => ∑ w ∈ placesOver₅ h v, ∑' j, lt c s (w, j)) (∑' x, lt c s x) := by
  have a := H.hasSum.prod_fiberwise fun w => (H.prod_factor w).hasSum
  refine ((Equiv.sigmaFiberEquiv (und (ic h))).hasSum_iff.2 a).sigma fun v => ?_
  have e : ∀ w, w ∈ placesOver₅ h v ↔ und (ic h) w = v := fun w =>
    ⟨fun hw => placeUnder_eq_of_liesOver₂ (mem_placesOverHom.1 hw), fun e => mem_placesOverHom.2 (e ▸ liesOver_placeBelow₂ _ w)⟩
  let _ := Fintype.subtype _ e
  rw [sum_subtype _ e]
  exact hasSum_fintype _
lemma sum_loc {c : Pl L → ℂ} {s : ℂ} (H : Summable (lt c s)) {v w} (hw : w ∈ placesOver₅ h v) :
    HasSum (fun n : ℕ => (if ff h w ∣ n then ff h w * c w ^ (n / ff h w) else 0) *
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(n * s)) / n)) (∑' j, lt c s (w, j)) := by
  have f0 := residueDegree_pos₃ h w
  have inj : Function.Injective fun j => ff h w * (j + 1) := fun a b e => by simpa [f0.ne'] using e
  refine (inj.hasSum_iff fun n hn => ?_).1 ?_
  · split_ifs with e
    · obtain ⟨j, rfl⟩ := e
      rcases j with _ | j
      · simp
      · exact (hn ⟨j, rfl⟩).elim
    · simp
  · refine (congrArg (HasSum · _) (funext fun j => ?_)).mpr (H.prod_factor w).hasSum
    have : (ff h w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 f0.ne'
    simp only [Function.comp, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ f0, lt, absNorm_eq_absNorm_pow_ff h hw, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul]
    push_cast
    rw [show -((ff h w : ℂ) * (j + 1) * s) = ff h w * -((j + 1) * s) by ring]
    field_simp
lemma ind_tw {χ : Gal L →* ℂˣ} (a : Gal k →* ℂˣ) (g : Gal k) :
    induceCharacter (Gal k) (Gal L) (th (χ * a.comp (Subgroup.inclusion (Gal_anti h)))) g =
      a g * induceCharacter (Gal k) (Gal L) (th χ) g := by
  have := gal_fi (inferInstance : FiniteDimensional ℚ L)
  obtain ⟨T, _, r, H⟩ := exists_reps (Gal k) (Gal L) inferInstance
  rw [ind_th _ H g.2, ind_th _ H g.2, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : (r t)⁻¹ * g * r t ∈ Gal L
  · rw [th_mem _ e, th_mem _ e, ← th_mem a g.2, ← th_conj a (H.mem t), th_mem a (Gal_anti h e), mul_comm]; rfl
  · simp [th_not _ e]
omit [NumberField k] in
lemma ind_inv {χ : Gal L →* ℂˣ} {g} (hg : g ∈ Gal k) :
    induceCharacter (Gal k) (Gal L) (th χ⁻¹) g = induceCharacter (Gal k) (Gal L) (th χ) g⁻¹ := by
  have := gal_fi (inferInstance : FiniteDimensional ℚ L)
  obtain ⟨T, _, r, H⟩ := exists_reps (Gal k) (Gal L) inferInstance
  rw [ind_th _ H hg, ind_th _ H (inv_mem hg)]
  refine sum_congr rfl fun t _ => ?_
  rw [show (r t)⁻¹ * g⁻¹ * r t = ((r t)⁻¹ * g * r t)⁻¹ by group]
  by_cases e : (r t)⁻¹ * g * r t ∈ Gal L
  · rw [th_mem _ e, th_mem _ (inv_mem e)]; exact congrArg _ (map_inv χ _).symm
  · rw [th_not _ e, th_not _ (mt inv_mem_iff.1 e)]
include h in
lemma isTotallyComplex_extension [IsTotallyComplex k] : IsTotallyComplex L :=
  letI := (ic h).toAlgebra; isTotallyComplex_of_algebra k L
include h in
lemma r2_up [IsTotallyComplex k] :
    InfinitePlace.nrComplexPlaces L = (Gal L).relIndex (Gal k) * InfinitePlace.nrComplexPlaces k := by
  have := isTotallyComplex_extension h
  have := Subgroup.relIndex_mul_index (Gal_anti h)
  rw [gal_index, gal_index, IsTotallyComplex.finrank, IsTotallyComplex.finrank, mul_left_comm] at this
  omega
end
variable {I : Type} [Fintype I] {m : I → ℤ} {L : I → Fld} [∀ i, NumberField (L i)]
def Rel (k : Fld) (m : I → ℤ) (χ : ∀ i, Gal (L i) →* ℂˣ) : Prop :=
  ∀ g ∈ Gal k, ∑ i, (m i : ℂ) * induceCharacter (Gal k) (Gal (L i)) (th (χ i)) g = 0
variable {χ : ∀ i, Gal (L i) →* ℂˣ} (h : ∀ i, k ≤ L i)
omit [NumberField k] in
lemma Rel.inv (H : Rel k m χ) : Rel k m fun i => (χ i)⁻¹ := fun g hg => by
  simp only [ind_inv hg]; exact H _ (inv_mem hg)
lemma Rel.tw (H : Rel k m χ) (a : Gal k →* ℂˣ) :
    Rel k m fun i => χ i * a.comp (Subgroup.inclusion (Gal_anti (h i))) := fun g hg => by
  simp only [fun i => ind_tw (h i) (χ := χ i) a ⟨g, hg⟩, mul_left_comm _ (a _ : ℂ), ← mul_sum, H g hg, mul_zero]
omit [NumberField k] in
lemma Rel.deg (H : Rel k m χ) : ∑ i, m i * (Gal (L i)).relIndex (Gal k) = 0 := by
  have := fun i => gal_fi (inferInstance : FiniteDimensional ℚ (L i))
  have := H 1 (one_mem _)
  simp only [ind_one] at this
  exact_mod_cast this
lemma Rel.loc (hc' : CFT) (H : Rel k m χ) (f : ∀ i, HasFiniteLevel₄ (χ i)) (v : Pl k) {n : ℕ} (n0 : n ≠ 0) :
    ∑ i, (m i : ℂ) * ∑ w ∈ placesOver₅ (h i) v,
      (if ff (h i) w ∣ n then ff (h i) w * hc (hecke (L i) (χ i)) w ^ (n / ff (h i) w) else 0) = 0 := by
  have := sum_mul_UU_eq_zero_of_sum_eq_zero (ptV k v) (J := Σ i, placesOver₅ (h i) v) (fun j => m j.1) (θ := fun j => pc v j.2.1 (f j.1))
    (fun j => ⟨_, (liesOver_points_of_mem_placesOver (h j.1) j.2.2).ind weil (isB_th (ptV (L j.1) j.2.1) (f j.1))⟩) (fun g => by
      by_cases hg : g ∈ (ptV k v).W
      · rw [← H g (weilGroup_le_galoisGroup₂ _ hg), Fintype.sum_sigma]
        exact sum_congr rfl fun i _ => by rw [mackey_ind (h i) v (f i) hg, mul_sum, ← sum_coe_sort (placesOver₅ _ v)]
      · simp [pc, restrictConjCharacter_of_not_mem hg]) n
  rw [Fintype.sum_sigma] at this
  refine (sum_congr rfl fun i _ => ?_).trans this
  rw [mul_sum, ← sum_coe_sort (placesOver₅ _ v)]
  refine sum_congr rfl fun w _ => congrArg _ ?_
  rw [unramifiedPowerSum_mackeyComponent (h i) hc' w.2]
  by_cases u : UnrAt (hecke (L i) (χ i)) w
  · simp only [u, true_and]
  · simp only [u, false_and, if_false, hc]
    split_ifs with e
    · rw [zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) e) (residueDegree_pos₃ _ _)).ne', mul_zero]
    · rfl
include h in
lemma Rel.prod_heckeLFunction_pow_eq_one (hc' : CFT) (hL : T.LogEulerTermsSummable) (H : Rel k m χ) (f : ∀ i, HasFiniteLevel₄ (χ i)) {s : ℂ} (hs : 1 < s.re) :
    ∏ i, EulerProductLFunction (hc (hecke (L i) (χ i))) s ^ m i = 1 := by
  have S := fun i => (hL (L i) _ s (hc_le hc' (f i)) hs).of_norm
  have a := hasSum_sum (s := univ) fun i _ => (sum_fib (h i) (S i)).mul_left (m i : ℂ)
  have b : ∀ v, ∑ i, (m i : ℂ) * ∑ w ∈ placesOver₅ (h i) v, ∑' j, lt (hc (hecke (L i) (χ i))) s (w, j) = 0 := fun v => by
    have := hasSum_sum (s := univ) fun i _ =>
      (hasSum_sum fun w hw => sum_loc (h i) (S i) (v := v) hw).mul_left (m i : ℂ)
    refine this.unique ?_
    convert hasSum_zero with n
    simp only [← sum_mul, ← mul_assoc]
    by_cases n0 : n = 0
    · simp [n0]
    · rw [H.loc h hc' f v n0, zero_mul]
  simp only [b] at a
  simp only [ClassFieldsTheory.EulerProductLFunction, ← Complex.exp_int_mul, ← Complex.exp_sum, a.unique hasSum_zero, Complex.exp_zero]
include h in
lemma Rel.pw (H : Rel k m χ) {z : ℂ} (z0 : z ≠ 0) : ∏ i, (z ^ (Gal (L i)).relIndex (Gal k)) ^ m i = 1 := by
  have : ∀ s : Finset I, ∏ i ∈ s, (z ^ (Gal (L i)).relIndex (Gal k)) ^ m i =
      z ^ ∑ i ∈ s, m i * (Gal (L i)).relIndex (Gal k) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ z0, mul_comm (m a), zpow_mul, zpow_natCast]
  rw [this, H.deg, zpow_zero]
lemma differentiable_ep_mul_om (x : Pt) (χ : x.Kˣ →* ℂˣ) : Differentiable ℂ fun s => ep x (χ * E.om x s) := by
  simp only [ep, E.tate_mul_normQuasicharacter]
  exact (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 (zpow_ne_zero _
    (by exact_mod_cast q_ne weil x))))).const_mul _
lemma localEpsilon_ne_zero (hN : T.TateNe) (x : Pt) {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ep x χ ≠ 0 :=
  hN x _ _ χ (psi_good x) (psi'.sd x _ (psi_good x)).1 h
def HeckeFunctionalEquationHolds (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* ℂˣ) (S : Finset (Pl k)) : Prop := ∃ f g : ℂ → ℂ,
  Differentiable ℂ f ∧ Differentiable ℂ g ∧
  (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω) s ∧
    g s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω⁻¹) s) ∧
  ∀ s, f s = Complex.I ^ (odd ω).card * (∏ v ∈ S, heckeLocalEpsilon k ω s v) * g (1 - s)
lemma eventually_functionalEquation (hF : T.HeckeFunctionalEquation₃) {ω : IdeleGroup₄ k →* ℂˣ} (h : IsOpenKernelHeckeCharacter₃ ω) : ∀ᶠ S in atTop, HeckeFunctionalEquationHolds k ω S :=
  let ⟨f, g, a, b, c, d, _⟩ := hF k ω h; d.mono fun _ e => ⟨f, g, a, b, c, e⟩
include h in
theorem Rel.eps [IsTotallyComplex k] (hc' : CFT) (hL : T.LogEulerTermsSummable) (hN : T.TateNe) (H : Rel k m χ) (f : ∀ i, HasFiniteLevel₄ (χ i))
    {S : ∀ i, Finset (Pl (L i))} (hS : ∀ i, HeckeFunctionalEquationHolds (L i) (hecke (L i) (χ i)) (S i)) (s : ℂ) :
    ∏ i, (∏ w ∈ S i, ep (ptV (L i) w) (lc (ptV (L i) w) (χ i) * E.om _ s)) ^ m i = 1 := by
  choose F G' a b c d using hS
  have := fun i => isTotallyComplex_extension (h i)
  have em : ∀ i, IsEmpty (RealInfinitePlace₂ (L i)) := fun i =>
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  let Γ := fun s => Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces k
  have g : ∀ i (p : Finset (RealInfinitePlace₂ (L i))) s, Gam p s = Γ s ^ (Gal (L i)).relIndex (Gal k) := fun i p s => by
    simp [Gam, Γ, r2_up (h i), ← pow_mul, mul_comm]
  have g0 : ∀ s : ℂ, 1 < s.re → Γ s ≠ 0 := fun s hs => pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
    (by simp [Real.pi_ne_zero])) (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
  refine prod_epsilon_zpow_eq_one_of_functionalEquation m (A := fun i s => Γ s ^ (Gal (L i)).relIndex (Gal k) * ClassFieldsTheory.EulerProductLFunction (hc (hecke (L i) (χ i))) s)
    (B := fun i s => Γ s ^ (Gal (L i)).relIndex (Gal k) * ClassFieldsTheory.EulerProductLFunction (hc (hecke (L i) (χ i)⁻¹)) s)
    (e := fun i s => ∏ w ∈ S i, ep (ptV (L i) w) (lc (ptV (L i) w) (χ i) * E.om _ s)) a b
    (fun i => Differentiable.fun_finsetProd fun w _ => differentiable_ep_mul_om _ _)
    (fun i s => prod_ne_zero_iff.2 fun w _ => localEpsilon_ne_zero hN _ ((lc_cont hc' _ (f i)).mul (E.continuous_normQuasicharacter s)))
    (fun i s hs => ⟨by rw [(c i s hs).1, g, mul_assoc], by rw [(c i s hs).2, g, mul_assoc, hecke_inv (f i)],
      mul_ne_zero (pow_ne_zero _ (g0 s hs)) (Complex.exp_ne_zero _),
      mul_ne_zero (pow_ne_zero _ (g0 s hs)) (Complex.exp_ne_zero _)⟩) (fun s hs => ?_) (fun i s => ?_) s
  · simp only [mul_zpow, prod_mul_distrib, H.pw h (g0 s hs), H.prod_heckeLFunction_pow_eq_one h hc' hL f hs,
      H.inv.prod_heckeLFunction_pow_eq_one h hc' hL (fun i => (f i).inv) hs, mul_one, and_self]
  · rw [d, eq_empty_of_isEmpty (odd _), card_empty, pow_zero, one_mul]; rfl
end ClassFieldsTheory.D
end
end
