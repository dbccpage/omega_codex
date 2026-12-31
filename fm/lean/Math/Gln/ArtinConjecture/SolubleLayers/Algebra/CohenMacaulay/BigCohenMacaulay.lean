import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.SeparatingForms
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.RegularSequences
namespace ArtinSoluble.CA
open IsLocalRing
variable {R : Type} (B : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing B] [Algebra R B]
  [IsBigCM R B] {ι : Type} [Fintype ι] {x : ι → R}

variable (R) in
theorem IsBigCM.complete' : IsAdicComplete ((maximalIdeal R).map (algebraMap R B)) B :=
  (IsAdicComplete.map_algebraMap_iff _ _).2 (IsBigCM.complete R B)

theorem Seq.Prim.isParam (h : Seq.Prim (maximalIdeal R) x) (hc : Fintype.card ι ≤ ringKrullDim R) : IsParam x :=
  ⟨h.1, (add_le_add ((dim_quot_anti h.2).trans (ringKrullDim_eq_zero_of_field (ResidueField R)).le) hc).trans (zero_add _).le⟩

theorem IsBigCM.map_ne_top {I : Ideal R} (h : I ≠ ⊤) : I.map (algebraMap R B) ≠ ⊤ := by
  have := IsBigCM.isLocalRing R B
  have := IsBigCM.complete' R B
  exact ne_top_of_le_ne_top (by simp [Ideal.jacobson_eq_top_iff])
    ((Ideal.map_mono (le_maximalIdeal h)).trans (IsAdicComplete.le_jacobson_bot _))

theorem IsParam.full (h : IsParam x) : Seq.Full fun i => algebraMap R B (x i) := fun s i hi b hb => by
  classical
  have := IsBigCM.regular (h.comp (Subtype.val_injective (p := (· ∈ insert i s)))) ⟨i, by simp⟩ b
  rw [Set.image_comp, show Subtype.val '' ({⟨i, by simp⟩}ᶜ : Set {j // j ∈ insert i s}) = s by ext; simp; grind,
    Algebra.smul_def] at this
  rw [← Seq.map_spanOn] at hb ⊢
  exact this hb

theorem IsParam.isWeaklyRegular {n : ℕ} {x : Fin n → R} (h : IsParam x) :
    RingTheory.Sequence.IsWeaklyRegular B (List.ofFn x) := by
  refine ⟨fun i hi => ?_⟩
  have hn : i < n := by simpa using hi
  have e : Ideal.ofList ((List.ofFn x).take i) = Seq.SubfamilySpan x (Finset.Iio ⟨i, hn⟩) := congrArg Ideal.span (by
    ext r; simp [List.mem_take_iff_getElem, Fin.exists_iff]; grind)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Ideal.smul_top_eq_map, e, Seq.map_spanOn]
  intro b hb
  exact h.full B _ ⟨i, hn⟩ (by simp) b (by simpa [Algebra.smul_def] using hb)

theorem IsBigCM.isSMulRegular [IsDomain R] {u : R} (hu : u ≠ 0) : IsSMulRegular B u := by
  by_cases h : IsUnit u
  · exact h.isSMulRegular B
  have hp : IsParam fun _ : Unit => u := ⟨fun _ => h, by
    rw [Set.range_const]; exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hu)⟩
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun b => ?_
  simpa [Seq.SubfamilySpan, Algebra.smul_def] using hp.full B ∅ () (by simp) b

omit [IsLocalRing R] [IsNoetherianRing R] [IsBigCM R B] in
theorem exists_monomials (h : Seq.Full fun i => algebraMap R B (x i)) {I : Ideal R} (hI : I = Ideal.span (Set.range x)) (n : ℕ) :
    ∃ (r : ℕ) (e : Fin r → R), I ^ n = Ideal.span (Set.range e) ∧
      ∀ b : Fin r → B, ∑ i, e i • b i ∈ (I ^ (n + 1)).map (algebraMap R B) → ∀ i, b i ∈ I.map (algebraMap R B) := by
  classical
  have hp : ∀ n, I ^ n = Ideal.span (Set.range fun d : Sym ι n => (d.1.map x).prod) := fun n => by
    induction n with
    | zero => simp [Set.range_unique, Sym.eq_nil_of_card_zero]
    | succ n ih =>
      rw [pow_succ', ih, hI, Ideal.span_mul_span']
      congr 1; ext r; constructor
      · rintro ⟨_, ⟨i, rfl⟩, _, ⟨d, rfl⟩, rfl⟩; exact ⟨i ::ₛ d, by simp [Sym.coe_cons]⟩
      · rintro ⟨d, rfl⟩
        obtain ⟨i, d, rfl⟩ := d.exists_eq_cons_of_succ
        exact ⟨_, ⟨i, rfl⟩, _, ⟨d, rfl⟩, by simp [Sym.coe_cons]⟩
  let E := (Fintype.equivFin (Sym ι n)).symm
  refine ⟨_, (fun d : Sym ι n => (d.1.map x).prod) ∘ E, by rw [E.surjective.range_comp, hp], fun b hb i => ?_⟩
  rw [hI, map_span_range]
  refine h.blocks.last.monomial (E i).1 _ ?_
  have key : ∀ d : Multiset ι, ¬ d ≤ (E i).1 → algebraMap R B (d.map x).prod ∈
      Seq.SubfamilySpan (fun j => algebraMap R B (x j) ^ ((E i).1.count j + 1)) Finset.univ := fun d hd => by
    rw [Multiset.le_iff_count] at hd; push Not at hd
    obtain ⟨j, hj⟩ := hd
    refine Ideal.mem_of_dvd _ ?_ (Seq.mem_spanOn_of_mem _ (Finset.mem_univ j))
    rw [← map_pow, ← Multiset.prod_replicate, ← Multiset.map_replicate]
    exact map_dvd _ (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.le_count_iff_replicate_le.1 hj)))
  rw [hp, map_span_range] at hb
  have := span_range_le.2 (fun d : Sym ι (n + 1) => key d.1 fun hd => by simpa using Multiset.card_le_card hd) hb
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Ideal.add_mem_iff_left _ (sum_mem fun j hj => ?_)] at this
  · exact Seq.mem_of this (by simp [Algebra.smul_def, map_multiset_prod, mul_comm])
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (key _ fun hd => Finset.ne_of_mem_erase hj
      (E.injective (Subtype.ext (Multiset.eq_of_le_of_card_le hd (by simp)))))

theorem IsParam.exists_basis (h : IsParam x) {𝔫 : Ideal B}
    (h𝔫 : 𝔫 = (Ideal.span (Set.range x)).map (algebraMap R B)) (n : ℕ) :
    ∃ (r : ℕ) (e : Fin r → B), 𝔫 ^ n = Ideal.span (Set.range e) ∧
      ∀ b : Fin r → B, ∑ i, b i * e i ∈ 𝔫 ^ (n + 1) → ∀ i, b i ∈ 𝔫 := by
  obtain ⟨r, e, h1, h2⟩ := exists_monomials B (h.full B) rfl n
  subst h𝔫
  exact ⟨r, fun i => algebraMap R B (e i), by rw [← Ideal.map_pow, h1, map_span_range],
    fun b hb => h2 b (by simpa [Algebra.smul_def, Ideal.map_pow, mul_comm] using hb)⟩

theorem bijective_of_injective {k M N : Type} [CommRing k] (hk : ∀ a : k, ¬ IsUnit a → IsNilpotent a)
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (b : Module.Basis ι k M)
    (c : Module.Basis ι k N) (f : M →ₗ[k] N) (hf : Function.Injective f) : Function.Bijective f := by
  classical
  suffices IsUnit (LinearMap.toMatrix b c f).det from (LinearEquiv.ofIsUnitDet this).bijective
  have hA : ∀ v, (LinearMap.toMatrix b c f).mulVec v = 0 → v = 0 := b.equivFun.surjective.forall.2 fun m hm => by
    simpa [LinearMap.toMatrix_mulVec_repr, map_eq_zero_iff f hf] using hm
  generalize LinearMap.toMatrix b c f = A at hA
  by_contra hd
  obtain ⟨P, hP, hm⟩ := exists_max_ideal_of_mem_nonunits hd
  obtain ⟨v, h0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((RingHom.map_det _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hm))
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ideal.span (Set.range (A.mulVec v))) (J := ⊥)
    (span_range_le.2 fun i => hk _ fun hu => (hu.map (Ideal.Quotient.mk P)).ne_zero
      ((RingHom.map_mulVec _ _ _ _).trans (congrFun hv i))) (Submodule.fg_span (Set.finite_range _))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hu : IsUnit (v j) := by_contra fun h => hj ((hk _ h).map (Ideal.Quotient.mk P)).eq_zero
  induction n with
  | zero => exact hP.ne_top (by simpa using hn.trans (bot_le (a := P)))
  | succ n ih =>
    refine ih fun a ha => hu.mul_left_eq_zero.1 (congrFun (hA (a • v) ?_) j)
    rw [Matrix.mulVec_smul]
    exact funext fun i => hn (by rw [pow_succ]; exact Ideal.mul_mem_mul ha (Ideal.subset_span ⟨i, rfl⟩))

variable (R) in
theorem IsBigCM.eq_zero_of_forms (p : ℕ) [Fact p.Prime] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    [CharP (ResidueField R) p] [PerfectField (ResidueField R)] (b : B) (h : ∀ ℓ : B →ₗ[R] R, ℓ b = 0) :
    b = 0 := by
  obtain ⟨A, _, _, _, _, _, -, -, κ, _, y, hm, hy⟩ := cohen' p R
  algebraize [(algebraMap R B).comp (algebraMap A R)]
  have hi : (algebraMap A R).IsIntegral := Algebra.IsIntegral.isIntegral
  have := IsBigCM.complete R B
  have : IsHausdorff (maximalIdeal A) B :=
    IsHausdorff.of_map (J := maximalIdeal R) (Ideal.le_radical.trans (radical_map_maximalIdeal hi).le)
  refine eq_zero_of_graded_free (maximalIdeal A) (fun n => ?_) b fun ℓ => by_contra fun hb =>
    (exists_form_of_finite R ℓ b hb).elim fun ℓ hℓ => hℓ (h ℓ)
  simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  exact exists_monomials (R := A) (x := y) B ((hy.map _ hi (FaithfulSMul.algebraMap_injective A R)).full B) hm n

theorem isBigCM_quotient {R' B' : Type} [CommRing R'] [IsLocalRing R'] [CommRing B'] [Algebra R' B']
    (h : IsParam x) (π : R →+* R') (ϖ : B →+* B') (hπ : Function.Surjective π) (hϖ : Function.Surjective ϖ)
    (hc : ∀ r, ϖ (algebraMap R B r) = algebraMap R' B' (π r)) (kπ : RingHom.ker π = Ideal.span (Set.range x))
    (kϖ : RingHom.ker ϖ = (RingHom.ker π).map (algebraMap R B)) : IsBigCM R' B' := by
  classical
  have hmap : ∀ I : Ideal R, (I.map π).map (algebraMap R' B') = (I.map (algebraMap R B)).map ϖ := fun I => by
    rw [Ideal.map_map, Ideal.map_map]; congr 1; exact RingHom.ext fun r => (hc r).symm
  have hmem : ∀ (I : Ideal B) b, ϖ b ∈ I.map ϖ ↔ b ∈ RingHom.ker ϖ ⊔ I := fun I b => by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ hϖ, sup_comm]
  have hm := map_maximalIdeal_of_surjective π hπ
  have := isNoetherianRing_of_surjective _ _ π hπ
  have := IsBigCM.complete' R B
  obtain ⟨n, y, hd, hy, hr⟩ := exists_system_of_parameters (span_range_le.2 h.mem)
  have hp : Seq.Prim (maximalIdeal R) (Sum.elim x y) :=
    ⟨Sum.forall.2 ⟨h.mem, hy⟩, by rwa [Set.Sum.elim_range, Ideal.span_union]⟩
  have hf := (hp.isParam (by simpa [hd, add_comm] using h.dim)).full B
  have hs : ∀ s, Seq.SubfamilySpan (fun i => algebraMap R B (Sum.elim x y i)) (Finset.univ.disjSum s) =
      RingHom.ker ϖ ⊔ Seq.SubfamilySpan (fun i => algebraMap R B (y i)) s := fun s =>
    eq_of_forall_ge_iff fun J => by simp [kϖ, kπ, map_span_range, Seq.spanOn_le_iff, span_range_le]
  have hcl := Seq.closed_of_strict (hf.blocks.last.strict (Seq.fg_map _) (hp.map (algebraMap R B))) (Finset.univ.disjSum ∅)
  rw [hs, sup_eq_left.2 (Seq.spanOn_le_iff.2 (by simp))] at hcl
  have : IsAdicComplete (((maximalIdeal R).map (algebraMap R B)).map ϖ) B' :=
    { toIsPrecomplete := isPrecomplete_map _ ϖ hϖ
      haus' := hϖ.forall.2 fun b hb => hcl b fun n => (hmem _ _).1 (by simpa [SModEq.zero, Ideal.map_pow] using hb n) }
  have : Nontrivial B' := nontrivial_of_ne 1 0 fun h0 => IsBigCM.map_ne_top B (RingHom.ker_ne_top π)
    (by rw [← kϖ, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one, h0])
  refine Seq.isBigCM_of_full (x := fun i => π (y i)) (I := ((maximalIdeal R).map (algebraMap R B)).map ϖ) (by rw [← hm, hmap])
    (hϖ.forall.2 fun b hb => Ideal.map_radical_le ϖ (Ideal.mem_map_of_mem _ (IsBigCM.pow_mem R b fun h => hb (h.map ϖ)))) ?_
    fun s i hi => hϖ.forall.2 fun b => ?_
  · have := hp.map π
    rw [hm] at this
    refine ⟨fun i => this.1 (.inr i), this.2.trans (Ideal.radical_mono (span_range_le.2 (Sum.forall.2 ⟨fun i => ?_, fun i => Ideal.subset_span ⟨i, rfl⟩⟩)))⟩
    exact Seq.mem_of (zero_mem _) (Eq.symm (span_range_le.1 kπ.ge i))
  · simp only [← hc, ← map_mul]
    rw [← Seq.map_spanOn, hmem, hmem, ← hs]
    exact hf _ (.inr i) (by simpa) b

variable (R) in
theorem isBigCM_mvPowerSeries (σ : Type) [Finite σ] [Algebra (MvPowerSeries σ R) (MvPowerSeries σ B)]
    (h : algebraMap (MvPowerSeries σ R) (MvPowerSeries σ B) = MvPowerSeries.map (algebraMap R B)) :
    IsBigCM (MvPowerSeries σ R) (MvPowerSeries σ B) := by
  classical
  have := Fintype.ofFinite σ
  have := IsBigCM.isLocalRing R B
  have := IsBigCM.complete' R B
  have := isAdicComplete_comap_constantCoeff (σ := σ) ((maximalIdeal R).map (algebraMap R B))
  obtain ⟨n, y, hd, hy, hr⟩ := exists_system_of_parameters (R := R) bot_le
  have hp : Seq.Prim (maximalIdeal R) y := ⟨hy, by simpa using hr⟩
  have hf := (hp.isParam (by simpa using hd.ge.trans (ringKrullDim_quotient_le _))).full B
  have hI : (maximalIdeal (MvPowerSeries σ R)).map (algebraMap _ (MvPowerSeries σ B)) =
      ((maximalIdeal R).map (algebraMap R B)).comap MvPowerSeries.constantCoeff := by
    rw [h, maximalIdeal_mvPowerSeries, comap_constantCoeff, comap_constantCoeff, Ideal.map_sup, map_span_range,
      Ideal.map_map, Ideal.map_map]
    congr 2
    · exact RingHom.ext fun r => by simp
    · simp
  have hp' : Seq.Prim (maximalIdeal (MvPowerSeries σ R)) (Sum.elim MvPowerSeries.X fun i => MvPowerSeries.C (y i)) := by
    refine ⟨by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using hy, ?_⟩
    rw [maximalIdeal_mvPowerSeries, comap_constantCoeff, Set.Sum.elim_range, Ideal.span_union]
    exact sup_le ((hp.map _).2.trans (Ideal.radical_mono le_sup_right)) (le_sup_left.trans Ideal.le_radical)
  refine Seq.isBigCM_of_full hI (fun b hb => ?_) hp' ?_
  · rw [← Ideal.comap_radical]
    exact IsBigCM.pow_mem R _ (MvPowerSeries.isUnit_iff_constantCoeff.not.1 hb)
  rw [← hI] at this
  refine Seq.full_of_strict ((Seq.Blocks.last (t := Finset.univ.disjSum ∅) ?_).strict (Seq.fg_map _) (hp'.map _))
  rw [h]
  rintro s (i | i) hi (hs | hs) <;> simp [Finset.subset_iff] at hs
  · convert (show Seq.Reg (Seq.SubfamilySpan _ _) _ from X_pow_regular (R := B) 1 (s := s.toLeft) (i := i) (by simpa)) using 1
    · exact eq_of_forall_ge_iff fun J => by simp [Seq.spanOn_le_iff, hs]
    · simp
  · exact absurd (hs i) hi
  · convert (show Seq.Reg ((Seq.SubfamilySpan (fun i => algebraMap R B (y i)) s.toRight).comap MvPowerSeries.constantCoeff)
      (MvPowerSeries.C (σ := σ) (algebraMap R B (y i))) from fun b hb => hf s.toRight i (by simpa) _ (by simpa using hb)) using 1
    · exact eq_of_forall_ge_iff fun J => by simp [comap_constantCoeff, Seq.map_spanOn, Seq.spanOn_le_iff, span_range_le, hs, and_comm]
    · simp

theorem hasBigCM_of_equiv [HasBigCM R] {σ S : Type} [Finite σ] [CommRing S] [IsLocalRing S]
    (e : MvPowerSeries σ R ≃+* S) : HasBigCM S := by
  have := Fintype.ofFinite σ
  let f := MvPowerSeries.map (σ := σ) (algebraMap R (BigCohenMacaulayAlgebra R))
  let _ := f.toAlgebra
  have := isBigCM_mvPowerSeries R (BigCohenMacaulayAlgebra R) σ rfl
  let _ := (f.comp e.symm.toRingHom).toAlgebra
  exact ⟨MvPowerSeries σ (BigCohenMacaulayAlgebra R), inferInstance, inferInstance, isBigCM_quotient (MvPowerSeries σ (BigCohenMacaulayAlgebra R))
    ((isParam_X (R := R) σ).comp (e := Empty.elim) fun a => a.elim) e.toRingHom (.id _) e.surjective Function.surjective_id
    (fun r => congrArg f (e.symm_apply_apply r).symm) (by simp [Set.range_eq_empty]) (by ext; simp)⟩

end ArtinSoluble.CA
