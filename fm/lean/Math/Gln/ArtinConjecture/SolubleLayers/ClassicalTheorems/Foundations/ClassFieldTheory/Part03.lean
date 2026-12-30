import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part02
import Gln.ForMathlib.Compatibility.MemLp
namespace ComplementsTheory
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
set_option linter.unusedSectionVars false
namespace WeilGroupLocal
variable {k k' : Fld} {P : Ideal AlgebraicIntegers₂} {φ g : G} {n : ℤ}
lemma relIndex_eq_of_mul {Γ : Type} [Group Γ] {A B H : Subgroup Γ} (hA : A ≤ H)
    (h : ∀ x ∈ H, ∃ a ∈ A, a⁻¹ * x ∈ B) : B.relIndex H = B.relIndex A := by
  refine (Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE B hA)
    ⟨Function.Embedding.injective _, fun y => ?_⟩).symm
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a, ha, e⟩ := h x x.2
  exact ⟨QuotientGroup.mk ⟨a, ha⟩, QuotientGroup.eq.2 e⟩
lemma finiteIndex_gal (k : Fld) [FiniteDimensional ℚ k] : (Gal k).FiniteIndex :=
  haveI := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal k)
  Subgroup.finiteIndex_of_finite_quotient
variable [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field
lemma exists_residueCard_eq_pow (h : k ≤ k') (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : ∃ f : ℕ, 0 < f ∧ qq k' P = qq k P ^ f := by
  have := fin_res k' P
  let i := NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
  let _ : Algebra (𝓞 k ⧸ P.under (𝓞 k)) (𝓞 k' ⧸ P.under (𝓞 k')) :=
    (Ideal.quotientMap (P.under (𝓞 k')) i fun a ha => ha).toAlgebra
  exact ⟨_, Module.finrank_pos, Module.natCard_eq_pow_finrank⟩
lemma isDeg_sub (h : k ≤ k') {f : ℕ} (hf : qq k' P = qq k P ^ f) (hg : IsDeg k' P g n) :
    IsDeg k P g (f * n) := by
  obtain ⟨h1, a, b, rfl, e⟩ := hg
  refine ⟨Gal_anti h h1, f * a, f * b, by push_cast; ring, fun x => ?_⟩
  simpa only [hf, ← pow_mul] using e x
lemma localWeilGroup_le_of_le (h : k ≤ k') : WW k' P ≤ WW k P := fun g hg => by
  obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow h P
  exact mem_localWeilGroup_iff.2 ⟨_, isDeg_sub h hf (isDeg_deg hg)⟩
lemma deg_sub (h : k ≤ k') {f : ℕ} (hf : qq k' P = qq k P ^ f) (hg : g ∈ WW k' P) :
    deg k P g = f * deg k' P g := (isDeg_sub h hf (isDeg_deg hg)).deg_eq
lemma small_deg {f r : ℕ} (hf : qq k' P = qq k P ^ f) (hr : r < f) (hg : IsDeg k P g r)
    (hg' : g ∈ Gal k') : r = 0 := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  have := fin_res k' P
  let _ := Fintype.ofFinite (𝓞 k' ⧸ P.under (𝓞 k'))
  have h1 : Fintype.card (𝓞 k' ⧸ P.under (𝓞 k')) - 1 ∣ qq k P ^ r - 1 := by
    rw [← FiniteField.forall_pow_eq_one_iff]
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
    have h2 := (smul_mem_iff_of_Dec (pow_mem (loc_Dec (frob_loc hφ)) r) _).2
      (mem_inertia_of_mem_inertiaSubgroupOver ((isDeg_iff hφ).1 hg) (algebraMap _ AlgebraicIntegers₂ a))
    rw [zpow_natCast, smul_sub, mul_smul, smul_inv_smul, smul_alg hg', ← Ideal.Quotient.eq,
      frob_pow hφ, ← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub] at h2
    have h3 : x.val = x.val ^ qq k P ^ r := by rw [← ha, ← map_pow, Ideal.Quotient.eq]; exact h2
    have h4 : x ^ (qq k P ^ r - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have := one_lt_residueCard₅ k P; omega)), one_mul]
      exact Units.ext (by simpa using h3.symm)
    exact mul_right_cancel h4
  rw [← Nat.card_eq_fintype_card] at h1
  change qq k' P - 1 ∣ _ at h1
  have h2 := Nat.pow_lt_pow_right (one_lt_residueCard₅ k P) hr
  by_contra h0
  have h3 := Nat.one_lt_pow h0 (one_lt_residueCard₅ k P)
  have := Nat.le_of_dvd (by omega) h1
  omega
lemma localWeilGroup_eq_inf_gal (h : k ≤ k') : WW k' P = WW k P ⊓ Gal k' := by
  refine le_antisymm (le_inf (localWeilGroup_le_of_le h) (localWeilGroup_le_decomposition.trans loc_le)) fun g hg => ?_
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow h P
  obtain ⟨φ, hφ⟩ := ex_frob k' P
  have f0' : (0 : ℤ) < f := by exact_mod_cast f0
  set n := deg k P g
  have h1 := (isDeg_sub h hf (isDeg_deg (zpow_mem (frobenius_mem_localWeilGroup hφ) (n / f)))).inv.mul (isDeg_deg hg.1)
  have h2 : (φ ^ (n / f))⁻¹ * g ∈ Gal k' := (Gal k').mul_mem (inv_mem (zpow_mem hφ.1 _)) hg.2
  rw [deg_zpow (frobenius_mem_localWeilGroup hφ), deg_frob hφ, mul_one,
    show -(f * (n / f)) + deg k P g = ((n % f).toNat : ℤ) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ f0'.ne'), Int.emod_def]; ring] at h1
  rw [small_deg hf (by have := Int.emod_lt_of_pos n f0'; omega) h1 h2] at h1
  exact mem_localWeilGroup_iff.2 ⟨_, (isDeg_iff hφ).2 ⟨mem_inertia_of_mem_inertiaSubgroupOver (isDeg_zero.1 h1), h2⟩⟩
lemma localWeilGroup_relIndex_eq_mul (h : k ≤ k') {f : ℕ} (f0 : 0 < f) (hf : qq k' P = qq k P ^ f) :
    (WW k' P).relIndex (WW k P) = (InertiaSubgroupOver k' P).relIndex (InertiaSubgroupOver k P) * f := by
  have : NeZero f := ⟨f0.ne'⟩
  let ψ : WW k P →* Multiplicative (ZMod f) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod f))).comp (localWeilDegreeHom k P)
  have hψ : ∀ w, w ∈ ψ.ker ↔ (f : ℤ) ∣ deg k P w := fun w =>
    ZMod.intCast_zmod_eq_zero_iff_dvd (deg k P w) f
  have hs : Function.Surjective ψ := fun y => by
    obtain ⟨φ, hφ⟩ := ex_frob k P
    obtain ⟨n, e⟩ := ZMod.intCast_surjective y.toAdd
    refine ⟨⟨_, zpow_mem (frobenius_mem_localWeilGroup hφ) n⟩, ?_⟩
    change Multiplicative.ofAdd ((deg k P (φ ^ n) : ℤ) : ZMod f) = y
    rw [deg_zpow (frobenius_mem_localWeilGroup hφ), deg_frob hφ, mul_one, e]; rfl
  have h1 : ψ.ker.index = f := by
    rw [Subgroup.index_ker, ψ.range_eq_top_of_surjective hs]; simp
  have h2 : (WW k' P).subgroupOf (WW k P) ≤ ψ.ker := fun w hw => (hψ w).2 ⟨_, deg_sub h hf hw⟩
  have h3 : InertiaSubgroupOver k' P = WW k' P ⊓ InertiaSubgroupOver k P := by
    rw [localWeilGroup_eq_inf_gal h, inf_right_comm, inf_eq_right.2 inertiaSubgroupOver_le_localWeilGroup, InertiaSubgroupOver, InertiaSubgroupOver, inf_assoc,
      inf_eq_right.2 (Gal_anti h)]
  rw [Subgroup.relIndex, ← Subgroup.relIndex_mul_index h2, h1, h3, Subgroup.inf_relIndex_right,
    ← Subgroup.relIndex_subgroupOf (inertiaSubgroupOver_le_localWeilGroup (k := k) (P := P))]
  congr 1
  refine relIndex_eq_of_mul (fun w hw => (hψ w).2 (by rw [deg_eq_zero_of_mem_inertiaSubgroupOver (g := w) hw]; simp)) fun w hw => ?_
  obtain ⟨c, hc⟩ := (hψ w).1 hw
  obtain ⟨φ, hφ⟩ := ex_frob k' P
  have hz := zpow_mem (frobenius_mem_localWeilGroup hφ) c
  refine ⟨w * ⟨_, localWeilGroup_le_of_le h hz⟩⁻¹, ?_, by simpa [Subgroup.mem_subgroupOf] using hz⟩
  refine (deg_eq_zero (g := w * (φ ^ c)⁻¹) (mul_mem w.2 (inv_mem (localWeilGroup_le_of_le h hz)))).1 ?_
  rw [deg_mul w.2 (inv_mem (localWeilGroup_le_of_le h hz)), deg_inv (localWeilGroup_le_of_le h hz), deg_sub h hf hz,
    deg_zpow (frobenius_mem_localWeilGroup hφ), deg_frob hφ, hc]; ring
section
variable (K N : Type) [Field K] [Field N] [NumberField K] [NumberField N] [Algebra K N]
  [Algebra K Qb] [Algebra N Qb] [IsScalarTower K N Qb]
lemma ram_eq (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (GaloisAlgebraFixingSubgroup N).relIndex (Ine P ⊓ GaloisAlgebraFixingSubgroup K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let M := IntermediateField.normalClosure K N Qb
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := NumberField.mk
  have : IsGalois K M :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal K N Qb }
  have : IsGalois N M := IsGalois.tower_top_of_isGalois K N M
  have : (P.under (𝓞 M)).LiesOver (P.under (𝓞 N)) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
  have t1 := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have p1 := Ideal.ramificationIdx_pos (R := 𝓞 N) (P.under (𝓞 M))
  have k1 := Subgroup.relIndex_inf_mul_relIndex (GaloisAlgebraFixingSubgroup M) (GaloisAlgebraFixingSubgroup N) (Ine P ⊓ GaloisAlgebraFixingSubgroup K)
  rw [inf_eq_left.2 (galoisAlgebraFixingSubgroup_le N M), inf_left_comm, inf_eq_left.2 (galoisAlgebraFixingSubgroup_le K N), ← (cards K M P).1,
    ← (cards N M P).1, t1, mul_comm] at k1
  exact (Nat.eq_of_mul_eq_mul_right p1 k1).symm
end
lemma idx {F K : TotallyRealFieldSetting.TotallyRealField₂} (h : F ≤ K) (w : TotallyRealFieldSetting.FinitePlaceOf K) :
    (InertiaSubgroupOver K.K (pt K w).P).relIndex (InertiaSubgroupOver F.K (pt K w).P) = TotallyRealFieldSetting.eIdx h w ∧
    (WW K.K (pt K w).P).relIndex (WW F.K (pt K w).P) = TotallyRealFieldSetting.deg h (.inl w) := by
  have := (pt K w).max
  have := K.fd
  have := F.fd
  have ov : (pt K w).P.under (𝓞 K.K) = w.asIdeal := (pt K w).ov
  have e1 : (InertiaSubgroupOver K.K (pt K w).P).relIndex (InertiaSubgroupOver F.K (pt K w).P) = TotallyRealFieldSetting.eIdx h w := by
    let _ := (TotallyRealFieldSetting.incl h).toAlgebra
    have : IsScalarTower F.K K.K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : w.asIdeal.LiesOver (TotallyRealFieldSetting.belowF h w).asIdeal := ⟨rfl⟩
    have := w.isPrime
    rw [TotallyRealFieldSetting.GlobalRamificationIndex.eIdx_eq, Ideal.ramificationIdx'_eq_ramificationIdx _ _ (TotallyRealFieldSetting.belowF h w).ne_bot, ← ov,
      ram_eq, algebraFixingSubgroup_eq_galois, algebraFixingSubgroup_eq_galois, ← Subgroup.inf_relIndex_right (Gal K.K), InertiaSubgroupOver, InertiaSubgroupOver, inf_left_comm,
      inf_eq_left.2 (Gal_anti h)]
  refine ⟨e1, ?_⟩
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow (k := F.K) (k' := K.K) h (pt K w).P
  rw [localWeilGroup_relIndex_eq_mul h f0 hf, e1]
  change _ = _ * Nat.log _ _
  have a1 : TotallyRealFieldSetting.finitePlaceAbsNorm w = qq K.K (pt K w).P := by rw [qq, ov]; rfl
  have a2 : TotallyRealFieldSetting.finitePlaceAbsNorm (TotallyRealFieldSetting.belowF h w) = qq F.K (pt K w).P := by
    have : (pt K w).P.under (𝓞 F.K) = (TotallyRealFieldSetting.belowF h w).asIdeal := by
      ext a
      change _ ↔ NumberField.RingOfIntegers.mapRingHom (TotallyRealFieldSetting.incl h) a ∈ w.asIdeal
      rw [← ov]; rfl
    rw [qq, this]; rfl
  rw [a1, a2, hf, Nat.log_pow (one_lt_residueCard₅ _ _)]
theorem weil : T.Weil where
  mem x g := haveI := x.fd; haveI := x.max; mem_localWeilGroup_iff
  uniq x g n h := haveI := x.fd; haveI := x.max; h.deg_eq
  le x := haveI := x.fd; haveI := x.max; ⟨inertiaSubgroupOver_le_localWeilGroup, localWeilGroup_le_decomposition⟩
  mul x a ha b hb := haveI := x.fd; haveI := x.max; deg_mul ha hb
  ker x a ha := haveI := x.fd; haveI := x.max; ⟨deg_eq_zero ha, deg_eq_one ha⟩
  phi x := by
    have := x.fd; have := x.max
    have h := frob_Phi x.k x.P
    have h1 : Phi x.k x.P ∈ x.W := by simpa using frobenius_mem_localWeilGroup h
    refine ⟨h1, ?_, one_lt_residueCard₅ _ _, by rw [← x.ov]; rfl⟩
    have := deg_inv h1; rw [deg_frob h] at this; omega
  dense x N hN d hd := haveI := x.fd; haveI := x.max; localWeilGroup_dense_in_decomposition N hd
  conj x s g hs := by
    have := x.fd; have := x.max
    have : (s • x.P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G AlgebraicIntegers₂ s)
    refine ⟨by simp only [mem_localWeilGroup_iff, isDeg_smul hs], ?_⟩
    unfold deg; congr 1; funext n; exact propext (isDeg_smul hs)
  sub x y h := by
    obtain ⟨k, fd, v, P, hP, ho⟩ := x
    obtain ⟨k', fd', v', P', hP', ho'⟩ := y
    obtain ⟨h, rfl⟩ : k ≤ k' ∧ P = P' := h
    obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow h P
    refine ⟨localWeilGroup_eq_inf_gal h, f, f0, hf, fun g hg => deg_sub h hf hg, ?_, localWeilGroup_relIndex_eq_mul h f0 hf⟩
    have := finiteIndex_gal k'
    change ((WW k' P).subgroupOf (WW k P)).FiniteIndex
    rw [localWeilGroup_eq_inf_gal h, Subgroup.inf_subgroupOf_left]; infer_instance
  idx := idx
  mv x y _ ho := by
    have := x.max; have := y.max
    exact Classical.epsilon_spec (p := fun s => s ∈ Gal x.k ∧ y.P = s • x.P)
      (trans_primes x.k x.P y.P (x.ov.trans ho.symm))
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
abbrev AdicCompletionAt (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletion K
lemma val_alg (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    Valued.v (algebraMap K (AdicCompletionAt v) a) = v.valuation K a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
lemma cont_val (v : HeightOneSpectrum (𝓞 K)) : Continuous (Valued.v : AdicCompletionAt v → ℤᵐ⁰) :=
  Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)
def Ov (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.asIdeal.comap (RingOfIntegers.mapRingHom c) = v.asIdeal
def IsCompletionExtension (c : K →+* L) {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} (f : AdicCompletionAt v →+* AdicCompletionAt w) :
    Prop := Continuous f ∧ ∀ a, f (algebraMap K _ a) = algebraMap L _ (c a)
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
lemma Ov.val (h : Ov c v w) : ∃ e : ℕ, e ≠ 0 ∧ ∀ a, w.valuation L (c a) = v.valuation K a ^ e := by
  let _ := c.toAlgebra
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot,
    fun a => (HeightOneSpectrum.valuation_liesOver L v w a).symm⟩
lemma dense_ext {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : AdicCompletionAt v → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a : K, f (algebraMap K _ a) = g (algebraMap K _ a)) (x) : f x = g x :=
  (HeightOneSpectrum.denseRange_algebraMap K v).induction_on x (isClosed_eq hf hg) h
lemma IsCompletionExtension.uniq {f g : AdicCompletionAt v →+* AdicCompletionAt w} (hf : IsCompletionExtension c f) (hg : IsCompletionExtension c g) : f = g :=
  RingHom.ext (dense_ext hf.1 hg.1 fun a => by rw [hf.2, hg.2])
lemma Ov.ex (h : Ov c v w) : ∃ f : AdicCompletionAt v →+* AdicCompletionAt w, IsCompletionExtension c f := by
  obtain ⟨e, he, h⟩ := h.val
  let f : WithVal (v.valuation K) →+* AdicCompletionAt w :=
    ((algebraMap L _).comp c).comp (WithVal.equiv _).toRingHom
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f fun s hs => ?_
    rw [map_zero] at hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    have hc0 : Continuous (Valued.v : WithVal (v.valuation K) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective K))
    have hc : Continuous fun x : WithVal (v.valuation K) => Valued.v (x ^ e) :=
      hc0.comp (continuous_pow e)
    have := (hc.tendsto' 0 0 (by simp [he]))
      (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    refine ((val_alg w _).trans (h _)).trans_lt ?_
    rw [← map_pow]; exact hx
  exact ⟨(UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom,
    UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v),
    fun e => UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e)⟩
lemma IsCompletionExtension.val {f : AdicCompletionAt v →+* AdicCompletionAt w} (hf : IsCompletionExtension c f) (h : Ov c v w) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ a, Valued.v (f a) = Valued.v a ^ e := by
  obtain ⟨e, he, h⟩ := h.val
  refine ⟨e, he, fun a => ?_⟩
  rw [← map_pow]
  exact dense_ext ((cont_val w).comp hf.1) ((cont_val v).comp (continuous_pow e))
    (fun a => by simp only [Function.comp, hf.2, map_pow, val_alg, h]) a
lemma IsCompletionExtension.comp {M : Type} [Field M] [NumberField M] {u : HeightOneSpectrum (𝓞 M)} {d : L →+* M}
    {f : AdicCompletionAt v →+* AdicCompletionAt w} {g : AdicCompletionAt w →+* AdicCompletionAt u} (hg : IsCompletionExtension d g) (hf : IsCompletionExtension c f) : IsCompletionExtension (d.comp c) (g.comp f) :=
  ⟨hg.1.comp hf.1, fun a => by simp [hf.2, hg.2]⟩
lemma ex_id : IsCompletionExtension (RingHom.id K) (RingHom.id (AdicCompletionAt v)) := ⟨continuous_id, fun _ => rfl⟩
lemma Ov.equiv {σ : K ≃+* L} (h : Ov σ.toRingHom v w) : ∃ f : AdicCompletionAt v ≃+* AdicCompletionAt w, IsCompletionExtension σ.toRingHom f.toRingHom := by
  have h' : Ov σ.symm.toRingHom w v := by
    rw [Ov, ← h, Ideal.comap_comap]
    convert Ideal.comap_id _
    ext a; simp
  obtain ⟨f, hf⟩ := h.ex
  obtain ⟨g, hg⟩ := h'.ex
  exact ⟨RingEquiv.ofRingHom f g (IsCompletionExtension.uniq (by simpa using hf.comp hg) ex_id)
    (IsCompletionExtension.uniq (by simpa using hg.comp hf) ex_id), hf⟩
local instance proper (v : HeightOneSpectrum (𝓞 K)) : ProperSpace (AdicCompletionAt v) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
    Nat.finite_of_card_ne_zero (by
      change Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ≠ 0
      rw [card_res v, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.F.proper
lemma compact_O (v : HeightOneSpectrum (𝓞 K)) : IsCompact {x : AdicCompletionAt v | Valued.v x ≤ 1} := by
  convert isCompact_closedBall (0 : AdicCompletionAt v) 1 using 1
  ext x; simp
lemma open_le (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsOpen {x : AdicCompletionAt v | Valued.v x ≤ exp n} :=
  (WithZeroTopology.isOpen_iff.2 (.inr ⟨exp n, exp_ne_zero, Set.Iio_subset_Iic_self⟩) :
    IsOpen (Set.Iic (exp n : ℤᵐ⁰))).preimage (cont_val v)
lemma closed_le (v : HeightOneSpectrum (𝓞 K)) (γ : ℤᵐ⁰) : IsClosed {x : AdicCompletionAt v | Valued.v x ≤ γ} :=
  isClosed_le (cont_val v) continuous_const
lemma small (v : HeightOneSpectrum (𝓞 K)) {s : Set (AdicCompletionAt v)} (hs : s ∈ 𝓝 0) :
    ∃ n : ℤ, ∀ x, Valued.v x ≤ exp n → x ∈ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  have h0 : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : ℤᵐ⁰) ≠ 0 := by simp
  refine ⟨log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : ℤᵐ⁰) - 1, fun x hx => hγ ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine hx.trans_lt ?_
  conv_rhs => rw [← exp_log h0]
  rw [exp_lt_exp]; omega
def od (a : (AdicCompletionAt v)ˣ) : ℤ := -log (Valued.v (a : AdicCompletionAt v))
lemma v_ne (a : (AdicCompletionAt v)ˣ) : Valued.v (a : AdicCompletionAt v) ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
lemma valued_eq_exp_neg_ord (a : (AdicCompletionAt v)ˣ) : Valued.v (a : AdicCompletionAt v) = exp (-od a) := by rw [od, neg_neg, exp_log (v_ne a)]
lemma localOrd_mul (a b : (AdicCompletionAt v)ˣ) : od (a * b) = od a + od b := by
  simp only [od, Units.val_mul, map_mul, log_mul (v_ne a) (v_ne b)]; ring
lemma localOrd_zpow (a : (AdicCompletionAt v)ˣ) (n : ℤ) : od (a ^ n) = n * od a := by
  simp [od, log_zpow]
lemma localOrd_eq_iff {a : (AdicCompletionAt v)ˣ} {n : ℤ} : od a = n ↔ Valued.v (a : AdicCompletionAt v) = exp (-n) := by
  rw [valued_eq_exp_neg_ord, exp_inj, neg_inj]
lemma ex_pi (v : HeightOneSpectrum (𝓞 K)) : ∃ π : (AdicCompletionAt v)ˣ, od π = 1 := by
  obtain ⟨p, hp⟩ := exists_unif v
  exact ⟨Units.mk0 p (by rintro rfl; exact exp_ne_zero (hp.symm.trans (map_zero _))), localOrd_eq_iff.2 hp⟩
def LocalUnitGroup (v : HeightOneSpectrum (𝓞 K)) : Subgroup (AdicCompletionAt v)ˣ where
  carrier := {a | od a = 0}
  one_mem' := by simp [od]
  mul_mem' {a b} ha hb := by simp_all [localOrd_mul]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, ← zpow_neg_one, localOrd_zpow, ha, mul_zero]
lemma mem_localUnitGroup_iff_ord {a : (AdicCompletionAt v)ˣ} : a ∈ LocalUnitGroup v ↔ od a = 0 := Iff.rfl
lemma mem_localUnitGroup_iff_valued {a : (AdicCompletionAt v)ˣ} : a ∈ LocalUnitGroup v ↔ Valued.v (a : AdicCompletionAt v) = 1 := by rw [mem_localUnitGroup_iff_ord, localOrd_eq_iff]; rfl
lemma isOpen_localUnitGroup (v : HeightOneSpectrum (𝓞 K)) : IsOpen (LocalUnitGroup v : Set (AdicCompletionAt v)ˣ) := by
  have : (LocalUnitGroup v : Set (AdicCompletionAt v)ˣ) = (fun a : (AdicCompletionAt v)ˣ => Valued.v (a : AdicCompletionAt v)) ⁻¹' {1} := Set.ext fun _ => mem_localUnitGroup_iff_valued
  rw [this]
  exact (WithZeroTopology.isOpen_iff.2 (.inl (by simp))).preimage ((cont_val v).comp Units.continuous_val)
lemma isCompact_localUnitGroup (v : HeightOneSpectrum (𝓞 K)) : IsCompact (LocalUnitGroup v : Set (AdicCompletionAt v)ˣ) := by
  rw [Units.isEmbedding_val₀.isCompact_iff]
  refine (compact_O v).of_isClosed_subset ?_ (by rintro _ ⟨a, ha, rfl⟩; exact (mem_localUnitGroup_iff_valued.1 ha).le)
  convert isClosed_eq (cont_val v) (continuous_const (y := 1)) using 1
  ext x
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact mem_localUnitGroup_iff_valued.1 ha,
    fun h => ⟨Units.mk0 x (by rintro rfl; simp at h), mem_localUnitGroup_iff_valued.2 h, rfl⟩⟩
lemma split {π : (AdicCompletionAt v)ˣ} (h : od π = 1) (a : (AdicCompletionAt v)ˣ) : a * π ^ (-od a) ∈ LocalUnitGroup v := by
  rw [mem_localUnitGroup_iff_ord, localOrd_mul, localOrd_zpow, h]; ring
lemma finiteIndex_of_isOpen_of_uniformizer_mem {U : Subgroup (AdicCompletionAt v)ˣ} (hU : IsOpen (U : Set (AdicCompletionAt v)ˣ)) {π : (AdicCompletionAt v)ˣ} (h : od π = 1)
    (hp : π ∈ U) : U.FiniteIndex := by
  have := QuotientGroup.discreteTopology hU
  have h1 := ((isCompact_localUnitGroup v).image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  have : Finite ((AdicCompletionAt v)ˣ ⧸ U) := Set.finite_univ_iff.1 (h1.subset fun y _ => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨_, split h a, QuotientGroup.mk_mul_of_mem _ (zpow_mem hp _)⟩)
  exact Subgroup.finiteIndex_of_finite_quotient
lemma exists_isOpen_finiteIndex_inf_localUnitGroup_le {V : Subgroup (AdicCompletionAt v)ˣ} (hV : IsOpen (V : Set (AdicCompletionAt v)ˣ)) :
    ∃ U : Subgroup (AdicCompletionAt v)ˣ, IsOpen (U : Set (AdicCompletionAt v)ˣ) ∧ U.FiniteIndex ∧ ∀ a ∈ U, a ∈ LocalUnitGroup v → a ∈ V := by
  obtain ⟨π, hπ⟩ := ex_pi v
  have ho := Subgroup.isOpen_mono (le_sup_left : V ⊓ LocalUnitGroup v ≤ V ⊓ LocalUnitGroup v ⊔ Subgroup.zpowers π)
    (hV.inter (isOpen_localUnitGroup v))
  refine ⟨_, ho, finiteIndex_of_isOpen_of_uniformizer_mem ho hπ (Subgroup.mem_sup_right (Subgroup.mem_zpowers π)), fun a ha h0 => ?_⟩
  obtain ⟨b, hb, _, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
  rw [mem_localUnitGroup_iff_ord, localOrd_mul, localOrd_zpow, hπ, mem_localUnitGroup_iff_ord.1 hb.2, zero_add, mul_one] at h0
  simpa [h0] using hb.1
def HigherUnitGroup (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : Subgroup (AdicCompletionAt v)ˣ where
  carrier := {a | Valued.v (a : AdicCompletionAt v) = 1 ∧ Valued.v ((a : AdicCompletionAt v) - 1) ≤ exp n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by
    rw [show ((a * b : (AdicCompletionAt v)ˣ) : AdicCompletionAt v) - 1 = a * (b - 1) + (a - 1) by push_cast; ring]
    exact Valuation.map_add_le _ (by rw [map_mul, ha.1, one_mul]; exact hb.2) ha.2⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], by
    rw [show ((a⁻¹ : (AdicCompletionAt v)ˣ) : AdicCompletionAt v) - 1 = -(a⁻¹ * (a - 1)) by simp [mul_sub]]
    simpa [ha.1] using ha.2⟩
lemma isOpen_higherUnitGroup (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsOpen (HigherUnitGroup v n : Set (AdicCompletionAt v)ˣ) := by
  have := (isOpen_localUnitGroup v).inter ((open_le v n).preimage (Units.continuous_val.sub (continuous_const (y := 1))))
  convert this using 1
  exact Set.ext fun a => and_congr_left' mem_localUnitGroup_iff_valued.symm
lemma exists_higherUnitGroup_subset {s : Set (AdicCompletionAt v)ˣ} (hs : s ∈ 𝓝 1) : ∃ n, (HigherUnitGroup v n : Set (AdicCompletionAt v)ˣ) ⊆ s := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, h⟩ := hs
  obtain ⟨n, hn⟩ := small v (((continuous_add_const (1 : AdicCompletionAt v)).tendsto' 0 1 (by simp)) ht)
  exact ⟨n, fun a ha => h (by simpa using hn _ ha.2)⟩
end abs
lemma no_small {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ 2 ^ k - 1‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z ^ 2 ^ (k + 1) - 1 = (z ^ 2 ^ k - 1) * (2 + (z ^ 2 ^ k - 1)) := by rw [pow_succ, pow_mul]; ring
      have h1 : 2 - ‖z ^ 2 ^ k - 1‖ ≤ ‖2 + (z ^ 2 ^ k - 1)‖ := by
        simpa using norm_sub_norm_le (2 : ℂ) (-(z ^ 2 ^ k - 1))
      rw [e, norm_mul, pow_succ]
      nlinarith [h (2 ^ k), norm_nonneg (z ^ 2 ^ k - 1)]
  by_contra hz
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ hp] at hk
  linarith [key k, h (2 ^ k)]
end F
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
local instance finiteDimensional_place_field (x : Pt) : FiniteDimensional ℚ x.k := x.fd
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.F.finiteDimensional_place_field
local instance isMaximal_place_prime (x : Pt) : x.P.IsMaximal := x.max
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.F.isMaximal_place_prime
section ab
variable {H : Subgroup G}
lemma toAb_mul (a b : H) : toAb (a * b) = toAb a * toAb b := rfl
lemma toAb_inv (a : H) : toAb a⁻¹ = (toAb a)⁻¹ := rfl
lemma toAb_one : toAb (1 : H) = 1 := rfl
lemma toAb_zpow (a : H) (n : ℤ) : toAb (a ^ n) = toAb a ^ n := QuotientGroup.mk_zpow _ _ _
lemma toAb_surj (a : Ab H) : ∃ g, a = toAb g := (QuotientGroup.mk_surjective a).imp fun _ h => h.symm
lemma toAb_eq {a b : H} : toAb a = toAb b ↔ a⁻¹ * b ∈ (commutator H).topologicalClosure :=
  QuotientGroup.eq
lemma toAb_comm (a b : H) : toAb (a * b * a⁻¹ * b⁻¹) = 1 := by
  simp only [toAb_mul, toAb_inv]; rw [mul_comm (toAb a)]; group
lemma mem_of_toAb {V : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (hN : H ⊓ Gal N ≤ V)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ V) {a b : H} (h : toAb a = toAb b) :
    (a : G)⁻¹ * b ∈ V := by
  have ho : IsOpen (V.subgroupOf H : Set H) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf H)
    (fun g hg => hN ⟨g.2, hg⟩) ((isOpen_Gal N).preimage continuous_subtype_val)
  exact Subgroup.topologicalClosure_minimal (t := V.subgroupOf H) _
    (Subgroup.commutator_le.2 fun a _ b _ => hc a a.2 b b.2) (Subgroup.isClosed_of_isOpen _ ho) (toAb_eq.1 h)
lemma sep {g : H} (hg : toAb g ≠ 1) : ∃ (V : Subgroup G) (N : Fld), FiniteDimensional ℚ N ∧ V ≤ H ∧
    H ⊓ Gal N ≤ V ∧ (∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ V) ∧ (g : G) ∉ V := by
  let C := (commutator H).topologicalClosure
  have h1 : g ∉ C := fun h => hg ((QuotientGroup.eq_one_iff _).2 h)
  have h2 : (C : Set H)ᶜ ∈ 𝓝 g := (Subgroup.isClosed_topologicalClosure _).isOpen_compl.mem_nhds h1
  rw [nhds_subtype_eq_comap, mem_comap] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    ((continuous_const_mul (g : G)).tendsto' 1 g (mul_one _) ht)
  refine ⟨(C ⊔ (Gal N).subgroupOf H).map H.subtype, N, hN, Subgroup.map_subtype_le _,
    fun a ha => ⟨⟨a, ha.1⟩, Subgroup.mem_sup_right ha.2, rfl⟩, fun a ha b hb =>
    ⟨_, Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).1 (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩)), rfl⟩, ?_⟩
  rintro ⟨g', h, e⟩
  obtain rfl : g' = g := Subtype.ext e
  obtain ⟨c, hc, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 h
  exact h2 (a := c) (by simpa using h3 (inv_mem hn : (n : G)⁻¹ ∈ Gal N)) hc
lemma exists_fld' {V : Subgroup G} {k N : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ N]
    (hH : H ≤ Gal k) (hV : V ≤ H) (hN : H ⊓ Gal N ≤ V) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ k ≤ L ∧ V ≤ Gal L ∧ ∀ D : Subgroup G, V ≤ D → D ⊓ Gal k ≤ H →
      D ⊓ Gal L ≤ V := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal (k ⊔ N)
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  have hk : Gal M ≤ Gal k := Gal_anti (le_sup_left.trans le)
  obtain ⟨L, hL, e⟩ := fld_of_sub (V ⊔ Gal M) hM le_sup_right
  refine ⟨L, hL, fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (sup_le (hV.trans hH) hk (e.le hg)) x hx,
    e ▸ le_sup_left, fun D h1 h2 g hg => ?_⟩
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hg.2)
  exact mul_mem ha (hN ⟨h2 ⟨(mul_mem_cancel_left (h1 ha)).1 hg.1, hk hn⟩, Gal_anti (le_sup_right.trans le) hn⟩)
end ab
variable {x y : Pt}
lemma ab_D (h : x.FieldWithPlaceLe y) : y.D = x.D ⊓ Gal y.k := by
  rw [Pt.D, Pt.D, TC9.loc, TC9.loc, h.2, inf_assoc, inf_eq_right.2 (Gal_anti h.1)]
lemma exists_pt (x : Pt) {V : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (hV : V ≤ x.D)
    (hN : x.D ⊓ Gal N ≤ V) : ∃ y, x.FieldWithPlaceLe y ∧ y.D = V := by
  obtain ⟨L, hL, h1, h2, h3⟩ := exists_fld' loc_le hV hN
  exact ⟨ptP L hL x.P x.max, ⟨h1, rfl⟩, le_antisymm (h3 _ (hV.trans inf_le_left) le_rfl)
    (le_inf (hV.trans inf_le_left) h2)⟩
lemma exists_abelian_not_mem_of_toAb_ne_one {g : x.D} (hg : toAb g ≠ 1) : ∃ y, x.IsAbelianLocalExtension y ∧ (g : G) ∉ y.D := by
  obtain ⟨V, N, _, h1, h2, h3, h4⟩ := sep hg
  obtain ⟨y, hy, rfl⟩ := exists_pt x h1 h2
  exact ⟨y, ⟨hy, h3⟩, h4⟩
lemma ab_mem (h : x.IsAbelianLocalExtension y) {a b : x.D} (e : toAb a = toAb b) : (a : G)⁻¹ * b ∈ y.D :=
  mem_of_toAb (ab_D h.1).ge h.2 e
lemma ab_self (x : Pt) : x.IsAbelianLocalExtension x := ⟨⟨le_rfl, rfl⟩, fun _ ha _ hb =>
  mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩
lemma ab_sup {y' : Pt} (h : x.IsAbelianLocalExtension y) (h' : x.IsAbelianLocalExtension y') : ∃ z, x.IsAbelianLocalExtension z ∧ z.D ≤ y.D ∧ z.D ≤ y'.D := by
  have e : ∀ g, g ∈ (ptP (y.k ⊔ y'.k) inferInstance x.P x.max).D ↔ g ∈ y.D ∧ g ∈ y'.D := fun g => by
    change g ∈ Dec x.P ∧ g ∈ Gal (y.k ⊔ y'.k) ↔ (g ∈ Dec y.P ∧ _) ∧ g ∈ Dec y'.P ∧ _
    rw [mem_Gal_sup, ← h.1.2, ← h'.1.2]; tauto
  exact ⟨ptP (y.k ⊔ y'.k) inferInstance x.P x.max, ⟨⟨h.1.1.trans le_sup_left, rfl⟩, fun a ha b hb => (e _).2 ⟨h.2 a ha b hb, h'.2 a ha b hb⟩⟩,
    fun g hg => ((e g).1 hg).1, fun g hg => ((e g).1 hg).2⟩
lemma q_mem (x : Pt) : (x.q : AlgebraicIntegers₂) ∈ x.P := by
  rw [← nat_mem_under x.k, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  have := fin_res x.k x.P
  let _ := Fintype.ofFinite (𝓞 x.k ⧸ x.P.under (𝓞 x.k))
  rw [Pt.q, ClassFieldAuxiliary.qq, Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero _
lemma exists_unr (x : Pt) {N : ℕ} (hN : N ≠ 0) : ∃ y, x.FieldWithPlaceLe y ∧ InertiaSubgroupOver x.k x.P ≤ y.D ∧
    ∀ w ∈ x.W, w ∈ y.D → (N : ℤ) ∣ deg x.k x.P w := by
  have hq : 1 < x.q := one_lt_residueCard₅ _ _
  have hr : 0 < x.q ^ N - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hN hq)
  have : NeZero (x.q ^ N - 1) := ⟨hr.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (x.q ^ N - 1)
  let ζ : AlgebraicIntegers₂ := ⟨z, hz.isIntegral hr⟩
  have h1 : ζ ^ (x.q ^ N - 1) = 1 := RingOfIntegers.ext hz.pow_eq_one
  have hP : ((x.q ^ N - 1 : ℕ) : AlgebraicIntegers₂) ∉ x.P := fun h => x.max.ne_top (by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one] at h
    rw [Ideal.eq_top_iff_one]
    simpa using x.P.sub_mem (x.P.pow_mem_of_mem (q_mem x) N (Nat.pos_of_ne_zero hN)) h)
  have hI : ∀ g ∈ InertiaSubgroupOver x.k x.P, g z = z := fun g hg =>
    congrArg (fun t : AlgebraicIntegers₂ => (t : Qb)) (inertia_smul_rootOfUnity hP h1 hg.1)
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  have hF : ∀ j : ℕ, (φ ^ j) z = z ^ x.q ^ j := fun j => by
    refine congrArg (fun t : AlgebraicIntegers₂ => (t : Qb)) (kummer_eq (y' := φ ^ j • ζ) (y := ζ ^ x.q ^ j) hP
      (fun h => x.max.ne_top ?_) (by rw [← smul_pow', h1, smul_one, pow_right_comm, h1, one_pow])
      (Ideal.Quotient.eq.1 (frob_pow hφ j ζ)))
    rw [Ideal.eq_top_iff_one, ← one_pow (x.q ^ j), ← h1, pow_right_comm]
    exact x.P.pow_mem_of_mem h _ hr
  have := fd_adjoin z
  refine ⟨ptP (x.k ⊔ IntermediateField.adjoin ℚ {z}) inferInstance x.P x.max, ⟨le_sup_left, rfl⟩,
    fun g hg => ⟨Ine_le_Dec _ hg.1, mem_Gal_sup.2 ⟨hg.2, mem_Gal_adjoin.2 (hI g hg)⟩⟩, fun w hw h => ?_⟩
  let S := MulAction.stabilizer G z
  have a1 : φ ^ deg x.k x.P w ∈ S := by
    have := mul_mem (show w ∈ S from mem_Gal_adjoin.1 (mem_Gal_sup.1 h.2).2)
      (inv_mem (show _ ∈ S from hI _ (frob_dec hφ hw)))
    simpa using this
  have a2 : φ ^ (N : ℤ) ∈ S := by
    rw [zpow_natCast]; change (φ ^ N) z = z
    rw [hF, ← Nat.sub_add_cancel (Nat.one_le_pow N _ (by omega : 0 < x.q)), pow_succ, hz.pow_eq_one, one_mul]
  have hN' : (0 : ℤ) < N := by omega
  obtain ⟨r, hr'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (deg x.k x.P w) hN'.ne')
  have a3 : φ ^ r ∈ S := by
    rw [← zpow_natCast, ← hr', Int.emod_def, zpow_sub, zpow_mul]
    exact mul_mem a1 (inv_mem (zpow_mem a2 _))
  have a4 : z ^ (x.q ^ r - 1) = 1 := by
    refine mul_right_cancel₀ (hz.ne_zero hr.ne') ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow r _ (by omega)), ← hF, one_mul]; exact a3
  have a5 : r < N := by have := Int.emod_lt_of_pos (deg x.k x.P w) hN'; omega
  have a6 := Nat.eq_zero_of_dvd_of_lt (hz.dvd_of_pow_eq_one _ a4)
    (Nat.sub_lt_sub_right (Nat.one_le_pow r _ (by omega)) (Nat.pow_lt_pow_right hq a5))
  have a7 : r = 0 := by_contra fun h => by have := Nat.one_lt_pow h hq; omega
  exact Int.dvd_of_emod_eq_zero (by rw [hr', a7]; rfl)
def inc (h : x.k ≤ y.k) : x.k →+* y.k := (IntermediateField.inclusion h).toRingHom
lemma isExt_iff (h : x.k ≤ y.k) {f} : x.IsExt y f ↔ IsCompletionExtension (inc h) f :=
  and_congr_right' ⟨fun H a => H a _ rfl, fun H a b e => by
    rw [H, show inc h a = b from Subtype.ext e]⟩
lemma liesOver_of_smul_prime (c : x.k →+* y.k) (s : G) (hc : ∀ a, (c a : Qb) = s a) (hP : y.P = s • x.P) : Ov c x.v y.v := by
  ext a
  rw [Ideal.mem_comap, ← x.ov, ← y.ov, hP, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap,
    show algebraMap (𝓞 y.k) AlgebraicIntegers₂ (RingOfIntegers.mapRingHom c a) = s • algebraMap _ AlgebraicIntegers₂ a from
      RingOfIntegers.ext (hc a)]
  exact Ideal.smul_mem_pointwise_smul_iff
lemma liesOver_of_le (h : x.FieldWithPlaceLe y) : Ov (inc h.1) x.v y.v := liesOver_of_smul_prime _ 1 (fun _ => rfl) (by rw [one_smul, h.2])
theorem ext (x y : Pt) (h : x.FieldWithPlaceLe y) : ∃! f, x.IsExt y f := by
  simp only [isExt_iff h.1]
  obtain ⟨f, hf⟩ := (liesOver_of_le h).ex
  exact ⟨f, hf, fun g hg => hg.uniq hf⟩
lemma localNorm_eq_of_isCompletionExtension (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : IsCompletionExtension (inc h) f) (b : y.K) :
    x.nm y b = (letI := f.toAlgebra; Algebra.norm x.K b) := by
  have h1 : ∃ f, x.IsExt y f := ⟨f, (isExt_iff h).2 hf⟩
  rw [Pt.nm, dif_pos h1, ((isExt_iff h).1 h1.choose_spec).uniq hf]
lemma tr_eq (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : IsCompletionExtension (inc h) f) (b : y.K) :
    x.tr y b = (letI := f.toAlgebra; Algebra.trace x.K y.K b) := by
  have h1 : ∃ f, x.IsExt y f := ⟨f, (isExt_iff h).2 hf⟩
  rw [Pt.tr, dif_pos h1, ((isExt_iff h).1 h1.choose_spec).uniq hf]
lemma exists_localNorm_monoidHom (h : x.FieldWithPlaceLe y) : ∃ n : y.Kˣ →* x.Kˣ, ∀ b, (n b : x.K) = x.nm y b := by
  obtain ⟨f, hf⟩ := (liesOver_of_le h).ex
  let _ := f.toAlgebra
  exact ⟨Units.map (Algebra.norm x.K), fun b => (localNorm_eq_of_isCompletionExtension h.1 hf b).symm⟩
abbrev mvP (x : Pt) (P' : Ideal AlgebraicIntegers₂) (hP' : P'.IsMaximal) (ho' : P'.under (𝓞 x.k) = x.v.asIdeal) : Pt :=
  ⟨x.k, x.fd, x.v, P', hP', ho'⟩
lemma exists_ringEquiv_localNorm_conj {y' : Pt} (h : x.FieldWithPlaceLe y) (s : G) (σ : y.k ≃+* y'.k) (hσ : ∀ a, (σ a : Qb) = s a)
    (hP : y'.P = s • y.P) {P' hP' ho'} (h' : (mvP x P' hP' ho').FieldWithPlaceLe y')
    (hs : s ∈ Gal x.k) : ∃ F : y.K ≃+* y'.K, ∀ b, (mvP x P' hP' ho').nm y' (F b) = x.nm y b := by
  obtain ⟨F, hF⟩ := Ov.equiv (liesOver_of_smul_prime σ.toRingHom s hσ hP)
  obtain ⟨f, hf⟩ := (liesOver_of_le h).ex
  have hc := hF.comp hf
  rw [show σ.toRingHom.comp (inc h.1) = inc h'.1 from RingHom.ext fun a => Subtype.ext
    ((hσ _).trans (mem_Gal.1 hs _ a.2))] at hc
  refine ⟨F, fun b => ?_⟩
  rw [localNorm_eq_of_isCompletionExtension h'.1 hc, localNorm_eq_of_isCompletionExtension h.1 hf]
  let _ := f.toAlgebra
  let _ := (F.toRingHom.comp f).toAlgebra
  exact Algebra.norm_eq_of_algEquiv (AlgEquiv.ofRingEquiv (f := F) fun _ => rfl) b
end F
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
variable {x y : Pt} {φ : x.Kˣ →* Ab x.D}
lemma phi_spec (h : LocRec) (x : Pt) : IsPhiL x (localArtinMap x) := Classical.epsilon_spec (h x).exists
lemma inv_mul_mem_inertiaSubgroupOver_of_toAb_eq (h : IsPhiL x φ) {a b : x.D} (e : toAb a = toAb b) : (a : G)⁻¹ * b ∈ InertiaSubgroupOver x.k x.P := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  have h1 := h.1 π F (localOrd_eq_iff.1 hπ) hF
  have h2 := h.1 π (F * (a⁻¹ * b)) (localOrd_eq_iff.1 hπ) (by rw [toAb_mul, toAb_mul, toAb_inv, e, hF]; simp)
  simpa using (isDeg_iff h1).1 (frob_iff.1 h2)
lemma phi_deg (h : IsPhiL x φ) {a : x.Kˣ} {g : x.D} (e : φ a = toAb g) : IsDeg x.k x.P g (od a) := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  obtain ⟨F', hF'⟩ := toAb_surj (φ (a * π ^ (1 - od a)))
  have h1 := h.1 π F (localOrd_eq_iff.1 hπ) hF
  have h2 := h.1 _ F' (localOrd_eq_iff.1 (by rw [localOrd_mul, localOrd_zpow, hπ]; ring)) hF'
  have h3 : toAb (F' * F ^ (od a - 1)) = toAb g := by
    rw [toAb_mul, toAb_zpow, ← hF, ← hF', ← e, ← map_zpow, ← map_mul, mul_assoc, ← zpow_add]; simp
  have h4 : IsDeg x.k x.P ((F : G) ^ (od a - 1)) (od a - 1) := (isDeg_iff h1).2 (by simp)
  have := ((frob_iff.1 h2).mul h4).mul (isDeg_zero.2 (inv_mul_mem_inertiaSubgroupOver_of_toAb_eq h h3))
  simpa [mul_assoc] using this
lemma exists_isOpen_subgroup_eq_localNormGroup (hE : LocEx) (h : x.IsAbelianLocalExtension y) : ∃ U : Subgroup x.Kˣ, (U : Set x.Kˣ) = x.LocalNormSet y ∧
    IsOpen (U : Set x.Kˣ) := by
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom h.1
  have : (n.range : Set x.Kˣ) = x.LocalNormSet y := Set.ext fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, e ▸ hn b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((hn b).trans e.symm)⟩⟩
  exact ⟨_, this, ((hE x _).1 ⟨y, h, this⟩).1⟩
lemma cut (hE : LocEx) (h : IsPhiL x φ) {V : Subgroup x.Kˣ} (hV : IsOpen (V : Set x.Kˣ)) :
    ∃ y, x.IsAbelianLocalExtension y ∧ ∀ a (g : x.D), φ a = toAb g → (g : G) ∈ y.D → (g : G) ∈ InertiaSubgroupOver x.k x.P → a ∈ V := by
  obtain ⟨U, h1, h2, h3⟩ := exists_isOpen_finiteIndex_inf_localUnitGroup_le hV
  obtain ⟨y, hy, e⟩ := (hE x U).2 ⟨h1, h2⟩
  refine ⟨y, hy, fun a g ea hg hI => h3 a ?_ ((phi_deg h ea).uniq (isDeg_zero.2 hI))⟩
  rw [← SetLike.mem_coe, e]; exact ((h.2 y hy).1 a g ea).1 hg
lemma phi_inj (hE : LocEx) (h : IsPhiL x φ) : Function.Injective φ :=
  (injective_iff_map_eq_one _).2 fun a ha => by_contra fun hn => by
    obtain ⟨n, hn'⟩ := exists_higherUnitGroup_subset (isOpen_compl_singleton.mem_nhds (Ne.symm hn : (1 : x.Kˣ) ∈ ({a}ᶜ : Set _)))
    obtain ⟨y, -, hy⟩ := cut hE h (isOpen_higherUnitGroup x.v n)
    exact hn' (hy a 1 ha (one_mem _) (one_mem _)) rfl
lemma unit_mod (h : IsPhiL x φ) (hy : x.IsAbelianLocalExtension y) {σ : x.D} (hσ : (σ : G) ∈ InertiaSubgroupOver x.k x.P) :
    ∃ u ∈ LocalUnitGroup x.v, ∃ g : x.D, φ u = toAb g ∧ (g : G)⁻¹ * σ ∈ y.D := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  have := finiteIndex_gal y.k
  obtain ⟨N, hN, -, hFN⟩ := (Gal y.k).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero F
  obtain ⟨z, hz, h1, h2⟩ := exists_unr x hN.ne'
  obtain ⟨t, ht, l1, l2⟩ := ab_sup hy ⟨hz, fun a ha b hb => h1 (by
    simpa using inv_mul_mem_inertiaSubgroupOver_of_toAb_eq h (toAb_one.trans (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩).symm))⟩
  obtain ⟨a, g, e, hg⟩ := (h.2 t ht).2 σ
  have d := (phi_deg h e).inv.mul (isDeg_zero.2 hσ)
  obtain ⟨m, hm⟩ := h2 _ (mem_localWeilGroup_iff.2 ⟨_, d⟩) (l2 hg)
  rw [d.deg_eq, add_zero] at hm
  refine ⟨_, split hπ a, F ^ (-od a) * g, by rw [map_mul, map_zpow, hF, e, toAb_mul, toAb_zpow, mul_comm], ?_⟩
  have hn : ((g⁻¹ * F ^ (-od a) * g : x.D) : G) ∈ y.D := by
    have a1 : ((F ^ (-od a) : x.D) : G) ∈ y.D := by
      rw [hm, zpow_mul, ab_D hy.1]
      exact ⟨Subtype.property _, zpow_mem (K := Gal y.k) (x := ((F ^ (N : ℤ) : x.D) : G)) (by simpa using hFN) m⟩
    simpa [mul_assoc] using mul_mem (hy.2 _ (inv_mem g.2) _ (F ^ (-od a)).2) a1
  simpa [mul_assoc] using mul_mem (inv_mem hn) (l1 hg)
lemma unit_surj (hE : LocEx) (h : IsPhiL x φ) {σ : x.D} (hσ : (σ : G) ∈ InertiaSubgroupOver x.k x.P) :
    ∃ u, φ u = toAb σ := by
  by_contra! hn
  have : ∃ y, x.IsAbelianLocalExtension y ∧ ∀ u ∈ (LocalUnitGroup x.v : Set x.Kˣ), ∀ g : x.D, φ u = toAb g → (g : G)⁻¹ * σ ∉ y.D := by
    refine (isCompact_localUnitGroup x.v).induction_on ⟨x, ab_self x, by simp⟩
      (fun s t l ⟨y, a, b⟩ => ⟨y, a, fun u hu => b u (l hu)⟩) (fun s t ⟨y, a, b⟩ ⟨y', a', b'⟩ => ?_)
      fun u _ => ?_
    · obtain ⟨z, c, l, l'⟩ := ab_sup a a'
      exact ⟨z, c, fun u hu g e m => hu.elim (fun hu => b u hu g e (l m)) fun hu => b' u hu g e (l' m)⟩
    obtain ⟨g, e⟩ := toAb_surj (φ u)
    obtain ⟨y, a, b⟩ := exists_abelian_not_mem_of_toAb_ne_one (g := g⁻¹ * σ) fun e' => hn u (by
      rw [toAb_mul, toAb_inv, inv_mul_eq_one] at e'; rw [e, e'])
    obtain ⟨U, e1, o⟩ := exists_isOpen_subgroup_eq_localNormGroup hE a
    refine ⟨(u⁻¹ * ·) ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((o.preimage (continuous_const_mul _)).mem_nhds
      (by simp)), y, a, fun u' hu' g' e' m => b ?_⟩
    have := ((h.2 y a).1 (u⁻¹ * u') (g⁻¹ * g') (by rw [map_mul, map_inv, e, e']; rfl)).2 (e1 ▸ hu')
    simpa [mul_assoc] using mul_mem this m
  obtain ⟨y, a, b⟩ := this
  obtain ⟨u, hu, g, e, m⟩ := unit_mod h a hσ
  exact b u hu g e m
lemma W_surj (hE : LocEx) (h : IsPhiL x φ) {g : x.D} (hg : (g : G) ∈ x.W) : ∃ a, φ a = toAb g := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  obtain ⟨u, hu⟩ := unit_surj hE h (σ := (F ^ deg x.k x.P g)⁻¹ * g) (frob_dec (h.1 π F (localOrd_eq_iff.1 hπ) hF) hg)
  exact ⟨π ^ deg x.k x.P g * u, by rw [map_mul, map_zpow, hu, hF, toAb_mul, toAb_inv, toAb_zpow]; simp⟩
def weilToDecomposition (x : Pt) : x.W →* x.D := Subgroup.inclusion localWeilGroup_le_decomposition
lemma rec_spec (h : ClassFieldTheoryStatements) (x : Pt) (w : x.W) (g : x.D) (e : (g : G) = w) :
    localArtinMap x (localWeilReciprocity x w) = (toAb g)⁻¹ := by
  have hp := phi_spec h.lr x
  choose r hr using fun w : x.W => W_surj h.le hp (g := (weilToDecomposition x w)⁻¹) (inv_mem w.2)
  refine Classical.epsilon_spec (p := fun r : x.W →* x.Kˣ =>
    ∀ (w : x.W) (g : x.D), (g : G) = w → localArtinMap x (r w) = (toAb g)⁻¹) ⟨MonoidHom.mk' r fun a b =>
      phi_inj h.le hp ?_, fun w g e => ?_⟩ w g e
  · rw [map_mul, hr, hr, hr, map_mul, mul_inv_rev, toAb_mul, mul_comm]
  · exact (hr w).trans (by rw [show g = weilToDecomposition x w from Subtype.ext e]; rfl)
lemma localArtinMap_reciprocity_eq_toAb_inv (h : ClassFieldTheoryStatements) (x : Pt) (w : x.W) : localArtinMap x (localWeilReciprocity x w) = toAb (weilToDecomposition x w)⁻¹ := rec_spec h x w _ rfl
lemma rec_surj (h : ClassFieldTheoryStatements) (x : Pt) : Function.Surjective (localWeilReciprocity x) := fun a => by
  obtain ⟨g, e⟩ := toAb_surj (localArtinMap x a)
  exact ⟨⟨_, inv_mem (mem_localWeilGroup_iff.2 ⟨_, phi_deg (phi_spec h.lr x) e⟩)⟩, phi_inj h.le (phi_spec h.lr x)
    ((rec_spec h x _ g⁻¹ rfl).trans (by rw [toAb_inv, inv_inv, e]))⟩
lemma ord_localReciprocity_eq_neg_deg (h : ClassFieldTheoryStatements) (x : Pt) (w : x.W) : od (localWeilReciprocity x w) = -deg x.k x.P w :=
  (phi_deg (phi_spec h.lr x) (localArtinMap_reciprocity_eq_toAb_inv h x w)).uniq (isDeg_deg w.2).inv
lemma rec_val (h : ClassFieldTheoryStatements) (x : Pt) (w : x.W) : Valued.v (localWeilReciprocity x w : x.K) = exp (deg x.k x.P w) := by
  rw [valued_eq_exp_neg_ord, ord_localReciprocity_eq_neg_deg h, neg_neg]
lemma rec_norm (h : ClassFieldTheoryStatements) (x y : Pt) (hl : x.FieldWithPlaceLe y) (w : x.W) (w' : y.W) (e : (w : G) = w') :
    (localWeilReciprocity x w : x.K) = x.nm y (localWeilReciprocity y w') := by
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom hl
  rw [← hn]; congr 1
  refine phi_inj h.le (phi_spec h.lr x) ((localArtinMap_reciprocity_eq_toAb_inv h x w).trans
    (h.ln x y hl _ _ _ _ ?_ (hn _) (localArtinMap_reciprocity_eq_toAb_inv h y w')).symm)
  exact congrArg Inv.inv e
end F
end WeilGroupLocal
end
end
section
namespace WeilGroupLocal
namespace T
def TrGood : Prop := ∀ x y : Pt, x.FieldWithPlaceLe y → ∀ ψ, GoodPsi x ψ → ∃ ψ', GoodPsi y ψ' ∧ ∀ b, ψ' b = ψ (x.tr y b)
end T
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : AdicCompletionAt v →+* AdicCompletionAt w}
lemma IsCompletionExtension.smul (hf : IsCompletionExtension c f) : letI := f.toAlgebra; ContinuousSMul (AdicCompletionAt v) (AdicCompletionAt w) :=
  letI := f.toAlgebra
  ⟨by simp only [Algebra.smul_def]; exact (hf.1.comp continuous_fst).mul continuous_snd⟩
lemma IsCompletionExtension.fin (hf : IsCompletionExtension c f) : letI := f.toAlgebra; Module.Finite (AdicCompletionAt v) (AdicCompletionAt w) := by
  let _ := f.toAlgebra
  let _ := c.toAlgebra
  have := hf.smul
  have : IsScalarTower K (AdicCompletionAt v) (AdicCompletionAt w) := .of_algebraMap_eq fun a => (hf.2 a).symm
  infer_instance
lemma IsCompletionExtension.tr_cont (hf : IsCompletionExtension c f) : letI := f.toAlgebra; Continuous (Algebra.trace (AdicCompletionAt v) (AdicCompletionAt w)) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  exact LinearMap.continuous_of_finiteDimensional _
lemma int_le {a : AdicCompletionAt v} (h : IsIntegral ℤ a) : Valued.v a ≤ 1 :=
  (Valuation.Integers.mem_of_integral (HeightOneSpectrum.adicCompletionIntegers.integers K v)
    h.tower_top : a ∈ Valued.v.integer)
lemma int_dense {p : Set (AdicCompletionAt v)} (hp : IsClosed p) (h : ∀ a : 𝓞 K, algebraMap K (AdicCompletionAt v) a ∈ p) {x : AdicCompletionAt v}
    (hx : Valued.v x ≤ 1) : x ∈ p := by
  by_contra hn
  obtain ⟨n, hn⟩ := small v (((continuous_add_const x).tendsto' 0 x (by simp)) (hp.isOpen_compl.mem_nhds hn))
  obtain ⟨a, ha⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).mem_nhds
    (((open_le v (min n 0)).preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp))
  have ha' : Valued.v (algebraMap K (AdicCompletionAt v) a - x) ≤ exp (min n 0) := ha
  have h1 : v.valuation K a ≤ 1 := by
    rw [← val_alg, ← sub_add_cancel (algebraMap K (AdicCompletionAt v) a) x]
    exact Valuation.map_add_le _ (ha'.trans (exp_le_exp.2 (min_le_right _ _))) hx
  obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer h1 (Units.mk0 (exp n) exp_ne_zero)
  refine hn (algebraMap K (AdicCompletionAt v) b - x) ?_ (by simpa using h b)
  rw [← sub_add_sub_cancel _ (algebraMap K (AdicCompletionAt v) a)]
  refine Valuation.map_add_le _ ?_ (ha'.trans (exp_le_exp.2 (min_le_left _ _)))
  rw [← map_sub, val_alg]; exact hb.le
lemma IsCompletionExtension.tr_int (hf : IsCompletionExtension c f) {b : AdicCompletionAt w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.trace (AdicCompletionAt v) (AdicCompletionAt w) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : IsScalarTower ℤ (AdicCompletionAt v) (AdicCompletionAt w) := AddCommGroup.intIsScalarTower
  refine int_dense ((closed_le v 1).preimage hf.tr_cont) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_trace (a.isIntegral_coe.algebraMap)
end abs
variable {x y : Pt}
lemma fin_ext (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : x.IsExt y f) :
    letI := f.toAlgebra; Module.Finite x.K y.K := ((isExt_iff h).1 hf).fin
end F
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
local instance t2Space_topAbelianization (H : Subgroup G) : T2Space (Ab H) :=
  haveI : IsClosed ((commutator H).topologicalClosure : Set H) := Subgroup.isClosed_topologicalClosure _
  inferInstance
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.F.t2Space_topAbelianization
lemma cont_toAb (H : Subgroup G) : Continuous (toAb : H → Ab H) := QuotientGroup.continuous_mk
lemma ab_lift {H : Subgroup G} {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] (χ : H →* A)
    (h : Continuous χ) : ∃ F : Ab H →* A, Continuous F ∧ ∀ g, F (toAb g) = χ g :=
  ⟨QuotientGroup.lift _ χ (Subgroup.topologicalClosure_minimal (t := χ.ker) _
    (Abelianization.commutator_subset_ker χ) (isClosed_singleton.preimage h)),
    continuous_quot_lift _ h, fun _ => rfl⟩
lemma exists_topAbelianization_conj_hom {H H' : Subgroup G} (s : G) (h : ∀ g ∈ H, s * g * s⁻¹ ∈ H') : ∃ F : Ab H →* Ab H',
    Continuous F ∧ ∀ (g : H) (g' : H'), (g' : G) = s * g * s⁻¹ → F (toAb g) = toAb g' := by
  let c : H →* H' := MonoidHom.mk' (fun g => ⟨_, h g g.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  obtain ⟨F, h0, hF⟩ := ab_lift ((QuotientGroup.mk' _).comp c : H →* Ab H')
    ((cont_toAb H').comp (Continuous.subtype_mk (by fun_prop) _))
  exact ⟨F, h0, fun g g' e => (hF g).trans (congrArg toAb (Subtype.ext e.symm))⟩
lemma mem_Gal_map {L : Fld} {s g : G} : g ∈ Gal (L.map (s⁻¹ : G).toAlgHom) ↔ s * g * s⁻¹ ∈ Gal L := by
  simp only [mem_Gal]
  exact ⟨fun h a ha => by
    have := congrArg s (h _ ⟨a, ha, rfl⟩)
    simpa using this, fun h _ ⟨a, ha, e⟩ => e ▸ by
    have := congrArg (s⁻¹ : G) (h a ha)
    simpa using this⟩
variable {x : Pt} {s : G} {hP' ho'}
lemma mem_D_smul (hs : s ∈ Gal x.k) {g : G} : g ∈ (mvP x (s • x.P) hP' ho').D ↔ s⁻¹ * g * s ∈ x.D :=
  and_congr mem_Dec_smul (show g ∈ Gal x.k ↔ s⁻¹ * g * s ∈ Gal x.k by
    rw [mul_mem_cancel_right hs, mul_mem_cancel_left (inv_mem hs)])
lemma pull_pt (hs : s ∈ Gal x.k) {y' : Pt} (h : (mvP x (s • x.P) hP' ho').FieldWithPlaceLe y') : ∃ y, x.FieldWithPlaceLe y ∧
    (∀ g, g ∈ y'.D ↔ s⁻¹ * g * s ∈ y.D) ∧ x.LocalNormSet y = (mvP x (s • x.P) hP' ho').LocalNormSet y' := by
  let τ := y'.k.equivMap (s⁻¹ : G).toAlgHom
  let y := ptP (y'.k.map (s⁻¹ : G).toAlgHom) τ.toLinearEquiv.finiteDimensional x.P x.max
  have hl : x.FieldWithPlaceLe y := ⟨fun a ha => ⟨a, h.1 ha, mem_Gal.1 (inv_mem hs) a ha⟩, rfl⟩
  obtain ⟨F, hF⟩ := exists_ringEquiv_localNorm_conj hl s τ.symm.toRingEquiv (fun a => by
    obtain ⟨b, rfl⟩ := τ.surjective a
    exact (congrArg Subtype.val (τ.symm_apply_apply b)).trans (s.apply_symm_apply b).symm) h.2.symm h hs
  refine ⟨y, hl, fun g => and_congr (by rw [← h.2]; exact mem_Dec_smul)
    (Iff.trans (show g ∈ Gal y'.k ↔ _ by simp [mul_assoc]) mem_Gal_map.symm), Set.ext fun a => ⟨fun ⟨b, e⟩ =>
    ⟨Units.map F.toMonoidHom b, e.trans (hF b).symm⟩, fun ⟨b, e⟩ => ⟨Units.map F.symm.toMonoidHom b, ?_⟩⟩⟩
  rw [← hF]; simpa using e
lemma isPhi_conj {φ : x.Kˣ →* Ab x.D} (hp : IsPhiL x φ) (hs : s ∈ Gal x.k)
    {φ' : x.Kˣ →* Ab (mvP x (s • x.P) hP' ho').D} (key : ∀ a (g : x.D) (g' : (mvP x (s • x.P) hP' ho').D),
      (g : G) = s⁻¹ * g' * s → (φ' a = toAb g' ↔ φ a = toAb g)) : IsPhiL (mvP x (s • x.P) hP' ho') φ' := by
  have m1 : ∀ g ∈ x.D, s * g * s⁻¹ ∈ (mvP x (s • x.P) hP' ho').D := fun g hg =>
    (mem_D_smul hs).2 (by simpa [mul_assoc])
  refine ⟨fun π g' hπ e => ?_, fun y' hy' => ?_⟩
  · have := frob_iff.1 (hp.1 π ⟨_, (mem_D_smul hs).1 g'.2⟩ hπ ((key π _ g' rfl).1 e))
    have _i := hP'
    exact (frob_iff (k := x.k) (P := s • x.P)).2 ((isDeg_smul hs).2 this)
  obtain ⟨y, hy, e1, e2⟩ := pull_pt hs hy'.1
  have hy2 : x.IsAbelianLocalExtension y := ⟨hy, fun a ha b hb => by
    have := (e1 _).1 (hy'.2 _ (m1 a ha) _ (m1 b hb))
    rwa [show s⁻¹ * (s * a * s⁻¹ * (s * b * s⁻¹) * (s * a * s⁻¹)⁻¹ * (s * b * s⁻¹)⁻¹) * s =
      a * b * a⁻¹ * b⁻¹ by group] at this⟩
  refine ⟨fun a g' e => ?_, fun g' => ?_⟩
  · rw [e1, ← e2]; exact (hp.2 y hy2).1 a ⟨_, (mem_D_smul hs).1 g'.2⟩ ((key a _ g' rfl).1 e)
  obtain ⟨a, g, e, hg⟩ := (hp.2 y hy2).2 ⟨_, (mem_D_smul hs).1 g'.2⟩
  refine ⟨a, ⟨_, m1 g g.2⟩, (key a g _ (by group)).2 e, (e1 _).2 ?_⟩
  change s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s ∈ y.D
  rw [show s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s = (g : G)⁻¹ * (s⁻¹ * g' * s) by group]; exact hg
lemma phi_conj (h : LocRec) (hs : s ∈ Gal x.k) (a : x.Kˣ) (g : x.D) (g' : (mvP x (s • x.P) hP' ho').D)
    (e : (g' : G) = s * g * s⁻¹) (ha : localArtinMap x a = toAb g) : localArtinMap (mvP x (s • x.P) hP' ho') a = toAb g' := by
  obtain ⟨F, -, hF⟩ := exists_topAbelianization_conj_hom (H := x.D) (H' := (mvP x (s • x.P) hP' ho').D) s fun g hg =>
    (mem_D_smul hs).2 (by simpa [mul_assoc])
  obtain ⟨F', -, hF'⟩ := exists_topAbelianization_conj_hom (H := (mvP x (s • x.P) hP' ho').D) (H' := x.D) s⁻¹ fun g hg => by
    simpa using (mem_D_smul hs).1 hg
  have := isPhi_conj (φ' := F.comp (localArtinMap x)) (phi_spec h x) hs fun a g g' e =>
    ⟨fun e' => by
      obtain ⟨g₁, eg⟩ := toAb_surj (localArtinMap x a)
      let g₂ : (mvP x (s • x.P) hP' ho').D := ⟨s * g₁ * s⁻¹, (mem_D_smul hs).2 (by simp [mul_assoc])⟩
      rw [MonoidHom.comp_apply, eg, hF g₁ g₂ rfl] at e'
      rw [← hF' g' g (by rw [e, inv_inv]), ← e', eg, hF' g₂ g₁ (by simp [g₂, mul_assoc])],
    fun e' => (congrArg F e').trans (hF _ _ (by rw [e]; group))⟩
  rw [(h _).unique (phi_spec h _) this]
  exact (congrArg F ha).trans (hF _ _ e)
lemma rec_conj (h : ClassFieldTheoryStatements) (x : Pt) (P' hP' ho') (w : x.W) (w' : WW x.k P') (s) (hs : s ∈ Gal x.k)
    (eP : P' = s • x.P) (e : (w' : G) = s * w * s⁻¹) : localWeilReciprocity (mvP x P' hP' ho') w' = localWeilReciprocity x w := by
  subst eP
  refine phi_inj h.le (phi_spec h.lr _) ((localArtinMap_reciprocity_eq_toAb_inv h (mvP x _ hP' ho') w').trans
    (phi_conj h.lr hs _ _ _ ?_ (localArtinMap_reciprocity_eq_toAb_inv h x w)).symm)
  change (w' : G)⁻¹ = s * (w : G)⁻¹ * s⁻¹
  rw [e]; group
lemma cont_of_ker {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] (χ : A →* B) {s : Set A} (hs : s ∈ 𝓝 1)
    (h : ∀ a ∈ s, χ a = 1) : Continuous χ :=
  continuous_of_continuousAt_one χ ((continuousAt_congr (g := fun _ => 1) (mem_of_superset hs h)).2
    continuousAt_const)
lemma exists_higherUnitGroup_le_ker (χ : x.Kˣ →* ℂˣ) (h : Continuous χ) : ∃ n, ∀ a ∈ HigherUnitGroup x.v n, χ a = 1 := by
  obtain ⟨n, hn⟩ := exists_higherUnitGroup_subset (((Units.continuous_val.comp h).tendsto' 1 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  exact ⟨n, fun a ha => Units.ext (no_small fun k => by simpa [dist_eq_norm] using hn (pow_mem ha k))⟩
lemma comm_mod {Γ : Type} [Group Γ] {M : Subgroup Γ} [M.Normal] {a b u v : Γ} (h1 : u⁻¹ * a ∈ M)
    (h2 : v⁻¹ * b ∈ M) : (u * v * u⁻¹ * v⁻¹)⁻¹ * (a * b * a⁻¹ * b⁻¹) ∈ M := by
  rw [← QuotientGroup.eq] at h1 h2 ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, h2]
lemma ab_of_char {φ} (hp : IsPhiL x φ) {A : Type} [CommGroup A] (l : x.W →* A) (N : Fld)
    [FiniteDimensional ℚ N] (hl : ∀ g : x.W, (g : G) ∈ InertiaSubgroupOver x.k x.P → (g : G) ∈ Gal N → l g = 1) :
    ∃ y, x.IsAbelianLocalExtension y ∧ ∀ w : x.W, (w : G) ∈ y.D → (w : G) ∈ InertiaSubgroupOver x.k x.P → l w = 1 := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal N
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ g, g ∈ H ↔ (∃ u : x.W, l u = 1 ∧ u = g) ∧ g ∈ InertiaSubgroupOver x.k x.P :=
    ⟨l.ker.map x.W.subtype ⊓ InertiaSubgroupOver x.k x.P, fun _ => Iff.rfl⟩
  obtain ⟨y, hy, e⟩ := exists_pt x (V := (H ⊔ Gal M) ⊓ x.D) (N := M) inf_le_right
    (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  refine ⟨y, ⟨hy, fun a ha b hb => ?_⟩, fun w a1 a2 => ?_⟩
  · rw [e]
    refine Subgroup.mem_inf.2 ⟨?_, (ab_self x).2 a ha b hb⟩
    obtain ⟨u, hu, h1⟩ := localWeilGroup_dense_in_decomposition M ha
    obtain ⟨v, hv, h2⟩ := localWeilGroup_dense_in_decomposition M hb
    refine Subgroup.mem_sup_of_normal_right.2 ⟨u * v * u⁻¹ * v⁻¹, (hH _).2
      ⟨⟨⟨u, hu⟩ * ⟨v, hv⟩ * ⟨u, hu⟩⁻¹ * ⟨v, hv⟩⁻¹, ?_, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]⟩, ?_⟩, _, comm_mod h1 h2, mul_inv_cancel_left _ _⟩
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (l _) (l ⟨v, hv⟩)]; group
    · simpa using inv_mul_mem_inertiaSubgroupOver_of_toAb_eq hp (toAb_one.trans (toAb_comm ⟨u, localWeilGroup_le_decomposition hu⟩ ⟨v, localWeilGroup_le_decomposition hv⟩).symm)
  rw [e] at a1
  obtain ⟨u', hu', n, hn, en⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_inf.1 a1).1
  obtain ⟨⟨u, hu, rfl⟩, hI⟩ := (hH _).1 hu'
  have a3 : ((u⁻¹ * w : x.W) : G) = n := by simp [← en]
  have := hl (u⁻¹ * w) (mul_mem (inv_mem hI) a2) (a3 ▸ Gal_anti le hn)
  rwa [map_mul, map_inv, hu, inv_one, one_mul] at this
lemma fac_rec (h : ClassFieldTheoryStatements) {A : Type} [CommGroup A] (l : x.W →* A) (N : Fld) [FiniteDimensional ℚ N]
    (hl : ∀ g : x.W, (g : G) ∈ InertiaSubgroupOver x.k x.P → (g : G) ∈ Gal N → l g = 1) :
    ∃ χ : x.Kˣ →* A, (∃ s ∈ 𝓝 (1 : x.Kˣ), ∀ a ∈ s, χ a = 1) ∧ ∀ w, χ (localWeilReciprocity x w) = l w := by
  have hp := phi_spec h.lr x
  obtain ⟨y, hy2, hk⟩ := ab_of_char hp l N hl
  have k1 : ∀ w : x.W, localWeilReciprocity x w ∈ x.LocalNormSet y → localWeilReciprocity x w ∈ LocalUnitGroup x.v → l w = 1 := fun w h1 h2 =>
    hk w (inv_mem_iff.1 (((hp.2 y hy2).1 _ _ (localArtinMap_reciprocity_eq_toAb_inv h x w)).2 h1))
      ((deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_localReciprocity_eq_neg_deg h x w).symm.trans h2)))
  obtain ⟨U, eU, oU⟩ := exists_isOpen_subgroup_eq_localNormGroup h.le hy2
  let χ := (localWeilReciprocity x).liftOfSurjective (rec_surj h x) ⟨l, fun w hw => k1 w (by
    rw [← eU, show localWeilReciprocity x w = 1 from hw]; exact U.one_mem) (by rw [show localWeilReciprocity x w = 1 from hw]; exact one_mem _)⟩
  have hχ : ∀ w, χ (localWeilReciprocity x w) = l w := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨χ, ⟨_, (oU.inter (isOpen_localUnitGroup x.v)).mem_nhds ⟨U.one_mem, one_mem (LocalUnitGroup x.v)⟩, fun a ha => ?_⟩, hχ⟩
  obtain ⟨w, rfl⟩ := rec_surj h x a
  rw [hχ]; exact k1 w (eU ▸ ha.1) ha.2
lemma rec_small (h : ClassFieldTheoryStatements) {V : Subgroup x.Kˣ} (hV : IsOpen (V : Set x.Kˣ)) : ∃ N : Fld,
    FiniteDimensional ℚ N ∧ ∀ g : x.W, (g : G) ∈ InertiaSubgroupOver x.k x.P → (g : G) ∈ Gal N → localWeilReciprocity x g ∈ V := by
  obtain ⟨y, hy, H⟩ := cut h.le (phi_spec h.lr x) hV
  exact ⟨y.k, y.fd, fun g h1 h2 => H _ _ (localArtinMap_reciprocity_eq_toAb_inv h x g)
    (inv_mem ((ab_D hy.1).ge ⟨inertiaSubgroupOver_le_decomposition h1, h2⟩)) (inv_mem h1)⟩
lemma ch1 (h : ClassFieldTheoryStatements) (x : Pt) (θ) : IsCh x.k x.P 1 θ ↔ ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ θ = chQ x χ := by
  constructor
  · rintro ⟨ρ, ⟨N, hN, hs⟩, rfl⟩
    obtain ⟨χ, ⟨s, h1, h2⟩, h3⟩ := fac_rec h (Matrix.detMonoidHom.comp ρ).toHomUnits N fun g a b =>
      Units.ext (by simp [hs g a b])
    refine ⟨χ, cont_of_ker χ h1 h2, ?_⟩
    unfold ch chQ; congr 1; funext w
    simp [h3, Matrix.trace_fin_one]
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨n, hn⟩ := exists_higherUnitGroup_le_ker χ hχ
    obtain ⟨N, hN, H⟩ := rec_small h (isOpen_higherUnitGroup x.v n)
    refine ⟨(algebraMap ℂ (Mat 1 ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp (χ.comp (localWeilReciprocity x))),
      ⟨N, hN, fun g a b => by simp [hn _ (H g a b)]⟩, ?_⟩
    unfold ch chQ; congr 1; funext w
    simp [Matrix.trace_fin_one, Matrix.algebraMap_matrix_apply]
end F
end WeilGroupLocal
namespace WeilGroupLocal
theorem rec' (h : ClassFieldTheoryStatements) (_hW : T.Weil) : T.Rec where
  ext := F.ext
  spec := F.rec_spec h
  surj := F.rec_surj h
  val := F.rec_val h
  norm := F.rec_norm h
  conj := F.rec_conj h
  ch1 := F.ch1 h
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A]
lemma globalArtinMap_spec (h : GlobRec) (k : Fld) [NumberField k] : IsPhiG k (globalArtinMap k) :=
  Classical.epsilon_spec (h k).1.exists
lemma hecke_eq {χ : Gal k →* A} {μ : IdeleGroup₂ k →* A} (h : ∀ a g, globalArtinMap k a = toAb g → μ a = (χ g)⁻¹) :
    hecke k χ = μ := MonoidHom.ext fun a => by
  obtain ⟨g, e⟩ := toAb_surj (globalArtinMap k a)
  rw [h a g e]
  exact Classical.epsilon_spec (p := fun μ : IdeleGroup₂ k →* A =>
    ∀ (a : IdeleGroup₂ k) (g : Gal k), globalArtinMap k a = toAb g → μ a = (χ g)⁻¹) ⟨μ, h⟩ a g e
section top
variable [TopologicalSpace A] [T2Space A] {χ : Gal k →* A}
lemma hecke_lift (h : Continuous χ) : ∃ F : Ab (Gal k) →* A, Continuous F ∧ (∀ g, F (toAb g) = χ g) ∧
    ∀ a, hecke k χ a = (F (globalArtinMap k a))⁻¹ := by
  obtain ⟨F, h1, h2⟩ := ab_lift χ h
  exact ⟨F, h1, h2, fun a => by
    rw [hecke_eq (μ := (F.comp (globalArtinMap k))⁻¹) fun a g e => by simp [e, h2]]; rfl⟩
lemma hecke_spec (h : Continuous χ) (a) (g) (e : globalArtinMap k a = toAb g) : hecke k χ a = (χ g)⁻¹ := by
  obtain ⟨F, -, h2, h3⟩ := hecke_lift h
  rw [h3, e, h2]
lemma hecke_loc (hc : ClassFieldTheoryStatements) (h : Continuous χ) (v P hP ho) (w : WW k P) (g : Gal k) (a) (e : (g : G) = w)
    (ha : IsLocalIdeleAt v (localWeilReciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w) a) : hecke k χ a = χ g := by
  rw [hecke_spec h a g⁻¹ (((globalArtinMap_spec hc.gr k).2.1 v P hP ho _ a _ ha
    (localArtinMap_reciprocity_eq_toAb_inv hc ⟨k, inferInstance, v, P, hP, ho⟩ w)).trans
    (congrArg toAb (Subtype.ext (congrArg Inv.inv e.symm)))), map_inv, inv_inv]
end top
lemma conj_sq {v : InfinitePlace k} {c : G} (h : IsConjAt k v c) : c * c = 1 := by
  obtain ⟨φ, -, h⟩ := h
  ext z; exact φ.injective (by simp [h])
lemma hecke_surj (h : ClassFieldTheoryStatements) (μ : IdeleGroup₂ k →* A) (h1 : IsOpen (μ.ker : Set (IdeleGroup₂ k))) (h2 : μ.ker.FiniteIndex)
    (h3 : ∀ u, μ (principalIdele₃ k u) = 1) : ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧ hecke k χ = μ := by
  obtain ⟨L, hL, e⟩ := h.ge k μ.ker h1 h2 (by rintro _ ⟨u, rfl⟩; exact h3 u)
  obtain ⟨k1, k2⟩ := (h.gr k).2.2 L hL
  have := hL.2.1
  choose a g' ea hg using k2
  have key : ∀ (b) (t g : Gal k), globalArtinMap k b = toAb t → (t : G)⁻¹ * g ∈ Gal L → μ (a g) = μ b :=
    fun b t g eb ht => by
      have := (e _).2 ((k1 (b⁻¹ * a g) (t⁻¹ * g' g) (by rw [map_mul, map_inv, eb, ea]; rfl)).1
        (by simpa [mul_assoc] using mul_mem ht (inv_mem (hg g))))
      rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, L, this, fun g hg => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [key (a s * a t) (g' s * g' t) _ (by rw [map_mul, ea, ea]; rfl), map_mul, mul_inv]
    have := mul_mem (mul_mem (hL.2.2 _ (inv_mem (g' t).2) _ ((g' s)⁻¹ * s).2) (hg s)) (hg t)
    simpa [mul_assoc] using this
  · exact inv_eq_one.2 ((key 1 1 g (map_one _) (by simpa using hg)).trans (map_one _))
  · exact ((inv_inv _).trans (key b g g eb (by simp))).symm
end F
end WeilGroupLocal
namespace WeilGroupLocal
theorem hecke' (h : ClassFieldTheoryStatements) (_hW : T.Weil) : T.Hecke where
  spec k _ A _ _ _ _ χ hχ := ⟨by
      obtain ⟨Φ, h1, -, h3⟩ := F.hecke_lift hχ
      exact ((h1.comp (F.globalArtinMap_spec h.gr k).1).inv).congr fun a => (h3 a).symm,
    fun u => by simpa using F.hecke_spec hχ _ 1 ((h.gr k).2.1 u), F.hecke_spec hχ, F.hecke_loc h hχ⟩
  surj _ _ _ _ := F.hecke_surj h
theorem hecke_inf (h : GlobRec) (k : Fld) [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A]
    [T2Space A] {χ : Gal k →* A} (hχ : Continuous χ) :
    (∀ v (b : ℝˣ), (0 < (b : ℝ) → hecke k χ ((Pi.mulSingle v b, 1), 1) = 1) ∧ ((b : ℝ) < 0 →
      ∀ c : Gal k, IsConjAt k v.1 c → hecke k χ ((Pi.mulSingle v b, 1), 1) = χ c)) ∧
    ∀ z, hecke k χ ((1, z), 1) = 1 := by
  obtain ⟨-, -, h1, h2⟩ := F.globalArtinMap_spec h k
  refine ⟨fun v b => ⟨fun hb => by simpa using F.hecke_spec hχ _ 1 ((h1 v b).1 hb), fun hb c hc => ?_⟩,
    fun z => by simpa using F.hecke_spec hχ _ 1 (h2 z)⟩
  rw [F.hecke_spec hχ _ c ((h1 v b).2 hb c hc), inv_eq_iff_mul_eq_one, ← map_mul,
    show c * c = 1 from Subtype.ext (F.conj_sq hc), map_one]
end WeilGroupLocal
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicPlaces
open AdelicSymplecticBasics (Pl LocalCompletion₂ toV)
variable (K : Type) [Field K] [NumberField K]
abbrev RealPlaceSubtype := {w : InfinitePlace K // w.IsReal}
abbrev ComplexPlace₂ := {w : InfinitePlace K // w.IsComplex}
abbrev FiniteAdeles₂ := FiniteAdeleRing (𝓞 K) K
variable {K}
def ev (v : Pl K) : FiniteAdeles₂ K →+* LocalCompletion₂ K v where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
local instance fintype_realPlace : Fintype (RealPlaceSubtype K) := Fintype.ofFinite _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicPlaces.fintype_realPlace
local instance fintype_complexPlace : Fintype (ComplexPlace₂ K) := Fintype.ofFinite _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicPlaces.fintype_complexPlace
def reE (w : RealPlaceSubtype K) : K →+* ℝ := InfinitePlace.embedding_of_isReal w.2
def coE (w : ComplexPlace₂ K) : K →+* ℂ := w.1.embedding
end AdelicPlaces
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicPlaces
open AdelicSymplecticBasics (Pl LocalCompletion₂ toV)
open TA (mem_int_iff int_coe isCompact_int)
variable {K : Type} [Field K] [NumberField K]
local instance instT2SpaceFiniteAdeles : T2Space (FiniteAdeles₂ K) := inferInstanceAs <|
  T2Space (Πʳ v : Pl K, [LocalCompletion₂ K v, v.adicCompletionIntegers K])
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicPlaces.instT2SpaceFiniteAdeles
theorem ev_int (x : FiniteAdeles₂ K) : ∀ᶠ v in cofinite, ‖ev v x‖ ≤ 1 := by
  filter_upwards [x.2] with v hv using (mem_int_iff _).1 hv
end AdelicPlaces
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicNorms
namespace Red
open TA AdelicSymplecticBasics
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
theorem int_of {x : F} (hx : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    have := (mem_int_iff _).2 (hx v)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
end Red
end AdelicNorms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicPlaces
open AdelicSymplecticBasics (Pl LocalCompletion₂ toV)
section pi
variable {R T : Type} [Field R] [Fintype T] {S : T → Type} [∀ t, CommRing (S t)] [∀ t, Algebra R (S t)]
  [∀ t, Module.Finite R (S t)]
theorem leftMulMatrix_pi_eq_blockDiagonal [DecidableEq T] (x : ∀ t, S t) :
    Algebra.leftMulMatrix (Pi.basis fun t => Module.finBasis R (S t)) x =
      blockDiagonal' fun t => Algebra.leftMulMatrix (Module.finBasis R (S t)) (x t) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply, blockDiagonal'_apply']
  split_ifs with h
  · subst h; simp [Algebra.leftMulMatrix_eq_repr_mul]
  · simp [Pi.single_eq_of_ne h]
theorem trace_pi (x : ∀ t, S t) : Algebra.trace R _ x = ∑ t, Algebra.trace R _ (x t) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (Pi.basis fun t => Module.finBasis R (S t)), leftMulMatrix_pi_eq_blockDiagonal, trace_blockDiagonal']
  simp only [← Algebra.trace_eq_matrix_trace]
theorem norm_pi (x : ∀ t, S t) : Algebra.norm R x = ∏ t, Algebra.norm R (x t) := by
  classical
  let _ : LinearOrder T := LinearOrder.lift' _ (Fintype.equivFin T).injective
  rw [Algebra.norm_eq_matrix_det (Pi.basis fun t => Module.finBasis R (S t)), leftMulMatrix_pi_eq_blockDiagonal,
    (blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Algebra.norm_eq_matrix_det (Module.finBasis R (S t)), ← det_submatrix_equiv_self (Equiv.sigmaSubtype t).symm]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq (fun t => Algebra.leftMulMatrix (Module.finBasis R (S t)) (x t)) t i j
end pi
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {v : Pl K}
theorem exists_den' {a : L} (h : ∀ w : Pl L, w.asIdeal.under (𝓞 K) = v.asIdeal → ‖toV w a‖ ≤ 1) :
    ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ ∃ c : 𝓞 L, (c : L) = algebraMap K L d * a := by
  classical
  have : ∀ w : Pl L, ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ ‖toV w (algebraMap K L d)‖ * ‖toV w a‖ ≤ 1 := fun w => by
    by_cases e : w.asIdeal.under (𝓞 K) = v.asIdeal
    · exact ⟨1, v.isPrime.one_notMem, by simpa using h w e⟩
    have := w.isMaximal
    have m : (w.asIdeal.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    obtain ⟨d, d1, d2⟩ := SetLike.not_le_iff_exists.1 fun l => e (m.eq_of_le v.isPrime.ne_top l)
    have h1 := (TA.norm_toCompletion_lt_one_iff (v := w) (algebraMap (𝓞 K) (𝓞 L) d)).2 d1
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const ‖toV w a‖
    rw [zero_mul] at this
    obtain ⟨k, hk⟩ := (this.eventually (ge_mem_nhds one_pos)).exists
    exact ⟨d ^ k, fun a => d2 (v.isPrime.mem_of_pow_mem _ a), by
      rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, map_pow, norm_pow]; exact hk⟩
  choose d d0 hd using this
  have i : ∀ (w : Pl L) (x : 𝓞 K), ‖toV w (algebraMap K L x)‖ ≤ 1 := fun w x =>
    TA.norm_toCompletion_int_le_one (v := w) (algebraMap (𝓞 K) (𝓞 L) x)
  let P := Set.Finite.toFinset (ev_int (algebraMap L (FiniteAdeles₂ L) a))
  refine ⟨∏ w ∈ P, d w, fun e => ?_, AdelicNorms.Red.int_of fun w => ?_⟩
  · have := v.isPrime
    obtain ⟨w, -, e⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact d0 w e
  rw [map_mul, norm_mul]
  by_cases hw : w ∈ P
  · rw [← Finset.prod_erase_mul P d hw, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul, norm_mul, mul_assoc]
    exact mul_le_one₀ (i w _) (by positivity) (hd w)
  · exact mul_le_one₀ (i w _) (norm_nonneg _) (by
      by_contra e; exact hw ((Set.Finite.mem_toFinset _).2 e))
theorem coord_bd (l : L →ₗ[K] K) : ∃ C, ∀ a : L,
    (∀ w : Pl L, w.asIdeal.under (𝓞 K) = v.asIdeal → ‖toV w a‖ ≤ 1) → ‖toV v (l a)‖ ≤ C := by
  let b := RingOfIntegers.basis L
  refine ⟨∑ i, ‖toV v (l (b i))‖, fun a h => ?_⟩
  obtain ⟨d, d0, c, e⟩ := exists_den' h
  have d1 : ‖toV v (d : K)‖ = 1 := le_antisymm (TA.norm_toCompletion_int_le_one _) (not_lt.1 (mt (TA.norm_toCompletion_lt_one_iff _).1 d0))
  have : l c = d * l a := by rw [e, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [← one_mul ‖_‖, ← d1, ← norm_mul, ← map_mul, ← this, ← b.sum_repr c, RingOfIntegers.coe_eq_algebraMap,
    map_sum, map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
variable (T : Finset (Pl L)) (hT : ∀ w, w ∈ T ↔ w.asIdeal.under (𝓞 K) = v.asIdeal)
  [∀ w : T, Algebra (LocalCompletion₂ K v) (LocalCompletion₂ L w.1)] (hc : ∀ w : T, Continuous (algebraMap (LocalCompletion₂ K v) (LocalCompletion₂ L w.1)))
  (he : ∀ (w : T) a, algebraMap (LocalCompletion₂ K v) (LocalCompletion₂ L w.1) (toV v a) = toV w.1 (algebraMap K L a))
include hT hc he
theorem exists_basis {n : Type} [Fintype n] (b : Module.Basis n K L) :
    ∃ β : Module.Basis n (LocalCompletion₂ K v) (∀ w : T, LocalCompletion₂ L w.1), ∀ i w, β i w = toV w.1 (b i) := by
  have cs : ∀ w : T, ContinuousSMul (LocalCompletion₂ K v) (LocalCompletion₂ L w.1) := fun w =>
    ⟨by simp only [Algebra.smul_def]; exact ((hc w).comp continuous_fst).mul continuous_snd⟩
  let Φ := Fintype.linearCombination (LocalCompletion₂ K v) fun i (w : T) => toV w.1 (b i)
  have Φc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have e : ∀ a : L, Φ (fun i => toV v (b.repr a i)) = fun w : T => toV w.1 a := fun a => funext fun w => by
    conv_rhs => rw [← b.sum_repr a]
    simp [Φ, Fintype.linearCombination_apply, Algebra.smul_def, he]
  have s : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    refine Set.eq_univ_of_forall fun x => Metric.mem_closure_iff.2 fun ε hε => ?_
    classical
    obtain ⟨q, hq, -⟩ := TA.StrongApproximation₂.strong_approx (fun w => if h : w ∈ T then x ⟨w, h⟩ else 0)
      (T.eventually_cofinite_notMem.mono fun w h => by simp [h]) T (half_pos hε)
    refine ⟨_, ⟨_, e q⟩, (dist_pi_lt_iff hε).2 fun w => ?_⟩
    have := hq w.1 w.2
    rw [dif_pos w.2] at this
    rw [dist_eq_norm]; exact this.trans_lt (half_lt_self hε)
  have i : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun c h0 => funext fun i => by
    obtain ⟨C, hC⟩ := coord_bd (v := v) (b.coord i)
    have o : IsOpen {c | ∀ w, ‖Φ c w‖ ≤ 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun w => (TA.isOpen_int w.1).preimage ((continuous_apply w).comp Φc)
    have k : ∀ c, (∀ w, ‖Φ c w‖ ≤ 1) → ‖c i‖ ≤ C := fun c h => by
      refine closure_minimal (t := {c : n → LocalCompletion₂ K v | ‖c i‖ ≤ C}) ?_ (isClosed_le (by fun_prop) continuous_const)
        ((DenseRange.piMap fun _ : n => TA.denseRange_toCompletion₂ v).open_subset_closure_inter o h)
      rintro _ ⟨h, q, rfl⟩
      have e' := e (b.equivFun.symm q)
      simp only [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at e'
      have := hC (b.equivFun.symm q) fun w hw => (congrArg norm (congrFun e' ⟨w, (hT w).2 hw⟩)).ge.trans (h _)
      rwa [b.coord_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
    by_contra z
    obtain ⟨t, ht⟩ := NormedField.exists_lt_norm (LocalCompletion₂ K v) (C / ‖c i‖)
    have := k (t • c) fun w => by simp [h0]
    rw [Pi.smul_apply, norm_smul, ← le_div_iff₀ (norm_pos_iff.2 z)] at this
    exact this.not_gt ht
  classical
  exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective Φ ⟨i, s⟩).symm, fun i w => by
    rw [Module.Basis.coe_ofEquivFun]
    exact congrFun ((Fintype.linearCombination_apply_single _ _ i 1).trans (one_smul _ _)) w⟩
theorem exists_basis_leftMulMatrix_completion {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K L) :
    ∃ β : Module.Basis n (LocalCompletion₂ K v) (∀ w : T, LocalCompletion₂ L w.1), ∀ a : L,
      Algebra.leftMulMatrix β (fun w => toV w.1 a) = (Algebra.leftMulMatrix b a).map (toV v) := by
  obtain ⟨β, h⟩ := exists_basis T hT hc he b
  refine ⟨β, fun a => Matrix.ext fun i j => ?_⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul, map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have : (fun w : T => toV w.1 a) * β j = ∑ i, toV v (b.repr (a * b j) i) • β i := funext fun w => by
    rw [Pi.mul_apply, h, ← map_mul]
    conv_lhs => rw [← b.sum_repr (a * b j)]
    simp [h, Algebra.smul_def, he]
  rw [this, β.repr_sum_self]
theorem fin_loc (w : T) : Module.Finite (LocalCompletion₂ K v) (LocalCompletion₂ L w.1) := by
  obtain ⟨β, -⟩ := exists_basis T hT hc he (Module.finBasis K L)
  have := Module.Finite.of_basis β
  exact .of_surjective (LinearMap.proj (φ := fun w : T => LocalCompletion₂ L w.1) w) (Function.surjective_eval w)
theorem norm_eq_prod_loc (a : L) : toV v (Algebra.norm K a) = ∏ w : T, Algebra.norm (LocalCompletion₂ K v) (toV w.1 a) := by
  obtain ⟨β, h⟩ := exists_basis_leftMulMatrix_completion T hT hc he (Module.finBasis K L)
  have := fin_loc T hT hc he
  rw [← norm_pi fun w : T => toV w.1 a, Algebra.norm_eq_matrix_det β, h,
    Algebra.norm_eq_matrix_det (Module.finBasis K L), RingHom.map_det]; rfl
theorem trace_eq_sum_loc (a : L) :
    toV v (Algebra.trace K L a) = ∑ w : T, Algebra.trace (LocalCompletion₂ K v) _ (toV w.1 a) := by
  obtain ⟨β, h⟩ := exists_basis_leftMulMatrix_completion T hT hc he (Module.finBasis K L)
  have := fin_loc T hT hc he
  rw [← trace_pi fun w : T => toV w.1 a, Algebra.trace_eq_matrix_trace β, h,
    Algebra.trace_eq_matrix_trace (Module.finBasis K L), AddMonoidHom.map_trace]
end AdelicPlaces
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
section abs
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
def eT : AddChar K Circle where
  toFun q := Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ K q : ℚ)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Circle.exp_add]; congr 1; simp [mul_add, add_comm]
lemma eT_eq_one {q : K} : eT q = 1 ↔ ∃ m : ℤ, Algebra.trace ℚ K q = m := by
  change Circle.exp _ = 1 ↔ _
  rw [Circle.exp_neg, inv_eq_one, Circle.exp_eq_one]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have : ((Algebra.trace ℚ K q : ℚ) : ℝ) = m := by
    apply mul_left_cancel₀ (a := 2 * Real.pi) (by positivity); rw [h]; ring
  exact_mod_cast this
lemma eT_int (a : 𝓞 K) : eT (a : K) = 1 := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (L := ℚ) a.isIntegral_coe)
  exact eT_eq_one.2 ⟨m, hm.symm⟩
lemma exists_den : ∃ N : 𝓞 K, N ≠ 0 ∧ ∀ q : K, (∀ a : 𝓞 K, eT (q * a) = 1) → ∃ b : 𝓞 K, (b : K) = N * q := by
  let B := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) (S := K) B
  refine ⟨N, nonZeroDivisors.coe_ne_zero N, fun q h => ?_⟩
  choose c hc using hN
  choose m hm using fun i => eT_eq_one.1 (h (RingOfIntegers.basis K i))
  refine ⟨∑ i, m i • c i, ?_⟩
  conv_rhs => rw [← B.sum_repr q]
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : B.repr q i = m i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, integralBasis_apply]; exact hm i
  rw [this]
  have h2 : ((c i : 𝓞 K) : K) = (N : 𝓞 K) * B i := (hc i).trans (Algebra.smul_def _ _)
  simp [h2, Algebra.smul_def]; ring
def IsPrincipalPartAt (x : AdicCompletionAt v) (q : K) : Prop :=
  Valued.v (x - algebraMap K _ q) ≤ 1 ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K q ≤ 1
lemma exists_ap (x : AdicCompletionAt v) : ∃ q, IsPrincipalPartAt x q := by
  obtain ⟨q, h1, h2⟩ := TA.StrongApproximation₂.strong_approx (Pi.single (M := fun v => AdelicSymplecticBasics.LocalCompletion₂ K v) v x)
    ((Set.finite_singleton v).eventually_cofinite_notMem.mono fun w hw => by
      rw [Pi.single_eq_of_ne hw]; simp) {v} one_pos
  refine ⟨q, (TA.mem_int_iff _).2 (by simpa [AdelicSymplecticBasics.toV] using h1 v (by simp)), fun w hw => ?_⟩
  have := h2 w (by simpa using hw)
  rw [Pi.single_eq_of_ne hw, zero_sub, norm_neg] at this
  rw [← val_alg]; exact (TA.mem_int_iff _).2 this
def Std (ψ : AddChar (AdicCompletionAt v) Circle) : Prop := (∀ y, Valued.v y ≤ 1 → ψ y = 1) ∧ ∀ a : K,
  (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) → ψ (algebraMap K _ a) = eT a
lemma Std.eq {ψ : AddChar (AdicCompletionAt v) Circle} (h : Std ψ) {x q} (a : IsPrincipalPartAt x q) : ψ x = eT q := by
  rw [← sub_add_cancel x (algebraMap K _ q), AddChar.map_add_eq_mul, h.1 _ a.1, one_mul, h.2 q a.2]
lemma Std.uniq {ψ ψ' : AddChar (AdicCompletionAt v) Circle} (h : Std ψ) (h' : Std ψ') : ψ = ψ' :=
  DFunLike.ext _ _ fun x => (h.eq (exists_ap x).choose_spec).trans (h'.eq (exists_ap x).choose_spec).symm
lemma ap_eq {x : AdicCompletionAt v} {q q' : K} (h : IsPrincipalPartAt x q) (h' : IsPrincipalPartAt x q') : eT q = eT q' := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (q - q') fun w => by
    by_cases e : w = v
    · rw [e, ← val_alg, map_sub, ← sub_sub_sub_cancel_left _ _ x]
      exact Valuation.map_sub_le _ h'.1 h.1
    · exact Valuation.map_sub_le _ (h.2 w e) (h'.2 w e)
  rw [show q = q' + a by rw [RingOfIntegers.coe_eq_algebraMap, ha]; ring, AddChar.map_add_eq_mul, eT_int, mul_one]
lemma exists_std (v : HeightOneSpectrum (𝓞 K)) : ∃ ψ : AddChar (AdicCompletionAt v) Circle, Std ψ := by
  choose r hr using exists_ap (v := v)
  have h0 : ∀ y, Valued.v y ≤ 1 → eT (r y) = 1 := fun y hy =>
    (ap_eq (hr y) (q' := 0) ⟨by simpa using hy, by simp⟩).trans (AddChar.map_zero_eq_one _)
  have h1 : ∀ x y, eT (r (x + y)) = eT (r x) * eT (r y) := fun x y => by
    rw [ap_eq (hr _) (q' := r x + r y) ⟨by
      rw [map_add, add_sub_add_comm]; exact Valuation.map_add_le _ (hr x).1 (hr y).1,
      fun w hw => Valuation.map_add_le _ ((hr x).2 w hw) ((hr y).2 w hw)⟩, AddChar.map_add_eq_mul]
  have h2 : ∀ a : K, (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) →
      eT (r (algebraMap K _ a)) = eT a := fun a ha => ap_eq (hr _) ⟨by simp, ha⟩
  let ψ : AddChar (AdicCompletionAt v) Circle := ⟨fun x => eT (r x), h0 0 (by simp), h1⟩
  have e : ∀ x, ψ x = eT (r x) := fun x => by rw [AddChar.coe_mk]
  exact ⟨ψ, fun y hy => (e y).trans (h0 y hy), fun a ha => (e _).trans (h2 a ha)⟩
lemma cont_of_triv {ψ : AddChar (AdicCompletionAt v) Circle} {n : ℤ} (h : ∀ y, Valued.v y ≤ exp n → ψ y = 1) :
    Continuous ψ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [((open_le v n).preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp)] with y hy
  rw [← add_sub_cancel x y, AddChar.map_add_eq_mul, h _ hy, mul_one]
lemma triv_of_cont {ψ : AddChar (AdicCompletionAt v) Circle} (h : Continuous ψ) :
    ∃ n : ℤ, ∀ y, Valued.v y ≤ exp n → ψ y = 1 := by
  have h' : Continuous fun x => (ψ x : ℂ) := continuous_subtype_val.comp h
  obtain ⟨n, hn⟩ := small v ((h'.tendsto' 0 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨n, fun y hy => Circle.ext (no_small fun k => ?_)⟩
  have := hn (k • y) (by
    rw [nsmul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (int_le (isIntegral_natCast k))).trans hy)
  simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, AddChar.map_nsmul_eq_pow, Circle.coe_pow] using this
lemma std_bd : ∃ N : 𝓞 K, N ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) (ψ : AddChar (AdicCompletionAt v) Circle) (n : ℤ),
    Std ψ → 0 < n → (∀ y, Valued.v y ≤ exp n → ψ y = 1) → v.valuation K N * exp n ≤ 1 := by
  obtain ⟨N, h0, hN⟩ := exists_den (K := K)
  refine ⟨N, h0, fun v ψ n hψ hn h => ?_⟩
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective K (exp n)
  obtain ⟨q, hq⟩ := exists_ap x
  have e : v.valuation K q = exp n := by
    rw [← val_alg, ← sub_sub_cancel x (algebraMap K _ q), Valuation.map_sub_eq_of_lt_left, hx]
    exact hq.1.trans_lt (hx ▸ exp_lt_exp.2 hn)
  obtain ⟨b, hb⟩ := hN q fun a => by
    rw [← hψ.2 _ fun w hw => by rw [map_mul]; exact mul_le_one' (hq.2 w hw) (w.valuation_le_one a)]
    refine h _ ?_
    rw [val_alg, map_mul, e]
    exact mul_le_of_le_one_right' (v.valuation_le_one a)
  rw [← e, ← map_mul, ← hb]; exact v.valuation_le_one b
lemma Std.ne {ψ : AddChar (AdicCompletionAt v) Circle} (h : Std ψ) : ψ ≠ 1 := fun e => by
  obtain ⟨N, h0, hN⟩ := std_bd (K := K)
  have h1 : v.valuation K N ≠ 0 := by simpa using h0
  have := hN v ψ (|log (v.valuation K N)| + 1) h (by positivity) (by simp [e])
  rw [← exp_log h1, log_exp, ← exp_add, ← exp_zero, exp_le_exp] at this
  have := neg_abs_le (log (v.valuation K N)); omega
lemma sSup_iff {ψ : AddChar (AdicCompletionAt v) Circle} (h : Continuous ψ) (h1 : ψ ≠ 1) (n : ℤ) :
    (∀ y, Valued.v y ≤ exp n → ψ y = 1) ↔ n ≤ sSup {n : ℤ | ∀ y, Valued.v y ≤ exp n → ψ y = 1} := by
  have b : BddAbove {n : ℤ | ∀ y, Valued.v y ≤ exp n → ψ y = 1} := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h1
    refine ⟨log (Valued.v y), fun m hm => not_lt.1 fun l => hy (hm y ?_)⟩
    by_cases z : Valued.v y = 0
    · simp [z]
    · rw [← exp_log z]; exact exp_le_exp.2 l.le
  exact ⟨fun a => le_csSup b a, fun a y hy => Int.csSup_mem (triv_of_cont h) b y (hy.trans (exp_le_exp.2 a))⟩
lemma val_one_ae {N : K} (h : N ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, v.valuation K N = 1 :=
  (FiniteAdeleRing.isUnit_iff.1 (FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.mk0 N h)).isUnit).2.mono
    fun v hv => (val_alg v N).symm.trans hv
variable {L : Type} [Field L] [NumberField L] {c : K →+* L}
def PlacesAboveAlong (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 L)) :=
  Set.Finite.toFinset (s := {w | Ov c v w}) ((Ideal.finite_factors (I := v.asIdeal.map (RingOfIntegers.mapRingHom c))
    (mt (Ideal.map_eq_bot_iff_of_injective fun _ _ e => RingOfIntegers.ext
      (c.injective (congrArg (fun t : 𝓞 L => (t : L)) e))).1 v.ne_bot)).subset
      fun w (hw : Ov c v w) => Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 hw.ge))
lemma mem_placesAboveAlong_iff {w} : w ∈ PlacesAboveAlong c v ↔ Ov c v w := Set.Finite.mem_toFinset _
def exT (w : PlacesAboveAlong c v) : AdicCompletionAt v →+* AdicCompletionAt w.1 := (mem_placesAboveAlong_iff.1 w.2).ex.choose
lemma isCompletionExtension_placesAboveAlong (w : PlacesAboveAlong c v) : IsCompletionExtension c (exT w) := (mem_placesAboveAlong_iff.1 w.2).ex.choose_spec
theorem trace_sum (v) (a : L) : letI := c.toAlgebra; algebraMap K (AdicCompletionAt v) (Algebra.trace K L a) =
    ∑ w : PlacesAboveAlong c v, (letI := (exT w).toAlgebra; Algebra.trace (AdicCompletionAt v) (AdicCompletionAt w.1) (algebraMap L _ a)) :=
  letI := c.toAlgebra; letI := fun w : PlacesAboveAlong c v => (exT w).toAlgebra
  AdelicPlaces.trace_eq_sum_loc (PlacesAboveAlong c v) (fun _ => mem_placesAboveAlong_iff) (fun w => (isCompletionExtension_placesAboveAlong w).1) (fun w => (isCompletionExtension_placesAboveAlong w).2) a
theorem norm_prod (v) (a : L) : letI := c.toAlgebra; algebraMap K (AdicCompletionAt v) (Algebra.norm K a) =
    ∏ w : PlacesAboveAlong c v, (letI := (exT w).toAlgebra; Algebra.norm (AdicCompletionAt v) (algebraMap L (AdicCompletionAt w.1) a)) :=
  letI := c.toAlgebra; letI := fun w : PlacesAboveAlong c v => (exT w).toAlgebra
  AdelicPlaces.norm_eq_prod_loc (PlacesAboveAlong c v) (fun _ => mem_placesAboveAlong_iff) (fun w => (isCompletionExtension_placesAboveAlong w).1) (fun w => (isCompletionExtension_placesAboveAlong w).2) a
theorem finrank_sum (v) : letI := c.toAlgebra;
    ∑ w : PlacesAboveAlong c v, (letI := (exT w).toAlgebra; Module.finrank (AdicCompletionAt v) (AdicCompletionAt w.1)) = Module.finrank K L := by
  let _ := c.toAlgebra
  let _ := fun w : PlacesAboveAlong c v => (exT w).toAlgebra
  have := fun w : PlacesAboveAlong c v => (isCompletionExtension_placesAboveAlong w).fin
  obtain ⟨β, -⟩ := AdelicPlaces.exists_basis (PlacesAboveAlong c v) (fun _ => mem_placesAboveAlong_iff) (fun w => (isCompletionExtension_placesAboveAlong w).1) (fun w => (isCompletionExtension_placesAboveAlong w).2)
    (Module.finBasis K L)
  rw [← Module.finrank_pi_fintype, Module.finrank_eq_card_basis β, Fintype.card_fin]
lemma Std.tr {ψ : AddChar (AdicCompletionAt v) Circle} (h : Std ψ) (w : PlacesAboveAlong c v) : letI := (exT w).toAlgebra;
    Std (ψ.compAddMonoidHom (Algebra.trace (AdicCompletionAt v) (AdicCompletionAt w.1)).toAddMonoidHom) := by
  let _ := c.toAlgebra
  refine ⟨fun y hy => h.1 _ ((isCompletionExtension_placesAboveAlong w).tr_int hy), fun a ha => ?_⟩
  have h1 := h.2 (Algebra.trace K L a) fun u hu => by
    rw [← val_alg, trace_sum]
    refine Valuation.map_sum_le _ fun t _ => (isCompletionExtension_placesAboveAlong t).tr_int ((val_alg _ _).trans_le (ha _ fun e => hu ?_))
    exact HeightOneSpectrum.ext ((mem_placesAboveAlong_iff.1 t.2).symm.trans (e ▸ mem_placesAboveAlong_iff.1 w.2))
  rw [trace_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w), AddChar.map_add_eq_mul, h.1 (∑ _ ∈ _, _)
    (Valuation.map_sum_le _ fun t ht => (isCompletionExtension_placesAboveAlong t).tr_int ((val_alg _ _).trans_le
      (ha _ fun e => Finset.ne_of_mem_erase ht (Subtype.ext e)))), mul_one] at h1
  refine h1.trans ?_
  have : IsScalarTower ℚ K L := .of_algebraMap_eq fun q => by simp
  change Circle.exp _ = Circle.exp _
  rw [Algebra.trace_trace]
end abs
end F
end WeilGroupLocal
end
end
end ComplementsTheory
