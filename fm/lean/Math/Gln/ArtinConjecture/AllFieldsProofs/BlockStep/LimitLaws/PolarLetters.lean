import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.AnnihilatorIdeal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]

theorem polar_cls_comp {K Y Z : Type} [Field K] [NumberField K] {S : Set (ArtinAllFields.Cx.Pl K)} {la : (ArtinSoluble.Z.K.Af K)ˣ → Y}
    (h : IsClassFn S la) (g : Y → Z) : IsClassFn S fun z => g (la z) :=
  ⟨h.smooth.comp g, fun x u => congrArg g (h.princ x u), fun x u hu => congrArg g (h.unram x u hu)⟩

theorem polar_cls_inv {K Y : Type} [Field K] [NumberField K] {S : Set (ArtinAllFields.Cx.Pl K)} {f : (ArtinSoluble.Z.K.Af K)ˣ → Y}
    (hf : IsClassFn S f) : IsClassFn S fun z => f z⁻¹ where
  smooth := hf.smooth.comp_continuous continuous_inv
  princ x u := by
    have k := hf.princ (x⁻¹ * (princ u)⁻¹) u
    rw [inv_mul_cancel_right] at k
    rw [mul_inv]; exact k.symm
  unram x u hu := by
    have k := hf.unram (x⁻¹ * (part Sᶜ u)⁻¹) u hu
    rw [inv_mul_cancel_right] at k
    rw [mul_inv]; exact k.symm

theorem polar_letter_mul {Λ G : Type} [CommRing Λ] [IsLocalRing Λ] [CommGroup G] [TopologicalSpace G]
    {l m : G → Λ} (hl : ArtinAllFields.CyclicPatchedModules.IsLetter l) (hm : ArtinAllFields.CyclicPatchedModules.IsLetter m) : ArtinAllFields.CyclicPatchedModules.IsLetter fun g => l g * m g := fun e => by
  obtain ⟨U, hU⟩ := hl e
  obtain ⟨V, hV⟩ := hm e
  refine ⟨U ⊓ V, fun g h hh => ?_⟩
  have e1 := hU g h (OpenSubgroup.mem_inf.1 hh).1
  have e2 := hV g h (OpenSubgroup.mem_inf.1 hh).2
  have : l (g * h) * m (g * h) - l g * m g = (l (g * h) - l g) * m (g * h) + l g * (m (g * h) - m g) := by ring
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ e1) (Ideal.mul_mem_left _ _ e2)

theorem polar_part_union {K : Type} [Field K] [NumberField K] {A B : Set (ArtinAllFields.Cx.Pl K)} (d : Disjoint A B)
    (h : (ArtinSoluble.Z.K.Af K)ˣ) : part (A ∪ B) h = part A h * part B h := by
  refine ArtinAllFields.Cx.Lc.idele_ext fun v => ?_
  rw [map_mul, ArtinAllFields.Cx.Lc.evalUnits_part, ArtinAllFields.Cx.Lc.evalUnits_part, ArtinAllFields.Cx.Lc.evalUnits_part]
  by_cases ha : v ∈ A
  · have hb : v ∉ B := Set.disjoint_left.1 d ha
    simp [ha, hb]
  · by_cases hb : v ∈ B <;> simp [ha, hb]

theorem polar_part_image {K ι : Type} [Field K] [NumberField K] [DecidableEq ι] (f : ι → ArtinAllFields.Cx.Pl K)
    (hf : Function.Injective f) (h : (ArtinSoluble.Z.K.Af K)ˣ) (t : Finset ι) :
    part (f '' (t : Set ι)) h = ∏ v ∈ t, part {f v} h := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, ArtinAllFields.Cx.Lc.part_empty, Finset.prod_empty]
  | @insert v t hv ih =>
    have d : Disjoint {f v} (f '' (t : Set ι)) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨w, hw, e⟩
      exact hv (hf e ▸ hw)
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, polar_part_union d, ih, Finset.prod_insert hv]

theorem polar_level (C : Ctx F W) {𝔯 : Rings p W} {L : ClassGroupModTorsion C.S → 𝔯.Λ} (hL : ArtinAllFields.CyclicPatchedModules.IsLetter L)
    (kill : ∀ (g : F.G) (a : C.S.primes → F.G),
      (p : 𝔯.Λ) ∣ ∑ J : Finset C.S.primes, (-1 : ℤ) ^ J.card • L (toG C.S g * ∏ v ∈ J, toG C.S (a v)))
    (e : ℕ) :
    ∃ f : ∀ i : StageIndex₂, (ArtinSoluble.Z.K.Af C.D.K)ˣ → 𝔯.R i.1, (∀ i : StageIndex₂, IsClassFn (C.D.lev C.S i.2) (f i)) ∧
      (∀ i : StageIndex₂, Set.InjOn (fun v => C.D.pl v i.2) (C.S.primes : Set F.Prime) → ∀ 𝔟 : Ideal (𝔯.R i.1), (p : 𝔯.R i.1) ∈ 𝔟 →
        ArtinAllFields.Zeta.RankOneChains.IsPolar p (C.D.lev C.S i.2) fun z => Ideal.Quotient.mk 𝔟 (f i z)) ∧
      ∀ a : StageIndex₂ → (ArtinSoluble.Z.K.Af C.D.K)ˣ, 𝔯.x (fun i => f i (a i)) -
        L (ClassGroupModTorsion.mk C.S (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => a (j, m))) ∈
          IsLocalRing.maximalIdeal 𝔯.Λ ^ e := by
  classical
  have : IsTopologicalGroup (ClassGroupModTorsion C.S) := ArtinSoluble.IsFiniteZpModule.isTopologicalGroup (p := p)
  obtain ⟨U, hU⟩ := hL e
  let f0 : C.S.LevelClassGroup →* ClassGroupModTorsion C.S ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp (ClassGroupModTorsion.mk C.S).toMonoidHom
  have hf0 : IsLocallyConstant f0 := (ArtinAllFields.Pat.UnitBasis.lc_mk U).comp_continuous (ClassGroupModTorsion.mk C.S).continuous
  obtain ⟨c, hcls, hlim⟩ := C.D.exists_chrCl C.S hf0
  obtain ⟨k, hk⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem (p := p) U
  obtain ⟨s, s0, hs⟩ := ArtinAllFields.Pat.UnitBasis.exists_sect (p := p) 𝔯.lim.surj (B := Ideal.span {(p : StageRingProduct 𝔯.R)})
    (Ideal.mem_span_singleton_self _) (IsLocalRing.maximalIdeal 𝔯.Λ ^ e)
  choose a h1 h2 using hs
  have hmap : (Ideal.span {(p : StageRingProduct 𝔯.R)}).map 𝔯.x = Ideal.span {(p : 𝔯.Λ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨fun i z => a (L (c i.2 z).out) i, fun i => polar_cls_comp (hcls i.2) fun t => a (L t.out) i,
    fun i inj 𝔟 hp𝔟 => ?_, fun y => ?_⟩
  · refine ⟨polar_cls_comp (hcls i.2) fun t => Ideal.Quotient.mk 𝔟 (a (L t.out) i), fun x h => ?_, ⟨k, fun x z => ?_⟩⟩
    · have hinj : Function.Injective (fun v : C.S.primes => C.D.pl v.1 i.2) :=
        fun v w e => Subtype.ext (inj (Finset.mem_coe.2 v.2) (Finset.mem_coe.2 w.2) e)
      have ex : ∀ z : (ArtinSoluble.Z.K.Af C.D.K)ˣ, ∃ g : F.G, ((toG C.S g : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup) = c i.2 z := fun z => by
        obtain ⟨t0, ht0⟩ := QuotientGroup.mk_surjective (c i.2 z)
        obtain ⟨g, rfl⟩ := toG_surjective C.S t0
        exact ⟨g, ht0⟩
      choose G hG using ex
      let rep : Finset C.S.primes → ClassGroupModTorsion C.S := fun t =>
        toG C.S (G x) * ∏ v ∈ t, toG C.S (G (part {C.D.pl v.1 i.2} h))
      have hrep : ∀ t : Finset C.S.primes,
          c i.2 (x * part ((fun v : C.S.primes => C.D.pl v.1 i.2) '' (t : Set C.S.primes)) h) =
            ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup) := fun t => by
        rw [polar_part_image _ hinj h t, map_mul, map_prod]
        simp only [rep, QuotientGroup.mk_mul, QuotientGroup.mk_prod, hG]
      have hE : (∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • a (L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out)) ∈
          Ideal.span {(p : StageRingProduct 𝔯.R)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        simp only [map_zsmul, h1]
        have split : ∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out =
            ∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • L (rep t) +
              ∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • (L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out - L (rep t)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by rw [← smul_add, add_sub_cancel]
        have z1 : Ideal.Quotient.mk ((Ideal.span {(p : StageRingProduct 𝔯.R)}).map 𝔯.x) (∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • L (rep t)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, hmap]
          exact Ideal.mem_span_singleton.2 (kill (G x) fun v => G (part {C.D.pl v.1 i.2} h))
        have z2 : (∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • (L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out - L (rep t))) ∈
            IsLocalRing.maximalIdeal 𝔯.Λ ^ e := by
          refine Ideal.sum_mem _ fun t _ => zsmul_mem ?_ _
          obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (rep t)
          rw [hu]
          exact hU _ _ u.2
        have hs' : ∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • s (Ideal.Quotient.mk ((Ideal.span {(p : StageRingProduct 𝔯.R)}).map 𝔯.x)
            (L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out)) = s (Ideal.Quotient.mk ((Ideal.span {(p : StageRingProduct 𝔯.R)}).map 𝔯.x)
              (∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out)) := by
          simp only [map_sum, map_zsmul]
        rw [hs', split, map_add, map_add, z1, map_zero, zero_add]
        exact s0 _ z2
      have hEi : (∑ t : Finset C.S.primes, (-1 : ℤ) ^ t.card • a (L ((rep t : ClassGroupModTorsion C.S) : ClassGroupModTorsion C.S ⧸ U.toSubgroup).out) i) ∈ 𝔟 := by
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hE
        have hdi := congrFun hd i
        rw [Finset.sum_apply] at hdi
        simp only [Pi.mul_apply, Pi.natCast_apply, Pi.smul_apply] at hdi
        rw [← hdi]
        exact Ideal.mul_mem_left _ _ hp𝔟
      have hP : 𝒫 (C.D.lev C.S i.2) = Set.range fun t : Finset C.S.primes =>
          (fun v : C.S.primes => C.D.pl v.1 i.2) '' (t : Set C.S.primes) := by
        ext T
        simp only [Set.mem_powerset_iff, Set.mem_range, ArtinAllFields.EF.Sh.Num.lev]
        constructor
        · intro hT
          refine ⟨Finset.univ.filter fun v : C.S.primes => C.D.pl v.1 i.2 ∈ T, Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
          · rintro ⟨v, hv, rfl⟩
            exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
          · obtain ⟨v, hv, rfl⟩ := hT hw
            exact ⟨⟨v, hv⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩), rfl⟩
        · rintro ⟨t, rfl⟩ w ⟨v, -, rfl⟩
          exact ⟨v.1, Finset.mem_coe.2 v.2, rfl⟩
      show ∑ᶠ T ∈ 𝒫 (C.D.lev C.S i.2), (-1 : ℤ) ^ T.ncard • Ideal.Quotient.mk 𝔟 (a (L (c i.2 (x * part T h)).out) i) = 0
      rw [hP, finsum_mem_range (fun t t' h' => Finset.coe_injective (hinj.image_injective h')), finsum_eq_sum_of_fintype]
      simp only [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hrep]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.2 hEi
      rw [map_sum] at h0
      simpa only [map_zsmul] using h0
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c i.2 z)
      have : c i.2 z ^ p ^ k = 1 := by
        rw [← hg, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hk g
      simp only [map_mul, map_pow, this, mul_one]
  · have tc : Filter.Tendsto (fun j => C.D.limCl C.S fun m => y (j, m)) (ArtinSoluble.NatHyperfilter : Filter ℕ)
        (nhds (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m))) := by
      obtain ⟨c0, -, hc0⟩ := isCompact_univ.ultrafilter_le_nhds (ArtinSoluble.NatHyperfilter.map fun j => C.D.limCl C.S fun m => y (j, m)) (by simp)
      exact tendsto_nhds_limUnder ⟨c0, by rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hc0⟩
    have ev1 := tc.eventually (hf0.eventually_eq (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m)))
    have ev : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a (L (c i.2 (y i)).out) i =
        a (L (f0 (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m))).out) i :=
      ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (ev1.mono fun j hj => (hlim fun m => y (j, m)).mono fun m hm =>
        congrArg (fun q => a (L q.out) (j, m)) (hm.trans hj))
    show 𝔯.x (fun i => a (L (c i.2 (y i)).out) i) - _ ∈ _
    rw [𝔯.lim.congr ev]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup
      (ClassGroupModTorsion.mk C.S (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m)))
    have e3 : L (f0 (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m))).out -
        L (ClassGroupModTorsion.mk C.S (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m))) ∈
          IsLocalRing.maximalIdeal 𝔯.Λ ^ e := by
      show L ((ClassGroupModTorsion.mk C.S (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m)) : ClassGroupModTorsion C.S) :
        ClassGroupModTorsion C.S ⧸ U.toSubgroup).out - _ ∈ _
      rw [hu]
      exact hU _ _ u.2
    have := add_mem (h2 (L (f0 (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y (j, m))).out)) e3
    rwa [sub_add_sub_cancel] at this

theorem exists_polar_stage_approximants (C : Ctx F W) {𝔯 : Rings p W} (pos : n ≠ 0) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {a : C.S.H} (ha : a ∈ C.S.U₀) (D : StageUnitBasis C y a) (X : StageCharacters C y D) :
    ∀ ν : DeepModulusLetter C.S 𝔯.Λ, ν.Polar (lastChr (y.map 𝔯.x)) → ∃ la, C.D.Approx 𝔯.x (ν.l ∘ ClassGroupModTorsion.mk ν.T) la ∧
      ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ArtinAllFields.Zeta.RankOneChains.IsPolar p (C.D.lev C.S i.2) fun z =>
        Ideal.Quotient.mk (stageCongruenceIdeal C y D.us i) (la i z * ((X.χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) := by
  classical
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  intro ν hν
  obtain ⟨T, mdl, l, hl⟩ := ν
  obtain ⟨hT, polarization_condition⟩ := hν
  dsimp only at hT polarization_condition ⊢
  subst hT
  have hχ1 := (lastChr_sub_one_not_isUnit_and_eq_one ok tors (le_rfl : C.S ≤ C.S)).2
  have hχeq : ∀ g g' : F.G, toG C.S g = toG C.S g' → lastChr (y.map 𝔯.x) g = lastChr (y.map 𝔯.x) g' := by
    intro g g' e
    have := hχ1 (g * g'⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have hto : ∀ t : ClassGroupModTorsion C.S, toG C.S t.out = t := fun t => Function.surjInv_eq (toG_surjective C.S) t
  have hout1 : ∀ g : F.G, lastChr (y.map 𝔯.x) (toG C.S g).out = lastChr (y.map 𝔯.x) g := fun g => hχeq _ _ (hto _)
  let ψ : ClassGroupModTorsion C.S →* 𝔯.Λˣ := MonoidHom.mk' (fun t => lastChr (y.map 𝔯.x) t.out) fun t1 t2 => by
    rw [← map_mul]
    exact hχeq _ _ (by rw [map_mul, hto, hto, hto])
  have hχl := (X.mdl C.S mdl).1
  let L : ClassGroupModTorsion C.S → 𝔯.Λ := fun t => l t * ((lastChr (y.map 𝔯.x) t.out : 𝔯.Λˣ) : 𝔯.Λ)
  have hL : ArtinAllFields.CyclicPatchedModules.IsLetter L := polar_letter_mul hl hχl
  have kill : ∀ (g : F.G) (a : C.S.primes → F.G),
      (p : 𝔯.Λ) ∣ ∑ J : Finset C.S.primes, (-1 : ℤ) ^ J.card • L (toG C.S g * ∏ v ∈ J, toG C.S (a v)) := by
    intro g a
    have e : ∑ J : Finset C.S.primes, (-1 : ℤ) ^ J.card • L (toG C.S g * ∏ v ∈ J, toG C.S (a v)) =
        ((lastChr (y.map 𝔯.x) g : 𝔯.Λˣ) : 𝔯.Λ) * ∑ J : Finset C.S.primes,
          (∏ v ∈ J, -((lastChr (y.map 𝔯.x) (a v) : 𝔯.Λˣ) : 𝔯.Λ)) * l (toG C.S g * ∏ v ∈ J, toG C.S (a v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hout : lastChr (y.map 𝔯.x) (toG C.S g * ∏ v ∈ J, toG C.S (a v)).out =
          lastChr (y.map 𝔯.x) g * ∏ v ∈ J, lastChr (y.map 𝔯.x) (a v) := by
        show ψ (toG C.S g * ∏ v ∈ J, toG C.S (a v)) = _
        rw [map_mul, map_prod]
        simp only [ψ, MonoidHom.mk'_apply, hout1]
      simp only [L, hout, Units.val_mul, Units.coe_prod, Finset.prod_neg, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      ring
    rw [e]
    exact Dvd.dvd.mul_left (polarization_condition g a) _
  choose f hf1 hf2 hf3 using polar_level C hL kill
  obtain ⟨J, hJ⟩ := 𝔯.lim.exists_limit f
    (fun y' => L (ClassGroupModTorsion.mk C.S (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => y' (j, m)))) hf3
  refine ⟨fun i z => f (J i) i z * ((X.χS i z⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1), ⟨fun i => ?_, fun y' => ?_⟩, ?_⟩
  · exact ArtinAllFields.Pat.UnitBasis.cls₂ (hf1 (J i) i) (polar_cls_comp (polar_cls_inv (X.cls i)) Units.val) fun u v => u * v
  · show 𝔯.x ((fun i => f (J i) i (y' i)) * fun i => ((X.χS i (y' i)⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) = _
    rw [map_mul, hJ]
    have e2 : 𝔯.x (fun i => ((X.χS i (y' i)⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) = _ := X.inv.lim y'
    rw [e2]
    simp only [L, derivativeLetter, Function.comp_apply, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul, MonoidHom.inv_apply]
    rw [mul_assoc, Units.mul_inv, mul_one]
  · filter_upwards [ArtinAllFields.Pat.StageUltrafilter₃.of_forall (P := fun i : StageIndex₂ => Set.InjOn (fun v => C.D.pl v i.2) (C.S.primes : Set F.Prime))
      fun _ => C.D.injOn C.S] with i hi
    have hpol' := hf2 (J i) i hi (stageCongruenceIdeal C y D.us i) (Ideal.subset_span ⟨none, rfl⟩)
    convert hpol' using 1
    funext z
    congr 1
    rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one]

end ArtinAllFieldsProofs.StageLimitDictionary
