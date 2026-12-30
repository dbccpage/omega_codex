import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit.LcChi
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

theorem pow_sub_one_mem {p : ℕ} (hp : p.Prime) {R : Type} [CommRing R] {M : Ideal R} (hM : (p : R) ∈ M) {u : R} (hu : u - 1 ∈ M) :
    ∀ k : ℕ, u ^ p ^ k - 1 ∈ M ^ (k + 1)
  | 0 => by simpa using hu
  | k + 1 => by
    have z := pow_sub_one_mem hp hM hu k
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp (1 : R) (u ^ p ^ k - 1)
    rw [add_sub_cancel, one_pow, mul_one] at e
    have e' : u ^ p ^ (k + 1) - 1 = (u ^ p ^ k - 1) ^ p + (u ^ p ^ k - 1) * (p : R) * r := by
      rw [pow_succ, pow_mul, e]; ring
    rw [e']
    refine add_mem (Ideal.pow_le_pow_right (show k + 1 + 1 ≤ (k + 1) * p by nlinarith [hp.two_le])
      (by rw [pow_mul]; exact Ideal.pow_mem_pow z p)) ?_
    · rw [pow_succ]; exact Ideal.mul_mem_right r _ (Ideal.mul_mem_mul z hM)

theorem exists_max_pow_eq_bot {p : ℕ} {R : Type} [CommRing R] [h : IsSt p R] :
    ∃ N : ℕ, (letI := h.isLocal; maximalIdeal R ^ N) = ⊥ := by
  have := h.isLocal; have := h.artinian
  obtain ⟨N, e⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  exact ⟨N, by simpa [jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.zero_eq_bot] using e⟩

theorem p_mem_max {p : ℕ} {R : Type} [CommRing R] [h : IsSt p R] : (letI := h.isLocal; (p : R) ∈ maximalIdeal R) := by
  have := h.isLocal
  obtain ⟨k, hk⟩ := h.nil
  exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun u => not_isUnit_zero (hk ▸ u.pow k))

theorem eq_of_max {p : ℕ} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, IsLocalRing (R j)] (st : ∀ j, IsSt p (R j))
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {x : StageRingProduct R →+* Λ} (l : Pat.IsLim StageUltrafilter₃ x)
    {a b : StageRingProduct R} (h : ∀ n : ℕ, ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a i - b i ∈ maximalIdeal (R i.1) ^ n) : x a = x b := by
  classical
  obtain ⟨r, g, hsp, ker⟩ := l.ker
  have nil (i : StageIndex₂) (y : R i.1) (hy : y ∈ maximalIdeal (R i.1)) : IsNilpotent y := by
    obtain ⟨N, hN⟩ := @exists_max_pow_eq_bot p (R i.1) _ (st i.1)
    refine ⟨N, ?_⟩
    have := Ideal.pow_mem_pow hy N
    rw [show maximalIdeal (R i.1) ^ N = ⊥ from hN] at this
    exact (Ideal.mem_bot).1 this
  have key : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), maximalIdeal (R i.1) ≤ Ideal.span (Set.range (g · i)) := by
    by_contra hne
    have hne' := Ultrafilter.eventually_not.2 hne
    have ex (i : StageIndex₂) : ∃ y : R i.1, IsNilpotent y ∧
        (¬ maximalIdeal (R i.1) ≤ Ideal.span (Set.range (g · i)) → y ∉ Ideal.span (Set.range (g · i))) := by
      by_cases hi : maximalIdeal (R i.1) ≤ Ideal.span (Set.range (g · i))
      · exact ⟨0, IsNilpotent.zero, fun k => (k hi).elim⟩
      · obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hi
        exact ⟨y, nil i y hy, fun _ => hy'⟩
    choose y ny hy using ex
    have hm : x y ∈ maximalIdeal Λ := (FixedFieldPlaces.mem_max l st _).2 ⟨y, ny, rfl⟩
    rw [← hsp, Ideal.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    choose c' hc' using fun k => l.surj (c k)
    have h0 : x (y - ∑ k, c' k * g k) = 0 := by
      simp only [map_sub, map_sum, map_mul, hc', Function.comp_apply] at hc ⊢
      rw [hc, sub_self]
    obtain ⟨i, h1, h2⟩ := (((ker _).1 h0 1).and hne').exists
    apply hy i h2
    have hs : ∑ k, c' k i * g k i ∈ Ideal.span (Set.range (g · i)) :=
      Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have h1' : y i - ∑ k, c' k i * g k i ∈ Ideal.span (Set.range (g · i)) := by
      simpa [Finset.sum_apply] using h1
    simpa using add_mem h1' hs
  rw [← sub_eq_zero, ← map_sub, ker]
  intro n
  filter_upwards [key, h n] with i k e
  exact Ideal.pow_right_mono k n e

theorem isLocallyConstant_of_pow {p : ℕ} {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Group H] (f : G →* H) (k : ℕ)
    (h : ∀ g, f g ^ p ^ k = 1) : IsLocallyConstant f := by
  have hker : IsOpen ((f.ker : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono (H₁ := (powMonoidHom (p ^ k)).range) (by rintro _ ⟨g, rfl⟩; simp [MonoidHom.mem_ker, h])
      (IsFiniteZpModule.isOpen_range_pow G k)
  refine (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(fun y => g⁻¹ * y) ⁻¹' (f.ker : Set G), hker.preimage (continuous_const.mul continuous_id), by simp, fun y hy => ?_⟩
  have : f (g⁻¹ * y) = 1 := hy
  rw [map_mul, map_inv] at this
  exact (inv_mul_eq_one.1 this).symm

theorem classFn_comp {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {Y Z : Type} {la : (Af K)ˣ → Y}
    (h : IsClassFn S la) (g : Y → Z) : IsClassFn S (fun z => g (la z)) :=
  ⟨h.smooth.comp g, fun x u => congrArg g (h.princ x u), fun x u hu => congrArg g (h.unram x u hu)⟩

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯 : Rings p W} {T : F.Lev}

theorem exists_chi_of (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1)) {χ : F.G →* 𝔯.Λˣ}
    (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) :
    ∃ χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ, (∀ i, IsClassFn (C.D.lev T i.2) (χ' i)) ∧
      C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1)) ∧
      C.D.Approx 𝔯.x (derivativeLetter T χ 1 ∘ ClassGroupModTorsion.mk T) (fun i a => (χ' i a⁻¹ : 𝔯.R i.1)) := by
  classical
  have hp : p.Prime := Fact.out
  have : ∀ j, IsLocalRing (𝔯.R j) := fun j => (𝔯.st j).isLocal
  have mem (g : ClassGroupModTorsion T) (i : StageIndex₂) : ψ g i - 1 ∈ maximalIdeal (𝔯.R i.1) := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 (small g i))
  have powk (g : ClassGroupModTorsion T) (i : StageIndex₂) (k : ℕ) : ψ g i ^ p ^ k - 1 ∈ maximalIdeal (𝔯.R i.1) ^ (k + 1) :=
    pow_sub_one_mem hp (@p_mem_max p (𝔯.R i.1) _ (𝔯.st i.1)) (mem g i) k
  let φ : ∀ j : ℕ, ClassGroupModTorsion T →* (ℕ → 𝔯.R j) := fun j => MonoidHom.pi fun m => (Pi.evalMonoidHom (fun i : StageIndex₂ => 𝔯.R i.1) (j, m)).comp ψ
  have hloc (j : ℕ) : IsLocallyConstant ((φ j).toHomUnits.comp (ClassGroupModTorsion.mk T).toMonoidHom) := by
    obtain ⟨N, hN⟩ := @exists_max_pow_eq_bot p (𝔯.R j) _ (𝔯.st j)
    have hpow : ∀ g, (φ j).toHomUnits g ^ p ^ N = 1 := fun g => Units.ext (funext fun m => by
      have e : ψ g (j, m) ^ p ^ N - 1 ∈ maximalIdeal (𝔯.R j) ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) (powk g (j, m) N)
      rw [show maximalIdeal (𝔯.R j) ^ N = ⊥ from hN, Ideal.mem_bot, sub_eq_zero] at e
      simpa [φ] using e)
    exact (isLocallyConstant_of_pow (p := p) _ N hpow).comp_continuous (ClassGroupModTorsion.mk T).continuous
  choose χs hcls hlim using fun j => Num.exists_chrCl C.D T (hloc j)
  let χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ := fun i => (Units.map (Pi.evalMonoidHom (fun _ : ℕ => 𝔯.R i.1) i.2)).comp (χs i.1 i.2)
  have cl : ∀ i, IsClassFn (C.D.lev T i.2) (χ' i) := fun i => classFn_comp (hcls i.1 i.2) (Units.map (Pi.evalMonoidHom (fun _ : ℕ => 𝔯.R i.1) i.2))
  have ap1 : C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1)) := by
    refine ⟨fun i => classFn_comp (cl i) Units.val, fun a => ?_⟩
    let c : ℕ → T.LevelClassGroup := fun j => C.D.limCl T fun m => a (j, m)
    let L : T.LevelClassGroup := Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) c
    show 𝔯.x (fun i => (χ' i (a i) : 𝔯.R i.1)) = (χ (ClassGroupModTorsion.mk T L).out : 𝔯.Λ)
    have st1 : 𝔯.x (fun i => (χ' i (a i) : 𝔯.R i.1)) = 𝔯.x (fun i => ψ (ClassGroupModTorsion.mk T (c i.1)) i) := by
      rw [← sub_eq_zero, ← map_sub]
      refine factorsThroughGerm_of_isLim 𝔯.lim _ (Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => (hlim j fun m => a (j, m)).mono fun m e => ?_))
      rw [Pi.sub_apply, sub_eq_zero]
      show ((χs j m (a (j, m)) : (ℕ → 𝔯.R j)) m) = _
      rw [e]; rfl
    have st2 : (χ (ClassGroupModTorsion.mk T L).out : 𝔯.Λ) = 𝔯.x (ψ (ClassGroupModTorsion.mk T L)) := by
      rw [hχ]; congr 2; exact Function.surjInv_eq (toG_surjective T) _
    rw [st1, st2]
    obtain ⟨c0, -, hc0⟩ := isCompact_univ.ultrafilter_le_nhds (ArtinSoluble.NatHyperfilter.map c) (by simp)
    have tc : Filter.Tendsto c (ArtinSoluble.NatHyperfilter : Filter ℕ) (nhds L) :=
      tendsto_nhds_limUnder ⟨c0, by rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hc0⟩
    have te : Filter.Tendsto (fun j => ClassGroupModTorsion.mk T (c j) * (ClassGroupModTorsion.mk T L)⁻¹) (ArtinSoluble.NatHyperfilter : Filter ℕ) (nhds 1) := by
      simpa using (((ClassGroupModTorsion.mk T).continuous.tendsto L).comp tc).mul_const (ClassGroupModTorsion.mk T L)⁻¹
    refine eq_of_max (fun j => 𝔯.st j) 𝔯.lim fun k => ?_
    have hk : ∀ᶠ j in (ArtinSoluble.NatHyperfilter : Filter ℕ), ClassGroupModTorsion.mk T (c j) * (ClassGroupModTorsion.mk T L)⁻¹ ∈ (((powMonoidHom (p ^ k)).range : Subgroup (ClassGroupModTorsion T)) : Set (ClassGroupModTorsion T)) :=
      te.eventually_mem ((IsFiniteZpModule.isOpen_range_pow (ClassGroupModTorsion T) k).mem_nhds ⟨1, by simp⟩)
    refine Pat.eventually_stageUltrafilter_iff.2 (hk.mono fun j hj => .of_forall fun m => ?_)
    obtain ⟨y, hy⟩ := hj
    have hmk : ClassGroupModTorsion.mk T (c j) = y ^ p ^ k * ClassGroupModTorsion.mk T L := by
      rw [powMonoidHom_apply] at hy; rw [hy]; simp
    show ψ (ClassGroupModTorsion.mk T (c j)) (j, m) - ψ (ClassGroupModTorsion.mk T L) (j, m) ∈ maximalIdeal (𝔯.R j) ^ k
    rw [hmk, map_mul, Pi.mul_apply, map_pow, Pi.pow_apply]
    have : ψ y (j, m) ^ p ^ k * ψ (ClassGroupModTorsion.mk T L) (j, m) - ψ (ClassGroupModTorsion.mk T L) (j, m) =
        ψ (ClassGroupModTorsion.mk T L) (j, m) * (ψ y (j, m) ^ p ^ k - 1) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ k) (powk y (j, m) k))
  refine ⟨χ', cl, ap1, ⟨fun i => ?_, fun a => ?_⟩⟩
  · have e : (fun z => (χ' i z⁻¹ : 𝔯.R i.1)) = fun z => (((χ' i z)⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1) :=
      funext fun z => by rw [map_inv]
    rw [e]; exact classFn_comp (cl i) fun u : (𝔯.R i.1)ˣ => ((u⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)
  · have : Fact (1 < p) := ⟨hp.one_lt⟩
    have e1 := ap1.lim a
    simp only [Function.comp_apply, derivativeLetter, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul, MonoidHom.inv_apply] at e1 ⊢
    symm
    apply Units.inv_eq_of_mul_eq_one_right
    rw [← e1, ← map_mul]
    convert 𝔯.x.map_one using 2
    funext i
    simp [map_inv]

end ArtinAllFieldsProofs.ClassFunctionLimit.LcChi
