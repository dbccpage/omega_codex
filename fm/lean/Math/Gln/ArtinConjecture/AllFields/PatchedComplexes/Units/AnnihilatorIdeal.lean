import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Shift
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.VanishingOrder
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat.UnitBasis
open ArtinSoluble Iwasawa Filter IsLocalRing ArtinAllFields.CyclicPatchedModules Function
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {M M' : Type} [AddCommGroup M] [AddCommGroup M']

def KillsG (φ : S.LevelClassGroup → M) : Prop :=
  ∀ g a, ∑ t : Finset S.primes, (-1 : ℤ) ^ t.card • φ (g * ∏ v ∈ t, S.art (S.incl v (S.proj v a))) = 0

theorem KillsG.map {φ : S.LevelClassGroup → M} (h : KillsG φ) (f : M →+ M') {φ' : S.LevelClassGroup → M'} (e : ∀ g, φ' g = f (φ g)) : KillsG (M := M') φ' := fun g a => by
  simpa only [map_sum, map_zsmul, map_zero, e] using congrArg f (h g a)

theorem killsG_of {A : Type} [CommRing A] (f : Iwasawa A S.LevelClassGroup →+ M) (h : ∀ j ∈ S.J A, f j = 0) : KillsG fun g => f (of A g) := fun g a => by
  have : ∏ v : S.primes, (1 + -of A (S.art (S.incl v (S.proj v a)))) ∈ S.J A := by
    rw [Fld.Lev.J, ← Finset.prod_coe_sort S.primes]
    exact Ideal.prod_mem_prod fun v _ => by rw [← sub_eq_add_neg, ← neg_sub]; exact neg_mem (Ideal.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
  rw [← h _ (Ideal.mul_mem_left _ (of A g) this), Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_zsmul, Finset.prod_neg, map_mul, map_prod, zsmul_eq_mul, mul_left_comm]; push_cast; rfl

theorem cls₂ {K X Y Z : Type} [Field K] [NumberField K] {S : Set (ArtinAllFields.Cx.Pl K)} {a : _ → X} {b : _ → Y} (ha : IsClassFn S a)
    (hb : IsClassFn S b) (f : X → Y → Z) : IsClassFn S fun x => f (a x) (b x) :=
  ⟨ha.smooth.comp₂ hb.smooth f, fun _ _ => by rw [ha.princ, hb.princ], fun _ _ h => by rw [ha.unram _ _ h, hb.unram _ _ h]⟩

theorem lc_mk {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) :
    IsLocallyConstant (QuotientGroup.mk' U.toSubgroup) :=
  fun _ => (@isOpen_discrete _ _ (QuotientGroup.discreteTopology U.isOpen) _).preimage QuotientGroup.continuous_mk

theorem isChr (U : OpenSubgroup S.LevelClassGroup) : S.IsChrCl (QuotientGroup.mk' U.toSubgroup) fun m => S.chrCl (QuotientGroup.mk' U.toSubgroup) m :=
  S.isChrCl (lc_mk U)

theorem polar_st (U : OpenSubgroup S.LevelClassGroup) : ∀ᶠ m in NatHyperfilter, ∀ (R : Type) [CommRing R] (φ : S.LevelClassGroup ⧸ U.toSubgroup → R),
    (KillsG fun g : S.LevelClassGroup => φ g) → Zeta.RankOneChains.IsPolar p (S.st m) fun x => φ (S.chrCl (QuotientGroup.mk' U.toSubgroup) m x) := by
  have H := isChr U
  generalize S.chrCl (QuotientGroup.mk' U.toSubgroup) = χ at H ⊢
  have : ∀ᶠ m in NatHyperfilter, ∀ h, ∃ a, ∀ t : Finset S.primes, χ m (part ((·.1.st m) '' (t : Set S.primes)) h) =
      QuotientGroup.mk' _ (∏ v ∈ t, S.art (S.incl v (S.proj v a))) := Fld.eventually_forall fun h => by
    refine (eventually_all.2 fun t : Finset S.primes => H.lim fun m => part ((·.1.st m) '' (t : Set S.primes)) (h m)).mono
      fun m e => ⟨S.localArtinSymbol h, fun t => (e t).trans (congrArg _ ?_)⟩
    have : {v : S.primes | ∀ᶠ m in NatHyperfilter, v.1.st m ∈ (·.1.st m) '' (t : Set S.primes)} = t := Set.ext fun v =>
      ⟨fun h => let ⟨_, b, u, hu, e⟩ := (S.bijOn_st.and h).exists; Subtype.ext (b.injOn u.2 v.2 e) ▸ hu,
        fun h => Eventually.of_forall fun _ => ⟨v, h, rfl⟩⟩
    rw [S.isRecCl.unram, S.localArtinSymbol_part, this, ← map_prod, ← S.prod_incl_proj (S.part _ _), ← Fintype.prod_ite_mem t]
    · exact congrArg _ (Finset.prod_congr rfl fun v _ => by rw [S.proj_part]; by_cases h : v ∈ t <;> simp [h])
    · exact .of_forall fun m v hv => by rw [ArtinAllFields.Cx.Lc.valuation_part, if_neg fun ⟨u, _, e⟩ => hv (.inl ⟨u, u.2, e⟩)]
  filter_upwards [this, S.bijOn_st] with m hm b R _ φ k
  refine ⟨cls₂ (H.cls m) (H.cls m) fun _ => φ, fun x h => ?_, (IsFiniteZpModule.exists_pow_mem U).imp fun k hk x y => ?_⟩
  · obtain ⟨a, ha⟩ := hm h
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (χ m x)
    have inj : Injective fun v : S.primes => v.1.st m := b.injOn.injective
    have e : 𝒫 S.st m = Set.range fun t : Finset S.primes => (·.1.st m) '' (t : Set S.primes) := by
      rw [← b.image_eq, Set.image_eq_range, ← Set.range_image]
      exact (Fintype.finsetEquivSet.surjective.range_comp _).symm
    rw [e, finsum_mem_range fun s t h => Finset.coe_injective (inj.image_injective h), finsum_eq_sum_of_fintype]
    simp only [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, map_mul, ha, ← hg]
    exact k g a
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (χ m y)
    rw [map_mul, map_pow, ← hg, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (hk g), mul_one]

theorem chr_lim (U : OpenSubgroup S.LevelClassGroup) (y : ∀ i, StageIdeles F i) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, S.chrCl (QuotientGroup.mk' U.toSubgroup) i.2 (y i) = limCl S y := by
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (NatHyperfilter.map fun j => S.recCl fun m => y (j, m)) (by simp)
  have t : Tendsto (fun j => S.recCl fun m => y (j, m)) NatHyperfilter (nhds (limCl S y)) := tendsto_nhds_limUnder ⟨g, hg⟩
  have lc := lc_mk U
  exact eventually_stageUltrafilter_iff.2 ((t.eventually (lc.eventually_eq _)).mono fun j h => ((isChr U).lim fun m => y (j, m)).mono fun m e => e.trans h)

theorem exists_sect {A Λ : Type} [CommRing A] [CommRing Λ] {x : A →+* Λ} (sx : Surjective x) {B : Ideal A} (hp : (p : A) ∈ B) (N : Ideal Λ) :
    ∃ s : Λ ⧸ B.map x →+ A ⧸ B, (∀ y ∈ N, s y = 0) ∧ ∀ y : Λ, ∃ a, Ideal.Quotient.mk B a = s y ∧ x a - y ∈ N := by
  let f : A ⧸ B →+* Λ ⧸ B.map x ⊔ N := Ideal.quotientMap _ x (Ideal.map_le_iff_le_comap.1 le_sup_left)
  have key : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R'), Surjective f → (p : R) = 0 → ∃ s : R' →+ R, ∀ y, f (s y) = y := by
    intro R R' _ _ f sf h
    have h' : (p : R') = 0 := by rw [← map_natCast f, h, map_zero]
    have : Module (ZMod p) R := AddCommGroup.zmodModule (by simp [h])
    have : Module (ZMod p) R' := AddCommGroup.zmodModule (by simp [h'])
    obtain ⟨s, hs⟩ := (f.toAddMonoidHom.toZModLinearMap p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sf)
    exact ⟨s.toAddMonoidHom, LinearMap.congr_fun hs⟩
  obtain ⟨s, hs⟩ := key _ _ f (Ideal.quotientMap_surjective sx) (Ideal.Quotient.eq_zero_iff_mem.2 hp)
  refine ⟨s.comp (Ideal.Quotient.factor le_sup_left).toAddMonoidHom,
    fun y h => (congrArg s (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right h))).trans s.map_zero, fun y => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s y)
  obtain ⟨_, hb', n, hn, e⟩ := Submodule.mem_sup.1 ((Ideal.Quotient.eq (x := x a)).1 ((congrArg f ha).trans (hs y)))
  obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective x sx).1 hb'
  refine ⟨a - b, by rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 hb, sub_zero]; exact ha, ?_⟩
  rwa [map_sub, sub_right_comm, ← e, add_sub_cancel_left]

theorem exists_level {A Λ : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] {x : A →+* Λ} (sx : Surjective x) {B : Ideal A} (hp : (p : A) ∈ B)
    {l : S.LevelClassGroup → Λ} (hl : IsLetter l) (k : KillsG fun g => Ideal.Quotient.mk (B.map x) (l g)) (n : ℕ) :
    ∃ (U : OpenSubgroup S.LevelClassGroup) (φ : S.LevelClassGroup ⧸ U.toSubgroup → A), (KillsG fun g : S.LevelClassGroup => Ideal.Quotient.mk B (φ g)) ∧
      ∀ g : S.LevelClassGroup, x (φ g) - l g ∈ maximalIdeal Λ ^ n := by
  obtain ⟨U, hU⟩ := hl n
  obtain ⟨s, s0, h⟩ := exists_sect sx hp (maximalIdeal Λ ^ n)
  choose a h1 h2 using h
  have e : ∀ g : S.LevelClassGroup, l (g : S.LevelClassGroup ⧸ U.toSubgroup).out - l g ∈ maximalIdeal Λ ^ n := fun g => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    rw [e]; exact hU g h h.2
  refine ⟨U, fun g => a (l g.out), k.map s fun g => ?_, fun g => by simpa using add_mem (h2 (l (g : S.LevelClassGroup ⧸ U.toSubgroup).out)) (e g)⟩
  rw [h1, ← sub_eq_zero, ← map_sub]; exact s0 _ (e g)

theorem exists_polar {A : StageIndex₂ → Type} {Λ : Type} [∀ i, CommRing (A i)] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {x : (∀ i, A i) →+* Λ} (hx : IsLim StageUltrafilter₃ x) {r : ℕ} (u : Fin (r + 1) → ∀ i, A i) {l : S.LevelClassGroup → Λ} (hl : IsLetter l)
    (k : KillsG fun g => Ideal.Quotient.mk (spanPSupIU p (x ∘ u)) (l g)) : ∃ f : ∀ i, StageIdeles F i → A i,
      (∀ i : StageIndex₂, IsClassFn (S.st i.2) (f i) ∧ Zeta.RankOneChains.IsPolar p (S.st i.2) fun y => Ideal.Quotient.mk (spanPSupIU p (u · i)) (f i y)) ∧
      ∀ y : ∀ i, StageIdeles F i, (x fun i => f i (y i)) = l (limCl S y) := by
  have map : ∀ {R : Type} [CommRing R] (z : (∀ i, A i) →+* R), (spanPSupIU p u).map z = spanPSupIU p (z ∘ u) := fun z => by
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, ← Set.range_comp]
  rw [← map] at k
  let P (i : StageIndex₂) (f : StageIdeles F i → A i) := IsClassFn (S.st i.2) f ∧ Zeta.RankOneChains.IsPolar p (S.st i.2) fun y => Ideal.Quotient.mk (spanPSupIU p (u · i)) (f y)
  suffices ∀ n : ℕ, ∃ f : ∀ i, StageIdeles F i → A i, (∀ i, P i (f i)) ∧ ∀ y : ∀ i, StageIdeles F i, (x fun i => f i (y i)) - l (limCl S y) ∈ maximalIdeal Λ ^ n by
    choose f h1 h2 using this
    obtain ⟨J, hJ⟩ := hx.exists_limit f _ h2
    exact ⟨fun i => f (J i) i, fun i => h1 _ i, hJ⟩
  intro n
  obtain ⟨U, φ, k, e⟩ := exists_level hx.surj (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) hl k n
  let f (i : StageIndex₂) (y : StageIdeles F i) := φ (S.chrCl (QuotientGroup.mk' U.toSubgroup) i.2 y) i
  have ev : ∀ᶠ i in StageUltrafilter₃, P i (f i) := StageUltrafilter₃.of_forall fun j => (polar_st U).mono fun m h =>
    ⟨cls₂ ((isChr U).cls m) ((isChr U).cls m) fun _ g => φ g (j, m), h _ (fun g => Ideal.Quotient.mk _ (φ g (j, m)))
      (k.map (Ideal.quotientMap _ (Pi.evalRingHom A (j, m)) (Ideal.map_le_iff_le_comap.1 (map _).le)).toAddMonoidHom fun _ => rfl)⟩
  refine ⟨fun i => if P i (f i) then f i else fun _ => 0, fun i => ?_, fun y => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact ⟨⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩, ⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp, 0, fun _ _ => rfl⟩
  · rw [hx.congr (b := φ (limCl S y))]
    · exact e _
    · filter_upwards [ev, chr_lim U y] with i a b
      rw [if_pos a, ← b]

theorem killsG_letter {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {𝔟 : Ideal (Iwasawa O Γ)}
    {χ : S.LevelClassGroup →ₜ* Γ} {l} (h : Kills 𝔟 χ l) : KillsG fun g => Ideal.Quotient.mk 𝔟 (of O (χ g) * l g) := by
  have hl := PolarWords.letter_mul χ h.1
  refine (killsG_of (.mk' (fun j => Ideal.Quotient.mk 𝔟 (integ (mapCoeff S.LevelClassGroup (algebraMap O _) j) fun g => of O (χ g) * l g))
    fun a b => by rw [map_add, hl.integ_linear.map_add, map_add]) fun j hj =>
      Ideal.Quotient.eq_zero_iff_mem.2 (PolarWords.integ_shift χ j h.1 ▸ h.2 j hj)).map (.id _) fun g => ?_
  rw [AddMonoidHom.id_apply, AddMonoidHom.mk'_apply, mapCoeff_of, hl.integ_of]

theorem zetaOne_mem {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : ArtinAllFields.Cx.Side p K} (κ : X.KroneckerData R)
    {S : Set (ArtinAllFields.Cx.Pl K)} (lev : ArtinAllFields.Cx.IsLev p S) (nil : IsNilpotent (p : R)) {𝔞 : Ideal R} (hp : (p : R) ∈ 𝔞) {χ : (ArtinAllFields.Cx.Af K)ˣ → R}
    (mul : ∀ x y, χ (x * y) = χ x * χ y) (cls : IsClassFn S χ) (k : Zeta.RankOneChains.IsPolar p S fun x => Ideal.Quotient.mk 𝔞 (χ x)) (g h) :
    (χ g - 1) * (χ h - 1) * Zeta.zetaOne κ S χ ∈ 𝔞 := by
  obtain ⟨κ', e⟩ := Zeta.exists_kernel_eq_map κ (Ideal.Quotient.mkₐ ℤ_[p] 𝔞)
  have m : Zeta.zetaOne κ' S (fun x => Ideal.Quotient.mk 𝔞 (χ x)) = Ideal.Quotient.mk 𝔞 (Zeta.zetaOne κ S χ) := by
    simpa only [comp_def, Ideal.Quotient.mkₐ_eq_mk] using Zeta.zetaOne_map κ lev nil (Ideal.Quotient.mkₐ ℤ_[p] 𝔞) (e 1 1) cls
  have p0 : (p : R ⧸ 𝔞) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hp
  have l := Zeta.zetaOne_lin κ' lev (p0 ▸ .zero) k.cls k.cls (Ideal.Quotient.mk 𝔞 ((χ g - 1) * (χ h - 1)) - 1)
  rw [← add_one_mul, sub_add_cancel, m, ← map_mul] at l
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← l, ← Zeta.zetaOne_second κ' lev p0 k.cls k.kills g h]
  exact congrArg _ (funext fun x => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul, map_mul, map_sub, map_one]; ring)

end ArtinAllFields.Pat.UnitBasis
