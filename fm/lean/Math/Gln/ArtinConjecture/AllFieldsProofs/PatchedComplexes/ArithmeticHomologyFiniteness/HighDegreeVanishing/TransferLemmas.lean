import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Convolution
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

open ArtinAllFields.Cx.Lc
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem coef_mono {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} {U U' : Subgroup (GA K N)}
    (le : U' ≤ U) (π : Submodule R (GA K N → W)) : coef S U π ≤ coef S U' π :=
  fun _ ⟨m, inv, sm, C⟩ => ⟨m, fun u hu => inv u (le hu), sm, C⟩

theorem isMap_inc {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} {U U' : Subgroup (GA K N)}
    (le : U' ≤ U) (π : Submodule R (GA K N → W)) (A : Set (Pos K)) :
    (X.sys (coef S U π) A).IsMap (X.sys (coef S U' π) A) id id id where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub _ _ _ m := coef_mono le π m
  null _ _ _ _ h := by rw [List.map_id]; exact h

theorem isConv_mono {S : Set (Pl K)} {R : Type} [CommRing R] {U₁ U₂ U₂' : Subgroup (GA K N)} {t : (Af K)ˣ} {e : GA K N → R}
    (he : IsConv S U₁ U₂ t e) (le : U₂' ≤ U₂) : IsConv S U₁ U₂' t e :=
  { he with inv := fun u₁ h₁ u₂ h₂ x => he.inv u₁ h₁ u₂ (le h₂) x }

theorem isMap_tr {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} (lev : IsLev p S) {v : Pl K} (hv : v ∉ S)
    {U' : Subgroup (GA K N)} (hU : IsLevelSubgroup p U') (π : Submodule R (GA K N → W)) (A : Set (Pos K)) (hA : X.IsSupp S A) :
    (X.sys (coef S U' π) A).IsMap (X.sys (coef S (cong p K N) π) A) id id (conv S U' (heckeFn p R S v 0)) :=
  let C : Cv.SupportedCoefficientModule N R X S := ⟨⟨W, π, A, hA⟩, none, fun _ h => nomatch h⟩
  Cv.SupportedCoefficientModule.isMap_conv C isLv_congruence_group hU le_rfl (isConv_mono (isConv_hecke lev hv 0) hU.le)

theorem heckeFn_zero {R : Type} [CommRing R] (S : Set (Pl K)) (v : Pl K) (x : GA K N) :
    heckeFn p R S v 0 x = if x ∈ (cong p K N).map (part Sᶜ) then 1 else 0 := by
  have d : (ArtinAllFields.Cx.diag fun j : Fin N => if (j : ℕ) < 0 then (unif v)⁻¹ else 1) = 1 := by
    simp only [Nat.not_lt_zero, if_false]; exact map_one _
  have : (∃ u₁ ∈ cong p K N, ∃ u₂ ∈ cong p K N, x = part Sᶜ u₁ * ArtinAllFields.Cx.diag (fun j : Fin N => if (j : ℕ) < 0 then (unif v)⁻¹ else 1) * part Sᶜ u₂)
      ↔ x ∈ (cong p K N).map (part Sᶜ) := by
    rw [d, Subgroup.mem_map]
    constructor
    · rintro ⟨u₁, h₁, u₂, h₂, rfl⟩; exact ⟨u₁ * u₂, mul_mem h₁ h₂, by simp⟩
    · rintro ⟨u, h, rfl⟩; exact ⟨u, h, 1, one_mem _, by simp⟩
  simp only [heckeFn, Nat.zero_le, true_and, this, pow_zero, one_mul, Nat.choose_zero_succ]

theorem conv_eq {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} (v : Pl K) {U' : Subgroup (GA K N)}
    (hT : {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.Finite)
    {f : GA K N → W} (hf : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) :
    conv S U' (heckeFn p R S v 0) f = (({x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.ncard : ℕ) : R) • f := by
  set T := {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)} with hTdef
  funext a
  have step : ∀ x : GA K N ⧸ U'.map (part Sᶜ), heckeFn p R S v 0 x.out • f (a * x.out) = if x ∈ T then f a else 0 := by
    intro x
    rw [heckeFn_zero]
    by_cases h : x.out ∈ (cong p K N).map (part Sᶜ)
    · have hx : x ∈ T := h
      obtain ⟨u, hu, e⟩ := Subgroup.mem_map.1 h
      rw [if_pos h, if_pos hx, ← e, hf u hu, one_smul]
    · have hx : x ∉ T := h
      rw [if_neg h, if_neg hx, zero_smul]
  rw [conv, finsum_congr step, finsum_eq_sum_of_support_subset (s := hT.toFinset) _ (fun x hx => by
      rw [Function.mem_support] at hx
      rw [Set.Finite.coe_toFinset]
      by_contra h; exact hx (if_neg h)),
    Finset.sum_congr rfl (fun x hx => if_pos ((Set.Finite.mem_toFinset hT).1 hx)), Finset.sum_const, Pi.smul_apply,
    Nat.cast_smul_eq_nsmul, Set.ncard_eq_toFinset_card T hT]

theorem count [NeZero p] (S : Set (Pl K)) {U' : Subgroup (GA K N)} (hU : IsOpen (U' : Set (GA K N))) (le : U' ≤ cong p K N) :
    {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.Finite ∧
    1 ≤ {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.ncard ∧
    {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.ncard ≤ U'.relIndex (cong p K N) := by
  set T := {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)} with hTdef
  have fin : Finite (↥(cong p K N) ⧸ U'.subgroupOf (cong p K N)) :=
    Subgroup.index_ne_zero_iff_finite.1 (EpsilonCharacter.relIndex_ne hU isCompact_cong)
  have ex : ∀ x : T, ∃ g : ↥(cong p K N), part Sᶜ (g : GA K N) = (x : GA K N ⧸ U'.map (part Sᶜ)).out := fun x => by
    obtain ⟨g, hg, e⟩ := Subgroup.mem_map.1 x.2
    exact ⟨⟨g, hg⟩, e⟩
  choose g hg using ex
  let φ : T → ↥(cong p K N) ⧸ U'.subgroupOf (cong p K N) := fun x => (g x : ↥(cong p K N) ⧸ U'.subgroupOf (cong p K N))
  have inj : Function.Injective φ := by
    intro x y hxy
    have h := QuotientGroup.eq.1 hxy
    rw [Subgroup.mem_subgroupOf] at h
    have h' : ((x : GA K N ⧸ U'.map (part Sᶜ)).out)⁻¹ * (y : GA K N ⧸ U'.map (part Sᶜ)).out ∈ U'.map (part Sᶜ) := by
      rw [← hg x, ← hg y, ← map_inv, ← map_mul]
      exact Subgroup.mem_map_of_mem _ (by simpa using h)
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' (x : GA K N ⧸ U'.map (part Sᶜ)), ← QuotientGroup.out_eq' (y : GA K N ⧸ U'.map (part Sᶜ))]
    exact QuotientGroup.eq.2 h'
  have : Finite T := Finite.of_injective φ inj
  have hfin : T.Finite := Set.toFinite T
  refine ⟨hfin, ?_, ?_⟩
  · have x0 : (QuotientGroup.mk 1 : GA K N ⧸ U'.map (part Sᶜ)) ∈ T := by
      have e : (QuotientGroup.mk (QuotientGroup.mk 1 : GA K N ⧸ U'.map (part Sᶜ)).out : GA K N ⧸ U'.map (part Sᶜ)) = QuotientGroup.mk 1 :=
        QuotientGroup.out_eq' _
      have h := QuotientGroup.eq.1 e
      rw [mul_one] at h
      exact Subgroup.map_mono le (by simpa using h)
    exact (Set.ncard_pos hfin).2 ⟨_, x0⟩
  · rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective φ inj

theorem chain {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} (lev : IsLev p S) {v : Pl K} (hv : v ∉ S)
    {U' : Subgroup (GA K N)} (hU : IsLevelSubgroup p U') (π : Submodule R (GA K N → W)) (A : Set (Pos K)) (hA : X.IsSupp S A)
    (hT : {x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.Finite) :
    ∃ (inc : (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := A)).isDifferentialGraded₂.cx ⟶ (X.valid_sys (S := S) (U := U') (π := π) (A := A)).isDifferentialGraded₂.cx)
      (tr : (X.valid_sys (S := S) (U := U') (π := π) (A := A)).isDifferentialGraded₂.cx ⟶ (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := A)).isDifferentialGraded₂.cx),
      inc ≫ tr = (({x : GA K N ⧸ U'.map (part Sᶜ) | x.out ∈ (cong p K N).map (part Sᶜ)}.ncard : ℕ) : R) • 𝟙 _ := by
  have mi := isMap_inc X hU.le π A (S := S)
  have mt := isMap_tr X lev hv hU π A hA
  have hf := mi.isHom X.valid_sys X.valid_sys
  have hg := mt.isHom X.valid_sys X.valid_sys
  refine ⟨IsDifferentialGraded.toHom _ _ (Sys.map _ _ id id), IsDifferentialGraded.toHom _ _ (Sys.map _ _ id (conv S U' (heckeFn p R S v 0))), ?_⟩
  have hid : IsHom 0 (LinearMap.id : (X.sys (coef S (cong p K N) π) A).Ch →ₗ[R] _) := ⟨fun _ _ m => by simpa using m, fun _ => rfl⟩
  rw [← IsDifferentialGraded.toHom_comp _ _ _ hf hg, ← IsDifferentialGraded.toHom_id, ← IsDifferentialGraded.toHom_smul _ _ hid]
  congr 1
  apply Sys.hom_ext
  intro s hs a ha
  rw [LinearMap.comp_apply, mi.map_of ha, mt.map_of (mi.sub s hs a ha)]
  simp only [List.map_id, id]
  rw [conv_eq v hT (fun u hu b => ha.2.1 u hu b), LinearMap.smul_apply, LinearMap.id_apply]
  exact ((Sys.isCo_of _).lin s).smul _ a ha

open Matrix NumberField in
theorem mulVec_eq_of_pow_mulVec_eq_of_cong {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (odd : ℓ ≠ 2) {v : Pl K} (hv : v ∈ wild ℓ K) {γ : ArtinAllFields.Ch.GeneralLinearOver K N} {a u : GA K N}
    (hu : u ∈ cong ℓ K N) (m : evG v (a⁻¹ * rat γ * a) = evG v u) {n : ℕ} (n0 : n ≠ 0) {x : Fin N → K}
    (h : (γ ^ n).val *ᵥ x = x) : γ.val *ᵥ x = x := by
  let ι := algebraMap K (v.adicCompletion K)
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap ι.injective
  have key (g : Matrix (Fin N) (Fin N) K) : ι.mapMatrix g *ᵥ (ι ∘ x) = ι ∘ x ↔ g *ᵥ x = x := by
    simp only [funext_iff, RingHom.mapMatrix_apply, ← RingHom.map_mulVec, Function.comp_apply, ι.injective.eq_iff]
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K),
      (v.adicCompletionIntegers K).subtype.mapMatrix (1 + (ℓ : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K)) * t) =
        (evG v (a⁻¹ * rat γ * a)).val := by
    rw [m]
    choose t ht e using fun i j => exists_eq_mul.2 ((mem_cong.1 hu).2 i j)
    have : u.val - 1 = ℓ • of t := Matrix.ext fun i j => (e i j).trans (nsmul_eq_mul _ _).symm
    refine ⟨of fun i j => ⟨ev v (t i j), ht i j v⟩, ?_⟩
    rw [val_evalGL, ← RingHom.mapMatrix_apply, eq_add_of_sub_eq' this, nsmul_eq_mul]
    simp only [map_add, map_one, map_mul, map_natCast]; rfl
  obtain ⟨f, e⟩ : ∃ f : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K) →+* Matrix (Fin N) (Fin N) (v.adicCompletion K),
      f (1 + ℓ * t) = ι.mapMatrix γ.val := by
    refine ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (evG v a))).comp (v.adicCompletionIntegers K).subtype.mapMatrix, ?_⟩
    rw [RingHom.comp_apply, ht]
    exact congrArg Units.val (show evG v a * evG v (a⁻¹ * rat γ * a) * (evG v a)⁻¹ = evG v (rat γ) by simp only [map_mul, map_inv]; group)
  rw [← key, ← e]
  refine EpsilonCharacter.fixed_of_pow odd (fun u => (mem_wild.1 hv).ne ?_) f t n0 (by rwa [e, ← map_pow, key])
  rw [← ArtinSoluble.Z.K.Ad.v_alg, map_natCast]
  exact (Valuation.valuationSubring.integers Valued.v).one_of_isUnit u

open Matrix in
theorem isNeatOff_of_le_cong {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ 2) {S : Set (Pl K)} {v : Pl K} (hv : v ∈ wild ℓ K) (hS : v ∉ S)
    {U : Subgroup (GA K N)} (le : U ≤ cong ℓ K N) : IsNeatOff S U := by
  intro a γ hm hfin
  obtain ⟨u, hu, e⟩ := Subgroup.mem_map.1 hm
  have ev : evG v (a⁻¹ * rat γ * a) = evG v u := by
    have := congrArg (evG v) e
    simp only [evalGL_part, Set.mem_compl_iff, hS, not_false_eq_true, if_true] at this
    exact this.symm
  obtain ⟨n, n0, hn⟩ := hfin.exists_pow_eq_one
  have key : ∀ x : Fin N → K, γ.val *ᵥ x = x := fun x =>
    mulVec_eq_of_pow_mulVec_eq_of_cong odd hv (le hu) ev n0.ne' (by rw [hn]; simp)
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using this

theorem exists_primes (p s : ℕ) : ∃ L : Finset ℕ, L.card = s + 1 ∧ ∀ ℓ ∈ L, ℓ.Prime ∧ p < ℓ := by
  have inf : ({q | q.Prime} \ Set.Iic p).Infinite := Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic p)
  obtain ⟨L, hL, c⟩ := inf.exists_subset_card_eq (s + 1)
  exact ⟨L, c, fun ℓ h => by have := hL h; exact ⟨this.1, lt_of_not_ge this.2⟩⟩

theorem wild_disj {ℓ ℓ' : ℕ} (h : ℓ.Prime) (h' : ℓ'.Prime) (ne : ℓ ≠ ℓ') {v : Pl K} (hv : v ∈ wild ℓ K) (hv' : v ∈ wild ℓ' K) : False := by
  have cop : IsCoprime (ℓ : ℤ) (ℓ' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h h').2 ne)
  obtain ⟨a, b, e⟩ := cop.map (Int.castRingHom (NumberField.RingOfIntegers K))
  have : (1 : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
    rw [← e]
    simp only [eq_intCast, Int.cast_natCast]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hv) (v.asIdeal.mul_mem_left _ hv')
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem exists_free {L : Finset ℕ} {s : ℕ} (hL : L.card = s + 1) (pr : ∀ ℓ ∈ L, ℓ.Prime) {S : Set (Pl K)} (fin : S.Finite)
    (card : S.ncard ≤ s) : ∃ ℓ ∈ L, ∀ v ∈ S, v ∉ wild ℓ K := by
  by_contra H
  push Not at H
  obtain ⟨ℓ₀, h₀⟩ : L.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v₀, -, -⟩ := H ℓ₀ h₀
  have : Nonempty (Pl K) := ⟨v₀⟩
  choose! f hfS hfw using H
  obtain ⟨x, hx, y, hy, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := L) (t := fin.toFinset) (f := f)
    (by rw [← Set.ncard_eq_toFinset_card S fin]; omega) (fun ℓ h => by simpa using hfS ℓ h)
  exact wild_disj (pr x hx) (pr y hy) ne (hfw x hx) (e ▸ hfw y hy)

theorem isLv_cong_inf_cong {ℓ : ℕ} [Fact ℓ.Prime] : IsLevelSubgroup p (cong p K N ⊓ cong ℓ K N) where
  isOpen := isLv_congruence_group.isOpen.inter isLv_congruence_group.isOpen
  le := inf_le_left
  part T u hu := ⟨isLv_congruence_group.part T u hu.1, isLv_congruence_group.part T u hu.2⟩

theorem scalar {R : Type} [CommRing R] [IsSt p R] {m c : ℕ} (m1 : 1 ≤ m) (mc : m ≤ c) :
    ∃ (u r : R), IsUnit u ∧ r * (m : R) = u * (p : R) ^ c := by
  have hp := (Fact.out : p.Prime)
  set c' := m.factorization p
  set m₀ := m / p ^ c'
  have hm : p ^ c' * m₀ = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have cop : p.Coprime m₀ := Nat.coprime_ordCompl hp (by omega)
  have c'c : c' ≤ c := by
    have h1 : p ^ c' ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    have h2 : c' < p ^ c' := Nat.lt_pow_self hp.one_lt
    omega
  obtain ⟨k, hk⟩ := (IsSt.nil : IsNilpotent (p : R))
  have unit : IsUnit (m₀ : R) := by
    have : IsCoprime ((m₀ : ℕ) : ℤ) ((p ^ k : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right k cop.symm)
    have := this.map (Int.castRingHom R)
    have e : ((p ^ k : ℕ) : R) = 0 := by rw [Nat.cast_pow, hk]
    simp only [eq_intCast, Int.cast_natCast] at this
    rw [e] at this
    exact isCoprime_zero_right.1 this
  refine ⟨m₀, (p : R) ^ (c - c'), unit, ?_⟩
  rw [← hm, Nat.cast_mul, Nat.cast_pow]
  calc (p : R) ^ (c - c') * ((p : R) ^ c' * m₀) = m₀ * ((p : R) ^ (c - c') * (p : R) ^ c') := by ring
    _ = m₀ * (p : R) ^ c := by rw [← pow_add, Nat.sub_add_cancel c'c]

end ArtinAllFieldsProofs.NeatLevelResolution
