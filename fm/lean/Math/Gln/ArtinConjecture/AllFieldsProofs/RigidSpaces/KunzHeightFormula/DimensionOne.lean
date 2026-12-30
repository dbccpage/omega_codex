import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.KunzHeightFormula.FrobeniusDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RTangent1

open IsLocalRing

section Lengths

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem length_eq_sub_add (N : Submodule A M) :
    Module.length A M = Module.length A N + Module.length A (M ⧸ N) :=
  Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
    (LinearMap.exact_subtype_mkQ N)

theorem length_quot_add {N₁ N₂ : Submodule A M} (h : N₁ ≤ N₂) :
    Module.length A (M ⧸ N₁) =
      Module.length A (N₂ ⧸ N₁.comap N₂.subtype) + Module.length A (M ⧸ N₂) := by
  rw [length_eq_sub_add (N₂.map N₁.mkQ), (Submodule.quotientQuotientEquivQuotient N₁ N₂ h).length_eq]
  congr 1
  let f : N₂ →ₗ[A] M ⧸ N₁ := N₁.mkQ ∘ₗ N₂.subtype
  have hk : LinearMap.ker f = N₁.comap N₂.subtype := by
    simp [f, LinearMap.ker_comp]
  have hr : LinearMap.range f = N₂.map N₁.mkQ := by
    simp [f, LinearMap.range_comp]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))).length_eq.symm

theorem length_quot_smul_eq (x : A) (hx : ∀ m : M, x • m = 0 → m = 0) (F : Submodule A M)
    (hF : Module.length A (M ⧸ F) ≠ ⊤) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M x)) =
      Module.length A (F ⧸ LinearMap.range (LinearMap.lsmul A F x)) := by
  set X := LinearMap.range (LinearMap.lsmul A M x) with hX
  set Y := LinearMap.range (LinearMap.lsmul A F x) with hY
  set N₁ := Y.map F.subtype with hN₁
  have hmem : ∀ z, z ∈ N₁ ↔ ∃ m ∈ F, x • m = z := by
    intro z
    constructor
    · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, f.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
  have h1 : N₁ ≤ F := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := (hmem z).1 hz
    exact F.smul_mem x hm
  have h2 : N₁ ≤ X := by
    intro z hz
    obtain ⟨m, _, rfl⟩ := (hmem z).1 hz
    exact ⟨m, rfl⟩
  have e1 := length_quot_add h1
  have e2 := length_quot_add h2
  rw [hN₁, Submodule.comap_map_eq_of_injective F.injective_subtype] at e1
  have hinj : Function.Injective (LinearMap.lsmul A M x) := fun a b hab => by
    have := hx (a - b) (by rw [smul_sub]; exact sub_eq_zero.mpr hab)
    exact sub_eq_zero.mp this
  let e : M ≃ₗ[A] X := LinearEquiv.ofInjective _ hinj
  have h3 : F.map (e : M →ₗ[A] X) = N₁.comap X.subtype := by
    ext ⟨z, hz⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, hmem]
    constructor
    · rintro ⟨m, hm, hme⟩
      refine ⟨m, hm, ?_⟩
      have := congrArg Subtype.val hme
      exact this
    · rintro ⟨m, hm, hme⟩
      exact ⟨m, hm, Subtype.ext hme⟩
  have e3 : Module.length A (X ⧸ N₁.comap X.subtype) = Module.length A (M ⧸ F) :=
    (Submodule.Quotient.equiv F _ e h3).length_eq.symm
  rw [e3, e1, add_comm] at e2
  exact (WithTop.add_left_cancel hF e2).symm

theorem length_free_quot {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A M) (x : A) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M x)) =
      Fintype.card ι * Module.length A (A ⧸ Ideal.span {x}) := by
  let e : M ≃ₗ[A] (ι → A) := b.equivFun
  have h1 : (LinearMap.range (LinearMap.lsmul A M x)).map (e : M →ₗ[A] (ι → A)) =
      Submodule.pi Set.univ (fun _ => Ideal.span {x}) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      true_imp_iff, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩ i
      exact ⟨e m i, by simp [mul_comm]⟩
    · intro h
      choose w hw using h
      refine ⟨x • e.symm w, ⟨e.symm w, rfl⟩, ?_⟩
      ext i
      simp [← hw, mul_comm]
  rw [(Submodule.Quotient.equiv _ _ e h1).length_eq, (Submodule.quotientPi _).length_eq,
    Module.length_pi_of_fintype]
  simp [Finset.sum_const, nsmul_eq_mul]

end Lengths

def Fr (_p : ℕ) (R : Type) : Type := R

namespace Fr

variable (p : ℕ) (R : Type) [CommRing R]

instance instCommRing : CommRing (Fr p R) := inferInstanceAs (CommRing R)
instance instIsDomain [IsDomain R] : IsDomain (Fr p R) := inferInstanceAs (IsDomain R)
instance instIsLocalRing [IsLocalRing R] : IsLocalRing (Fr p R) := inferInstanceAs (IsLocalRing R)

def mk (x : R) : Fr p R := x

def val (x : Fr p R) : R := x

theorem mk_val (x : Fr p R) : mk p R (val p R x) = x := rfl

theorem val_mul (x y : Fr p R) : val p R (x * y) = val p R x * val p R y := rfl

theorem val_injective : Function.Injective (val p R) := fun _ _ h => h

variable [Fact p.Prime] [CharP R p]

instance instAlgebra : Algebra (Fr p R) R := (frobenius R p).toAlgebra

theorem algebraMap_apply (x : Fr p R) : algebraMap (Fr p R) R x = val p R x ^ p := rfl

theorem smul_def (x : Fr p R) (y : R) : x • y = val p R x ^ p * y := rfl

instance [IsLocalRing R] : IsLocalHom (algebraMap (Fr p R) R) :=
  ⟨fun x hx => (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp hx⟩

end Fr


section RingPart

variable {p : ℕ} [hp : Fact p.Prime]

theorem finiteDimensional_of_pow {F K : Type} [Field F] [Field K] [Algebra F K] [CharP K p]
    [ArtinAllFields.FFinite p K] (hpow : ∀ y : K, ∃ c : F, algebraMap F K c = y ^ p) :
    FiniteDimensional F K := by
  classical
  obtain ⟨n, s, hs⟩ := ArtinAllFields.RelPerf.exists_gens p K
  refine ⟨⟨Finset.univ.image s, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro a
  obtain ⟨c, d, rfl⟩ := hs a
  rw [CharP.cast_eq_zero, zero_mul, add_zero]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨e, he⟩ := hpow (c i)
  rw [← he, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem length_range_lsmul {R : Type} [CommRing R] [CharP R p] (x : Fr p R) :
    Module.length (Fr p R) (R ⧸ LinearMap.range (LinearMap.lsmul (Fr p R) R x)) =
      Module.length (Fr p R) (R ⧸ Ideal.span {Fr.val p R x ^ p}) := by
  have h : LinearMap.range (LinearMap.lsmul (Fr p R) R x) =
      (Ideal.span {Fr.val p R x ^ p}).restrictScalars (Fr p R) := by
    ext y
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton', LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [LinearMap.lsmul_apply, Fr.smul_def, mul_comm]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [LinearMap.lsmul_apply, Fr.smul_def, mul_comm]⟩
  rw [(Submodule.quotEquivOfEq _ _ h).length_eq,
    (Submodule.Quotient.restrictScalarsEquiv (Fr p R) (Ideal.span {Fr.val p R x ^ p})).length_eq]

theorem ring_length_identity {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [CharP R p] [ArtinAllFields.FFinite p R]
    (hm : maximalIdeal R ≠ ⊥) [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p]
    [ArtinAllFields.FFinite p K] [FiniteDimensional (ResidueField (Fr p R)) (ResidueField R)] :
    Module.finrank (frobenius K p).fieldRange K =
      p * Module.finrank (ResidueField (Fr p R)) (ResidueField R) := by
  classical
  have hp1 := hp.out.one_le
  have := finiteDimensional_of_fFinite (p := p) (K := K)
  set n := Module.finrank (frobenius K p).fieldRange K with hn
  let B₀ := Module.finBasis (frobenius K p).fieldRange K
  have hint : ∀ i, ∃ s : nonZeroDivisors R, ∃ a : R, algebraMap R K a = (s : R) • B₀ i := by
    intro i
    obtain ⟨s, a, ha⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors R) (B₀ i)
    exact ⟨s, a, ha⟩
  choose s a ha using hint
  have hu : ∀ i, algebraMap R K (s i : R) ^ p ∈ (frobenius K p).fieldRange :=
    fun i => ⟨_, frobenius_def _ _⟩
  have hu0 : ∀ i, (⟨_, hu i⟩ : (frobenius K p).fieldRange) ≠ 0 := by
    intro i h
    have h' := congrArg Subtype.val h
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (s i).2
      (pow_eq_zero_iff hp.out.ne_zero |>.mp h')
  let w : Fin n → ((frobenius K p).fieldRange)ˣ := fun i => Units.mk0 _ (hu0 i)
  let B := B₀.unitsSMul w
  let b : Fin n → R := fun i => a i * (s i : R) ^ (p - 1)
  have hb : ∀ i, algebraMap R K (b i) = B i := by
    intro i
    rw [Module.Basis.unitsSMul_apply]
    have e1 : algebraMap R K (b i) = algebraMap R K (a i) * algebraMap R K (s i : R) ^ (p - 1) := by
      simp [b]
    rw [e1, ha, Algebra.smul_def, Units.smul_def]
    change _ = (algebraMap R K (s i : R) ^ p) * B₀ i
    rw [show algebraMap R K (s i : R) ^ p =
      algebraMap R K (s i : R) * algebraMap R K (s i : R) ^ (p - 1) by
        rw [← pow_succ']; congr 1; omega]
    ring
  have hli : LinearIndependent (Fr p R) b := by
    rw [linearIndependent_iff']
    intro t g hg i hi
    have hmem : ∀ j, algebraMap R K (Fr.val p R (g j)) ^ p ∈ (frobenius K p).fieldRange :=
      fun j => ⟨_, frobenius_def _ _⟩
    have h1 : ∑ j ∈ t, (⟨_, hmem j⟩ : (frobenius K p).fieldRange) • B j = 0 := by
      have := congrArg (algebraMap R K) hg
      simp only [map_sum, Fr.smul_def, map_mul, map_pow, hb, map_zero] at this
      exact this
    have h2 := (linearIndependent_iff'.mp B.linearIndependent) t _ h1 i hi
    have h3 : algebraMap R K (Fr.val p R (g i)) ^ p = 0 := congrArg Subtype.val h2
    have h4 := (pow_eq_zero_iff hp.out.ne_zero).mp h3
    exact Fr.val_injective p R (IsFractionRing.injective R K (by rw [h4]; exact (map_zero (algebraMap R K)).symm))
  have hden : ∀ y : R, ∃ d : R, d ≠ 0 ∧ d ^ p * y ∈ Submodule.span (Fr p R) (Set.range b) := by
    intro y
    have hz : ∀ i, ∃ z : K, z ^ p = (B.repr (algebraMap R K y) i : K) := by
      intro i
      obtain ⟨z, hz⟩ := (B.repr (algebraMap R K y) i).2
      exact ⟨z, by rw [← frobenius_def]; exact hz⟩
    choose z hz using hz
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ z
    choose α hα using fun i => hd i (Finset.mem_univ i)
    refine ⟨d, nonZeroDivisors.ne_zero d.2, ?_⟩
    have key : (d : R) ^ p * y = ∑ i, α i ^ p * b i := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_pow, map_sum]
      conv_lhs => rw [← B.sum_repr (algebraMap R K y)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hα i, hb]
      rw [show ((d : R) • z i) = algebraMap R K d * z i from Algebra.smul_def _ _, mul_pow, hz,
        mul_assoc]
      rfl
    rw [key]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : α i ^ p * b i = (Fr.mk p R (α i)) • b i := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨m, gens, hgens⟩ := ArtinAllFields.RelPerf.exists_gens p R
  choose dd hdd0 hdd using fun j : Fin m => hden (gens j)
  let c : Fr p R := Fr.mk p R (∏ j, dd j)
  have hcF : ∀ y : R, c • y ∈ Submodule.span (Fr p R) (Set.range b) := by
    intro y
    obtain ⟨cc, d, rfl⟩ := hgens y
    rw [CharP.cast_eq_zero, zero_mul, add_zero, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have e : c • (cc j ^ p * gens j) =
        (Fr.mk p R (cc j * ∏ k ∈ Finset.univ.erase j, dd k)) • (dd j ^ p * gens j) := by
      simp only [Fr.smul_def]
      change (∏ k, dd k) ^ p * (cc j ^ p * gens j) =
        (cc j * ∏ k ∈ Finset.univ.erase j, dd k) ^ p * (dd j ^ p * gens j)
      rw [← Finset.mul_prod_erase Finset.univ dd (Finset.mem_univ j)]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (hdd j)
  have hc0 : Fr.val p R c ^ p ∈ nonZeroDivisors R := by
    apply mem_nonZeroDivisors_of_ne_zero
    apply pow_ne_zero
    show (∏ j, dd j) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hdd0 j
  set e := Module.length (ResidueField (Fr p R)) (ResidueField R) with he
  have heE : e = Module.finrank (ResidueField (Fr p R)) (ResidueField R) :=
    Module.length_eq_finrank _ _
  have hlen : ∀ x : Fr p R, Fr.val p R x ^ p ∈ nonZeroDivisors R →
      Module.length (Fr p R) (R ⧸ LinearMap.range (LinearMap.lsmul (Fr p R) R x)) =
        Ring.ord R (Fr.val p R x ^ p) * e := by
    intro x _
    rw [length_range_lsmul, IsLocalRing.length_restrictScalars (Fr p R) R (R ⧸ Ideal.span {Fr.val p R x ^ p})]
    rfl
  let F := Submodule.span (Fr p R) (Set.range b)
  have hF : Module.length (Fr p R) (R ⧸ F) ≠ ⊤ := by
    have hle : LinearMap.range (LinearMap.lsmul (Fr p R) R c) ≤ F := by
      rintro _ ⟨y, rfl⟩
      exact hcF y
    have hs : Function.Surjective (Submodule.factor hle) := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    have h1 := Module.length_le_of_surjective _ hs
    rw [hlen c hc0] at h1
    refine ne_top_of_le_ne_top ?_ h1
    rw [heE]
    exact WithTop.mul_ne_top (Ring.ord_ne_top hc0) (WithTop.natCast_ne_top _)
  obtain ⟨t, htm, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have htnz : t ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ht0
  have htpnz : t ^ p ∈ nonZeroDivisors R := pow_mem htnz p
  let tR : Fr p R := Fr.mk p R t
  have hx : ∀ y : R, tR • y = 0 → y = 0 := by
    intro y hy
    rw [Fr.smul_def] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ ht0)
  have h_a := length_quot_smul_eq tR hx F hF
  have h_b := length_free_quot (Module.Basis.span hli) tR
  have h_c : Module.length (Fr p R) (Fr p R ⧸ Ideal.span {tR}) = Ring.ord R t := rfl
  rw [h_b, h_c, Fintype.card_fin, hlen tR htpnz] at h_a
  change Ring.ord R (t ^ p) * e = _ at h_a
  rw [Ring.ord_pow htnz, heE] at h_a
  have hℓ : Ring.ord R t ≠ ⊤ := Ring.ord_ne_top htnz
  have hℓ0 : Ring.ord R t ≠ 0 := by
    rw [Ring.ord, ne_eq, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal t).mp htm
  obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp hℓ
  rw [← hL] at h_a hℓ0
  have hL0 : L ≠ 0 := by rintro rfl; exact hℓ0 rfl
  have h_n : p * L * Module.finrank (ResidueField (Fr p R)) (ResidueField R) = n * L := by
    have := h_a
    simp only [nsmul_eq_mul] at this
    exact_mod_cast this
  have : (p * Module.finrank (ResidueField (Fr p R)) (ResidueField R)) * L = n * L := by
    rw [← h_n]; ring
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hL0) this).symm

theorem ring_main {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [CharP R p] [ArtinAllFields.FFinite p R] (hm : maximalIdeal R ≠ ⊥)
    [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p] [ArtinAllFields.FFinite p K] :
    ArtinAllFields.tanDim (RingHom.id K) = ArtinAllFields.tanDim (RingHom.id (ResidueField R)) + 1 := by
  have hchar : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue R), CharP.cast_eq_zero, map_zero])
  have hpowk : ∀ y : ResidueField R, ∃ c : ResidueField (Fr p R),
      algebraMap (ResidueField (Fr p R)) (ResidueField R) c = y ^ p := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    exact ⟨residue (Fr p R) (Fr.mk p R a), by
      rw [ResidueField.algebraMap_residue, Fr.algebraMap_apply, map_pow]; rfl⟩
  have hrangek : ∀ c : ResidueField (Fr p R), ∃ y : ResidueField R,
      algebraMap (ResidueField (Fr p R)) (ResidueField R) c = y ^ p := by
    intro c
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact ⟨residue R (Fr.val p R a), by
      rw [ResidueField.algebraMap_residue, Fr.algebraMap_apply, map_pow]⟩
  have : FiniteDimensional (ResidueField (Fr p R)) (ResidueField R) :=
    finiteDimensional_of_pow hpowk
  have hk := finrank_eq_pow_tanDim hpowk hrangek
  have hK := finrank_frob (p := p) K
  have key := ring_length_identity (p := p) (K := K) hm
  rw [hK, hk, ← pow_succ'] at key
  exact Nat.pow_right_injective hp.out.two_le key

end RingPart
