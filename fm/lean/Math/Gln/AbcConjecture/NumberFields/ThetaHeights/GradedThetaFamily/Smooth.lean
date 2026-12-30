module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.Base
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.DerivationLift
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Rank
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Smooth
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Transcendence
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Localisation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective TensorProduct

variable {g M : ℕ}

theorem trdeg_localizationAway {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem modularJacobian_update_eq_zero {M : ℕ} (f : Frame g M) {i j : BaseIndex g} (hij : i ≠ j) :
    modularJacobian (Function.update (fun s => thetaNull M (f s)) i (thetaNull M (f j))) = 0 := by
  rw [modularJacobian, smoothRing.jacobian, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem derivation_mem_range_of_modularJacobian {B : Type} [CommRing B] [Algebra B (TotalField g)]
    {h : BaseRing g} (hh : h ∈ modularRing g M)
    (hB : ∀ x : TotalField g, x ∈ (algebraMap B (TotalField g)).range ↔
      ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧ x * baseElement g h ^ m = baseElement g F)
    (f : Frame g M) (i : BaseIndex g) (E : Derivation ℂ (TotalField g) (TotalField g))
    (hE : ∀ F : BaseRing g, E (baseElement g F) =
      baseElement g (modularJacobian (Function.update (fun s => thetaNull M (f s)) i F)))
    {x : TotalField g} (hx : x ∈ (algebraMap B (TotalField g)).range) :
    E x ∈ (algebraMap B (TotalField g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : BaseRing g → BaseRing g := fun G => modularJacobian (Function.update (fun s => thetaNull M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : BaseRing g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (modularJacobian_mem_modularRing hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (modularJacobian_mem_modularRing hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination baseElement g h ^ m * h1

theorem trdeg_le_of_mul_pow_mem {B : Type} [CommRing B] [Algebra B (TotalField g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (TotalField g))) {h : BaseRing g} (hh : h ∈ modularRing g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧
      algebraMap B (TotalField g) b * baseElement g h ^ m = baseElement g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (modularRing g M) := by
  let h' : modularRing g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : modularRing g M →+* TotalField g := (baseElement g).toRingHom.comp (modularRing g M).val.toRingHom
  have hφ : Function.Injective φ := baseElement_injective.comp Subtype.val_injective
  have hφh : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (hφh.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* TotalField g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (modularRing g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (modularRing g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let ψq : L →ₐ[ℚ] TotalField g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (TotalField g)).toRatAlgHom b ∈ ψq.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : modularRing g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : modularRing g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have hpow : φ (s : modularRing g M) = φ h' ^ m := map_pow φ h' m
    rw [hpow] at hs
    refine mul_right_cancel₀ (pow_ne_zero m hφh) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ ψq.range :=
        trdeg_le_of_injective (((algebraMap B (TotalField g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective ψq hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (modularRing g M) := trdeg_localizationAway hh'

theorem away_le_away_natCast_mul {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : away K h ≤ away K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem exists_mul_pow_mem_away {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ away K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ away K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have hNm : (N : K) ∈ away K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem hNm l)) (mul_mem hl (pow_mem hNm k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem baseFieldMap_algebraMap (F : BaseRing g) :
    baseFieldMap g (algebraMap (BaseRing g) (BaseField g) F) = baseElement g F :=
  IsFractionRing.lift_algebraMap _ _

theorem baseFieldMap_sum_intCast_mul {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → BaseRing g) :
    baseFieldMap g (∑ i, (n i : BaseField g) * algebraMap (BaseRing g) (BaseField g) (F i)) =
      baseElement g (∑ i, (n i : BaseRing g) * F i) := by
  have e : (∑ i, (n i : BaseField g) * algebraMap (BaseRing g) (BaseField g) (F i)) =
      algebraMap (BaseRing g) (FractionRing (BaseRing g)) (∑ i, (n i : BaseRing g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (baseFieldMap g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem baseFieldMap_natCast_mul (c : ℕ) (F : BaseRing g) :
    baseFieldMap g ((c : BaseField g) * algebraMap (BaseRing g) (BaseField g) F) = c * baseElement g F := by
  have e : (c : BaseField g) * algebraMap (BaseRing g) (BaseField g) F =
      algebraMap (BaseRing g) (FractionRing (BaseRing g)) ((c : BaseRing g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (baseFieldMap g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem ThetaCone.finiteType_openRing (T : ThetaCone g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.openRing N k) := by
  have : Algebra.FiniteType ℤ T.cone.coordRing := inferInstance
  have : Algebra.FiniteType T.cone.coordRing (T.openRing N k) := by
    unfold ThetaCone.openRing away
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.coordRing) inferInstance inferInstance

theorem ThetaBase.smoothCharts {c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : ModularTranscendence g M) (T : ThetaBase g M c B)
    {h : BaseRing g} (hh : h ∈ modularRing g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : TotalField g, x ∈ (algebraMap B (TotalField g)).range ↔
      ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧ x * baseElement g h ^ m = baseElement g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (TotalField g) (W f) = baseElement g (frameForm M f))
    (hspan : Ideal.span (Set.range W) = ⊤) (P : Parallelism B (Characteristic g M) g (familyCoordinate M))
    (hP : ∀ j f, P.deriv j f = familyDerivation j f) :
    SmoothCharts B (familyCoordinate (g := g) M) ∧ ∀ a, P.Faithful a := by
  have hBK : Function.Injective (algebraMap B (TotalField g)) := T.injective
  have : FaithfulSMul B (TotalField g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, baseElement g (frameForm M f) ∈ (algebraMap B (TotalField g)).range :=
    fun f => ⟨W f, hW f⟩
  have htB : Algebra.trdeg ℚ B ≤ Fintype.card (BaseIndex g) :=
    (trdeg_le_of_mul_pow_mem hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (chart B (familyCoordinate (g := g) M) a) ≤ g := fun a =>
    trdeg_chart_le (C := (M ^ 2) ^ g) (familyCoordinate_ne_zero M) (fun m hm => by
      have := T.rank_piece_le hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (chart B (familyCoordinate (g := g) M) a) ∧ P.Faithful a := by
    intro a
    choose E hEF hEc using fun (l : Frame g M) (i : BaseIndex g) => T.exists_derivation_lift hM h2 hW' l i a
    refine P.smooth_chart (familyCoordinate_ne_zero M) a (fun l s => T.null (l s)) W hspan
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => hEc l i b) htB (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.algebraMap_null, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [modularJacobian_update_eq_zero l hij, map_zero]
    · intro l i b
      exact derivation_mem_range_of_modularJacobian hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem exists_smoothCharts_away {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : SmoothCharts (rationalHull (away K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → SmoothCharts (away K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (away K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (away K h) := by
    unfold away
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (away K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (away K h) (rationalHull (away K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => exists_forall_smooth_chart (B := away K h) (B' := rationalHull (away K h) K)
    (Algebra.algebraMapSubmonoid (away K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := away_le_away_natCast_mul (K := K) h hNK
  let _ : Algebra (away K h) (away K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (away K h) (away K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : away K h, ((algebraMap (away K h) (away K ((N : R) * h)) b : away K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have hNu : IsUnit (N : away K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ away K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : away K h)) (away K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact hNu.pow k
    · intro z
      obtain ⟨k, hk⟩ := exists_mul_pow_mem_away h hNK z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : away K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (away K h) (away K ((N : R) * h)) ((N : away K h) ^ k) : away K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : away K h)) (away K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : away K ((N : R) * h)) = (n c : away K ((N : R) * h)) * (k : away K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : away K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ hNu)

namespace ThetaCone

variable (T : ThetaCone g M)

theorem smoothCharts_rational (hM : 0 < M) (h2 : 2 ∣ M) (ht : ModularTranscendence g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : Parallelism (T.rationalRing N k) (Characteristic g M) g (familyCoordinate M))
    (hP : ∀ j f, P.deriv j f = familyDerivation j f) :
    SmoothCharts (T.rationalRing N k) (familyCoordinate (g := g) M) ∧ ∀ a, P.Faithful a := by
  obtain ⟨TB⟩ := T.exists_thetaBase_rational hN h k
  obtain ⟨n, -, hn⟩ := T.existsIntegerCombination k
  set h₀ : BaseRing g := ∑ σ, (n σ : BaseRing g) * (transversalElement M σ).1 with hh₀_def
  have hρ : baseFieldMap g (T.ρ (T.ch k)) = baseElement g h₀ := by
    rw [hn, hh₀_def]
    exact baseFieldMap_sum_intCast_mul n fun σ => (transversalElement M σ).1
  have hh : h₀ ∈ modularRing g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (transversalElement M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (baseFieldMap g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (baseFieldMap g)).symm)
    apply T.denominator_ne_zero hN k
    rw [ThetaCone.denominator, Ideal.Quotient.eq_zero_iff_mem, ← T.ker_ρ, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : TotalField g, x ∈ (algebraMap (T.rationalRing N k) (TotalField g)).range ↔
      ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧ x * baseElement g h₀ ^ m = baseElement g F := by
    intro x
    rw [← hρ, ← T.mem_rationalHull_iff_modularRing hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.c_pos.ne'
  let W : Frame g M → T.rationalRing N k := fun f => algebraMap ℚ (T.rationalRing N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.openRing N k) (T.rationalRing N k)
      (algebraMap T.cone.coordRing (T.openRing N k) (T.cone.classOf (T.cone.W (T.eΦ.symm f))))
  have hW : ∀ f, algebraMap (T.rationalRing N k) (TotalField g) (W f) = baseElement g (frameForm M f) := by
    intro f
    have e : algebraMap (T.rationalRing N k) (TotalField g) (W f) = algebraMap ℚ (TotalField g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.cone.W (T.eΦ.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have hcK : (T.c : TotalField g) ≠ 0 := Nat.cast_ne_zero.2 T.c_pos.ne'
    rw [e, T.algebraMap_classOf, T.ρ_W, Equiv.apply_symm_apply, baseFieldMap_natCast_mul, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ hcK, one_mul]
  have hspan : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.openRing N k) (T.rationalRing N k)))
      (T.span_jacobian hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.openRing N k) (T.rationalRing N k)
        (algebraMap T.cone.coordRing (T.openRing N k) (T.cone.classOf (T.cone.W φ))) =
        algebraMap ℚ (T.rationalRing N k) (T.c : ℚ) * W (T.eΦ φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.finiteType_openRing N k
  exact TB.smoothCharts hM h2 ht hh hh₀ hB W hW hspan P hP

theorem exists_smoothCharts (hM : 0 < M) (h2 : 2 ∣ M) (ht : ModularTranscendence g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, SmoothCharts (T.openRing N k) (familyCoordinate (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.N₀_pos
  have hR : ∀ k, SmoothCharts (T.rationalRing (2 * T.N₀) k) (familyCoordinate (g := g) M) := fun k => by
    obtain ⟨TB⟩ := T.exists_thetaBase_rational hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := TB.exists_parallelism hM h2
    exact (T.smoothCharts_rational hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => exists_smoothCharts_away (R := T.cone.coordRing) T.algebraMap_injective
    (T.denominator_ne_zero hN₀ k) (hR k)
  have hprod : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos hprod hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.denominator ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.coordRing) * T.denominator (2 * T.N₀) k := by
    simp only [ThetaCone.denominator, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show SmoothCharts (away (TotalField g) (T.denominator _ k)) _
  rw [e]
  exact H k _ hprod (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end ThetaCone

end AbcNumberFields.ThetaHeights
