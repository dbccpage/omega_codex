import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Compression
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂

theorem dvd_compression_iff {A : Type} [CommRing A] {h m : ℕ} (a : Matrix (Fin h) (Fin m) A) (b : Matrix (Fin m) (Fin h) A)
    (Zx : Matrix (Fin h) (Fin h) A) (hba : b * a = 1) :
    a * b * Zx * (a * b) ∣ a * b * Zx ↔ ∃ Y : Matrix (Fin m) (Fin h) A, b * Zx * a * Y = b * Zx := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨b * M, ?_⟩
    have e1 : b * (a * b * Zx) = b * Zx := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hba, Matrix.one_mul]
    have e2 : b * (a * b * Zx * (a * b) * M) = b * Zx * a * (b * M) := by
      simp only [← Matrix.mul_assoc, hba, Matrix.one_mul]
    rw [← e2, ← hM, e1]
  · rintro ⟨Y, hY⟩
    refine ⟨a * Y, ?_⟩
    have e3 : a * b * Zx * (a * b) * (a * Y) = a * (b * Zx * a * Y) := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ b a, hba, Matrix.mul_one]
    rw [e3, hY, Matrix.mul_assoc]

theorem exists_denominator_notMem_of_prime_pow {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {P P' : Ideal R} {L : R} (hL : Prime L) (hLP : L ∈ P') (m : ℕ) (y : K)
    (h' : ∃ r, ∃ s ∉ P', algebraMap R K s * y = algebraMap R K r)
    (h : ∃ r, ∃ s ∉ P, algebraMap R K s * (algebraMap R K L ^ m * y) = algebraMap R K r) :
    ∃ r, ∃ s ∉ P, algebraMap R K s * y = algebraMap R K r := by
  obtain ⟨r, s, hs, hy⟩ := h'
  obtain ⟨r2, s2, hs2, hy2⟩ := h
  have hLs : ¬ L ∣ s := fun ⟨t, ht⟩ => hs (ht ▸ P'.mul_mem_right t hLP)
  have hinj := IsFractionRing.injective R K
  have key : L ^ m * r * s2 = r2 * s := by
    apply hinj
    simp only [map_mul, map_pow]
    rw [← hy, ← hy2]
    ring
  obtain ⟨t, ht⟩ : L ^ m ∣ r2 := hL.pow_dvd_of_dvd_mul_right m hLs ⟨r * s2, by rw [← key]; ring⟩
  refine ⟨t, s2, hs2, ?_⟩
  have hL0 : L ^ m ≠ 0 := pow_ne_zero _ hL.ne_zero
  have hs0 : algebraMap R K s ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    rintro rfl
    exact hs P'.zero_mem
  have e2 : r * s2 = t * s := by
    apply mul_left_cancel₀ hL0
    rw [ht] at key
    linear_combination key
  apply mul_left_cancel₀ hs0
  calc algebraMap R K s * (algebraMap R K s2 * y) = algebraMap R K (r * s2) := by
        rw [map_mul, ← hy]; ring
    _ = algebraMap R K (t * s) := by rw [e2]
    _ = algebraMap R K s * algebraMap R K t := by rw [map_mul]; ring

theorem divisorXi {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] :
    ∃ ι : Localization.AtPrime P →+* FractionRing R,
      ι.comp (algebraMap R _) = algebraMap R (FractionRing R) ∧ Function.Injective ι := by
  have hu : ∀ y : P.primeCompl, IsUnit (algebraMap R (FractionRing R) y) := by
    intro y
    refine IsUnit.mk0 _ ?_
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
    intro h0
    exact y.2 (by rw [h0]; exact P.zero_mem)
  refine ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu, ?_⟩
  rw [IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors).eq_iff,
    (IsFractionRing.injective R (FractionRing R)).eq_iff]

theorem mem_range_localization_of_pow_mul {R : Type} [CommRing R] [IsDomain R] {P P' : Ideal R} [P.IsPrime] [P'.IsPrime]
    {ι : Localization.AtPrime P →+* FractionRing R} (hι : ι.comp (algebraMap R _) = algebraMap R (FractionRing R))
    {ι' : Localization.AtPrime P' →+* FractionRing R} (hι' : ι'.comp (algebraMap R _) = algebraMap R (FractionRing R))
    {L : R} (hL : Prime L) (hLP : L ∈ P') (m : ℕ) (y' : Localization.AtPrime P') (z : Localization.AtPrime P)
    (hz : algebraMap R (FractionRing R) L ^ m * ι' y' = ι z) : ∃ y0, ι y0 = ι' y' := by
  have comp' : ∀ t, ι' (algebraMap R _ t) = algebraMap R (FractionRing R) t := fun t => by
    rw [← RingHom.comp_apply, hι']
  have comp : ∀ t, ι (algebraMap R _ t) = algebraMap R (FractionRing R) t := fun t => by
    rw [← RingHom.comp_apply, hι]
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (S := Localization.AtPrime P') P'.primeCompl y'
  obtain ⟨⟨r2, s2⟩, hs2⟩ := IsLocalization.surj (S := Localization.AtPrime P) P.primeCompl z
  have e1 := congrArg ι' hs
  rw [map_mul, comp', comp'] at e1
  have e2 := congrArg ι hs2
  rw [map_mul, comp, comp] at e2
  obtain ⟨t, s3, hs3, ht⟩ := exists_denominator_notMem_of_prime_pow (P := P) hL hLP m (ι' y') ⟨r, s, s.2, by rw [mul_comm]; exact e1⟩
    ⟨r2, s2, s2.2, by rw [hz, mul_comm]; exact e2⟩
  refine ⟨IsLocalization.mk' (Localization.AtPrime P) t (⟨s3, hs3⟩ : P.primeCompl), ?_⟩
  have hs30 : algebraMap R (FractionRing R) s3 ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
    rintro rfl
    exact hs3 P.zero_mem
  apply mul_left_cancel₀ hs30
  rw [ht, ← comp s3, ← comp t, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec' (Localization.AtPrime P) t (⟨s3, hs3⟩ : P.primeCompl)

theorem map_compressed_product {k A B : Type} [Field k] [CommRing A] [CommRing B] {Λ : Type} [CommRing Λ] {h m : ℕ}
    (a : Matrix (Fin h) (Fin m) k) (b : Matrix (Fin m) (Fin h) k) (Zm : Matrix (Fin h) (Fin h) Λ)
    (φ : A →+* B) (j : k →+* A) (x : Λ →+* A) (Y : Matrix (Fin m) (Fin h) A) :
    (b.map j * Zm.map x * a.map j * Y).map φ = b.map (φ.comp j) * Zm.map (φ.comp x) * a.map (φ.comp j) * Y.map φ ∧
      (b.map j * Zm.map x).map φ = b.map (φ.comp j) * Zm.map (φ.comp x) := by
  constructor <;> simp only [Matrix.map_mul, Matrix.map_map, RingHom.coe_comp]

variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

omit [CA.IsCNL O] in
variable (p O) in
theorem iwasawa_isDomain_and_uniqueFactorization (T : F.Lev) : IsDomain (Iwasawa O (ClassGroupModTorsion T)) ∧ UniqueFactorizationMonoid (Iwasawa O (ClassGroupModTorsion T)) := by
  obtain ⟨r, -, c, hc⟩ := exists_coords (p := p) T
  obtain ⟨e, -⟩ := hc O
  have : IsDomain (MvPowerSeries (Fin r) O) := RegularLocalRings.isDomain _
  exact ⟨MulEquiv.isDomain _ e.toRingEquiv.toMulEquiv,
    MulEquiv.uniqueFactorizationMonoid e.toRingEquiv.toMulEquiv.symm (RegularLocalRings.ufd _)⟩

omit [CA.IsCNL O] [PComplete p O] in
theorem exists_field_map_to_localization {T : F.Lev} (ev : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O) [(RingHom.ker ev).IsPrime] :
    ∃ j : k →+* Localization.AtPrime (RingHom.ker ev), ∀ a : O,
      algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev)) (algebraMap O _ a) = j (algebraMap O k a) := by
  have hu : ∀ y : nonZeroDivisors O, IsUnit (((algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev))).comp
      (algebraMap O (Iwasawa O (ClassGroupModTorsion T)))) y) := by
    intro y
    refine IsLocalization.map_units (Localization.AtPrime (RingHom.ker ev))
      (⟨algebraMap O _ (y : O), ?_⟩ : (RingHom.ker ev).primeCompl)
    show algebraMap O _ (y : O) ∉ RingHom.ker ev
    rw [RingHom.mem_ker, AlgHom.commutes]
    exact nonZeroDivisors.coe_ne_zero y
  exact ⟨IsLocalization.lift (M := nonZeroDivisors O) hu, fun a => (IsLocalization.lift_eq hu a).symm⟩

omit [CA.IsCNL O] [PComplete p O] [IsDomain O] [IsDiscreteValuationRing O] in
theorem isUnit_localization_of_eval_ne_zero {T : F.Lev} (ev : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O) [(RingHom.ker ev).IsPrime] (b : Iwasawa O (ClassGroupModTorsion T)) (hb : ev b ≠ 0) :
    IsUnit (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev)) b) :=
  IsLocalization.map_units _ (⟨b, by show b ∉ RingHom.ker ev; rwa [RingHom.mem_ker]⟩ : (RingHom.ker ev).primeCompl)


theorem divisor (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ)
    (hz : ∀ ν : Iwasawa O (ClassGroupModTorsion T), der χ ν 1 ≠ 0 → ∃ χ' : F.G →* Oˣ, IsPair T ρ χ' ∧ der χ' ν 1 ≠ 0 ∧ der χ' (xi T ρ) 1 = 0 ∧
      ((∀ q : Iwasawa O (ClassGroupModTorsion T), Prime q → q ∣ xi T ρ → der χ' q 1 = 0 → der χ q 1 = 0) → RegAt T Z (evalWords id (lets Z c) e) χ')) :
    RegAt T Z (evalWords id (lets Z c) e) χ := by
  classical
  obtain ⟨hdom, hufd⟩ := iwasawa_isDomain_and_uniqueFactorization p O T
  have le : S ≤ T := good.toIsDeepModulus.toDeepLE.le
  obtain ⟨ev, -, hev, hD⟩ := H.pair.exists_eval le
  obtain ⟨hz0, η, hη⟩ := good.simple H.pair H.zero H.sm
  obtain ⟨Dη, hDη, hLeib⟩ := hD η
  rw [hDη] at hη
  rw [hev] at hz0
  have hξ0 : xi T ρ ≠ 0 := by
    intro h0
    apply hη
    rw [h0, map_zero]
  obtain ⟨L, hLf, hLe⟩ : ∃ L ∈ UniqueFactorizationMonoid.factors (xi T ρ), ev L = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hξ0
    have h1 : ev (UniqueFactorizationMonoid.factors (xi T ρ)).prod = 0 := by
      have h2 : ev ((UniqueFactorizationMonoid.factors (xi T ρ)).prod * u) = 0 := by rw [hu]; exact hz0
      rw [map_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_right (u.isUnit.map ev).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h1
    obtain ⟨L, hL, hL0⟩ := h1
    exact ⟨L, hL, hL0⟩
  have hLp : Prime L := UniqueFactorizationMonoid.prime_of_factor L hLf
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = ((UniqueFactorizationMonoid.factors (xi T ρ)).erase L).prod := ⟨_, rfl⟩
  have hLν : Associated (L * ν) (xi T ρ) := by
    rw [hνdef, Multiset.prod_erase hLf]
    exact UniqueFactorizationMonoid.factors_prod hξ0
  have hνe : ev ν ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hLν
    apply hη
    rw [← hu, hLeib, hLeib]
    simp [map_mul, hLe, h0]
  obtain ⟨χ', hpair', hν', hξ', hreg'⟩ := hz ν (by rw [hev]; exact hνe)
  obtain ⟨ev', -, hev', -⟩ := hpair'.exists_eval (le_refl T)
  have hν'e : ev' ν ≠ 0 := by rw [← hev']; exact hν'
  have hL' : ev' L = 0 := by
    obtain ⟨u, hu⟩ := hLν
    have h3 : ev' (L * ν * u) = 0 := by rw [hu, ← hev']; exact hξ'
    rw [map_mul, map_mul] at h3
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact (mul_eq_zero.1 h4).resolve_right hν'e
    · exact absurd h4 (u.isUnit.map ev').ne_zero
  have hreg := hreg' (by
    intro q hq hqξ hq'
    rw [hev'] at hq'
    rw [hev]
    have hqLν : q ∣ L * ν := hqξ.trans hLν.symm.dvd
    rcases hq.dvd_or_dvd hqLν with hqL | hqν
    · obtain ⟨r, hr⟩ := hqL
      rcases hLp.irreducible.isUnit_or_isUnit hr with hu | hu
      · exact absurd hu hq.not_isUnit
      · have h5 : ev L = ev q * ev r := by rw [hr, map_mul]
        rw [hLe] at h5
        exact (mul_eq_zero.1 h5.symm).resolve_right (hu.map ev).ne_zero
    · obtain ⟨r, hr⟩ := hqν
      exact absurd (by rw [hr, map_mul, hq', zero_mul]) hν'e)

  obtain ⟨m, a, b, ζ, hab, hba, hζ, hN⟩ := compress H
  have hNT := hN T good
  have hζne : ∀ i, ζ i ≠ 0 := by
    intro i h0
    have h1 := congrFun hζ i
    simp only [Pi.pow_apply, Pi.one_apply, h0] at h1
    have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    rw [zero_pow hp] at h1
    exact zero_ne_one h1
  have hdet : ∀ (A : Type) [CommRing A] (j : k →+* A) (x : Iwasawa O (ClassGroupModTorsion T) →+* A),
      (∀ a, x (algebraMap O _ a) = j (algebraMap O k a)) →
      (b.map j * (Z T).map x * a.map j).det = (∏ i, j (c⁻¹ * ζ i)) * x (μ T) ^ m := by
    intro A _ j x hx
    have hdiag : ∀ i, (b.map j * (Z T).map x * a.map j) i i = j (c⁻¹ * ζ i) * x (μ T) := fun i => by
      rw [hNT A j x hx i i le_rfl, if_pos rfl]
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_congr rfl (fun i _ => hdiag i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · intro i i' hlt
      rw [hNT A j x hx i i' (le_of_lt hlt)]
      exact if_neg (ne_of_lt hlt)
  have hbaj : ∀ {A : Type} [CommRing A] (j : k →+* A), b.map j * a.map j = 1 := fun j => by
    rw [← Matrix.map_mul, hba, Matrix.map_one _ (map_zero j) (map_one j)]
  have hP : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hP' : (RingHom.ker ev').IsPrime := RingHom.ker_isPrime ev'
  obtain ⟨jχ, hjχ⟩ := exists_field_map_to_localization (k := k) ev
  obtain ⟨j', hj'⟩ := exists_field_map_to_localization (k := k) ev'
  obtain ⟨ιχ, hιχ, hιinj⟩ := divisorXi (RingHom.ker ev)
  obtain ⟨ι', hι', -⟩ := divisorXi (RingHom.ker ev')
  have cχ : ∀ t, ιχ (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev)) t) =
      algebraMap _ (FractionRing (Iwasawa O (ClassGroupModTorsion T))) t := fun t => by rw [← RingHom.comp_apply, hιχ]
  have c' : ∀ t, ι' (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev')) t) =
      algebraMap _ (FractionRing (Iwasawa O (ClassGroupModTorsion T))) t := fun t => by rw [← RingHom.comp_apply, hι']
  have hjK : ι'.comp j' = ιχ.comp jχ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors O)
    ext a'
    simp only [RingHom.comp_apply, ← hjχ, ← hj', cχ, c']
  unfold RegAt at hreg ⊢
  rw [← hab] at hreg ⊢
  obtain ⟨Y', hY'⟩ := (dvd_compression_iff (a.map j') (b.map j')
      ((Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev')))) (hbaj j')).1 (by
    have h6 := hreg (Localization.AtPrime (RingHom.ker ev')) j' (algebraMap _ _) hj'
      (fun t ht => isUnit_localization_of_eval_ne_zero ev' t (by rwa [← hev']))
    rwa [Matrix.map_mul] at h6)
  obtain ⟨Nχ, hNχ⟩ : ∃ N, N = b.map jχ * (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) * a.map jχ :=
    ⟨_, rfl⟩
  obtain ⟨Bχ, hBχ⟩ : ∃ B, B = b.map jχ * (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) := ⟨_, rfl⟩
  have hK2 : Nχ.map ιχ * Y'.map ι' = Bχ.map ιχ := by
    have h7 := congrArg (fun M => M.map ι') hY'
    simp only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, hjK, hι'] at h7
    rw [hNχ, hBχ]
    simp only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, hιχ]
    exact h7
  have hadj : ∀ i l, ιχ Nχ.det * ι' (Y' i l) = ιχ ((Nχ.adjugate * Bχ) i l) := by
    intro i l
    have h8 : (Nχ.map ιχ).adjugate * (Nχ.map ιχ * Y'.map ι') = (Nχ.map ιχ).adjugate * Bχ.map ιχ := by rw [hK2]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h8
    have h9 := congrFun (congrFun h8 i) l
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h9
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h9, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate,
      RingHom.mapMatrix_apply, ← Matrix.map_mul, Matrix.map_apply]
  obtain ⟨w, hw⟩ := (H.hμ T good.toIsDeepModulus).trans hLν.symm
  have hκ : IsUnit (∏ i, jχ (c⁻¹ * ζ i)) := by
    rw [← map_prod]
    exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (inv_ne_zero H.hc) (hζne i))).map jχ
  have hu : IsUnit ((∏ i, jχ (c⁻¹ * ζ i)) * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) ν ^ m) :=
    hκ.mul ((isUnit_localization_of_eval_ne_zero ev ν hνe).pow m)
  have he : (∏ i, jχ (c⁻¹ * ζ i)) * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) ν ^ m *
      algebraMap _ (Localization.AtPrime (RingHom.ker ev)) L ^ m =
      Nχ.det * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (w : Iwasawa O (ClassGroupModTorsion T)) ^ m := by
    rw [hNχ, hdet _ jχ _ hjχ, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, ← map_mul, ← map_mul, hw, mul_comm ν L]
  have hLm : algebraMap _ (Localization.AtPrime (RingHom.ker ev)) L ^ m =
      ↑hu.unit⁻¹ * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (w : Iwasawa O (ClassGroupModTorsion T)) ^ m * Nχ.det := by
    calc _ = (↑hu.unit⁻¹ * ((∏ i, jχ (c⁻¹ * ζ i)) * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) ν ^ m)) *
          algebraMap _ (Localization.AtPrime (RingHom.ker ev)) L ^ m := by rw [IsUnit.val_inv_mul, one_mul]
      _ = ↑hu.unit⁻¹ * ((∏ i, jχ (c⁻¹ * ζ i)) * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) ν ^ m *
          algebraMap _ (Localization.AtPrime (RingHom.ker ev)) L ^ m) := by ring
      _ = _ := by rw [he]; ring
  have hex : ∀ i l, ∃ y0, ιχ y0 = ι' (Y' i l) := by
    intro i l
    refine mem_range_localization_of_pow_mul hιχ hι' hLp (by rw [RingHom.mem_ker]; exact hL') m (Y' i l)
      (↑hu.unit⁻¹ * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (w : Iwasawa O (ClassGroupModTorsion T)) ^ m *
        (Nχ.adjugate * Bχ) i l) ?_
    rw [← cχ, ← map_pow ιχ, hLm, map_mul ιχ _ Nχ.det, mul_assoc, hadj, ← map_mul]
  choose Y0 hY0 using hex
  have hYm : (Matrix.of Y0).map ιχ = Y'.map ι' := by
    ext i' l'
    simp only [Matrix.map_apply, Matrix.of_apply, hY0]
  have hY : Nχ * Matrix.of Y0 = Bχ := by
    ext i l
    apply hιinj
    calc ιχ ((Nχ * Matrix.of Y0) i l) = ((Nχ * Matrix.of Y0).map ιχ) i l := rfl
      _ = (Nχ.map ιχ * Y'.map ι') i l := by rw [Matrix.map_mul, hYm]
      _ = ιχ (Bχ i l) := by rw [hK2]; rfl
  intro A _ j x hx hu'
  obtain ⟨φ, hφx, hφj⟩ : ∃ φ : Localization.AtPrime (RingHom.ker ev) →+* A,
      φ.comp (algebraMap _ _) = x ∧ φ.comp jχ = j := by
    have hφu : ∀ y : (RingHom.ker ev).primeCompl, IsUnit (x y) := fun y =>
      hu' y (by rw [hev]; exact fun h0 => y.2 (RingHom.mem_ker.2 h0))
    refine ⟨IsLocalization.lift (S := Localization.AtPrime (RingHom.ker ev)) hφu, IsLocalization.lift_comp hφu, ?_⟩
    apply IsLocalization.ringHom_ext (nonZeroDivisors O)
    ext a'
    simp only [RingHom.comp_apply, ← hjχ, ← hx]
    exact IsLocalization.lift_eq hφu _
  rw [Matrix.map_mul]
  refine (dvd_compression_iff (a.map j) (b.map j) ((Z T).map x) (hbaj j)).2 ⟨(Matrix.of Y0).map φ, ?_⟩
  have h10 : (Nχ * Matrix.of Y0).map φ = Bχ.map φ := by rw [hY]
  rw [hNχ, hBχ, (map_compressed_product a b (Z T) φ jχ _ _).1, (map_compressed_product a b (Z T) φ jχ _ (Matrix.of Y0)).2, hφx, hφj] at h10
  exact h10

end ArtinAllFieldsProofs.NoPoleAtZeros
