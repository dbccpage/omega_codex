import Gln.ForMathlib.NumberTheory.SphericalFunctions.Spherical

open Finset Matrix MvPolynomial

namespace Science.SphericalFunctions

open SplitGroups (HeckeAlgebra)

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

omit [IsFractionRing R K] in
private theorem satakeTransform_eq_pair {x : Fin n → (AddMonoidAlgebra ℂ (Fin n → ℤ))ˣ}
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    (T : HeckeAlgebra ℂ (maximalCompact R K n)) :
    satakeTransform R ϖ T = pair ℂ _ (sphericalVector R ϖ x)
      (T (MonoidAlgebra.single ((1 : GL (Fin n) K) : _ ⧸ maximalCompact R K n) 1)) := by
  rw [pair_apply]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [sphericalVector, prod_zpow_eq_single hx, smul_smul, AddMonoidAlgebra.smul_single',
    mul_one]

variable [Finite (IsLocalRing.ResidueField R)]

private theorem pair_apply_eq_mul (hϖ : IsUniformizer R ϖ)
    (T : HeckeAlgebra ℂ (maximalCompact R K n)) (v : MonoidAlgebra ℂ (_ ⧸ maximalCompact R K n)) :
    pair ℂ _ (sphericalVector R ϖ (laurentX n)) (T v) =
      satakeTransform R ϖ T * pair ℂ _ (sphericalVector R ϖ (laurentX n)) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, mul_add]
  | single y r =>
    obtain ⟨u, hu, k, hk, h⟩ := iwasawaExponent_spec hϖ y.out
    generalize iwasawaExponent R ϖ y.out = m at h
    have hy : y = (u * torus ϖ m : GL (Fin n) K) := by
      rw [← QuotientGroup.out_eq' y, h, QuotientGroup.mk_mul_of_mem _ hk]
    have := sphericalVector_mul_left hϖ (laurentX n) hu m
    rw [pair_single, mul_smul_comm, ← mul_one r, ← MonoidAlgebra.smul_single', map_smul, map_smul,
      mul_one, hy, SplitGroups.HeckeAlgebra.apply_single T, pair_cosetRep (sphericalVector_mul_right hϖ _) this,
      ← satakeTransform_eq_pair fun _ => rfl, apply_out (sphericalVector_mul_right hϖ _),
      ← mul_one (u * torus ϖ m), this, sphericalVector_one hϖ, mul_one, mul_comm]

private theorem pair_orbitSum_torus (hϖ : IsUniformizer R ϖ) {l : Fin n → ℤ} (hl : Antitone l)
    {q : ℂ} (hq : q = Nat.card (IsLocalRing.ResidueField R))
    (x : Fin n → (AddMonoidAlgebra ℂ (Fin n → ℤ))ˣ) :
    pair ℂ (maximalCompact R K n) (sphericalVector R ϖ x) (orbitSum ℂ finite_orbit (torus ϖ l)) =
      sqrtCard R ^ twoRho l • hallLittlewoodLaurent (algebraMap ℂ _ q⁻¹) l x := by
  rw [pair_orbitSum, heckeOperator_sphericalVector hϖ x hl hq, sphericalVector_one hϖ, mul_one]

theorem satakeTransform_doubleCoset (hϖ : IsUniformizer R ϖ) {l : Fin n → ℤ} (hl : Antitone l)
    {q : ℂ} (hq : q = Nat.card (IsLocalRing.ResidueField R))
    {x : Fin n → (AddMonoidAlgebra ℂ (Fin n → ℤ))ˣ}
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) :
    ∃ T : HeckeAlgebra ℂ (maximalCompact R K n),
      ⇑T.coeff = (MulAction.orbit (maximalCompact R K n)
        (torus ϖ l : _ ⧸ maximalCompact R K n)).indicator 1 ∧
      satakeTransform R ϖ T =
        sqrtCard R ^ twoRho l • hallLittlewoodLaurent (algebraMap ℂ _ q⁻¹) l x := by
  obtain ⟨T, hT⟩ := SplitGroups.HeckeAlgebra.exists_apply_one_eq fun _ =>
    cosetRep_orbitSum (C := ℂ) (H := maximalCompact R K n) finite_orbit (torus ϖ l)
  refine ⟨T, ?_, ?_⟩
  · rw [SplitGroups.HeckeAlgebra.coeff, hT, coeff_orbitSum]
  · rw [satakeTransform_eq_pair hx, hT, pair_orbitSum_torus hϖ hl hq]

theorem satake_isomorphism (hϖ : IsUniformizer R ϖ) :
    ∃ S : HeckeAlgebra ℂ (maximalCompact R K n) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ),
      (∀ T, S T = satakeTransform R ϖ T) ∧ Function.Injective S ∧
      ∀ f, f ∈ S.range ↔ ∀ (w : Equiv.Perm (Fin n)) m, f.coeff (m ∘ w) = f.coeff m := by
  have hx : ∀ i, (laurentX n i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1 := fun _ => rfl
  have hs := sqrtCard_ne_zero (R := R)
  set δ : MonoidAlgebra ℂ (_ ⧸ maximalCompact R K n) := .single (1 : GL (Fin n) K) 1 with hδ
  set Φ := pair ℂ (maximalCompact R K n) (sphericalVector R ϖ (laurentX n)) with hΦ
  let L : HeckeAlgebra ℂ (maximalCompact R K n) →ₗ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
    { toFun T := Φ (T δ)
      map_add' T T' := map_add Φ _ _
      map_smul' c T := map_smul Φ _ _ }
  have hL (T) : L T = satakeTransform R ϖ T := (satakeTransform_eq_pair hx T).symm
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = Nat.card (IsLocalRing.ResidueField R) := ⟨_, rfl⟩
  let b : {l : Fin n → ℤ // Antitone l} → MonoidAlgebra ℂ (_ ⧸ maximalCompact R K n) :=
    fun l => sqrtCard R ^ (-twoRho l.1) • orbitSum ℂ finite_orbit (torus ϖ l.1)
  have hb : Φ ∘ b = fun l => hallLittlewoodLaurent (algebraMap ℂ _ q⁻¹) l.1 (laurentX n) := by
    funext l
    rw [Function.comp_apply, map_smul, hΦ, pair_orbitSum_torus hϖ l.2 hq, _root_.zpow_neg,
      inv_smul_smul₀ (zpow_ne_zero _ hs)]
  have hspan (T : HeckeAlgebra ℂ (maximalCompact R K n)) : T δ ∈ Submodule.span ℂ (Set.range b) := by
    refine Submodule.span_le.2 ?_ (mem_span_orbitSum finite_orbit fun k hk =>
      SplitGroups.HeckeAlgebra.cosetRep_apply_one T hk)
    rintro _ ⟨g, rfl⟩
    obtain ⟨l, hl, hg⟩ := exists_mem_orbit_torus hϖ (g : _ ⧸ maximalCompact R K n)
    have : orbitSum ℂ finite_orbit g = sqrtCard R ^ twoRho l • b ⟨l, hl⟩ := by
      simp only [b, _root_.zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ hs)]
      simp only [orbitSum, MulAction.orbit_eq_iff.2 hg]
    exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨AlgHom.ofLinearMap L ?_ fun T T' => ?_, hL, ?_, fun f => ?_⟩
  · change Φ δ = 1
    rw [hδ, hΦ, pair_single, one_smul, apply_out (sphericalVector_mul_right hϖ _),
      sphericalVector_one hϖ]
  · exact (pair_apply_eq_mul hϖ T (T' δ)).trans (by rw [hL]; rfl)
  · intro T T' h
    have hli := hb ▸ linearIndependent_hallLittlewoodLaurent q⁻¹ hx
    exact SplitGroups.HeckeAlgebra.ext_one (LinearMap.injOn_of_disjoint_ker subset_rfl
      (Submodule.range_ker_disjoint hli) (hspan T) (hspan T') h)
  · rw [← mem_span_hallLittlewoodLaurent q⁻¹ hx, ← hb, Set.range_comp, ← Submodule.map_span]
    refine ⟨?_, ?_⟩
    · rintro ⟨T, rfl⟩
      exact ⟨_, hspan T, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have : ∀ k ∈ maximalCompact R K n, cosetRep ℂ _ k v = v := fun k hk => by
        refine LinearMap.eqOn_span' (f := cosetRep ℂ _ k) (g := LinearMap.id) ?_ hv
        rintro _ ⟨l, rfl⟩
        rw [map_smul, cosetRep_orbitSum _ _ hk]
        rfl
      obtain ⟨T, hT⟩ := SplitGroups.HeckeAlgebra.exists_apply_one_eq this
      exact ⟨T, congrArg Φ hT⟩

theorem heckeAlgebra_mul_comm (T T' : HeckeAlgebra ℂ (maximalCompact R K n)) : T * T' = T' * T := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h0 : algebraMap R K π ≠ 0 := by simpa using hπ.ne_zero
  obtain ⟨S, -, hS, -⟩ := satake_isomorphism (n := n) (ϖ := Units.mk0 _ h0) ⟨π, hπ, rfl⟩
  exact hS (by rw [map_mul, map_mul, mul_comm])

end Science.SphericalFunctions
