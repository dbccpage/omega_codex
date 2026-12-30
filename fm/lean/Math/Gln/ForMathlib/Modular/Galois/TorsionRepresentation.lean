import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Group.Dickson
import Gln.ForMathlib.Modular.Galois.Matrix
import Gln.ForMathlib.NumberField.Galois.RootsOfUnity
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular ModularForm Real WeierstrassCurve.Affine
open scoped MatrixGroups Classical

namespace WeierstrassCurve

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {N : ℕ}

theorem IsTorsionBasis.exists_galoisRep {W : WeierstrassCurve F}
    {e : (Fin 2 → ZMod N) →+ (W.baseChange K).toAffine.Point} (he : IsTorsionBasis e) :
    ∃ ρ : Gal(K/F) →* GL (Fin 2) (ZMod N),
      ∀ (g : Gal(K/F)) v, Point.map (W' := W) (g : K →ₐ[F] K) (e v) = e ((ρ g).1 *ᵥ v) := by
  choose φ hφ using fun (g : Gal(K/F)) v => he.mem_range (Point.map (W' := W) (g : K →ₐ[F] K) (e v))
    (by simp only [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero])
  let M (g) := ((AddMonoidHom.mk' (φ g) fun v w =>
    he.injective (by simp only [map_add, hφ])).toZModLinearMap N).toMatrix'
  have hM (g : Gal(K/F)) (v) : Point.map (W' := W) (g : K →ₐ[F] K) (e v) = e (M g *ᵥ v) := by
    simp [M, hφ]
  have M_one : M 1 = 1 := ext_iff_mulVec.2 fun v => he.injective <| by
    rw [← hM, one_mulVec]
    cases e v <;> rfl
  have M_mul (g h) : M (g * h) = M g * M h := ext_iff_mulVec.2 fun v => he.injective <| by
    rw [← mulVec_mulVec, ← hM, ← hM, ← hM, Point.map_map]
    rfl
  exact ⟨MonoidHom.toHomUnits ⟨⟨M, M_one⟩, M_mul⟩, hM⟩

variable [Algebra F ℂ] {W : WeierstrassCurve F} {τ τ' : ℍ} {ρ : Gal(ℂ/F) →* GL (Fin 2) (ZMod N)}

theorem mem_range_map_of_finite_orbit [IsAlgClosed K] (f : K →ₐ[F] ℂ)
    {T : (W.baseChange ℂ).toAffine.Point} {S : Set (W.baseChange ℂ).toAffine.Point}
    (finite : S.Finite) (mem : ∀ σ : Gal(ℂ/F), Point.map (W' := W) (σ : ℂ →ₐ[F] ℂ) T ∈ S) :
    T ∈ Set.range (Point.map (W' := W) f) := by
  rcases T with _ | @⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  let coord (i : Fin 2) : (W.baseChange ℂ).toAffine.Point → ℂ
    | .zero => 0
    | .some x y _ => ![x, y] i
  have coord_mem (i : Fin 2) : ![x, y] i ∈ f.range := by
    have algebraic : IsAlgebraic F (![x, y] i) :=
      Complex.isAlgebraic_of_countable_conjugates (finite.countable.image (coord i))
        fun σ => ⟨_, mem σ, by fin_cases i <;> rfl⟩
    exact algebraic.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) f
  obtain ⟨x, rfl⟩ := coord_mem 0
  obtain ⟨y, rfl⟩ := coord_mem 1
  exact ⟨.some x y ((baseChange_nonsingular (W := W) f.injective x y).1 h), rfl⟩

theorem IsTorsionBasis.exists_map_eq [IsAlgClosed K] [NeZero N] (f : K →ₐ[F] ℂ)
    {e₀ : (Fin 2 → ZMod N) →+ (W.baseChange ℂ).toAffine.Point} (he₀ : IsTorsionBasis e₀) :
    ∃ e, IsTorsionBasis e ∧ ∀ a, Point.map (W' := W) f (e a) = e₀ a := by
  obtain ⟨ρ, hρ⟩ := he₀.exists_galoisRep
  choose e he using fun a => mem_range_map_of_finite_orbit f (Set.finite_range e₀) fun σ =>
    ⟨_, (hρ σ a).symm⟩
  have injective := Point.map_injective (W' := W) f
  refine ⟨.mk' e fun a b => injective (by simp only [map_add, he]),
    ⟨fun a b (hab : e a = e b) => he₀.injective (by rw [← he, hab, he]), fun T hT => ?_⟩, he⟩
  obtain ⟨a, ha⟩ := he₀.mem_range (Point.map (W' := W) f T) (by rw [← map_nsmul, hT, map_zero])
  exact ⟨a, injective ((he a).trans ha)⟩

theorem exists_torsionRep [IsAlgClosed K] [Normal F K] [W.IsElliptic]
    (nonCM : ∀ L : PeriodPair, (W.baseChange ℂ).IsPeriodPair L → ∀ α : ℂ,
      (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) (N : ℕ) [NeZero N] :
    ∃ (τ : ℍ) (ρ : Gal(ℂ/F) →* GL (Fin 2) (ZMod N))
      (e : (Fin 2 → ZMod N) →+ (W.baseChange K).toAffine.Point), HasNoComplexMultiplication τ ∧
      (∀ σ : Gal(ℂ/F), IsGaloisMatrix σ.toRingEquiv τ τ (ρ σ).1) ∧
      IsTorsionBasis e ∧ ∀ A ∈ ρ.range, ∃ g : Gal(K/F),
        ∀ v, Point.map (W' := W) (g : K →ₐ[F] K) (e v) = e (A.1 *ᵥ v) := by
  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  obtain ⟨τ, j_eq⟩ : ∃ τ, jInvariant τ = (W.baseChange ℂ).j := jInvariant_surjective _
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq j_eq
  let X (a) := torsionValue N a τ / d ^ 2 - (W.baseChange ℂ).b₂ / 12
  have normalised (a) : fricke N a τ = (W.baseChange ℂ).c₄ * (W.baseChange ℂ).c₆ *
      (X a + (W.baseChange ℂ).b₂ / 12) / (W.baseChange ℂ).Δ := by
    have Δ_eq : discriminant τ = d ^ 12 * (W.baseChange ℂ).Δ := by
      grind [discriminant_eq_E₄_cube_sub_E₆_sq, (W.baseChange ℂ).c_relation]
    rw [fricke, ← h₄, ← h₆, Δ_eq, sub_add_cancel]
    field
  obtain ⟨e₀, he₀, abscissa : ∀ a ≠ 0, ∃ y hxy, e₀ a = .some (X a) y hxy⟩ :=
    exists_isTorsionBasis _ τ hd h₄ h₆ N
  obtain ⟨ρ, hρ⟩ := he₀.exists_galoisRep
  obtain ⟨L, periods, mem_iff⟩ := exists_isPeriodPair _ τ hd h₄ h₆
  have hτ : HasNoComplexMultiplication τ := hasNoComplexMultiplication_of_mul_mem fun α hα => nonCM L periods α fun ω => by
    obtain ⟨z, rfl⟩ := mul_left_surjective₀ (a := 2 * π * d) (by simp [hd]) ω
    simpa only [mul_left_comm α, mem_iff] using hα z
  have fricke_eq (σ : Gal(ℂ/F)) (a) : σ (fricke N a τ) = fricke N ((ρ σ).1 *ᵥ a) τ := by
    obtain rfl | ha := eq_or_ne a 0
    · simp [fricke]
    obtain ⟨y, hy, point⟩ := abscissa a ha
    obtain ⟨y', hy', point'⟩ := abscissa ((ρ σ).1 *ᵥ a) ((smul_ne_zero_iff_ne (ρ σ)).2 ha)
    have conj : σ (X a) = X ((ρ σ).1 *ᵥ a) := by
      have points_eq := hρ σ a
      rw [point, point'] at points_eq
      exact (Point.some.inj points_eq).1
    rw [normalised, normalised, ← conj]
    simp [baseChange, map_ofNat]
  have galois (σ : Gal(ℂ/F)) : IsGaloisMatrix σ.toRingEquiv τ τ (ρ σ).1 :=
    .of_fricke_eq hτ (by simp [j_eq.trans (W.map_j _)]) (isUnits_det_units _) (fricke_eq σ)
  let f : K →ₐ[F] ℂ := IsAlgClosed.lift
  let _ := f.toAlgebra
  obtain ⟨e, he, map_e : ∀ a, Point.map (W' := W) f (e a) = e₀ a⟩ := he₀.exists_map_eq f
  refine ⟨τ, ρ, e, hτ, galois, he, ?_⟩
  rintro _ ⟨σ, rfl⟩
  let g : Gal(K/F) := σ.restrictNormal K
  have commutes : f.comp (g : K →ₐ[F] K) = (σ : ℂ →ₐ[F] ℂ).comp f :=
    AlgHom.ext (σ.restrictNormal_commutes K)
  refine ⟨g, fun v => Point.map_injective f ?_⟩
  rw [map_e, ← hρ, ← map_e, Point.map_map, Point.map_map, commutes]

end WeierstrassCurve

open NumberField Module
open scoped Nat

variable {F : Type} [Field F] [NumberField F]

theorem RingEquiv.pow_factorial_apply (σ : ℂ ≃+* ℂ) (ι : F →+* ℂ) (x : F) :
    (σ ^ (finrank ℚ F)!) (ι x) = ι x := by
  let permute : (ℂ ≃+* ℂ) →* Equiv.Perm (F →+* ℂ) :=
    MonoidHom.toHomPerm ⟨⟨fun g e ↦ .comp g e, rfl⟩, fun _ _ ↦ rfl⟩
  have eq_one : permute (σ ^ (finrank ℚ F)!) = 1 := by
    rw [map_pow, ← Embeddings.card F ℂ, ← Fintype.card_perm, pow_card_eq_one]
  exact congr($eq_one ι x)

variable {p : ℕ} [Fact p.Prime] [Algebra F ℂ] {τ τ' : ℍ}
  {ρ : Gal(ℂ/F) →* GL (Fin 2) (ZMod p)}
  (hρ : ∀ σ : Gal(ℂ/F), IsGaloisMatrix σ.toRingEquiv τ τ (ρ σ).1)
include hρ

theorem Modular.mem_range_of_ker_det_le (contains : GeneralLinearGroup.det.ker ≤ ρ.range)
    {A : GL (Fin 2) (ZMod p)} (hA : A.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F) : A ∈ ρ.range := by
  obtain det_eq | unramified := hA
  · exact contains (Units.ext det_eq)
  obtain ⟨σ, hσ⟩ := (isPrimitiveRoot_stdAddChar p).exists_algEquiv_apply_eq_pow
    (irreducible_cyclotomic_of_not_dvd_discr unramified) (ZMod.val_coe_unit_coprime A.det)
  have det_eq : (ρ σ).det = A.det := Units.ext <|
    (hρ σ).det_eq.trans ((cyclotomicExponent_eq hσ).trans (ZMod.natCast_zmod_val _))
  have mem : A * (ρ σ)⁻¹ ∈ ρ.range := contains (by simp [det_eq])
  simpa using mul_mem mem ⟨σ, rfl⟩

theorem Modular.ker_det_le_range_of_isIsogeny (hτ : HasNoComplexMultiplication τ)
    (hp : 2 < p) (hF : finrank ℚ F < p) {B : MatInt} (hB : IsIsogeny B τ τ')
    (contains : GeneralLinearGroup.det.ker ≤ galoisImage p τ') :
    GeneralLinearGroup.det.ker ≤ ρ.range := by
  have prime : p.Prime := Fact.out
  obtain ⟨B, generator⟩ := hτ.exists_generatesIsogenies τ'
  replace hB := generator.isIsogeny hB
  set X := reduce p B
  set n := (finrank ℚ F)!
  have intertwines (u : SL(2, ZMod p)) : ∃ A ∈ ρ.range, u.1 ^ (n * 2) * X = X * A := by
    obtain ⟨σ, hσ⟩ : ∃ σ, (σ, u.toGL) ∈ galoisGraph p τ' := by
      simpa using contains (x := u.toGL) (Units.ext u.2)
    let g : Gal(ℂ/F) := .ofRingEquiv (σ.pow_factorial_apply (algebraMap F ℂ))
    have power : IsGaloisMatrix g.toRingEquiv τ' τ' (u.1 ^ n) := pow_mem hσ n
    obtain ⟨B', hB', det_eq, comm⟩ :=
      (hρ g).exists_isIsogeny_mul_eq power (hτ.of_isIsogeny hB) hB
    have up_to_sign : u.1 ^ n * X = X * ρ g ∨ u.1 ^ n * X = -(X * ρ g) := by
      obtain rfl | rfl := hτ.eq_or_eq_neg hB hB' det_eq.symm
      · exact .inl comm
      · exact .inr (by simpa [Matrix.map_neg] using comm)
    refine ⟨ρ g * ρ g, ⟨g * g, map_mul ..⟩, ?_⟩
    rw [pow_mul, sq, mul_assoc]
    obtain eq | eq := up_to_sign <;> simp [eq, ← mul_assoc (u.1 ^ n), mul_assoc]
  have not_dvd : ¬p ∣ n * 2 := prime.not_dvd_mul (by simpa [n, prime.dvd_factorial])
    (Nat.not_dvd_of_pos_of_lt two_pos hp)
  refine Dickson.ker_le_of_transvection_mul_eq
    (generator.reduce_ne_zero hB prime.one_lt) fun i j hij c ↦ ?_
  obtain ⟨a, rfl⟩ : ↑(n * 2) ∣ c := (Ne.isUnit (by rwa [Ne, ZMod.natCast_eq_zero_iff])).dvd
  rw [← Dickson.transvection_pow]
  exact intertwines _
