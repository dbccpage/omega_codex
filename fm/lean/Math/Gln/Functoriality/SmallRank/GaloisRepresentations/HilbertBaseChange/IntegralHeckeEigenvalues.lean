import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup CharactersWithLocalConditions Matrix
open QuaternionJacquetLanglands (FormsOfLevel₃ pw)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ HeckeDoubleCoset₂ EigV hk qw hpoly SplitE HFn)
noncomputable section
namespace HilbertGaloisRepresentation.HeckeMaximumPrinciple

section mat
variable {Y : Type} [Fintype Y] {v : Y → ℂ}

theorem int_of_eig (hv : v ≠ 0) {m : Matrix Y Y ℤ} {t : ℂ} (h : (m.map (Int.cast : ℤ → ℂ)) *ᵥ v = t • v) : IsIntegral ℤ t := by
  refine ⟨m.charpoly, m.charpoly_monic, ?_⟩
  have h1 : (Matrix.scalar Y t - m.map (Int.cast : ℤ → ℂ)) *ᵥ v = 0 := by
    have : Matrix.scalar Y t *ᵥ v = t • v := by
      rw [Matrix.scalar_apply]
      refine _root_.funext fun y => ?_
      simp [Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, h, this, sub_self]
  have h2 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h1⟩
  have h3 : ((m.map (Int.cast : ℤ → ℂ)).charpoly).eval t = 0 := by rw [Matrix.eval_charpoly, h2]
  rw [show (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ) from rfl, Matrix.charpoly_map, eval_map] at h3
  exact h3

theorem num_field (hv : v ≠ 0) : ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧
    ∀ (m : Matrix Y Y ℤ) (t : ℂ), (m.map (Int.cast : ℤ → ℂ)) *ᵥ v = t • v → t ∈ M := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, v y ≠ 0 := by
    by_contra c; exact hv (_root_.funext fun x => by_contra fun e => c ⟨x, e⟩)
  let φ : Matrix Y Y ℚ →ₐ[ℚ] Matrix Y Y ℂ := (Algebra.ofId ℚ ℂ).mapMatrix
  let B : Subalgebra ℚ ℂ :=
    { carrier := {s | ∃ T, φ T *ᵥ v = s • v}
      mul_mem' := by
        rintro a b ⟨S, hS⟩ ⟨T, hT⟩
        refine ⟨S * T, ?_⟩
        rw [map_mul, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_smul, hS, smul_smul, mul_comm]
      add_mem' := by
        rintro a b ⟨S, hS⟩ ⟨T, hT⟩
        exact ⟨S + T, by rw [map_add, Matrix.add_mulVec, hS, hT, add_smul]⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℚ _ r, by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, algebraMap_smul]⟩ }
  let L : Matrix Y Y ℚ →ₗ[ℚ] ℂ :=
    { toFun := fun T => (φ T *ᵥ v) y₀ / v y₀
      map_add' := fun S T => by rw [map_add, Matrix.add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun r T => by
        rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, RingHom.id_apply, smul_div_assoc] }
  have hL : Subalgebra.toSubmodule B ≤ LinearMap.range L := by
    rintro s ⟨T, hT⟩
    exact ⟨T, by simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hT, Pi.smul_apply, smul_eq_mul]; field_simp⟩
  have : FiniteDimensional ℚ (Subalgebra.toSubmodule B) := Submodule.finiteDimensional_of_le hL
  have : FiniteDimensional ℚ B := this
  have hinv : ∀ x ∈ B, x⁻¹ ∈ B := fun x hx =>
    Subalgebra.inv_mem_of_algebraic B (x := ⟨x, hx⟩) ((IsIntegral.of_finite ℚ (⟨x, hx⟩ : B)).map B.val).isAlgebraic
  let I := B.toIntermediateField hinv
  refine ⟨I.toSubfield, ?_, fun m t h => ?_⟩
  · let g : B →+ I.toSubfield := ⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
    exact Module.Finite.of_surjective g.toRatLinearMap fun x => ⟨⟨x.1, x.2⟩, rfl⟩
  · show t ∈ B
    refine ⟨m.map (Int.cast : ℤ → ℚ), ?_⟩
    rw [← h]
    congr 1
end mat

theorem exists_int_matrix_mulVec_eq_smul {G Γ : Type} [Group G] [Group Γ] {K : Subgroup G} {i : G →* Γ} {φ : G → ℤ} (hφ : HFn K φ) {f : Γ → ℂ} {t : ℂ}
    (h : hk K ((UnitarySimilitudeShimura.rt Γ).comp i) φ f = t • f) {Y : Type} [Fintype Y] (e : Y → Γ) (π : Γ → Y)
    (hπ : ∀ g, f (e (π g)) = f g) : ∃ m : Matrix Y Y ℤ, (m.map (Int.cast : ℤ → ℂ)) *ᵥ (f ∘ e) = t • (f ∘ e) := by
  set s := hφ.2.toFinset
  refine ⟨Matrix.of fun y y' => ∑ δ ∈ s, if π (e y * i δ.out) = y' then φ δ.out else 0, ?_⟩
  rw [UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum hφ, finsum_eq_sum_of_support_subset _ (s := s) (fun δ hδ => by
    simp only [Function.mem_support] at hδ
    by_contra c
    exact hδ (by
      rw [show φ δ.out = 0 by
        by_contra c'; exact c (hφ.2.mem_toFinset.2 c'), zero_smul]))] at h
  refine _root_.funext fun y => ?_
  have := congrFun h (e y)
  rw [Finset.sum_apply] at this
  have h2 : ∀ δ : G ⧸ K, (φ δ.out • ((UnitarySimilitudeShimura.rt Γ).comp i) δ.out f) (e y) = (φ δ.out : ℂ) * f (e y * i δ.out) :=
    fun δ => by
      show (φ δ.out) • f (e y * i δ.out) = _
      rw [zsmul_eq_mul]
  simp only [h2] at this
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_sum, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_eq_single (π (e y * i δ.out)) (fun b _ hb => by simp [hb.symm]) (by simp)]
  simp [hπ]

theorem mem_Ol_of_isIntegral {l : ℕ} [Fact l.Prime] {x : Ql l} (h : IsIntegral ℤ x) : x ∈ Ol l := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := Ol l))
  exact y.2

open HilbertGaloisRepresentation.A in
theorem exists_mat {d : CMQuaternionData} {U : Subgroup d.Γ} {f : d.Γ → ℂ} {α : Pl d.K → Fin 2 → ℂ} (hK : AdelicUnitaryGroupFacts d) (he : d.IsHeckeEigenform U f α) :
    ∃ (Y : Type) (_ : Fintype Y) (v : Y → ℂ), v ≠ 0 ∧ ∀ w (i : GLw w 2 →* d.Γ), SplitE d.E₀ w → d.At U i (KOs w 2) →
      (∃ m : Matrix Y Y ℤ, (m.map (Int.cast : ℤ → ℂ)) *ᵥ v = (α w 0 + α w 1) • v) ∧
      ∃ m : Matrix Y Y ℤ, (m.map (Int.cast : ℤ → ℂ)) *ᵥ v = (α w 0 * α w 1 / qw w) • v := by
  obtain ⟨Yf, hY⟩ := hK.cls U he.oc.1
  have hc : ∀ g, ∃ y : Yf, f y.1 = f g := fun g => by
    obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hY g
    exact ⟨⟨y, hy⟩, by rw [he.mem.2 u hu, he.mem.1 δ hδ]⟩
  choose π hπ using hc
  refine ⟨Yf, inferInstance, f ∘ Subtype.val, fun e => he.ne (_root_.funext fun g => ?_), fun w i hS hAt => ?_⟩
  · rw [← hπ g]; exact congrFun e _
  obtain ⟨-, t, ht, hp⟩ := he.eig w i hS hAt
  obtain ⟨-, e1, e2⟩ := hp_coeff hp
  have hq0 : (qw w : ℂ) ≠ 0 := by
    have := one_lt_q (w := w); exact_mod_cast (by omega : qw w ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [← e1]; exact exists_int_matrix_mulVec_eq_smul (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator 1) (ht 1 (by omega)) _ π hπ
  · rw [← e2, mul_div_cancel_left₀ _ hq0]; exact exists_int_matrix_mulVec_eq_smul (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator 2) (ht 2 le_rfl) _ π hπ
end HilbertGaloisRepresentation.HeckeMaximumPrinciple
namespace HilbertGaloisRepresentation.A

theorem int : EigenvalueIntegrality₂ := by
  intro d l _ ι U f α R hK he hO
  obtain ⟨Y, _, v, hv, hm⟩ := HeckeMaximumPrinciple.exists_mat hK he
  obtain ⟨M, hM, hMm⟩ := HeckeMaximumPrinciple.num_field hv
  let A : ℂ → Ol l := fun z => if h : ι.symm z ∈ Ol l then ⟨_, h⟩ else 0
  have hA : ∀ z, IsIntegral ℤ z → ι (A z) = z := fun z hz => by
    have : ι.symm z ∈ Ol l := HeckeMaximumPrinciple.mem_Ol_of_isIntegral (hz.map ι.symm.toRingHom.toIntAlgHom)
    simp [A, this]
  have key : ∀ w ∉ R, SplitE d.E₀ w → (IsIntegral ℤ (α w 0 + α w 1) ∧ α w 0 + α w 1 ∈ M) ∧
      (IsIntegral ℤ (α w 0 * α w 1 / qw w) ∧ α w 0 * α w 1 / qw w ∈ M) := fun w hw hS => by
    have hc : conjPlace d.K w ≠ w := by
      obtain ⟨x, h1, -, h2⟩ := hS
      exact fun e => h2 (by rwa [e])
    obtain ⟨i, hi, -⟩ := hK.inc w hc
    obtain ⟨⟨m, h1⟩, ⟨m', h2⟩⟩ := hm w i hS (hO w hw i hS hi)
    exact ⟨⟨HeckeMaximumPrinciple.int_of_eig hv h1, hMm _ _ h1⟩, ⟨HeckeMaximumPrinciple.int_of_eig hv h2, hMm _ _ h2⟩⟩
  refine ⟨fun p => if p.2 = 0 then A (α p.1 0 + α p.1 1) else A (α p.1 0 * α p.1 1 / qw p.1), fun w hw hS => ?_,
    M, hM, fun w hw hS j => ?_⟩
  · obtain ⟨⟨a1, -⟩, a2, -⟩ := key w hw hS
    have hq0 : (qw w : ℂ) ≠ 0 := by
      have := HeckeMaximumPrinciple.one_lt_q (w := w); exact_mod_cast (by omega : qw w ≠ 0)
    refine ⟨by simp [hA _ a1], ?_⟩
    simp only [one_ne_zero, if_false, hA _ a2]
    field_simp
  · obtain ⟨⟨a1, b1⟩, a2, b2⟩ := key w hw hS
    by_cases hj : j = 0
    · simpa [hj, hA _ a1] using b1
    · simpa [hj, hA _ a2] using b2

end HilbertGaloisRepresentation.A
