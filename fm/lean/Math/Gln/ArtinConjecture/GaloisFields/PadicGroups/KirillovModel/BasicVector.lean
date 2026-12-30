import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.MirabolicEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.KirillovCellSupport
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem unitriangular_iff {K : Type} [Field K] {n : ℕ} (u : GL (Fin n) K) :
    UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => by rw [h i j (le_of_lt l), one_apply_ne]; exact ne_of_gt l, fun i => by
    rw [h i i le_rfl, one_apply_eq]⟩, fun h i j l => ?_⟩
  rcases l.lt_or_eq with e | rfl
  · rw [h.1 e, one_apply_ne (ne_of_gt e)]
  · rw [h.2, one_apply_eq]

theorem superdiagonalSum_eq_sum_sum {A : Type} [CommRing A] {n : ℕ} (u : Matrix (Fin n) (Fin n) A) :
    supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : i ⋖ j ↔ i.val + 1 = j.val := by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  simp [e]

section wh
variable {n : ℕ} (σ : LocalCorrespondence.Irr x n)

def Tm (Λ : σ.V →ₗ[ℂ] ℂ) : σ.V →ₗ[ℂ] (x.G n → ℂ) := LinearMap.pi fun g => Λ ∘ₗ σ.π g

theorem functionalCoefficient_apply (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (g : x.G n) : Tm σ Λ a g = Λ (σ.π g a) := rfl

def WhittakerSpaceOfFunctional (Λ : σ.V →ₗ[ℂ] ℂ) : Submodule ℂ (x.G n → ℂ) := LinearMap.range (Tm σ Λ)

theorem rt_Tm_eq_Tm_apply (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (h : x.G n) : rt h (Tm σ Λ a) = Tm σ Λ (σ.π h a) := by
  funext g; simp only [rt, functionalCoefficient_apply, map_mul, Module.End.mul_apply]

theorem rInv_PW (Λ : σ.V →ₗ[ℂ] ℂ) : IsRightInvariantSpace (WhittakerSpaceOfFunctional σ Λ) := by
  rintro h _ ⟨a, rfl⟩; exact ⟨σ.π h a, (rt_Tm_eq_Tm_apply σ Λ a h).symm⟩

theorem fSmooth_of_mem_PW (Λ : σ.V →ₗ[ℂ] ℂ) : ∀ W ∈ WhittakerSpaceOfFunctional σ Λ, FSmooth W := by
  rintro _ ⟨a, rfl⟩
  refine smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [(σ.smooth a).mem_nhds (show σ.π 1 a = a by simp)] with j hj
  rw [rt_Tm_eq_Tm_apply, show σ.π j a = a from hj]

theorem isWhittakerSpace_PW (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ) (hΛ : ∀ u : x.G n, u.val.BlockTriangular id →
    (∀ i, u.val i i = 1) → ∀ b, Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) :
    IsWhittakerSpace ψ (WhittakerSpaceOfFunctional σ Λ) := by
  rintro _ ⟨a, rfl⟩ u hu g
  rw [functionalCoefficient_apply, functionalCoefficient_apply, map_mul, Module.End.mul_apply, hΛ u ((unitriangular_iff u).1 hu).1 ((unitriangular_iff u).1 hu).2, superdiagonalSum_eq_sum_sum]

end wh

theorem char_sum {ι : Type} (s : Finset ι) (f : ι → x.K) (ψ : AddChar x.K Circle) (h : ∀ i ∈ s, ψ (f i) = 1) :
    ψ (∑ i ∈ s, f i) = 1 := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) fun a s ha ih h => ?_
  rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, h a (Finset.mem_insert_self a s),
    ih fun i hi => h i (Finset.mem_insert_of_mem hi), one_mul]

theorem psi_one (D : LocalCorrespondence.Ms x) : ∃ c : ℕ, 0 < c ∧ ∀ {n : ℕ} (j : x.G n), j ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) c → UniT j →
    D.ψ (supA j.val) = 1 := by
  obtain ⟨c, hc, -⟩ := exists_conductor D.ψ D.cont D.ne
  refine ⟨max 1 (-c).toNat, by omega, fun j hj _ => ?_⟩
  unfold supA
  refine char_sum _ _ _ fun i _ => ?_
  refine char_sum _ _ _ fun k _ => ?_
  split_ifs with h
  · apply hc
    have := (mem_principalCongruenceSubgroupGL.1 hj).1 i k
    rw [Matrix.sub_apply, one_apply_ne h.lt.ne, sub_zero] at this
    refine this.trans ?_
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ _).le (by omega)
  · exact AddChar.map_zero_eq_one _

def ConjugatedCongruenceSubgroup (x : LocalCorrespondence.LF) (m : ℕ) (u : x.G m) (L : ℕ) : Subgroup (x.G (m + 1)) :=
  (PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L).comap (MulAut.conj (E x m u)⁻¹).toMonoidHom

theorem mem_conjugatedCongruenceSubgroup {u : x.G m} {L : ℕ} {j : x.G (m + 1)} :
    j ∈ ConjugatedCongruenceSubgroup x m u L ↔ (E x m u)⁻¹ * j * E x m u ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L := by
  simp [ConjugatedCongruenceSubgroup]

theorem isOpen_conjugatedCongruenceSubgroup (u : x.G m) (L : ℕ) : IsOpen (ConjugatedCongruenceSubgroup x m u L : Set (x.G (m + 1))) := by
  have e : (ConjugatedCongruenceSubgroup x m u L : Set (x.G (m + 1))) =
      (fun j => (E x m u)⁻¹ * j * E x m u) ⁻¹' (PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L : Set (x.G (m + 1))) := by
    ext j; exact mem_conjugatedCongruenceSubgroup
  rw [e]; exact (principalCongruenceSubgroupGL_open L).preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem exists_L (u : x.G m) (c : ℕ) : ∃ L, ∀ k ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L,
    E x m u * k * (E x m u)⁻¹ ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) c :=
  exists_principalCongruenceSubgroupGL (((principalCongruenceSubgroupGL_open c).preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds
    (by simp))

theorem basic (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 1)) (Λ : σ.V →ₗ[ℂ] ℂ) (hP : WhittakerSpaceOfFunctional σ Λ ≠ ⊥)
    (hΛ : ∀ u : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b)
    {J : Subgroup (x.G (m + 1))} (ho : IsOpen (J : Set (x.G (m + 1)))) (hK : J ≤ IntegralGLSubgroup x.v (Fin (m + 1)))
    (hJ : ∀ u ∈ J, UniT u → D.ψ (supA u.val) = 1) :
    ∃ B ∈ WhittakerSpaceOfFunctional σ Λ, ∀ p : x.G (m + 1), p ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v →
      (p ∈ J → B p = 1) ∧ (B p ≠ 0 → ∃ w, UniT w ∧ w⁻¹ * p ∈ J) := by
  obtain ⟨B, hB, H⟩ := WhittakerFunctionals.inKirS (m + 1) D.cont D.ne (WhittakerSpaceOfFunctional σ Λ) hP (rInv_PW σ Λ) (fSmooth_of_mem_PW σ Λ)
    (isWhittakerSpace_PW σ D.ψ Λ hΛ) J ho hK hJ
  exact ⟨B, hB, fun p hp => H p hp⟩

end ArtinGaloisProofs.KirillovCellSupport
