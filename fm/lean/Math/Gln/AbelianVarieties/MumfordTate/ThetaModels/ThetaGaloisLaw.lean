import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaQuasiPeriodicity
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.TorusExistence
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.ConjugateGaloisLaw

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix CategoryTheory

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgNumberField} {e : AlgNumbers →+* ℂ}
  {A : Variety K}

theorem four_char (β : ThetaIndexType g) : 4 • realCharacteristic β =
    latticeVector (fun i => ((β.1 i : ℕ) : ℤ), fun i => ((β.2 i : ℕ) : ℤ)) := by
  ext <;> simp [realCharacteristic, latticeVector] <;> ring

theorem symp_char (β : ThetaIndexType g) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ z : ℤ, 4 * realSymplectic (realCharacteristic β) (latticeVector l) = z := by
  refine ⟨_, Eq.trans ?_ (realSymplectic_latticeVector
    (fun i => ((β.1 i : ℕ) : ℤ), fun i => ((β.2 i : ℕ) : ℤ)) l)⟩
  rw [← four_char, ← Nat.cast_smul_eq_nsmul ℝ, realSymplectic_smul_left]
  norm_num

theorem lattice_smul (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    latticeVector (8 • l) = (8 : ℝ) • latticeVector l := by
  ext <;> simp [latticeVector]

theorem T_shift (h : IsPeriodMatrix Ω) (β : ThetaIndexType g) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    levelTranslate 1 (realCharacteristic β + (8 : ℝ) • latticeVector l) (realTheta Ω) = T Ω β := by
  have a := levelTranslate_levelTranslate 1 (realCharacteristic β) (latticeVector (8 • l))
    (realTheta Ω)
  obtain ⟨z, hz⟩ := symp_char β l
  rw [h.levelTranslate_latticeVector_realTheta, Even.neg_one_zpow
    ⟨32 * (l.1 ⬝ᵥ l.2), by
      rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul,
        nsmul_eq_mul]
      push_cast; ring⟩, one_smul, lattice_smul, realSymplectic_smul_left,
    realSymplectic_swap, show 8 * -realSymplectic (realCharacteristic β) (latticeVector l) =
      2 * ((-z : ℤ) : ℝ) by push_cast; linarith] at a
  have b := expPiI_two_mul_intCast (-z)
  push_cast at a b
  rw [one_mul, b, one_smul] at a
  exact a.symm

theorem law [NumberField K] {j : RealVector (Fin g) →+ ComplexPoints A e}
    (t : IsUniformization A Ω j) {β₀ : ThetaIndexType g} (h₀ : T Ω β₀ 0 ≠ 0) :
    ∃ S : Finset AlgNumbers, ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z),
      (∀ z ∈ S, σ (e z) = e z) → ∀ N : ℕ, N ≠ 0 →
      ∃ U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g),
        (∀ l ∈ realLattice g, U l ∈ realLattice g) ∧ ∀ a, N • a ∈ realLattice g →
        conjugation A hσ (j a) = j (U a) ∧
        (∀ β, σ (T Ω β a / T Ω β₀ 0) = T Ω β (U a) / T Ω β₀ 0) ∧ ∀ b ∈ realLattice g,
          σ (expPiI (realSymplectic a b)) = expPiI (realSymplectic (U a) (U b)) := by
  classical
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := ValuedPoint.mapRing A (i := algebraMap K AlgNumbers) e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ComplexPoints A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_geometricPoint_of_torsion
      (torsionCount_of_multiplicationIsogeny multiplication_surjective_card_ker) rfl z q
  have fx (σ : pointwiseFixer (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixer (e '' K) →* Module.End ℤ (ComplexPoints A e) :=
    { toFun σ := (conjugation A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => ValuedPoint.ext (by
        change specMorphism (RingHom.id ℂ) ≫ P.toSchemeHom = _
        simp [specMorphism])
      map_mul' σ τ := LinearMap.ext fun P => ValuedPoint.ext (by
        change specMorphism ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.toSchemeHom =
          specMorphism (σ.1 : ℂ →+* ℂ) ≫ specMorphism (τ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom
        simp [specMorphism]) }
  have gl (σ : pointwiseFixer (e '' K)) (ν : AbsGalois K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := ValuedPoint.ext (by
    change specMorphism (σ.1 : ℂ →+* ℂ) ≫ specMorphism e ≫ _ =
      specMorphism e ≫ specMorphism (ν.1 : AlgNumbers →+* AlgNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, specMap_comp_specMap, specMap_comp_specMap]
    congr 2
    exact RingHom.ext q)
  have G : Conjugate.IsGaloisTorus Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finset_fixing_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_absGalois_restrict e (fx σ)
      rw [gl σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.isHolomorphicConjugate (fx σ)⟩
  obtain ⟨S₀, lw⟩ := G.exists_finset_theta_law
  have c4 : ∀ β : ThetaIndexType g, 4 • realCharacteristic β ∈ realLattice g := fun β =>
    mem_realLattice_iff_exists_eq_int.2 ⟨_, four_char β⟩
  have c32 : ∀ β : ThetaIndexType g, 32 • ((1 / 8 : ℝ) • realCharacteristic β) ∈ realLattice g := fun β => by
    convert c4 β using 1
    module
  choose S hS using fun β : ThetaIndexType g => G.tor (m * 32) (j ((1 / 8 : ℝ) • realCharacteristic β))
    (by positivity) (by rw [← map_nsmul, mul_smul]; exact k₂ _ (c32 β))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun σ hσ hs N N0 => ?_⟩
  let s : pointwiseFixer (e '' K) := ⟨σ, Conjugate.mem_fixer_of_forall_apply_eq hσ⟩
  obtain ⟨U, d, u₁, u₂⟩ := lw s (fun z hz => hs z (Finset.mem_union_left _ hz)) (N * 32)
    (by positivity)
  have up : ∀ {c : ℕ} {a : RealVector (Fin g)}, c ∣ N * 32 → c • a ∈ realLattice g →
      (N * 32) • a ∈ realLattice g := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  have key : ∀ β a, N • a ∈ realLattice g → σ (T Ω β a) = d * T Ω β (U a) := fun β a ha => by
    have h1 := (u₂ _ (up (dvd_mul_left _ _) (c32 β))).1
    rw [hS β s fun z hz => hs z (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, hz⟩))] at h1
    obtain ⟨l, hl⟩ := mem_realLattice_iff_exists_eq_int.1 (k₁ (AddMonoidHom.mem_ker.2
      ((map_sub j _ _).trans (sub_eq_zero.2 h1.symm))))
    have h2 : U (realCharacteristic β) = realCharacteristic β + (8 : ℝ) • latticeVector l := by
      rw [← hl, map_smul]
      module
    have b1 := up ⟨N * 8, by ring⟩ (c4 β)
    have a1 := up (dvd_mul_right _ _) ha
    have h3 := (u₂ _ b1).2.2 _ a1
    have h4 := (u₂ (a + realCharacteristic β) (by rw [smul_add]; exact add_mem a1 b1)).2.1
    conv_rhs => rw [← T_shift t.sg β l, ← h2]
    simp only [T, levelTranslate, Complex.ofReal_one, one_mul, map_mul]
    rw [map_add] at h4
    exact (congrArg₂ (· * ·) h3 h4).trans (by ring)
  have k0 := key β₀ 0 (by simp)
  rw [map_zero] at k0
  have d0 : d ≠ 0 := left_ne_zero_of_mul (k0 ▸ (map_ne_zero σ).2 h₀)
  refine ⟨U, u₁, fun a ha => ⟨(u₂ _ (up (dvd_mul_right _ _) ha)).1, fun β => ?_, fun b hb =>
    (u₂ _ (up (dvd_mul_right _ _) ha)).2.2 _ (nsmul_mem hb _)⟩⟩
  rw [map_div₀, key β a ha, k0, mul_div_mul_left _ _ d0]

end MumfordTateTateForms.Bridge
