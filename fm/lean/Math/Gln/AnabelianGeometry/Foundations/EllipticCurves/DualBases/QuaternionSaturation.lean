import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.SumDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem isInSaturation_add {H : Type} [AddCommGroup H] {L : AddSubgroup H} {x y : H} (hx : IsInSaturation L x) (hy : IsInSaturation L y) : IsInSaturation L (x + y) := by
  obtain ⟨N1, h1, m1⟩ := hx
  obtain ⟨N2, h2, m2⟩ := hy
  refine ⟨N1 * N2, mul_ne_zero h1 h2, ?_⟩
  have e : (N1 * N2) • (x + y) = N2 • (N1 • x) + N1 • (N2 • y) := by
    rw [smul_add, mul_comm N1 N2, mul_smul, mul_comm N2 N1, mul_smul]
  rw [e]
  exact add_mem (zsmul_mem m1 _) (zsmul_mem m2 _)

theorem isInSaturation_neg {H : Type} [AddCommGroup H] {L : AddSubgroup H} {x : H} (hx : IsInSaturation L x) : IsInSaturation L (-x) := by
  obtain ⟨N1, h1, m1⟩ := hx
  exact ⟨N1, h1, by rw [smul_neg]; exact neg_mem m1⟩

theorem linearMap_finset_sum_comp {K V W Z : Type} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {ι : Type} (s : Finset ι) (T : ι → W →ₗ[K] Z) (G : V →ₗ[K] W) :
    (∑ b ∈ s, T b) ∘ₗ G = ∑ b ∈ s, T b ∘ₗ G := by
  apply LinearMap.ext; intro z; simp [LinearMap.sum_apply]

section U4B
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

set_option maxHeartbeats 1000000 in
theorem comp_isInSaturation_quaternion_span (hT1 : T1) (hX2 : X2) (hU0 : U0) (hW1 : W1) (hN1 : N1) (U : TiltedModelCover X Y) {n : Fin M.n → ℕ}
    {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (hD : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N) (J : (Σ i, Fin (n i)) → CoverHom E S)
    (J' : (Σ i, Fin (n i)) → E.toSv.Z →ₗ[ℚ_[l]] S.Z) (hJ : ∀ s, IsInducedByPoint X E s.1 (u' s.1 s.2) (J s))
    (hJ' : ∀ s z m, U.mu (J' s z) m = Pi.single s.1 (pl _ (U.up s.1 (u s.1 s.2)) (Y.β z m))) :
    ∀ j ∈ InducedHomLattice X E, ∀ s, IsInSaturation (AddSubgroup.closure {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1}) (j ∘ₗ J' s) := by
  have key : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
      (I : Fin 2 → Module.End ℚ_[l] W) (G : W →ₗ[ℚ_[l]] V) (A : Set (V →ₗ[ℚ_[l]] W)),
      (∀ Jv ∈ A, ∃ (m : ℕ) (N' : ℤ) (c : Fin m → Fin 4 → ℤ) (Js : Fin m → V →ₗ[ℚ_[l]] W), N' ≠ 0 ∧
        (∀ t, Js t ∘ₗ G = N • LinearMap.id ∨ Js t ∘ₗ G = 0) ∧
        N' • Jv = ∑ s, (c s 0 • Js s + c s 1 • (I 0 ∘ₗ Js s) + c s 2 • (I 1 ∘ₗ Js s) + c s 3 • ((I 0 * I 1) ∘ₗ Js s))) →
      ∀ j ∈ AddSubgroup.closure A, IsInSaturation (AddSubgroup.closure {1, I 0, I 1, I 0 * I 1}) (j ∘ₗ G) := by
    intro V W _ _ _ _ I G A hA j hj
    induction hj using AddSubgroup.closure_induction with
    | mem Jv hv =>
      obtain ⟨m, N', c, Js, hN', hO, heq⟩ := hA Jv hv
      refine ⟨N', hN', ?_⟩
      have m1 : (1 : Module.End ℚ_[l] W) ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1} := AddSubgroup.subset_closure (by simp)
      have m2 : I 0 ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1} := AddSubgroup.subset_closure (by simp)
      have m3 : I 1 ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1} := AddSubgroup.subset_closure (by simp)
      have m4 : I 0 * I 1 ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1} := AddSubgroup.subset_closure (by simp)
      have hEq : N' • (Jv ∘ₗ G) = ∑ t, (c t 0 • ((1 : Module.End ℚ_[l] W) ∘ₗ (Js t ∘ₗ G)) + c t 1 • (I 0 ∘ₗ (Js t ∘ₗ G)) +
          c t 2 • (I 1 ∘ₗ (Js t ∘ₗ G)) + c t 3 • ((I 0 * I 1) ∘ₗ (Js t ∘ₗ G))) := by
        apply LinearMap.ext
        intro z
        have h1 := LinearMap.congr_fun heq (G z)
        simpa only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, Module.End.one_apply] using h1
      rw [hEq]
      refine AddSubgroup.sum_mem _ fun t _ => ?_
      have hx : ∀ T : Module.End ℚ_[l] W, T ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1} →
          T ∘ₗ (Js t ∘ₗ G) ∈ AddSubgroup.closure {(1 : Module.End ℚ_[l] W), I 0, I 1, I 0 * I 1} := by
        intro T hT
        rcases hO t with h | h
        · have e : T ∘ₗ (Js t ∘ₗ G) = N • T := by
            rw [h]
            apply LinearMap.ext
            intro z
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]
          rw [e]
          exact nsmul_mem hT _
        · rw [h, LinearMap.comp_zero]
          exact zero_mem _
      exact add_mem (add_mem (add_mem (zsmul_mem (hx _ m1) _) (zsmul_mem (hx _ m2) _))
        (zsmul_mem (hx _ m3) _)) (zsmul_mem (hx _ m4) _)
    | zero => exact ⟨1, one_ne_zero, by rw [LinearMap.zero_comp, smul_zero]; exact zero_mem _⟩
    | add j j' _ _ h1 h2 => rw [LinearMap.add_comp G j' j]; exact isInSaturation_add h1 h2
    | neg j _ h => rw [LinearMap.neg_comp G j]; exact isInSaturation_neg h
  intro j hj s
  refine @key S.Z E.toSv.Z _ S.md _ E.toSv.md Y.I (J' s) {J | ∃ i u, IsInducedByPoint X E i u J} ?_ j hj
  intro Jv hv
  obtain ⟨i, v, hv⟩ := hv
  obtain ⟨N', c, Js, hN', hJs, heq⟩ := readingQuaternionReduction_of hT1 hX2 hU0 hW1 hN1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (n i) (u i) (u' i) N (hD i) v Jv hv
  have hJe : ∀ c', Js c' = J ⟨i, c'⟩ := fun c' =>
    (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u' i c')).2.1.unique (hJs c') (hJ ⟨i, c'⟩)
  refine ⟨n i, N', c, Js, hN', fun t => ?_, ?_⟩
  · have hO := (congrArg (fun G : CoverHom E S => G ∘ₗ J' s) (hJe t)).trans (dual_basis_comp_orthogonal hX2 hU0 U hD J J' hJ hJ' ⟨i, t⟩ s)
    by_cases hs : (⟨i, t⟩ : Σ i, Fin (n i)) = s
    · have h := hO.trans (if_pos hs)
      exact Or.inl h
    · have h := hO.trans (if_neg hs)
      exact Or.inr h
  · exact heq
end U4B
end PadicSections.G.LocalCurveModels
