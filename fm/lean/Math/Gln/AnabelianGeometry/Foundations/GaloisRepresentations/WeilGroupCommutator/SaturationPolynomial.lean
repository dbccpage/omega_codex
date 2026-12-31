import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationTransfer
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section L
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

theorem In_add₂ {y y' : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y' z') : X.PicardSequenceMapsTo (y + y') (z + z') := by
  intro n
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  refine ⟨M.SameDiscClasses.add_mem h1 h2, ?_⟩
  have e3 : S.at (z + z') n = S.at z n + S.at z' n := rfl
  rw [e3, e1, e2, ← map_add]
  rfl

theorem In_zsmul (c : ℤ) {y : ℕ → Pic Ω F} {z : S.Z} (h : X.PicardSequenceMapsTo y z) : X.PicardSequenceMapsTo (c • y) (c • z) := by
  intro n
  obtain ⟨h1, e1⟩ := h n
  refine ⟨M.SameDiscClasses.zsmul_mem h1 c, ?_⟩
  have e3 : S.at (c • z) n = c • S.at z n := rfl
  rw [e3, e1, ← map_zsmul]
  rfl

theorem In_aeval_push (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (hs : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z))
    (q : Polynomial ℤ) : ∀ y z, X.PicardSequenceMapsTo y z →
      X.PicardSequenceMapsTo (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) q ∘ y) (Polynomial.aeval s' q z) := by
  induction q using Polynomial.induction_on with
  | C c =>
    intro y z h
    have e1 : (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) (Polynomial.C c) ∘ y) = c • y := by
      funext n; simp [Polynomial.aeval_C, Module.End.intCast_apply]
    have e2 : Polynomial.aeval s' (Polynomial.C c) z = c • z := by
      simp [Polynomial.aeval_C, Module.End.intCast_apply]
    rw [e1, e2]
    exact In_zsmul X c h
  | add p q hp hq =>
    intro y z h
    have e1 : (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) (p + q) ∘ y) =
        (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) p ∘ y) +
        (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) q ∘ y) := by
      funext n; simp
    rw [e1, map_add, LinearMap.add_apply]
    exact In_add₂ X (hp y z h) (hq y z h)
  | monomial n c hn =>
    intro y z h
    have e1 : (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) (Polynomial.C c * Polynomial.X ^ (n + 1)) ∘ y) =
        (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) (Polynomial.C c * Polynomial.X ^ n) ∘ (Pic.push s ∘ y)) := by
      funext i; simp [pow_succ, ← mul_assoc]
    have e2 : Polynomial.aeval s' (Polynomial.C c * Polynomial.X ^ (n + 1)) z =
        Polynomial.aeval s' (Polynomial.C c * Polynomial.X ^ n) (s' z) := by
      simp [pow_succ, ← mul_assoc]
    rw [e1, e2]
    exact hn _ _ (hs y z h)
end L

section S
variable {H : Type} [AddCommGroup H]

theorem saturation_add {L : AddSubgroup H} {x y : H} (hx : IsInSaturation L x) (hy : IsInSaturation L y) : IsInSaturation L (x + y) := by
  obtain ⟨N, hN, h1⟩ := hx
  obtain ⟨N', hN', h2⟩ := hy
  refine ⟨N * N', mul_ne_zero hN hN', ?_⟩
  rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
  exact L.add_mem (L.zsmul_mem h1 _) (L.zsmul_mem h2 _)

theorem saturation_zsmul {L : AddSubgroup H} {x : H} (c : ℤ) (hx : IsInSaturation L x) : IsInSaturation L (c • x) := by
  obtain ⟨N, hN, h1⟩ := hx
  exact ⟨N, hN, by rw [smul_comm]; exact L.zsmul_mem h1 _⟩
end S

theorem saturation_comp_aeval {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    (L : AddSubgroup (V →ₗ[ℚ_[l]] W)) (s : Module.End ℚ_[l] V) (hs : ∀ j ∈ L, IsInSaturation L (j ∘ₗ s)) (q : Polynomial ℤ) :
    ∀ x, IsInSaturation L x → IsInSaturation L (x ∘ₗ Polynomial.aeval s q) := by
  have step : ∀ x, IsInSaturation L x → IsInSaturation L (x ∘ₗ s) := by
    intro x ⟨N, hN, h1⟩
    obtain ⟨N', hN', h2⟩ := hs _ h1
    refine ⟨N' * N, mul_ne_zero hN' hN, ?_⟩
    rw [mul_smul, ← LinearMap.smul_comp]
    exact h2
  induction q using Polynomial.induction_on with
  | C c =>
    intro x hx
    have e : x ∘ₗ Polynomial.aeval s (Polynomial.C c) = c • x := by
      ext v; simp [Polynomial.aeval_C, Module.End.intCast_apply]
    rw [e]; exact saturation_zsmul c hx
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.comp_add]
    exact saturation_add (hp x hx) (hq x hx)
  | monomial n c hn =>
    intro x hx
    have e : x ∘ₗ Polynomial.aeval s (Polynomial.C c * Polynomial.X ^ (n + 1)) =
        (x ∘ₗ Polynomial.aeval s (Polynomial.C c * Polynomial.X ^ n)) ∘ₗ s := by
      ext v; simp [pow_succ, ← mul_assoc]
    rw [e]; exact step _ (hn x hx)

end PadicSections.G.LocalCurveModels
