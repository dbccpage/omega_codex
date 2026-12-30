import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FixedPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem exists_family_sum_eq_weighted_sum {R ι A B C : Type} [CommRing R] [Fintype ι] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (c : ι → ℤ) (hc : ∀ s, c s ≠ 0) (Jsum : ι → A →ₗ[R] B) (Jp : ι → B →ₗ[R] C)
    (Pr : (A →ₗ[R] B) → (B →ₗ[R] C) → Prop) (hP : ∀ s, Pr (Jsum s) (Jp s)) (hneg : ∀ J J', Pr J J' → Pr (-J) J') :
    ∃ (Nb : ℤ) (tt : ι → ℤ), Nb ≠ 0 ∧ (∀ s, tt s * c s = Nb) ∧ ∃ (m : ℕ) (J : Fin m → A →ₗ[R] B) (J' : Fin m → B →ₗ[R] C),
      (∀ i, Pr (J i) (J' i)) ∧ ∀ z, ∑ i, J' i (J i z) = ∑ s, tt s • Jp s (Jsum s z) := by
  set Nb : ℤ := ∏ s, c s ^ 2 with hNb
  have hNb0 : Nb ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (hc s)
  have hdvd : ∀ s, c s ∣ Nb := fun s =>
    dvd_trans (dvd_pow_self _ two_ne_zero) (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
  let tt : ι → ℤ := fun s => Nb / c s
  have htt : ∀ s, tt s * c s = Nb := fun s => Int.ediv_mul_cancel (hdvd s)
  let Ix := Σ s : ι, Fin (tt s).natAbs
  let Jt : Ix → A →ₗ[R] B := fun p => if 0 < tt p.1 then Jsum p.1 else -Jsum p.1
  have hPt : ∀ p : Ix, Pr (Jt p) (Jp p.1) := by
    intro p
    by_cases hp : 0 < tt p.1
    · simp only [Jt, if_pos hp]; exact hP p.1
    · simp only [Jt, if_neg hp]; exact hneg _ _ (hP p.1)
  have hsum : ∀ z, ∑ p : Ix, Jp p.1 (Jt p z) = ∑ s, tt s • Jp s (Jsum s z) := by
    intro z
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ∑ _y : Fin (tt s).natAbs, Jp s ((if 0 < tt s then Jsum s else -Jsum s) z) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    by_cases hp : 0 < tt s
    · simp only [if_pos hp]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg hp.le]
    · simp only [if_neg hp, LinearMap.neg_apply, map_neg, smul_neg]
      have : tt s = -((tt s).natAbs : ℤ) := by omega
      rw [show tt s • (Jp s) ((Jsum s) z) = -(((tt s).natAbs : ℤ) • (Jp s) ((Jsum s) z)) by
        conv_lhs => rw [this]
        rw [neg_smul], natCast_zsmul]
  let e := Fintype.equivFin Ix
  refine ⟨Nb, tt, hNb0, htt, Fintype.card Ix, fun i => Jt (e.symm i), fun i => Jp (e.symm i).1, fun i => hPt _, fun z => ?_⟩
  rw [← hsum z]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

section I
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ F F' : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {M' : GaussModel b F'}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem thetaPart_correspondence_identity (hTM : ArtinSchreierPicard.TM) (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    {φ : Pic Ω F →+ Pic Ω F} {φ' : Pic Ω F' →+ Pic Ω F'} {θ : ℂ_[l]} {N : ℕ}
    (io : Vp T φ θ →ₗ[ℚ_[l]] S.Z) (io' : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] S'.Z) (ps : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ))
    (ζ' : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (F1 : S.Z →ₗ[ℚ_[l]] S'.Z) (φc : Pic Ω F →+ Pic Ω F') (Kφ K1 : ℤ)
    (hIc : CoverInclusionCondition X T io) (hIc' : CoverInclusionCondition X' T' io') (hs' : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push ζ' ∘ y) (s' z))
    (hVst : ∀ x ∈ Vp T φ θ, mq T (Pic.push ζ') x ∈ Vp T φ θ) (hF1 : ∀ d, F1 (io d) = io' (K1 • ps d))
    (hOPr : ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → X'.PicardSequenceMapsTo (φc ∘ y) (Kφ • F1 (s' z - z))) :
    ∀ x, x ∈ Vp T φ θ → ∃ h : (mq T (Pic.push ζ') - 1) x ∈ Vp T φ θ,
      φc (T.b x) = T'.b ((Kφ * K1) • (ps ⟨(mq T (Pic.push ζ') - 1) x, h⟩).1) := by
  intro x hx
  have hsub : ∀ v ∈ Vp T φ θ, (mq T (Pic.push ζ') - 1) v ∈ Vp T φ θ := fun v hv => by
    rw [LinearMap.sub_apply, Module.End.one_apply]; exact (Vp T φ θ).sub_mem (hVst v hv) hv
  refine ⟨hsub x hx, ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_smul_norm_le_one₂ x
  set c : ℚ_[l] := (l : ℚ_[l]) ^ m with hc
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hcinv : (((l : ℚ_[l]) ^ m)⁻¹) * c = 1 := inv_mul_cancel₀ (pow_ne_zero _ hl0)
  have hx0 : c • x ∈ Vp T φ θ := (Vp T φ θ).smul_mem c hx
  let x0 : Vp T φ θ := ⟨c • x, hx0⟩
  let y : ℕ → Pic Ω F := fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (c • x))
  have hy : X.PicardSequenceMapsTo y (io x0) := hIc x0
  have hy0 : y 0 = 0 := by
    show T.b (((l : ℚ_[l]) ^ 0)⁻¹ • (c • x)) = 0
    rw [pow_zero, inv_one, one_smul]; exact (T.ker _).2 hm
  have hmx0 : mq T (Pic.push ζ') (c • x) ∈ Vp T φ θ := hVst _ hx0
  have hpy : Pic.push ζ' ∘ y = fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T (Pic.push ζ') (c • x)) := by
    funext n
    simp only [Function.comp_apply, y]
    rw [map_torsion_basis_eq_matrix_apply hTM T (Pic.push ζ'), map_smul]
  have hs1 : s' (io x0) = io ⟨_, hmx0⟩ := by
    have h1 := hs' y _ hy
    rw [hpy] at h1
    exact system_representative_unique X h1 (hIc ⟨_, hmx0⟩)
  have hd : (⟨_, hmx0⟩ : Vp T φ θ) - x0 = c • (⟨_, hsub x hx⟩ : Vp T φ θ) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, LinearMap.sub_apply, Module.End.one_apply, map_smul, smul_sub, x0]
  have hW : Kφ • F1 (s' (io x0) - io x0) = io' ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩) := by
    rw [hs1, ← map_sub, hd, hF1, ← map_zsmul io' Kφ, smul_smul, LinearMap.map_smul ps]
  have h2 := hOPr y (io x0) hy hy0
  rw [hW] at h2
  have h3 := hIc' ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩)
  obtain ⟨ha, ea⟩ := h2 m
  obtain ⟨hb, eb⟩ := h3 m
  have e := X'.cls.1 (ea.symm.trans eb)
  have e' : φc (y m) = T'.b (((l : ℚ_[l]) ^ m)⁻¹ • ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩ : Vp T' φ' (N * θ)).1) :=
    congrArg Subtype.val e
  have hym : y m = T.b x := by
    show T.b (((l : ℚ_[l]) ^ m)⁻¹ • (c • x)) = T.b x
    rw [smul_smul, hcinv, one_smul]
  rw [← hym, e']
  congr 1
  rw [smul_comm (Kφ * K1) c, Submodule.coe_smul, smul_smul, hcinv, one_smul, Submodule.coe_smul_of_tower]
end I
end PadicSections.G.LocalCurveModels
