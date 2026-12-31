import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.TorsionBasis
noncomputable section
open Classical Filter Matrix Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem exists_torsionBasis_of_level_zero (hD2 : D2) {l f r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω]
    [Field κ] [Field F'] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'}
    (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') (z : S'.Z) (hz : S'.at z 0 = 0) :
    ∃ u : Fin T'.w → ℚ_[l], X'.PicardSequenceMapsTo (fun n => T'.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z := by
  have hsy : ∀ n, l • S'.at z (n + 1) = S'.at z n := by
    intro n
    have h := z.2
    unfold CompatibleDivisionSequences at h
    rw [AddMonoidHom.mem_ker] at h
    have h' := congrArg (fun w : ℕ → S'.C.toCe.G 1 => (w n : S'.C.toCe.Q)) h
    have h'' : l • ((z.1 (n + 1) : S'.C.toCe.G 1) : S'.C.toCe.Q) = z.1 n := by simpa [sub_eq_zero] using h'
    exact h''
  have htor : ∀ n, l ^ n • S'.at z n = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ, ← smul_smul, hsy n, ih]
  obtain ⟨hD2a, -, -⟩ := hD2 l Ω κ F' b M' k r' S'.D S'.K τ' S'.C X'
  have hex : ∀ n, ∃ x : M'.SameDiscClasses, X'.io x = S'.at z n := fun n => by
    obtain ⟨δ, -, hδ⟩ := hD2a n
    exact (hδ _ (z.1 n).2 (htor n)).2
  choose pp hpp using hex
  have hinj := X'.cls.1
  have hstep : ∀ n, l • (pp (n + 1)).1 = (pp n).1 := fun n => by
    have : l • pp (n + 1) = pp n := hinj (by rw [map_nsmul, hpp, hpp, hsy])
    exact congrArg Subtype.val this
  have hpt : ∀ n, l ^ n • (pp n).1 = 0 := fun n => by
    have : l ^ n • pp n = 0 := hinj (by rw [map_nsmul, hpp, htor, map_zero])
    exact congrArg Subtype.val this
  choose vv hvv using fun n => T'.rng (pp n).1 n (hpt n)
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hker : ∀ n i, ‖(l : ℚ_[l]) * vv (n + 1) i - vv n i‖ ≤ 1 := fun n => by
    have h0 : T'.b (l • vv (n + 1) - vv n) = 0 := by rw [map_sub, map_nsmul, hvv, hvv, hstep, sub_self]
    intro i
    have := (T'.ker _).1 h0 i
    simpa [nsmul_eq_mul] using this
  have hlim : ∀ i, ∃ L : ℚ_[l], ∀ n, ‖L - (l : ℚ_[l]) ^ n * vv n i‖ ≤ ‖(l : ℚ_[l])‖ ^ n := fun i =>
    exists_padic_limit_norm_sub_le_pow _ fun n => by
      have e : (l : ℚ_[l]) ^ (n + 1) * vv (n + 1) i - (l : ℚ_[l]) ^ n * vv n i =
          (l : ℚ_[l]) ^ n * ((l : ℚ_[l]) * vv (n + 1) i - vv n i) := by ring
      rw [e, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hker n i)
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  have hb : T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L) = (pp n).1 := by
    have hk : T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L - vv n) = 0 := (T'.ker _).2 fun i => by
      have e : (((l : ℚ_[l]) ^ n)⁻¹ • L - vv n) i = ((l : ℚ_[l]) ^ n)⁻¹ * (L i - (l : ℚ_[l]) ^ n * vv n i) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e, norm_mul, norm_inv, norm_pow]
      have hpos : 0 < ‖(l : ℚ_[l])‖ ^ n := pow_pos (norm_pos_iff.2 hl0) n
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hL i n
    rw [map_sub, sub_eq_zero] at hk
    rw [hk, hvv]
  refine ⟨by show T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L) ∈ M'.SameDiscClasses; rw [hb]; exact (pp n).2, ?_⟩
  rw [← hpp n]
  congr 1
  exact Subtype.ext hb.symm
end PadicSections.G.LocalCurveModels
