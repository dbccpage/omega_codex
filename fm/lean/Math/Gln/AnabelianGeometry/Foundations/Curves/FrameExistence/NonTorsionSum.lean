import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.MapToPower
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClasses.Part01

noncomputable section

open Classical

namespace PadicSections.G.ModelDegreeZeroDivisor

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.HomomorphismIdentity

theorem md_mem_div0_of_nsmul_mem_prin {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hUm : IsUniversalDomain p k k Ω)
    {Fk : Type} [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk) (hM : M.ok) (D : HDiv k Fk) (m : ℕ)
    (hm : m ≠ 0) (hD : m • D ∈ Prin k Fk) : M.md D ∈ B.DegreeZeroDivisors Ω M.C.F := by
  haveI : IsAlgClosed k := hUm.2.1.isAlgClosed
  haveI : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨hF, hC, -⟩ := hM
  obtain ⟨-, -, -, -, -, hdk1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base k Fk hF
  obtain ⟨-, -, -, -, -, hdΩ1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base Ω M.C.F hC.1.1
  have h1 := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ k Fk hF _ hD
  have h2 : HDiv.deg (m • D) = (m : ℤ) * HDiv.deg D := by
    have := (degHom k Fk).map_nsmul m D
    rw [nsmul_eq_mul] at this
    exact this
  have h3 : HDiv.deg D = 0 := by
    rw [h2] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (by exact_mod_cast h) hm
    · exact h
  apply AddMonoidHom.mem_ker.2
  change HDiv.deg (Finsupp.mapDomain M.e D : M.C.Dv) = 0
  rw [ZarhinThetaJacobians.divisor_deg_mapDomain₂ hdk1 hdΩ1 M.e D]; exact h3

theorem nonTorsionSum_holds : PadicSections.G.NonTorsionJacobianMap.NdU := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 n hn
  have hp : p.Prime := Fact.out
  obtain ⟨κ, hκr, hκ0, hκex, -⟩ := TateMapOnPicardProof.bi p l k Ω hp hU2 _ M a1 T₀ Φ dd η i a2 a3 ζ ι₀ Ψ a5 hl
  have hg : 1 ≤ M.C.g := a1.2.1.1.2.2.1
  set i₀ : Fin (2 * M.C.g) := ⟨0, by omega⟩
  set N' : ℕ := (n * n₁).natAbs with hN'
  obtain ⟨j, hj⟩ : ∃ j : ℕ, N' < l ^ j := ⟨N', Nat.lt_pow_self (Fact.out : l.Prime).one_lt⟩
  set v : Fin (2 * M.C.g) → ℚ_[l] := Pi.single i₀ (((l : ℚ_[l]) ^ j)⁻¹) with hv
  have hnn : n * n₁ ≠ 0 := mul_ne_zero hn e1
  have hkey : κ ((n * n₁) • v) ≠ 0 := by
    intro h0
    have h1 := ((hκ0 _).1 h0) i₀
    simp only [hv, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, norm_mul, norm_inv, Padic.norm_p_pow] at h1
    have hpos : (0 : ℝ) < (l : ℝ) ^ (-(j : ℤ)) := by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Fact.out : l.Prime).pos
      positivity
    have h2 : ‖((n * n₁ : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
    have h3 := (Padic.norm_int_le_pow_iff_dvd (n * n₁) j).1 h2
    have h5 : l ^ j ≤ N' := by
      have := Int.natAbs_dvd_natAbs.mpr h3
      simp only [Int.natAbs_pow, Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnn) this
    omega
  obtain ⟨X, D, hX, hiX, hκD⟩ := hκex v
  have hmem : (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ' N)) ∈
      AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l := by
    rw [← hκD, ← hκr]; exact ⟨v, rfl⟩
  set x' : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l := ⟨_, hmem⟩
  obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (n₁ • φ x')
  obtain ⟨a, ha⟩ := hmem
  have hxa : l ^ a • x' = 0 := by
    apply Subtype.ext
    show l ^ a • (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ' N)) = 0
    rw [← ha]
  have hD'a : l ^ a • D' ∈ Prin k (fx k 𝒯.ρ N) := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change l ^ a • (QuotientAddGroup.mk D' : B.Pic k (fx k 𝒯.ρ N)) = 0
    rw [hD', smul_comm, ← map_nsmul, hxa, map_zero, smul_zero]
  have hdiv := md_mem_div0_of_nsmul_mem_prin hU2 MX m1 D' (l ^ a) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) hD'a
  set X' : T₁.M := i₁.symm ⟨_, hdiv⟩
  have hiX' : (i₁ X' : MX.C.Dv) = MX.md D' := by simp [X']
  have hId := e5 v x' D D' X X' rfl hiX hX hD'.symm hiX'
  refine ⟨v, fun h0 => hkey ?_⟩
  rw [← hId] at h0
  have hΛ : n • X' ∈ T₁.Λ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul]; exact h0
  have hP := (m2.2.2.2.2.1 _).mp hΛ
  have hmd : (i₁ (n • X') : MX.C.Dv) = MX.md (n • D') := by
    rw [map_zsmul, AddSubgroup.coe_zsmul, hiX']
    exact (map_zsmul (Finsupp.mapDomain.addMonoidHom MX.e) n D').symm
  rw [hmd] at hP
  have hP2 := PrincipalDivisorModelDescent.principal_of_model_principal hU2 MX m1 _ hP
  have hz : φ ((n * n₁) • x') = 0 := by
    rw [map_zsmul, mul_smul, ← hD', ← QuotientAddGroup.mk_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hP2
  have hz2 : (n * n₁) • x' = 0 := hφi (by rw [hz, map_zero])
  rw [map_zsmul, hκD]
  have := congrArg Subtype.val hz2
  simpa using this

end PadicSections.G.ModelDegreeZeroDivisor
