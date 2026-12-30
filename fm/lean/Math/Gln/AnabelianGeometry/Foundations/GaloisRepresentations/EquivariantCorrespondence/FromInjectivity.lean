import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.InjectivityStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem epsilon_matrix_spec (hTM : ArtinSchreierPicard.TM) {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (f : Pic Ω F →+ Pic Ω F) :
    ∀ v, f (T.b v) = T.b ((epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)) *ᵥ v) := by
  apply epsilon_spec (p := fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v))
  obtain ⟨M, hM, -⟩ := (hTM l Ω F T).1 T.w (f.comp T.b) (fun v hv => by simp [(T.ker v).2 hv])
  exact ⟨M, hM⟩

theorem map_mul_matrix_comm_of_equivariant (hTM : ArtinSchreierPicard.TM) {l : ℕ} [Fact l.Prime] {Ω F X : Type} [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X]
    (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) (φ : Pic Ω F →+ Pic Ω X) (Φ : Matrix (Fin T'.w) (Fin T.w) ℚ_[l])
    (hΦ : ∀ v, φ (T.b v) = T'.b (Φ *ᵥ v)) (s : ConstantPreservingAut₃ Ω F) (s' : ConstantPreservingAut₃ Ω X)
    (h : ∀ x, φ (Pic.push s x) = Pic.push s' (φ x)) :
    Φ.map (algebraMap ℚ_[l] ℂ_[l]) * T.m s = T'.m s' * Φ.map (algebraMap ℚ_[l] ℂ_[l]) := by
  have e1 := epsilon_matrix_spec hTM T (Pic.push s)
  have e2 := epsilon_matrix_spec hTM T' (Pic.push s')
  set Ms := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push s (T.b v) = T.b (M *ᵥ v)
  set Ms' := epsilon fun M : Matrix (Fin T'.w) (Fin T'.w) ℚ_[l] => ∀ v, Pic.push s' (T'.b v) = T'.b (M *ᵥ v)
  have hm : T.m s = Ms.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have hm' : T'.m s' = Ms'.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have key : Φ * Ms = Ms' * Φ := by
    obtain ⟨M0, -, hu⟩ := (hTM l Ω X T').1 T.w ((φ.comp (Pic.push s)).comp T.b) (fun v hv => by simp [(T.ker v).2 hv])
    have a1 : ∀ v, ((φ.comp (Pic.push s)).comp T.b) v = T'.b ((Φ * Ms) *ᵥ v) := by
      intro v; simp only [AddMonoidHom.comp_apply]; rw [e1, hΦ, Matrix.mulVec_mulVec]
    have a2 : ∀ v, ((φ.comp (Pic.push s)).comp T.b) v = T'.b ((Ms' * Φ) *ᵥ v) := by
      intro v; simp only [AddMonoidHom.comp_apply]; rw [h, hΦ, e2, Matrix.mulVec_mulVec]
    exact (hu _ a1).trans (hu _ a2).symm
  rw [hm, hm', ← Matrix.map_mul, ← Matrix.map_mul, key]

theorem hl_isAwayFromConstantTerms_key (hTM : ArtinSchreierPicard.TM) (hCJ : CorrespondenceStatementC) (hK : ExistsCorrespondenceMatrixCorrection) : CoverMainStatement := by
  intro hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG
  by_cases hA0 : A = 0
  · exact ⟨∅, ∅, fun _ _ _ _ _ _ _ _ _ => by simp [hA0]⟩
  obtain ⟨φ, Φ, Q, J1, c, hCr, hΦ, hPsA, hinj, hcomm⟩ :=
    hK hND hSR l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG hA0
  have hac := hLo.ac
  have : IsAlgClosed Ω := hac.ff.1
  have : CharZero Ω := RingHom.charZero j
  obtain ⟨J0, J0', hJ⟩ := hCJ Ω F X φ hac.ff.2.1 hAc'.ff.2.1 hCr
  refine ⟨J0 ∪ J1, J0', ?_⟩
  intro g s s' M hs hs' hJs hJs' hBM
  have hs0 : Fx J0 s := fun z hz => hJs z (Finset.mem_union_left _ hz)
  have hs1 : Fx J1 s := fun z hz => hJs z (Finset.mem_union_right _ hz)
  obtain ⟨hQ, hTa⟩ := hcomm s hs1
  have hC := map_mul_matrix_comm_of_equivariant hTM T T' φ Φ hΦ s s' (hJ g s s' hs hs' hs0 hJs')
  set Φc := Φ.map (algebraMap ℚ_[l] ℂ_[l])
  set D := T.m s * A - A * M with hD
  have h1 : Φc * Q * (T.m s * A) = Φc * Q * (A * M) := by
    calc Φc * Q * (T.m s * A) = (Φc * T.m s) * Q * A := by
          rw [Matrix.mul_assoc Φc Q, ← Matrix.mul_assoc Q, ← hQ]; simp only [Matrix.mul_assoc]
      _ = T'.m s' * (Φc * Q * A) := by rw [hC]; simp only [Matrix.mul_assoc]
      _ = (Φc * Q * A) * M := by
          rw [hPsA, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, hBM n]
      _ = Φc * Q * (A * M) := by simp only [Matrix.mul_assoc]
  have hPD : Φc * Q * D = 0 := by rw [hD, Matrix.mul_sub, h1, sub_self]
  have hTD : T.mt a * D = θ • D := by
    rw [hD, Matrix.mul_sub, ← Matrix.mul_assoc, ← hTa, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hA,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hcol : ∀ i, D *ᵥ Pi.single i 1 = 0 := by
    intro i
    apply hinj
    · rw [Matrix.mulVec_mulVec, hTD, Matrix.smul_mulVec]
    · rw [Matrix.mulVec_mulVec, hPD, Matrix.zero_mulVec]
  have hD0 : D = 0 := by
    ext r i
    have := congrFun (hcol i) r
    simpa [Matrix.mulVec_single_one] using this
  exact sub_eq_zero.mp hD0
end PadicSections.G.LocalCurveModels
