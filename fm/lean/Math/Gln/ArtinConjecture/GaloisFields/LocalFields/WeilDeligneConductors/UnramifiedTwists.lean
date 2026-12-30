import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.DeligneHenniart
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.SemisimpleMatrices
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.InertialFiniteness
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.inertFin
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LocalCorrespondence.LF}

theorem nrm_zero_deg (z : ℂ) {w : x.W} (hw : deg w = 0) : nrm z w = 1 := by
  simp [nrm, hw]

theorem mat_one_of {m : ℕ} (A : Mat m) (h : ∀ v : Fin m → ℂ, A *ᵥ v = v) : A = 1 := by
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  have h2 : (A *ᵥ Pi.single j 1) i = A i j := by simp
  rw [← h2, h1]
  simp [Matrix.one_apply, Pi.single_apply]

theorem one_of_mul {m d : ℕ} (A : Mat m) (J : Matrix (Fin m) (Fin d) ℂ)
    (hJ : LinearMap.range J.mulVecLin = ⊤) (h : A * J = J) : A = 1 := by
  refine mat_one_of A fun v => ?_
  have hv : v ∈ LinearMap.range J.mulVecLin := hJ ▸ Submodule.mem_top
  obtain ⟨u, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]

theorem unramifiedTwist_eq_one {d m : ℕ} {R : WD x d} {U : WD x m} (h : ArtinGalois.ConverseMainTheoremsReduction.UTw R U) {w : x.W} (hw : deg w = 0)
    (hR : R.ρ w = 1) : U.ρ w = 1 := by
  obtain ⟨z, -, j, hsp, hj⟩ := h
  rw [iSup_unique] at hsp
  have e := (hj default).2 w
  rw [hR, nrm_zero_deg _ hw, one_smul, Matrix.mul_one] at e
  exact one_of_mul _ _ hsp e

def zeroWeilDeligne (x : LocalCorrespondence.LF) : WD x 0 where
  ρ := 1
  N := 0
  smooth := by simp
  nil := ⟨1, by simp⟩
  rel := fun w => by simp
  ss := fun w => by
    have e : ((1 : x.W →* Mat 0) w).mulVecLin = 0 := Subsingleton.elim _ _
    rw [e]; exact Module.End.isSemisimple_zero

theorem sum_ex : ∀ (k : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)), ∃ (m : ℕ) (T : WD x m),
    T.tr = ∑ i, (U i).tr ∧ ∀ w, (∀ i, (U i).ρ w = 1) → T.ρ w = 1
  | 0, d, U => ⟨0, zeroWeilDeligne x, by funext w; simp [WD.tr], fun w _ => Subsingleton.elim _ _⟩
  | k + 1, d, U => by
    obtain ⟨m, T, htr, hT⟩ := sum_ex k (fun i => d i.succ) (fun i => U i.succ)
    refine ⟨_, ArtinGaloisProofs.e_swap0.sumWeilDeligne (U 0) T, ?_, fun w hw => ?_⟩
    · rw [ArtinGaloisProofs.e_swap0.sum_weilDeligne_trace, htr, Fin.sum_univ_succ]
    · simp only [ArtinGaloisProofs.e_swap0.sumWeilDeligne, ArtinGaloisProofs.e_swap0.sumHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hw 0, hT w (fun i => hw i.succ), ArtinGaloisProofs.e_swap0.block_sum_one]

theorem rho_one_of_tr (hW : ArtinGalois.EL.WDa) {n k : ℕ} (V : WD x n) (d : Fin k → ℕ) (U : ∀ i, WD x (d i))
    (hs : V.tr = ∑ i, (U i).tr) {w : x.W} (hw : ∀ i, (U i).ρ w = 1) : V.ρ w = 1 := by
  obtain ⟨m, T, htr, hT⟩ := sum_ex k d U
  obtain ⟨h, g, hg⟩ := (hW x).1 n m V T (hs.trans htr.symm)
  subst h
  have e := hg w
  rw [hT w hw, Matrix.mul_one] at e
  have e2 := congrArg (· * (g⁻¹ : GL (Fin m) ℂ).val) e
  simpa [Matrix.mul_assoc] using e2

theorem deg_zero_snd {w : x.W} (hw : deg w = 0) : (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 = 1 := by
  unfold deg at hw
  exact toAdd_eq_zero.1 hw

theorem exists_field {d : ℕ} (R : WD x d) : ∃ L : IntermediateField x.K x.Kb, FiniteDimensional x.K L ∧
    ∀ w : x.W, deg w = 0 → (∀ z ∈ L, w.1.1 z = z) → R.ρ w = 1 := by
  have ho := R.smooth
  rw [isOpen_induced_iff] at ho
  obtain ⟨t, ht, hpre⟩ := ho
  have h1 : ((1 : x.Kb ≃ₐ[x.K] x.Kb), (1 : Multiplicative ℤ)) ∈ t := by
    have : (1 : x.W) ∈ Subtype.val ⁻¹' t := by rw [hpre]; simp
    exact this
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (ht.mem_nhds h1)
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb u).1 hu
  refine ⟨E, hE, fun w hw hfix => ?_⟩
  have hw1 : (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ t := by
    apply huv
    refine ⟨hEu ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => hfix z hz), ?_⟩
    rw [deg_zero_snd hw]
    exact mem_of_mem_nhds hv
  have : w ∈ Subtype.val ⁻¹' t := hw1
  rw [hpre] at this
  exact this

end ArtinGaloisProofs.inertFin
