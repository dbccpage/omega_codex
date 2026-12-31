import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.UnramifiedTwistIrreducible
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

theorem isSum_reindex {x : LocalCorrespondence.LF} {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} (V : ∀ i, WD x (d i))
    (s : ι → ℂ) {n : ℕ} (U : WD x n) (e : κ ≃ ι) (h : WD.IsSum V s U) :
    WD.IsSum (fun k => V (e k)) (fun k => s (e k)) U := by
  obtain ⟨hd, j, hr, hj⟩ := h
  refine ⟨by rw [hd]; exact (Equiv.sum_comp e d).symm, fun k => j (e k), ?_, fun k => hj (e k)⟩
  rw [← hr]; exact Equiv.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin) e

section fam
variable {F : Type} [Field F] [NumberField F]

theorem isSum_option {v : RamanujanSelberg.Pl F} {k : ℕ} (θ' : Fin k → Fam F) (θ Y Z : Fam F)
    (hY : WD.IsSum (fun i => (θ' i).fin v) 0 (Y.fin v))
    (hZ : WD.IsSum (ι := Bool) (d := fun b => (cond b Y θ).n) (fun b => (cond b Y θ).fin v) 0 (Z.fin v)) :
    WD.IsSum (fun o : Option (Fin k) => (o.elim θ θ').fin v) 0 (Z.fin v) := by
  obtain ⟨hdY, j, hjr, hj⟩ := hY
  obtain ⟨hdZ, J, hJr, hJ⟩ := hZ
  simp only [Pi.zero_apply, nrm_zero, one_smul] at hj hJ
  let Jt : Matrix (Fin Z.n) (Fin Y.n) ℂ := J true
  let Jf : Matrix (Fin Z.n) (Fin θ.n) ℂ := J false
  have hJt : (Z.fin v).N * Jt = Jt * (Y.fin v).N ∧ ∀ w, (Z.fin v).ρ w * Jt = Jt * (Y.fin v).ρ w := hJ true
  have hJf : (Z.fin v).N * Jf = Jf * (θ.fin v).N ∧ ∀ w, (Z.fin v).ρ w * Jf = Jf * (θ.fin v).ρ w := hJ false
  have hJr' : LinearMap.range Jt.mulVecLin ⊔ LinearMap.range Jf.mulVecLin = ⊤ := by
    rw [← hJr, iSup_bool_eq]
  refine ⟨?_, fun o => match o with | none => Jf | some i => Jt * j i, ?_, ?_⟩
  · rw [Fintype.sum_option]; rw [Fintype.sum_bool] at hdZ
    simp only [cond_true, cond_false, Option.elim] at hdZ ⊢
    rw [hdZ, hdY, add_comm]
  · rw [iSup_option]
    have e1 : ∀ i, LinearMap.range (Jt * j i).mulVecLin =
        (LinearMap.range (j i).mulVecLin).map Jt.mulVecLin := fun i => by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    show LinearMap.range Jf.mulVecLin ⊔ ⨆ i, LinearMap.range (Jt * j i).mulVecLin = ⊤
    simp only [e1]
    rw [← Submodule.map_iSup, hjr, Submodule.map_top, sup_comm, hJr']
  · rintro (_ | i)
    · refine ⟨hJf.1, fun w => ?_⟩
      show (Z.fin v).ρ w * Jf = LocalCorrespondence.LF.nrm ((0 : Option (Fin k) → ℂ) none) w • (Jf * (θ.fin v).ρ w)
      rw [Pi.zero_apply, nrm_zero, one_smul]; exact hJf.2 w
    · refine ⟨?_, fun w => ?_⟩
      · show (Z.fin v).N * (Jt * j i) = (Jt * j i) * ((θ' i).fin v).N
        rw [← Matrix.mul_assoc, hJt.1, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
      · show (Z.fin v).ρ w * (Jt * j i) = LocalCorrespondence.LF.nrm ((0 : Option (Fin k) → ℂ) (some i)) w • ((Jt * j i) * ((θ' i).fin v).ρ w)
        rw [Pi.zero_apply, nrm_zero, one_smul]
        rw [← Matrix.mul_assoc, hJt.2 w, Matrix.mul_assoc, (hj i).2 w, Matrix.mul_assoc]

abbrev isobaricNoShift (k : ℕ) (f : Fin k → RamanujanSelberg.Form F) : RamanujanSelberg.RealIsobaricSum F := ⟨k, f, fun _ => 0⟩

theorem ofSum_snoc (r : LocalCorrespondence.Rec) {k : ℕ} (f : Fin (k + 1) → RamanujanSelberg.Form F) (Y θ Z : Fam F)
    (hY : OfSum r (isobaricNoShift k fun i => f i.castSucc) Y) (hθ : OfForm r (f (Fin.last k)) θ) (hZ : Add Y θ Z) :
    OfSum r (isobaricNoShift (k + 1) f) Z := by
  obtain ⟨θ', hθ', hfin, hre, hco⟩ := hY
  obtain ⟨hZf, hZr, hZc⟩ := hZ
  refine ⟨fun i => (finSuccEquivLast i).elim θ θ', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [isobaricNoShift, Option.elim] using hθ
    · simpa [isobaricNoShift, Option.elim] using hθ' i
  · intro v
    have hv : WD.IsSum (fun i => (θ' i).fin v) 0 (Y.fin v) := by
      convert hfin v using 1; skip
    convert isSum_reindex _ _ _ finSuccEquivLast (isSum_option θ' θ Y Z hv (hZf v)) using 1
    skip
  · intro w hw
    rw [hZr w hw, hre w hw]; simp only [isobaricNoShift]; rw [Fin.sum_univ_castSucc]
    simp [Option.elim]
  · intro w hw
    rw [hZc w hw, hco w hw]; simp only [isobaricNoShift]; rw [Fin.sum_univ_castSucc]
    simp [Option.elim]
end fam
end ArtinGaloisProofs.BaseChangeGaloisConductor
