import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWeilDeligneSum
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem eig_mat (A : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple A.mulVecLin) :
    ∃ (v : Fin n → Fin n → ℂ) (z : Fin n → ℂ), LinearIndependent ℂ v ∧ ∀ i, A *ᵥ v i = z i • v i := by
  let s : Set (Fin n → ℂ) := {u | ∃ c : ℂ, A *ᵥ u = c • u}
  have hs : Submodule.span ℂ s = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun μ => ?_
    rw [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact fun u hu => Submodule.subset_span ⟨μ, by simpa using Module.End.mem_eigenspace_iff.1 hu⟩
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ s
  let B : Module.Basis b ℂ (Fin n → ℂ) := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hs])
  let e : b ≃ Fin n := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  choose z hz using fun i : Fin n => hb (e.symm i).2
  exact ⟨fun i => (e.symm i).1, z, hli.comp _ e.symm.injective, hz⟩

theorem rho_zpow {V : LocalCorrespondence.WD x n} {Φ : x.W} {v : Fin n → ℂ} {z : ℂ} (hz : z ≠ 0) (h : V.ρ Φ *ᵥ v = z • v) (k : ℤ) :
    V.ρ (Φ ^ k) *ᵥ v = z ^ k • v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      zpow_add_one₀ hz, mul_comm]
  | pred k ih =>
    have h' : V.ρ Φ⁻¹ *ᵥ v = z⁻¹ • v := by
      have e := congrArg (fun u => z⁻¹ • (V.ρ Φ⁻¹ *ᵥ u)) h
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ hz, one_smul] at e
      exact e.symm
    rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, h', Matrix.mulVec_smul, ih, smul_smul, zpow_sub_one₀ hz,
      mul_comm]

def chi (V : LocalCorrespondence.WD x n) (v : Fin n → ℂ) (hv : v ≠ 0) (z : ℂ) (hz : z ≠ 0)
    (h : ∀ g, V.ρ g *ᵥ v = z ^ (-deg g) • v) : LocalCorrespondence.WD x 1 where
  ρ := { toFun := fun g => Matrix.scalar (Fin 1) (z ^ (-deg g))
         map_one' := by simp [ArtinGaloisProofs.F13_zero.deg_one']
         map_mul' := fun g h => by rw [ArtinGaloisProofs.F13_zero.deg_mul, neg_add, zpow_add₀ hz, map_mul] }
  N := 0
  smooth := by
    let H : Subgroup x.W :=
      { carrier := {g | V.ρ g = 1}
        one_mem' := map_one _
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul, ha, hb, one_mul]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have e : V.ρ (a⁻¹ * a) = 1 := by rw [inv_mul_cancel, map_one]
          rwa [map_mul, ha, mul_one] at e }
    let T : Subgroup x.W :=
      { carrier := {g | z ^ (-deg g) = 1}
        one_mem' := by simp [ArtinGaloisProofs.F13_zero.deg_one']
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [ArtinGaloisProofs.F13_zero.deg_mul, neg_add, zpow_add₀ hz, ha, hb, one_mul]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [ArtinGaloisProofs.F13_zero.deg_inv, _root_.zpow_neg, ha, inv_one] }
    have hle : H ≤ T := fun g hg => by
      have e := h g
      rw [show V.ρ g = 1 from hg, Matrix.one_mulVec] at e
      show z ^ (-deg g) = 1
      by_contra c
      have e' : (z ^ (-deg g) - 1) • v = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
      exact hv ((smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 c))
    have hT : IsOpen (T : Set x.W) := Subgroup.isOpen_mono hle V.smooth
    convert hT using 1
    ext g
    show Matrix.scalar (Fin 1) (z ^ (-deg g)) = 1 ↔ z ^ (-deg g) = 1
    rw [← map_one (Matrix.scalar (Fin 1) (α := ℂ)), Matrix.scalar_inj]
  nil := IsNilpotent.zero
  rel := fun g => by simp
  ss := fun g => by
    rw [Module.End.isSemisimple_iff]
    intro p hp
    obtain ⟨q, hq⟩ := p.exists_isCompl
    refine ⟨q, fun u hu => ?_, hq⟩
    show Matrix.scalar (Fin 1) (z ^ (-deg g)) *ᵥ u ∈ q
    rw [show Matrix.scalar (Fin 1) (z ^ (-deg g)) *ᵥ u = (z ^ (-deg g)) • u by
      ext a; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]]
    exact q.smul_mem _ hu

theorem sum_of_unr (V : LocalCorrespondence.WD x n) (hV : V.Unr) (Φ : x.W) (hΦ : deg Φ = -1) :
    ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ i, (U i).Unr := by
  obtain ⟨v, z, hli, hv⟩ := eig_mat (V.ρ Φ) (V.ss Φ)
  have hz : ∀ i, z i ≠ 0 := fun i hi => hli.ne_zero i (by
    have e := congrArg (fun u => V.ρ Φ⁻¹ *ᵥ u) (hv i)
    simpa [hi, Matrix.mulVec_mulVec, ← map_mul] using e)
  have hall : ∀ i g, V.ρ g *ᵥ v i = z i ^ (-deg g) • v i := fun i g => by
    have h0 : deg (g * Φ ^ deg g) = 0 := by
      rw [ArtinGaloisProofs.F13_zero.deg_mul, ArtinGaloisProofs.F13_zero.deg_zpow, hΦ]; ring
    have e : g = g * Φ ^ deg g * Φ ^ (-deg g) := by rw [_root_.zpow_neg, mul_inv_cancel_right]
    conv_lhs => rw [e, map_mul, ArtinGaloisProofs.F13_zero.rho_one hV h0, one_mul]
    exact rho_zpow (hz i) (hv i) _
  let U : Fin n → LocalCorrespondence.WD x 1 := fun i => chi V (v i) (hli.ne_zero i) (z i) (hz i) (hall i)
  have hU : ∀ i g, ArtinGaloisProofs.F13_zero.cval (U i) g = z i ^ (-deg g) := fun i g => by
    show Matrix.scalar (Fin 1) (z i ^ (-deg g)) 0 0 = _
    simp
  refine ⟨U, ArtinGaloisProofs.F13_zero.sum_of_mat (Matrix.of fun a i => v i a) ?_ ?_ fun g => ?_, fun i => ?_⟩
  · exact Matrix.linearIndependent_cols_iff_isUnit.1 hli
  · rw [hV.1, zero_mul, show (fun i => (U i).N 0 0) = 0 from rfl]
    simp
  · ext a i
    rw [Matrix.mul_diagonal, hU]
    have := congrFun (hall i g) a
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this
  · refine ArtinGaloisProofs.F13_zero.unr_of rfl fun g hg => ?_
    show Matrix.scalar (Fin 1) (z i ^ (-deg g)) = 1
    rw [hg, neg_zero, zpow_zero, map_one]

end ArtinGaloisProofs.UnramifiedWeilDeligneSum
