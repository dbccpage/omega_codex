import Gln.GaussianModel.AllRanks.Column.Level

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Column
open Matrix 𝔸
open GaussianFoundations.Ideles (Adele Idele arch)
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Cusp.Volume (corner coe_corner det_corner map_corner)
open Test (turn columns)
open Cusp (detNorm)

variable {n j D : ℕ} [HasField n] {R S K : Type} [CommRing R] [CommRing S] [Field K] [NumberField K]

theorem rmul_corner (X : Matrix (Fin n) (Fin j) 𝔸) (a) (z : Idele (Fld n)) (i c) :
    (X *ᶠ (corner a z).1) i c = if c = a then ((ideleGL n z).1 * X) i c else X i c := by
  rw [coe_corner, rmul_diagonal, val_ideleGL, Pi.mulSingle_apply]; split_ifs <;> simp

theorem turn_corner {𝕜 : Type} [RCLike 𝕜] (a) (z : Idele (Fld n)) (φ : Fin j → Test (Fin n) 𝕜) :
    turn (corner a z) (columns φ) = columns (Function.update φ a ((ideleGL n z)⁻¹ • φ a)) := Test.ext fun x => by
  simp only [Test.turn_apply, Test.mat, Test.columns_apply, rmul_corner]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain rfl | h := eq_or_ne c a
  · simp only [ite_true, Function.update_self]; rfl
  · simp [h]

@[simp] theorem detNorm_corner (a : Fin j) (z : Idele K) : detNorm (corner a z) = GaussianFoundations.Ideles.inorm z := by rw [Cusp.detNorm_apply, det_corner]

theorem compArch_corner (a : Fin j) {z : Idele K} (h : arch z.1 = 1) : compArch (corner a z) = 1 :=
  (map_corner ..).trans ((congrArg _ (Units.ext h)).trans (map_one _))

theorem global_corner (a : Fin j) (c : Kˣ) : global (corner a c) = corner a (GaussianFoundations.Ideles.diag c) := map_corner ..

def grow : GL (Fin j) R →* GL (Fin (j + 1)) R := Units.map
  { toFun A := of (Fin.snoc (fun a => Fin.snoc (A a) 0) (Fin.snoc 0 1))
    map_one' := by
      ext a c
      cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm]
    map_mul' A B := by
      ext a c
      cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc] }

theorem val_grow (γ : GL (Fin j) R) : (grow γ).1 = of (Fin.snoc (fun a => Fin.snoc (γ.1 a) 0) (Fin.snoc 0 1)) := rfl

theorem map_grow (f : R →+* S) (γ : GL (Fin j) R) : GeneralLinearGroup.map f (grow γ) = grow (.map f γ) := by
  ext a c
  cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [val_grow]

@[simp] theorem det_grow (γ : GL (Fin j) R) : (grow γ).det = γ.det := Units.ext <| by
  simp only [GeneralLinearGroup.val_det_apply]
  rw [det_succ_row _ (.last j), Fin.sum_univ_castSucc, show (grow γ).1.submatrix (Fin.last j).succAbove (Fin.last j).succAbove = γ.1 by ext; simp [val_grow]]
  simp [val_grow]

@[fun_prop] theorem continuous_grow [TopologicalSpace R] : Continuous (grow : GL (Fin j) R → _) := Units.continuous_map <| continuous_matrix fun a c => by
  cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [continuous_const]
  exact continuous_id.matrix_elem ..

@[simp] theorem detNorm_grow (γ : GA j K) : detNorm (grow γ) = detNorm γ := by simp only [Cusp.detNorm_apply, det_grow]
theorem global_grow (δ : GL (Fin j) K) : global (grow δ) = grow (global δ) := map_grow ..
theorem compArch_grow {γ : GA j K} (r : compArch γ = 1) : compArch (grow γ) = 1 := (map_grow ..).trans ((congrArg grow r).trans (map_one _))

theorem rmul_grow (X : Matrix (Fin n) (Fin (j + 1)) 𝔸) (γ : GA j (Fld n)) :
    X *ᶠ (grow γ).1 = of fun i => Fin.snoc ((X.submatrix id Fin.castSucc *ᶠ γ.1) i) (X i (.last j)) := Matrix.ext fun i c => by
  cases c using Fin.lastCases <;> simp [rmul_apply, val_grow, Fin.sum_univ_castSucc, one_apply]

theorem snoc_rmul_grow (X : Matrix (Fin n) (Fin j) 𝔸) (v : Fin n → 𝔸) (γ : GA j (Fld n)) :
    (of fun i => Fin.snoc (X i) (v i)) *ᶠ (grow γ).1 = of fun i => Fin.snoc ((X *ᶠ γ.1) i) (v i) := by
  rw [rmul_grow, show (of fun i => Fin.snoc (X i) (v i) : Matrix _ _ 𝔸).submatrix id Fin.castSucc = X from Matrix.ext (by simp)]; simp

theorem HasDen.grow {γ : GA j (Fld n)} (h : HasDen D γ) : HasDen D (grow γ) := by
  have {γ : GA j (Fld n)} (h : HasDen D γ) (a c i l) : (adeleMulMatrix n ((Column.grow γ).1 a c) i l).2 ∈ multiples (D : ℚ)⁻¹ := by
    have := ((HasDen.one (n := n) (j := 1)).mono (one_dvd D) h.1).2 0 0 i l
    cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [val_grow, h.2]
    simpa using this
  exact ⟨h.1, this h, this h.inv⟩

end Grand.Column
