import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem map_up {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) R) :
    GeneralLinearGroup.map f (up h g) = up h (GeneralLinearGroup.map f g) := by
  apply Units.ext
  show ((1 + inc R n m * (g.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)).map f =
    1 + inc R' n m * (g.val.map f - 1) * (inc R' n m)ᵀ
  have e : (inc R n m).map f = inc R' n m := by
    ext a b; simp only [inc, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e,
    Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f)]

theorem col_zero {R : Type} [CommRing R] {n : ℕ} (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show (1 + blk _ : Matrix (Fin n) (Fin n) R) = 1
  have : (blk (n := n) (i := l) fun p => if p.1.2.val = l then (0 : Fin l → R) ⟨p.1.1, p.2.1⟩ else 0) = 0 := by
    ext a b; simp [blk]
  rw [this, add_zero]

theorem map_det {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : GL (Fin n) R) :
    f (GeneralLinearGroup.det g).val = (GeneralLinearGroup.map f g).val.det := by
  show f g.val.det = (f.mapMatrix g.val).det
  rw [RingHom.map_det]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem continuous_adelicBlockEmbed : Continuous (uh : G k m → G k (m + 1)) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) (m + 1) m * (g - 1) * (inc (Ad k) (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad k))
  fun_prop)

theorem localComponent_adelicBlockEmbed₂ (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) := map_up _ _ _
theorem archComponent_adelicBlockEmbed (h : G k m) : glInfiniteComponent (uh h) = up m.le_succ (glInfiniteComponent h) := map_up _ _ _
theorem adelicBlockEmbed_rational (γ : GL (Fin m) k) : uh (rat γ : G k m) = rat (up m.le_succ γ) := (map_up _ _ _).symm

theorem commute_adelicBlockEmbed_localEmbed (c : St_cmp) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {u : Pl k} (hu : u ∈ S)
    (x : GL (Fin m) (u.adicCompletion k)) : g * uh (finitePlaceEmbedding u x) = uh (finitePlaceEmbedding u x) * g := by
  refine (c k (m + 1)).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, archComponent_adelicBlockEmbed, ((c k m).jF u x).1, map_one, one_mul, mul_one]
  · rw [map_mul, map_mul, localComponent_adelicBlockEmbed₂]
    by_cases hw : w = u
    · subst hw; rw [hg w hu, one_mul, mul_one]
    · rw [((c k m).jF u x).2.2 w hw, map_one, one_mul, mul_one]

theorem comm_ne (c : St_cmp) {u v : Pl k} (huv : u ≠ v) (x : GL (Fin m) (u.adicCompletion k))
    (y : GL (Fin m) (v.adicCompletion k)) : (finitePlaceEmbedding u x : G k m) * finitePlaceEmbedding v y = finitePlaceEmbedding v y * finitePlaceEmbedding u x := by
  refine (c k m).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, ((c k m).jF u x).1, ((c k m).jF v y).1]
  · rw [map_mul, map_mul]
    by_cases hw : w = u
    · subst hw; rw [((c k m).jF v y).2.2 w huv, one_mul, mul_one]
    · rw [((c k m).jF u x).2.2 w hw, one_mul, mul_one]

theorem logDet_mul₄ (l : AllIdeleLogNormProperties) (g h : G k m) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, (l k).mul]

theorem continuous_logDet₃ (l : AllIdeleLogNormProperties) : Continuous (lnd : G k m → ℝ) := by
  unfold lnd
  refine (l k).cont.comp ?_
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun g : G k m => g.val.det
    exact Units.continuous_val.matrix_det
  · show Continuous fun g : G k m => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val
    have : (fun g : G k m => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val) = fun g : G k m => (g⁻¹).val.det := by
      funext g; rw [← map_inv]; rfl
    rw [this]
    exact Units.continuous_coe_inv.matrix_det

theorem logDet_localEmbed (c : St_cmp) (l : AllIdeleLogNormProperties) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v x : G k m) = Real.log ‖x.val.det‖ := by
  unfold lnd
  rw [(l k).fin _ {v}]
  · rw [Finset.sum_singleton, map_det]
    show Real.log ‖(gv v (finitePlaceEmbedding v x)).val.det‖ = _
    rw [((c k m).jF v x).2.1]
  · rw [map_det]
    show (glInfiniteComponent (finitePlaceEmbedding v x)).val.det = 1
    rw [((c k m).jF v x).1]; simp
  · intro w hw
    rw [map_det]
    show ‖(gv w (finitePlaceEmbedding v x)).val.det‖ = 1
    rw [((c k m).jF v x).2.2 w (by simpa using hw)]; simp

end GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
