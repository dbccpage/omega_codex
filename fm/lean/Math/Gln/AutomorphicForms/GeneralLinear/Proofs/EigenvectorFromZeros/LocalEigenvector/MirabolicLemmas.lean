import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.LocalGodementJacquetIntegral
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem sup_one (hm : St_mat) {R : Type} [CommRing R] (p : ℕ) : SymmetricFunctions.sup p (1 : GL (Fin n) R) = 0 := by
  have h := (hm R n).sup p 1 1 (((hm R n).z0 1).2.1.2 ((hm R n).zs 0).1) (((hm R n).z0 1).2.1.2 ((hm R n).zs 0).1)
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem uni_jFin (hb : St_bas) (hc : St_cmp) (v : Pl k) {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) :
    Uni (finitePlaceEmbedding v u : G k n) := by
  intro a b hab
  refine (hb k).ext _ _ ?_ fun w => ?_
  · have : pinf ((finitePlaceEmbedding v u : G k n).val a b) = (glInfiniteComponent (finitePlaceEmbedding v u : G k n)).val a b := rfl
    rw [this, ((hc k n).jF v u).1]
    by_cases e : a = b <;> simp [e]
  · have : pv w ((finitePlaceEmbedding v u : G k n).val a b) = (gv w (finitePlaceEmbedding v u : G k n)).val a b := rfl
    rw [this]
    by_cases hw : w = v
    · subst hw
      rw [((hc k n).jF w u).2.1, hu a b hab]
      by_cases e : a = b <;> simp [e]
    · rw [((hc k n).jF v u).2.2 w hw]
      by_cases e : a = b <;> simp [e]

theorem sup_jFin (hb : St_bas) (hc : St_cmp) (hm : St_mat) (v : Pl k) (u : GL (Fin n) (v.adicCompletion k)) (p : ℕ) :
    SymmetricFunctions.sup p (finitePlaceEmbedding v u : G k n) = ev v (SymmetricFunctions.sup p u) := by
  refine (hb k).ext _ _ ?_ fun w => ?_
  · have := (((hm (Ad k) n).map _ pinf).2.2.2 (finitePlaceEmbedding v u : G k n)).2.1 p
    rw [← this, ((hb k).ev v _).1]
    show SymmetricFunctions.sup p (glInfiniteComponent (finitePlaceEmbedding v u : G k n)) = 0
    rw [((hc k n).jF v u).1, sup_one hm]
  · have := (((hm (Ad k) n).map _ (pv w)).2.2.2 (finitePlaceEmbedding v u : G k n)).2.1 p
    rw [← this]
    show SymmetricFunctions.sup p (gv w (finitePlaceEmbedding v u : G k n)) = _
    by_cases hw : w = v
    · subst hw
      rw [((hc k n).jF w u).2.1, ((hb k).ev w _).2.1]
    · rw [((hc k n).jF v u).2.2 w hw, sup_one hm, ((hb k).ev v _).2.2 w hw]

theorem comm1 (hc : St_cmp) {v : Pl k} {y : G k n} (hy : gv v y = 1) (x : GL (Fin n) (v.adicCompletion k)) :
    y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, ((hc k n).jF v x).1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [hy, one_mul, mul_one]
    · rw [((hc k n).jF v x).2.2 w hw, one_mul, mul_one]

theorem dif_iff (hb : St_bas) (hd : St_dif) {v : Pl k} {c : k} (hU : IsUnramifiedCharacterOff c {v}ᶜ) (s : v.adicCompletion k) :
    (∀ x, ‖x‖ ≤ 1 → psi (algebraMap k (Ad k) c * ev v (s * x)) = 1) ↔ ‖s‖ ≤ 1 := by
  obtain ⟨D, hD⟩ := hd k
  have hn : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖ := hU.2 D hD v (by simp)
  have hD0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  have key : ∀ x, D.val * ev v ((pv v D.val)⁻¹ * pv v (algebraMap k (Ad k) c) * s * x) = algebraMap k (Ad k) c * ev v (s * x) := by
    intro x
    refine (hb k).ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, ((hb k).ev v _).1, ((hb k).ev v _).1, mul_zero, mul_zero]
    · rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw
        rw [((hb k).ev w _).2.1, ((hb k).ev w _).2.1]
        field_simp
      · rw [((hb k).ev v _).2.2 w hw, ((hb k).ev v _).2.2 w hw, mul_zero, mul_zero]
  have h := hD.2.2 v ((pv v D.val)⁻¹ * pv v (algebraMap k (Ad k) c) * s)
  simp only [key] at h
  rw [h, norm_mul, norm_mul, norm_inv, hn, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hD0), one_mul]

theorem fourierCoeffChain_congr [AdeleTopologyProperties k] (c : k) (Y : Set (G k n)) (hY : ∀ p (x : Fin p → Ad k) g, g ∈ Y → col p x * g ∈ Y) (φ φ' : G k n → ℂ)
    (h : ∀ g ∈ Y, φ g = φ' g) (j : ℕ) : ∀ g ∈ Y, coF c φ j g = coF c φ' j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g hg
    simp only [coF, step]
    congr 1
    funext x
    rw [ih _ (hY _ x g hg)]

theorem centreMirabolic_unipotent_mul {R : Type} [CommRing R] {u g : GL (Fin (m + 1)) R} (hu : Uni u) (hg : HasLastRowZeroOffDiagonal g) : HasLastRowZeroOffDiagonal (u * g) := by
  intro b hb
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [hg b hb, mul_zero]
  · intro c _ hc
    rw [hu _ c (Fin.le_last c), if_neg (Ne.symm hc), zero_mul]
  · simp

theorem centreMirabolic_mul_mem {R : Type} [CommRing R] {x g : GL (Fin (m + 1)) R} (hx : HasLastRowZeroOffDiagonal x) (hg : HasLastRowZeroOffDiagonal g) : HasLastRowZeroOffDiagonal (x * g) := by
  intro b hb
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [hg b hb, mul_zero]
  · intro c _ hc
    rw [hx c (by have := c.is_lt; have : c.val ≠ m := fun e => hc (Fin.ext e); omega), zero_mul]
  · simp

theorem centreMirabolic_of_unipotent {R : Type} [CommRing R] {u : GL (Fin (m + 1)) R} (hu : Uni u) : HasLastRowZeroOffDiagonal u := by
  intro b hb
  rw [hu _ b (Fin.le_last b), if_neg]
  intro e; rw [← e] at hb; simp at hb

theorem centreMirabolic_blockEmbed_succ (hm : St_mat) {R : Type} [CommRing R] (a : GL (Fin m) R) : HasLastRowZeroOffDiagonal (up m.le_succ a) := by
  intro b hb
  rw [((hm R (m + 1)).up m m.le_succ a).2.2.2.2, dif_neg (by simp), if_neg]
  intro e; rw [← e] at hb; simp at hb

theorem centreMirabolic_identity {R : Type} [CommRing R] : HasLastRowZeroOffDiagonal (1 : GL (Fin (m + 1)) R) := by
  intro b hb
  rw [Units.val_one, Matrix.one_apply_ne]
  intro e; rw [← e] at hb; simp at hb

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
