import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.CharacterInvariance
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}

theorem Tm_apply_of_not_lt {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (b : OffBlockIndex n r → Q.x.K) (t : OffBlockIndex n r)
    (h : ¬ t.1.1.val < r) : Tm hr p b t = b t := dif_neg h

theorem Tm_add_eq_add {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (b c : OffBlockIndex n r → Q.x.K) :
    Tm hr p (b + c) = Tm hr p b + Tm hr p c := by
  funext t
  rw [Pi.add_apply]
  by_cases h : t.1.1.val < r
  · rw [Tm_apply_eq_sum_of_lt hr p _ t h, Tm_apply_eq_sum_of_lt hr p _ t h, Tm_apply_eq_sum_of_lt hr p _ t h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.add_apply, mul_add]
  · rw [Tm_apply_of_not_lt hr p _ t h, Tm_apply_of_not_lt hr p _ t h, Tm_apply_of_not_lt hr p _ t h, Pi.add_apply]

theorem Tm_Tm_eq_Tm_mul {n r : ℕ} (hr : r ≤ n - r) (p q : Matrix (Fin r) (Fin r) Q.x.K) (b : OffBlockIndex n r → Q.x.K) :
    Tm hr q (Tm hr p b) = Tm hr (q * p) b := by
  funext t
  by_cases h : t.1.1.val < r
  · rw [Tm_apply_eq_sum_of_lt hr q _ t h, Tm_apply_eq_sum_of_lt hr (q * p) _ t h]
    have hin : ∀ l : Fin r, Tm hr p b (idx hr l t) = ∑ m : Fin r, p l m * b (idx hr m t) :=
      fun l => Tm_apply_eq_sum_of_lt hr p b (idx hr l t) l.isLt
    simp only [hin, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc]
  · rw [Tm_apply_of_not_lt hr q _ t h, Tm_apply_of_not_lt hr (q * p) _ t h, Tm_apply_of_not_lt hr p _ t h]

theorem coordinateChange_one {n r : ℕ} (hr : r ≤ n - r) (b : OffBlockIndex n r → Q.x.K) : Tm hr (1 : Matrix (Fin r) (Fin r) Q.x.K) b = b := by
  funext t
  by_cases h : t.1.1.val < r
  · rw [Tm_apply_eq_sum_of_lt hr _ _ t h, Finset.sum_eq_single (⟨t.1.1.val, h⟩ : Fin r)]
    · rw [Matrix.one_apply_eq, one_mul]
      congr 1
    · intro l _ hl
      rw [Matrix.one_apply_ne (Ne.symm hl), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · exact Tm_apply_of_not_lt hr _ b t h

theorem continuous_coordinateChange {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) :
    Continuous (Tm (n := n) hr p) := by
  refine continuous_pi fun t => ?_
  by_cases h : t.1.1.val < r
  · have : (fun b : OffBlockIndex n r → Q.x.K => Tm hr p b t) = fun b => ∑ l : Fin r, p ⟨t.1.1.val, h⟩ l * b (idx hr l t) :=
      funext fun b => Tm_apply_eq_sum_of_lt hr p b t h
    rw [this]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply _)
  · have : (fun b : OffBlockIndex n r → Q.x.K => Tm hr p b t) = fun b => b t := funext fun b => Tm_apply_of_not_lt hr p b t h
    rw [this]
    exact continuous_apply t

theorem norm_Tm_le_one {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (hp : ∀ i j, ‖p i j‖ ≤ 1)
    (b : OffBlockIndex n r → Q.x.K) (hb : ∀ t, ‖b t‖ ≤ 1) (t : OffBlockIndex n r) : ‖Tm hr p b t‖ ≤ 1 := by
  by_cases h : t.1.1.val < r
  · rw [Tm_apply_eq_sum_of_lt hr p b t h]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro l _
    rw [norm_mul]
    exact mul_le_one₀ (hp _ _) (norm_nonneg _) (hb _)
  · rw [Tm_apply_of_not_lt hr p b t h]; exact hb t

def BlockActionAddEquiv {n r : ℕ} (hr : r ≤ n - r) (p q : Matrix (Fin r) (Fin r) Q.x.K) (h1 : q * p = 1) (h2 : p * q = 1) :
    (OffBlockIndex n r → Q.x.K) ≃+ (OffBlockIndex n r → Q.x.K) where
  toFun := Tm hr p
  invFun := Tm hr q
  left_inv b := by rw [Tm_Tm_eq_Tm_mul, h1, coordinateChange_one]
  right_inv b := by rw [Tm_Tm_eq_Tm_mul, h2, coordinateChange_one]
  map_add' := Tm_add_eq_add hr p

theorem measurePreserving_coordinateChange {n r : ℕ} (hr : r ≤ n - r) (p q : Matrix (Fin r) (Fin r) Q.x.K) (h1 : q * p = 1) (h2 : p * q = 1)
    (hp : ∀ i j, ‖p i j‖ ≤ 1) (hq : ∀ i j, ‖q i j‖ ≤ 1) :
    MeasurePreserving (Tm hr p) (Measure.pi fun _ : OffBlockIndex n r => Q.Dx.dx) (Measure.pi fun _ : OffBlockIndex n r => Q.Dx.dx) :=
  mp_box Q.Dx (BlockActionAddEquiv hr p q h1 h2) (continuous_coordinateChange hr p) (continuous_coordinateChange hr q) (fun b hb => norm_Tm_le_one hr p hp b hb)
    (fun b hb => norm_Tm_le_one hr q hq b hb)

end ArtinGaloisProofs.MirabolicCoordinates
