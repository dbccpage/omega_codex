import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.ModerateGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
variable {l m n k : ℕ} {E : Type} [Field E] [NumberField E]

variable (m n E) in
abbrev Mat := Matrix (Fin m) (Fin n) (Adele E)

def rationalMatrix (t : Matrix (Fin m) (Fin n) E) : Mat m n E := t.map (algebraMap E (Adele E))

def IsRapid (Φ : Mat m n E → ℂ) : Prop := Rapid fun y : Fin m × Fin n → Adele E => Φ (of y.curry)

def IsBruhat (Φ : Mat m n E → ℂ) : Prop := Bruhat fun y : Fin m × Fin n → Adele E => Φ (of y.curry)

def theta (Φ : Mat m n E → ℂ) (g : GA m E) (h : GA n E) : ℂ := ∑' t : Matrix (Fin m) (Fin n) E, Φ (g⁻¹.1 * rationalMatrix t * h.1)

open Classical in
def mass (Φ : Mat m n E → ℂ) (g : GA m E) (h : GA n E) : ℝ≥0∞ := ∑' t : Matrix (Fin m) (Fin n) E, if t = 0 then 0 else ‖Φ (g⁻¹.1 * rationalMatrix t * h.1)‖ₑ

structure IsCusp (φ : GA n E → ℂ) : Prop where
  measurable : Measurable φ
  left (γ g) : φ (global γ * g) = φ g
  zero (k : ℕ) : 0 < k → k < n → ∀ g, ∫ x, φ (unipotent k x * g) ∂box n E = 0

structure Pairs (φ F : GA n E → ℂ) (z : ℂ) : Prop where
  integrable : Integrable (fun g => φ g * F g) (vol n E)
  eq : ∫ g, φ g * F g ∂vol n E = z

def power (s : ℂ) (g : GA n E) : ℂ := Complex.exp (-s * detPos g)

def IsZero (f : GA n E → ℂ) (F : Mat n n E → ℂ) (s : ℂ) : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ Z s = 0 ∧ ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → Z z = ∫ g, power z g * f g * F g.1 ∂.haar

scoped instance instCountableMatrixFin : Countable (Matrix (Fin m) (Fin n) E) := have := countable E; inferInstanceAs (Countable (Fin m → Fin n → E))

scoped instance instCountableForallFin : Countable (Fin n → E) := have := countable E; inferInstance

theorem IsBruhat.rapid {Φ : Mat m n E → ℂ} (b : IsBruhat Φ) : IsRapid Φ := b.toRapid

theorem IsRapid.continuous {Φ : Mat m n E → ℂ} (r : IsRapid Φ) : Continuous Φ :=
  (Rapid.continuous r).comp (f := fun (X : Mat m n E) (p : Fin m × Fin n) => X p.1 p.2) (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

theorem rationalMatrix_apply (t : Matrix (Fin m) (Fin n) E) (i j) : rationalMatrix t i j = algebraMap E _ (t i j) := rfl

@[simp] theorem rationalMatrix_zero : rationalMatrix (0 : Matrix (Fin m) (Fin n) E) = 0 := by simp [rationalMatrix]

theorem rationalMatrix_mul₃ (s : Matrix (Fin l) (Fin m) E) (t : Matrix (Fin m) (Fin n) E) : rationalMatrix (s * t) = rationalMatrix s * rationalMatrix t := Matrix.map_mul

theorem rationalMatrix_val (γ : GL (Fin n) E) : rationalMatrix γ.1 = (global γ).1 := rfl

theorem rat_vecMul (v) (t : Matrix (Fin m) (Fin n) E) : rat (v ᵥ* t) = rat v ᵥ* rationalMatrix t := funext fun _ => by simp [vecMul, dotProduct, rationalMatrix_apply]

theorem rat_mulVec (t : Matrix (Fin m) (Fin n) E) (v) : rat (t *ᵥ v) = rationalMatrix t *ᵥ rat v := funext fun _ => by simp [mulVec, dotProduct, rationalMatrix_apply]

@[simps] def onLeft {R : Type} [CommRing R] (γ : GL (Fin m) R) : Equiv.Perm (Matrix (Fin m) (Fin n) R) :=
  ⟨fun t => γ.1 * t, fun t => γ⁻¹.1 * t, fun _ => by simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
    fun _ => by simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩

@[simps] def onRight {R : Type} [CommRing R] (γ : GL (Fin n) R) : Equiv.Perm (Matrix (Fin m) (Fin n) R) :=
  ⟨fun t => t * γ.1, fun t => t * γ⁻¹.1, fun _ => by simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one],
    fun _ => by simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]⟩

theorem theta_left (Φ : Mat m n E → ℂ) (γ g h) : theta Φ (global γ * g) h = theta Φ g h := by
  refine .trans (tsum_congr fun t => ?_) ((onLeft γ⁻¹).tsum_eq _)
  simp only [onLeft_apply, rationalMatrix_mul₃, rationalMatrix_val, _root_.mul_inv_rev, map_inv, Units.val_mul, Matrix.mul_assoc]

theorem mass_global (Φ : Mat m n E → ℂ) (γ δ g h) : mass Φ (global γ * g) (global δ * h) = mass Φ g h := by
  classical
  let e : Equiv.Perm (Matrix (Fin m) (Fin n) E) := (onLeft γ⁻¹).trans (onRight δ)
  conv_rhs => rw [mass, ← e.tsum_eq]
  refine tsum_congr fun t => if_congr (e.injective.eq_iff' (by simp [e])).symm rfl ?_
  simp only [e, Equiv.trans_apply, onLeft_apply, onRight_apply, rationalMatrix_mul₃, rationalMatrix_val, _root_.mul_inv_rev, map_inv, Units.val_mul, Matrix.mul_assoc]

@[simp] theorem detPos_one : detPos (1 : GA n E) = 0 := by simp [detPos]

@[simp] theorem detPos_inv (g : GA n E) : detPos g⁻¹ = -detPos g := eq_neg_of_add_eq_zero_left (by rw [← detPos_mul, inv_mul_cancel, detPos_one])

@[simp] theorem detPos_unipotent (x : Fin n → Fin n → Adele E) : detPos (unipotent k x) = 0 := by
  rw [← upper_entries (g := unipotent k x) (fun i k l => by rw [unipotent_apply, ite_eq_right l.ne', ite_eq_right (by omega), add_zero]) (by simp [unipotent_apply]),
    detPos_upper]

theorem unipotent_inv {R : Type} [CommRing R] (x : Fin n → Fin n → R) : (unipotent k x)⁻¹ = unipotent k (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← unipotent_add, add_neg_cancel, unipotent_zero])

theorem global_unipotent (a : Fin n → Fin n → E) : global (unipotent k a) = unipotent k fun i => rat (a i) := map_unipotent ..

theorem norm_power (s) (g : GA n E) : ‖power s g‖ = Real.exp (-s.re * detPos g) := by simp [power, Complex.norm_exp]

@[fun_prop] theorem continuous_power (s) : Continuous (power (n := n) (E := E) s) := by unfold power; fun_prop

variable {φ F F' : GA n E → ℂ} {z z' : ℂ}

theorem IsCusp.of_cuspidal (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : IsCuspidal φ) : IsCusp φ :=
  ⟨c.measurable, left, (isCuspidal_iff c left).1 z⟩

theorem IsCusp.weight (c : IsCusp φ) {η : ℝ → ℂ} (m : Measurable η) : IsCusp fun g => η (detPos g) * φ g :=
  ⟨(m.comp continuous_detPos.measurable).mul c.measurable, by simp [c.left], fun k p q g => by simp [integral_const_mul, c.zero k p q]⟩

theorem IsCusp.power (c : IsCusp φ) (s) : IsCusp fun g => power s g * φ g := c.weight (η := fun p => Complex.exp (-s * p)) (by fun_prop)

theorem Pairs.congr (p : Pairs φ F z) (e : ∀ g, F g = F' g) (h : z = z') : Pairs φ F' z' := funext e ▸ h ▸ p

theorem Pairs.add (p : Pairs φ F z) (q : Pairs φ F' z') : Pairs φ (fun g => F g + F' g) (z + z') := by
  constructor <;> simp only [mul_add]
  exacts [p.1.add q.1, by rw [integral_add p.1 q.1, p.2, q.2]]

theorem Pairs.sub (p : Pairs φ F z) (q : Pairs φ F' z') : Pairs φ (fun g => F g - F' g) (z - z') := by
  constructor <;> simp only [mul_sub]
  exacts [p.1.sub q.1, by rw [integral_sub p.1 q.1, p.2, q.2]]

theorem Pairs.move (p : Pairs (fun g => F' g * φ g) F z) : Pairs φ (fun g => F' g * F g) z := by
  constructor <;> simp only [mul_left_comm (φ _)] <;> simp only [← mul_assoc]
  exacts [p.1, p.2]

scoped instance instSFiniteGAVol_gaussianModel : SFinite (vol n E) := inferInstanceAs (SFinite (Measure.haar.restrict _))

theorem integrable_tsum {X Y : Type} [Countable X] [MeasurableSpace Y] {μ : Measure Y} {φ : Y → ℂ} {F : X → Y → ℂ} (c : Measurable φ) (m : ∀ i, Measurable (F i))
    (fin : ∫⁻ g, ‖φ g‖ₑ * ∑' i, ‖F i g‖ₑ ∂μ < ⊤) : Integrable (fun g => φ g * ∑' i, F i g) μ :=
  ⟨(c.mul (Measurable.tsum m)).aestronglyMeasurable, (lintegral_mono fun g => by rw [enorm_mul]; exact mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans_lt fin⟩

theorem integrable_unfold (c : IsCusp φ) (m : Measurable F) (fin : ∫⁻ g, ‖φ g‖ₑ * ∑' γ, ‖F (global γ * g)‖ₑ ∂vol n E < ⊤) : Integrable (fun g => φ g * F g) .haar := by
  refine ⟨(c.1.mul m).aestronglyMeasurable, (lintegral_unfold (c.1.mul m).enorm).symm.trans_lt ?_⟩
  simpa only [Pi.mul_apply, c.left, enorm_mul, ENNReal.tsum_mul_left] using fin

theorem Pairs.unfold (c : IsCusp φ) (m : Measurable F) (fin : ∫⁻ g, ‖φ g‖ₑ * ∑' γ, ‖F (global γ * g)‖ₑ ∂vol n E < ⊤) :
    Pairs φ (fun g => ∑' γ, F (global γ * g)) (∫ g, φ g * F g ∂.haar) :=
  ⟨integrable_tsum c.1 (fun _ => m.comp (measurable_const_mul _)) fin, by simpa only [c.left, tsum_mul_left] using integral_vol_tsum (integrable_unfold c m fin)⟩

end Grand.Edge
