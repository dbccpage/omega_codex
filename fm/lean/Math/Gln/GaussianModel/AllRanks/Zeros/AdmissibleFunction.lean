import Gln.GaussianModel.AllRanks.Zeros.Bounds
import Gln.GaussianModel.AllRanks.Zeros.AdelicLatticeMatrix
import Gln.GaussianModel.AllRanks.Chart.Admissible
import Gln.GaussianModel.AllRanks.Chart.Field.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Filter Topology 𝔸 Zeta Limit Tube Series
open scoped SchwartzMap FourierTransform Kronecker
variable {n k k' r M : ℕ} {J B B' : Type} [Fintype J] [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup B'] [NormedSpace ℂ B']

def mapSlices (T : 𝓢(Euc J, B) →ₗ[ℂ] 𝓢(Euc J, B')) (φ : Test J B) : Test J B' :=
  ⟨fun x => T (φ.slice (finite x)) (real x), ⟨_, φ.hasLevel.ne_zero, fun {x} z => by_contra fun m => z <| by
    rw [show φ.slice (finite x) = 0 from SchwartzMap.ext fun t => not_not.1 (mt φ.hasLevel.support m), map_zero]; rfl, fun {x y} a b => by
    rw [a, show φ.slice (finite x) = φ.slice (finite y) from SchwartzMap.ext fun t => φ.hasLevel.periodic rfl b]⟩, fun y => ⟨T (φ.slice y), fun _ => rfl⟩⟩

section
variable (T : 𝓢(Euc J, B) →ₗ[ℂ] 𝓢(Euc J, B')) {φ : Test J B}

theorem mapSlices_apply (φ : Test J B) (x) : mapSlices T φ x = T (φ.slice (finite x)) (real x) := rfl

@[simp] theorem slice_mapSlices (φ : Test J B) (y) : (mapSlices T φ).slice y = T (φ.slice y) := rfl

theorem level_mapSlices (φ : Test J B) : (mapSlices T φ).level ∣ φ.level := (Test.hasLevel_iff.1 ⟨φ.hasLevel.ne_zero, fun {x} z => by_contra fun m => z <| by
    rw [mapSlices_apply, show φ.slice (finite x) = 0 from SchwartzMap.ext fun t => not_not.1 (mt φ.hasLevel.support m), map_zero]; rfl, fun {x y} a b => by
    rw [mapSlices_apply, a, show φ.slice (finite x) = φ.slice (finite y) from SchwartzMap.ext fun t => φ.hasLevel.periodic rfl b]; rfl⟩).2

variable [DecidableEq J] [NeZero M]

variable (M) in
theorem exists_slice_transform (y : J → 𝔸f) : ∃ c : (J → ZMod (M ^ 2)) → ℂ, ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {φ : Test J B}, φ.level ∣ M →
    (Test.transform φ).slice y = 𝓕 (∑ t, c t • φ.slice (Test.cellPoint (M : ℚ)⁻¹ t)) := by
  classical
  refine ⟨fun t => if y ∈ lattice J (M : ℚ)⁻¹ then (psi (-𝔸.vec 0 (Test.cellPoint (M : ℚ)⁻¹ t) ⬝ᵥ 𝔸.vec 0 y) : ℂ) * (((M : ℝ) ^ Fintype.card J)⁻¹ : ℝ) else 0,
    fun {B} _ _ φ l => SchwartzMap.ext fun u => ?_⟩
  rw [Test.slice_apply, Test.transform_apply, Test.integral_psi_eq l, Test.sum_apply, FourierTransform.fourier_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Test.modulate_apply, Test.smul_apply, Test.cell_apply _ _ (by simp [NeZero.ne M]), FourierTransform.fourier_smul, _root_.smul_apply]
  simp only [finite_vec, sub_zero, real_vec]
  split_ifs
  · rw [mul_smul, Complex.coe_smul]; congr 3; simp [dotProduct]
  · simp

theorem slice_transform_eq_zero [CompleteSpace B] (l : φ.level ∣ M) {y} (z : (Test.transform φ).slice y = 0) : (Test.transform (mapSlices T φ)).slice y = 0 := by
  obtain ⟨c, e⟩ := exists_slice_transform M y
  have := congrArg (fun f => 𝓕 (T (𝓕⁻ f))) ((e l).symm.trans z)
  simpa [e ((level_mapSlices T φ).trans l), -FourierTransform.fourier_sum] using this

theorem fourier_slice_eq_zero [CompleteSpace B] (l : φ.level ∣ M) {η} (z : ∀ y, Test.transform φ (𝔸.vec η y) = 0) (y) : 𝓕 (φ.slice y) η = 0 := by
  obtain ⟨c, e⟩ := exists_slice_transform M (-y)
  suffices φ.slice y = 𝓕⁻ (∑ t, c t • (Test.transform φ).slice (Test.cellPoint (M : ℚ)⁻¹ t)) by simp [this, z]
  ext u
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe, ← e ((Test.level_transform_dvd φ).trans l),
    Test.slice_apply, Test.slice_apply, Test.transform_transform]
  exact congrArg φ (by ext <;> simp)

end

variable (r) in
def nearMap (h : Matrix (Fin n) (Fin n) ℝ) : 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin k), Jet r (Mat n)) where
  toFun := near r h
  map_add' _ _ := by
    by_cases d : h.det = 0
    · simp [near_of_singular _ d]
    · ext; simp [near_eq _ d]
  map_smul' _ _ := by
    by_cases d : h.det = 0
    · simp [near_of_singular _ d]
    · ext; simp [near_eq _ d, mul_left_comm]

@[simp] theorem nearMap_apply (h : Matrix (Fin n) (Fin n) ℝ) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) : nearMap r h Φ = near r h Φ := rfl

variable [NeZero M] (d : Tube.Datum n (.sym M)) {Ψ : Test (Fin n × Fin k) ℂ} {ℓ : Fin 2 → ℕ} {y : Fin n × Fin k → 𝔸f} {t : Fin n × Fin k → ZMod (M ^ 2)}

open Classical in
def cellSum (Ψ : Test (Fin n × Fin k) ℂ) (t : Fin n × Fin k → ZMod (M ^ 2)) : 𝓢(Euc (Fin n × Fin k), ℂ) :=
  ∑ a : Fin k → d.tors, Ψ.slice (Test.cellPoint (M : ℚ)⁻¹ fun p => ∑ j, d.cell p.1 j * t (j, p.2) + (a p.2).1 p.1)

def pullTest (Ψ : Test (Fin n × Fin k) ℂ) : Test (Fin n × Fin k) ℂ := Test.ofCells (M : ℚ)⁻¹ (cellSum d Ψ)

def labelTest (h : Matrix (Fin n) (Fin n) ℝ) (Ψ : Test (Fin n × Fin k) ℂ) : Test (Fin n × Fin k) (Jet 2 (Mat n)) := mapSlices (nearMap 2 h) (pullTest d Ψ)

def divide (M : ℕ) (z : J → Zhat) : J → 𝔸f := fun p => (M : ℚ)⁻¹ • (z p).1

omit [Fintype J] [NeZero M] in
theorem exists_over {y : J → 𝔸f} : y ∈ lattice J (M : ℚ)⁻¹ ↔ ∃ z, divide M z = y :=
  ⟨fun h => by choose z a b using fun p => mem_multiples.1 (mem_lattice.1 h p); exact ⟨fun p => ⟨z p, a p⟩, funext b⟩,
    fun ⟨z, e⟩ => e ▸ mem_lattice.2 fun p => mem_multiples.2 ⟨_, (z p).2, rfl⟩⟩

omit [Fintype J] in
theorem over_sub_mem {z w : J → Zhat} : divide M z - divide M w ∈ lattice J M ↔ ∀ p, (Window.sym M).residue (z p) = (Window.sym M).residue (w p) :=
  mem_lattice.trans <| forall_congr' fun p => by
    rw [← sub_eq_zero, ← map_sub, Window.residue_eq_zero, Pi.sub_apply, divide, divide, ← smul_sub, smul_mem_multiples_iff (by simp [NeZero.ne M])]
    simp [sq]

omit [Fintype J] [NeZero M] in
theorem cellPoint_eq_over (t : J → ZMod (M ^ 2)) : Test.cellPoint (M : ℚ)⁻¹ t = divide M fun p => (t p).val := by
  ext; simp [Test.cellPoint, divide, Algebra.smul_def, -ZMod.natCast_val]

theorem slice_over {φ : Test J B} (l : φ.level ∣ M) (z) : φ.slice (divide M z) = φ.slice (Test.cellPoint (M : ℚ)⁻¹ fun p => (Window.sym M).residue (z p)) :=
  SchwartzMap.ext fun _ => (Test.hasLevel_iff.2 ⟨NeZero.ne M, l⟩).periodic rfl <| by
    rw [finite_vec, finite_vec, cellPoint_eq_over, over_sub_mem]
    exact fun _ => ((map_natCast ..).trans (ZMod.natCast_zmod_val _)).symm

theorem slice_of_notMem {φ : Test J B} (l : φ.level ∣ M) {y} (h : y ∉ lattice J (M : ℚ)⁻¹) : φ.slice y = 0 :=
  SchwartzMap.ext fun _ => not_not.1 (mt (Test.hasLevel_iff.2 ⟨NeZero.ne M, l⟩).support h)

theorem level_pullTest (Ψ : Test (Fin n × Fin k) ℂ) : (pullTest d Ψ).level ∣ M := Test.level_ofCells_inv _

theorem slice_pullTest (Ψ : Test (Fin n × Fin k) ℂ) (z) : (pullTest d Ψ).slice (divide M z) = cellSum d Ψ fun p => (Window.sym M).residue (z p) :=
  (slice_over (level_pullTest d Ψ) z).trans (Test.slice_ofCells (by simp [NeZero.ne M]) ..)

theorem slice_pullTest_cases (Ψ : Test (Fin n × Fin k) ℂ) (y) : (pullTest d Ψ).slice y = 0 ∨ ∃ t, (pullTest d Ψ).slice y = cellSum d Ψ t :=
  (em' (y ∈ lattice _ (M : ℚ)⁻¹)).imp (slice_of_notMem (level_pullTest d Ψ)) fun h => let ⟨z, e⟩ := exists_over.1 h; ⟨_, e ▸ slice_pullTest d Ψ z⟩

theorem slice_slide (l : GL (Fin n) Zhat) (Ψ : Test (Fin n × Fin k) ℂ) (y) :
    (Test.slide (joinGL 1 (.map Zhat.subtype l)) 1 Ψ).slice y = Ψ.slice fun p => ∑ j, (l.1 p.1 j).1 * y (j, p.2) := by
  refine SchwartzMap.ext fun u => congrArg Ψ (funext fun p => ?_)
  rw [Units.val_one, Matrix.mul_one]
  exact (adelic_mul_apply (of.symm 1) l ..).trans (by simp [one_apply])

theorem pullTest_clean (v : Ψ.level ∣ M) (l : GL (Fin n) Zhat) :
    pullTest (.clean (.map (Window.sym M).residue l)) Ψ = Test.slide (joinGL 1 (.map Zhat.subtype l)) 1 Ψ := by
  suffices ∀ y, (pullTest (.clean (.map (Window.sym M).residue l)) Ψ).slice y = Ψ.slice fun p => ∑ j, (l.1 p.1 j).1 * y (j, p.2) from
    Test.ext fun x => congr($((this (finite x)).trans (slice_slide l Ψ _).symm) (real x))
  classical
  intro y
  by_cases h : y ∈ lattice _ (M : ℚ)⁻¹
  · obtain ⟨z, rfl⟩ := exists_over.1 h
    have : Subsingleton (Datum.clean (.map (Window.sym M).residue l)).tors := inferInstanceAs (Subsingleton (⊥ : AddSubgroup _))
    rw [slice_pullTest, cellSum, Fintype.sum_subsingleton _ 0]
    convert (slice_over v fun p => ∑ j, l.1 p.1 j * z (j, p.2)).symm using 3 <;> simp [divide, Finset.smul_sum]
  · rw [slice_of_notMem (level_pullTest ..) h, slice_of_notMem v fun m => h (mem_lattice.2 fun p => ?_)]
    exact mem_lattice.1 ((integralGL_mem_iff (k := .map Zhat.subtype l) ⟨l, rfl⟩ (y := fun j => y (j, p.2))).1 (mem_lattice.2 fun i => mem_lattice.1 m (i, p.2))) p.1

variable [HasField n] {N : Window}

def straight (U : Chart n N) (φ : Test (Fin n × Fin k) B) : Test (Fin n × Fin k) B := Test.slide (ratGL U.frame) 1 φ

theorem mat_straight (U : Chart n N) (φ : Test (Fin n × Fin k) B) (X : Matrix (Fin n) (Fin k) 𝔸) : (straight U φ).mat X = φ.mat ((ratGL U.frame).1 * X) := by simp [straight]

@[simp] theorem straight_zero (U : Chart n N) : straight U (0 : Test (Fin n × Fin k) B) = 0 := rfl

theorem over_frame (U : Chart n N) : Over (fieldLevel n : ℚ)⁻¹ (U.frame.1.map (algebraMap ℚ 𝔸)) ∧ Over (fieldLevel n : ℚ)⁻¹ (U.frame⁻¹.1.map (algebraMap ℚ 𝔸)) :=
  have z : (fieldLevel n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (fieldLevel_ne_zero n)
  ⟨over_rat.2 fun i j => (U.frame_den i j).imp fun _ e => (inv_mul_eq_iff_eq_mul₀ z).2 e.symm,
    over_rat.2 fun i j => (U.frame_inv_den i j).imp fun _ e => (inv_mul_eq_iff_eq_mul₀ z).2 e.symm⟩

variable (n k N) in
theorem distorts_frame : ∃ A : Chart n N → ℝ, Bounded Chart.height A ∧
    ∀ U, Test.LevelSeminormBound ((Test.twoSidedMulGL (ratGL U.frame) (1 : GL (Fin k) 𝔸)).1 *ᵥ ·) (fieldLevel n) (A U) := by
  obtain ⟨C, c⟩ := Chart.exists_frame_le n
  have h {A : Matrix (Fin n) (Fin n) 𝔸} {q R} (o : Over q A) (l : ∀ i j, |(A i j).1| ≤ R) (i j : Fin n × Fin k) :
      ((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) 𝔸)ᵀ) i j).2 ∈ multiples q ∧ |((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) 𝔸)ᵀ) i j).1| ≤ R := by
    rw [transpose_one, kroneckerMap_apply, one_apply]
    split_ifs
    · rw [mul_one]; exact ⟨o _ _, l _ _⟩
    · simpa using (abs_nonneg _).trans (l i.1 j.1)
  refine ⟨_, ?_, fun U => .of_entries (Q := (Test.twoSidedMulGL (ratGL U.frame) (1 : GL (Fin k) 𝔸))⁻¹.1) (fun _ => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])
    (fieldLevel_ne_zero n) (h (over_frame U).1 (c U · · |>.1)) (h (over_frame U).2 (c U · · |>.2))⟩
  exact ((Bounded.const _).max ((Bounded.const _).mul (Bounded.self.big.pow C))).pow 2

theorem straight_apply (U : Chart n N) (φ : Test (Fin n × Fin k) B) (x) : straight U φ x = φ ((Test.twoSidedMulGL (ratGL U.frame) 1).1 *ᵥ x) :=
  congrArg φ (Test.twoSidedMulGL_mulVec ..).symm

omit [NeZero M] in
theorem level_straight (U : Chart n N) {φ : Test (Fin n × Fin k) B} (l : φ.level ∣ M) : (straight U φ).level ∣ fieldLevel n * M :=
  (((distorts_frame n k N).choose_spec.2 U).dvd (straight_apply U φ)).trans (mul_dvd_mul_left _ l)

structure OneLeg (U : Chart n (.sym M)) : Prop where
  dvd : fieldLevel n ∣ M
  meets : ∃ c : Chain n, c.IsFixed ∧ c ∈ U.patch

theorem acts_frame {ι : Type} {U : ι → Chart n (.sym M)} (o : ∀ i, OneLeg (U i)) : Acts (U · |>.frame) (U · |>.box.center.Q) := by
  obtain ⟨q, z, h⟩ := exists_over_rat fun b => mult n (fieldBasis n b)
  choose C c using fun b => Chart.exists_quad_mult_le n (fieldBasis n b)
  refine ⟨⟨(fieldLevel n : ℚ)⁻¹ * q * (fieldLevel n : ℚ)⁻¹, by simp [z, fieldLevel_ne_zero], fun i b => ?_⟩, ‖C‖, norm_nonneg C, fun i b v => ?_⟩
  · rw [onAtoms, Matrix.map_mul, Matrix.map_mul]; exact ((over_frame _).1.mul (h b)).mul (over_frame _).2
  obtain ⟨d, x, f, m⟩ := o i
  have := c b d f m _ (U i).box.center_mem (((U i).frameIn ℝ)⁻¹.1 *ᵥ v)
  rw [mulVec_mulVec v ((U i).frameIn ℝ).1, Units.mul_inv, one_mulVec] at this
  rw [← map_inv, multIn_eq] at this
  rw [onAtoms, Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C b)) (quad_nonneg (U i).box.center_le.posDef.posSemidef v))

section
variable {L : Type} [Field L] [Algebra ℚ L] {X : Matrix (Fin n) (Fin k) L} {K : Matrix (Fin n) (Fin n) L}

def Singular (X : Matrix (Fin n) (Fin k) L) : Prop := ∃ v ≠ 0, ∀ a, v ᵥ* (multIn n L a * X) = 0

theorem Singular.mul (s : Singular X) (c : ∀ a, Commute K (multIn n L a)) : Singular (K * X) := by
  obtain ⟨v, z, r⟩ := s
  have e (w a) : w ᵥ* (multIn n L a * (K * X)) = w ᵥ* K ᵥ* (multIn n L a * X) := by rw [vecMul_vecMul, ← Matrix.mul_assoc, ← (c a).eq, Matrix.mul_assoc]
  by_cases d : K.det = 0
  · exact (exists_vecMul_eq_zero_iff.2 d).imp fun w h => ⟨h.1, fun a => by rw [e, h.2, zero_vecMul]⟩
  obtain ⟨w, rfl⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det K).2 (Ne.isUnit d)) v
  exact ⟨w, fun e => z (by simp [e]), fun a => (e w a).trans (r a)⟩

theorem Singular.dual (s : Singular X) {g : GL (Fin n) L} {A : GL (Fin n) ℚ} (m : g * .map (algebraMap ℚ L) A ∈ linearIn n L) :
    Singular ((twistIn n L).1 * (g⁻¹.1ᵀ * ((dualFrame A).1.map (algebraMap ℚ L) * X))) := by
  have J (Y : Matrix (Fin n) (Fin n) L) : (twistIn n L).1 * ((twistIn n L).1 * Y) = Y := by rw [← mul_assoc, val_twistIn_mul_self, one_mul]
  convert s.mul (K := (twistIn n L).1 * (g * .map (algebraMap ℚ L) A)⁻¹.1ᵀ * (twistIn n L).1) fun a => ?_ using 1
  · rw [val_dualFrame, Matrix.map_mul, show (twistIn n ℚ).1.map (algebraMap ℚ L) = _ from congrArg Units.val (map_twistIn n (algebraMap ℚ L))]
    simp only [_root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.mul_assoc]; rfl
  · simpa only [commute_iff_eq, transpose_mul, transpose_multIn, mul_assoc, J, val_twistIn_mul_self, mul_one] using
      congr((twistIn n L).1 * $((mem_linearIn.1 (inv_mem m) a).symm)ᵀ * (twistIn n L).1)

theorem singular_map (f : 𝔸 →+* L) {X : Matrix (Fin n) (Fin k) 𝔸} {v} (z : v ≠ 0) (r : ∀ a, rat v ᵥ* (multIn n 𝔸 a * X) = 0) : Singular (X.map f) :=
  ⟨f ∘ rat v, fun e => z (funext fun i => (map_eq_zero (f.comp (algebraMap ℚ 𝔸))).1 (congrFun e i)), fun a => funext fun c => by
    rw [← map_multIn n f, ← Matrix.map_mul, ← f.map_vecMul, r]; exact f.map_zero⟩

omit [HasField n] in
theorem map_ratGL_mul (f : 𝔸 →+* L) (A : GL (Fin n) ℚ) (X : Matrix (Fin n) (Fin k) 𝔸) : ((ratGL A).1 * X).map f = A.1.map (algebraMap ℚ L) * X.map f :=
  Matrix.map_mul.trans (congrArg (fun g : ℚ →+* L => A.1.map g * X.map f) (Subsingleton.elim (f.comp (algebraMap ℚ 𝔸)) _))

end

def atPrime (p : ℕ) [Fact p.Prime] : 𝔸 →+* ℚ_[p] := (ev p).comp (.snd ℝ 𝔸f)

theorem not_regularAt {p : ℕ} [Fact p.Prime] {X : Matrix (Fin n) (Fin k) 𝔸} (s : Singular (X.map (atPrime p))) : ¬RegularAt p X := by
  obtain ⟨w, ne, r⟩ := s
  refine fun h => ne (funext fun i => ?_)
  have := h (fun i => 𝔸.single p (w i)) (tendsto_pi_nhds.2 fun i => ?_) fun a => funext fun c => ?_
  · simpa [ev_single] using congr(ev p ($this i))
  · simpa only [Function.comp_def, zero_mul, map_zero, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, Pi.zero_apply] using
      ((𝔸.continuous_single p).tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (w i))
  · have e : w ᵥ* (multIn n 𝔸f a * X.map Prod.snd).map (ev p) = 0 := by rw [Matrix.map_mul, map_multIn]; exact r a
    simp only [vecMul, dotProduct, mul_comm (𝔸.single p _), mul_single, ← map_sum, mul_comm _ (w _)]
    exact (congrArg _ (congrFun e c)).trans (map_zero _)

variable {U : Chart n (.sym M)}

theorem OneLeg.slice_eq_zero (o : OneLeg U) (l : Ψ.level ∣ M) (pr : ∀ i, (ℓ i).Prime) (ne : ℓ 0 ≠ ℓ 1) (c : Fin k' → Fin k)
    (reg : ∀ i X, Ψ.mat X ≠ 0 → RegularAt (ℓ i) (X.submatrix id c)) {X : Matrix (Fin n) (Fin k) 𝔸} {v : Fin n → ℚ} (z : v ≠ 0)
    (r : ∀ a, rat v ᵥ* (multIn n 𝔸 a * X.submatrix id c) = 0) : (pullTest U.datum Ψ).slice (finite fun p => ((ratGL U.frame).1 * X) p.1 p.2) = 0 := by
  obtain ⟨dv, x, f, m⟩ := o
  obtain ⟨tors, K, cell, lin⟩ := Chart.exists_linear_ev dv f m
  obtain ⟨p, hp, ne, reg⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ x.leg ∧ ∀ X, Ψ.mat X ≠ 0 → RegularAt p (X.submatrix id c) :=
    (ne.ne_or_ne x.leg).elim (⟨_, pr _, ·, reg _⟩) (⟨_, pr _, ·, reg _⟩)
  have := Fact.mk hp
  refine (em' _).elim (slice_of_notMem (level_pullTest _ Ψ)) fun h => ?_
  obtain ⟨w, ew⟩ := exists_over.1 h
  refine ew ▸ (slice_pullTest _ Ψ w).trans (Finset.sum_eq_zero fun a _ => ?_)
  have this (y : Fin n × Fin k) : ∃ b : Zhat, (Window.sym M).residue b = (a y.2).1 y.1 ∧ ev p b = 0 := by
    obtain ⟨m, e⟩ := tors _ (a y.2).2
    obtain ⟨b, h⟩ := ZMod.ringHom_surjective (Window.sym M).residue ((a y.2).1 y.1)
    have o : ‖(x.leg : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp x.leg_prime).2 ne)
    refine ⟨b - x.leg ^ m • b * ⟨𝔸.single p (x.leg ^ m)⁻¹, single_mem_Zhat.2 (by simp [o])⟩, ?_, ?_⟩
    · rw [map_sub, map_mul, map_nsmul, h, ← Pi.smul_apply, e]; simp
    · simp [ev_single, mul_right_comm _ (ev p b), x.leg_prime.ne_zero]
  choose b e o using this
  have := slice_over l fun x => ∑ j, K x.1 j * w (j, x.2) + b x
  simp only [map_add, map_sum, map_mul, e, show ∀ i j, (Window.sym M).residue (K i j) = U.datum.cell i j from congrFun₂ cell] at this
  refine this ▸ SchwartzMap.ext fun u => by_contra fun nz => not_regularAt ?_ (reg (of fun i j => 𝔸.vec u (divide M fun x => ∑ j, K x.1 j * w (j, x.2) + b x) (i, j)) nz)
  convert (singular_map (atPrime p) z r).mul (lin p ne) using 1
  have q : (U.frameIn 𝔸f).1.map (ev p) * (X.submatrix id c).map (atPrime p) = of fun i j => ev p (divide M w (i, c j)) := by
    rw [ew]; exact (Matrix.map_mul (f := atPrime p) (L := (ratGL U.frame).1) (M := X.submatrix id c)).symm
  rw [Matrix.map_mul, Matrix.mul_assoc, q]
  ext i j
  simp [atPrime, mul_apply, divide, ev_smul, o, Finset.mul_sum, mul_left_comm]

theorem regular_pullTest (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) (o : OneLeg U) (T : 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin k), B)) :
    Regular (straight U (mapSlices T (pullTest U.datum Ψ))).mat := fun X v z r => by
  rw [mat_straight, Test.mat, mapSlices_apply, o.slice_eq_zero l a.prime a.ne id a.regular z r, map_zero]; rfl

theorem regular_face {Ψ : Test (Fin n × Fin (k + 1)) ℂ} (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) (o : OneLeg U)
    (reg : ∀ i X, Ψ.mat X ≠ 0 → RegularAt (ℓ i) (X.submatrix id Fin.castSucc)) (T : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin (k + 1)), B)) (u : Fin n → 𝔸) :
    Regular fun X : Matrix (Fin n) (Fin k) 𝔸 => (straight U (mapSlices T (pullTest U.datum Ψ))).mat (of fun a => Fin.snoc (X a) (u a)) := fun X v z r => by
  dsimp only
  rw [mat_straight, Test.mat, mapSlices_apply, o.slice_eq_zero l a.prime a.ne _ reg z fun b => .trans (by congr 2; ext : 1; simp) (r b), map_zero]; rfl

theorem regular_transform_clean [CompleteSpace B] (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) (o : OneLeg U) (c : U.datum.Clean)
    (T : 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin k), B)) : Regular (Test.fieldFourierTransform (straight U (mapSlices T (pullTest U.datum Ψ)))).mat := fun X v z r => by
  have := Fact.mk (a.prime 0)
  obtain ⟨dv, x, f, m⟩ := o
  obtain ⟨u, e, lin⟩ := (Chart.IsSheet.refl c).exists_linear dv f m
  have s := (singular_map (atPrime (ℓ 0)) z r).dual (A := U.frame) (g := .map (ev (ℓ 0)) (.map Zhat.subtype u)) (by
    convert map_mem_linearIn (ev (ℓ 0)) lin
    rw [map_mul, Subsingleton.elim (algebraMap ℚ ℚ_[ℓ 0]) ((ev (ℓ 0)).comp (algebraMap ℚ 𝔸f))]; rfl)
  rw [← map_ratGL_mul, ← map_twistIn n (atPrime (ℓ 0))] at s
  rw [straight, fieldFourierTransform_rat]
  generalize (ratGL (dualFrame U.frame)).1 * X = Y at s
  refine congr($(slice_transform_eq_zero T (level_pullTest _ Ψ) (y := finite fun p => Y p.1 p.2) (SchwartzMap.ext fun w => ?_)) (real fun p => Y p.1 p.2))
  rw [e, pullTest_clean l, Test.transform_slide]
  rw [Test.slice_apply, Test.smul_apply]
  refine smul_eq_zero_of_right (_ : ℝ) ((Test.mat_slide (𝔸.dualGL (joinGL 1 (.map Zhat.subtype u))) (𝔸.dualGL 1) (Test.transform Ψ) (of fun i c => (w (i, c), (Y i c).2))).trans ?_)
  rw [map_one, Units.val_one, Matrix.mul_one, Test.mat_transform]
  refine by_contra fun ne => not_regularAt ?_ (a.dual 0 _ ne)
  rw [Matrix.map_mul, Matrix.map_mul]
  exact s

theorem regular_transform_jet [NeZero k] (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) (h) {g : Mat n} (lin : ∀ a, Commute (of g * (U.frameIn ℝ).1) (multIn n ℝ a)) :
    Regular fun X => (Test.fieldFourierTransform (straight U (labelTest U.datum h Ψ))).mat X g := fun X v z r => by
  dsimp only
  rw [straight, fieldFourierTransform_rat]
  refine congr($((Test.transform_map (Jet.eval g) (labelTest U.datum h Ψ)).symm).mat _).trans <| norm_le_zero_iff.1 <|
    (norm_transform_le_of_slice ((level_mapSlices ((SchwartzMap.postcompCLM (Jet.eval g)).toLinearMap ∘ₗ nearMap 2 h) _).trans (level_pullTest U.datum Ψ)) (C := 0)
      fun y => norm_le_zero_iff.2 ?_).trans_eq (mul_zero _)
  refine (fourier_map (Jet.eval g) (near 2 h ((pullTest U.datum Ψ).slice y)) _).trans (fourier_near_eq_zero _ fun d => ?_)
  obtain ⟨w, ne, e⟩ := (singular_map (.fst ℝ 𝔸f) z r).dual (A := U.frame) (g := .mkOfDetNeZero _ d) (mem_linearIn.2 (lin · |>.eq))
  rw [← map_ratGL_mul, ← map_twistIn n (.fst ℝ 𝔸f)] at e
  generalize (ratGL (dualFrame U.frame)).1 * X = Y at e
  suffices ∀ y, 𝓕 (Ψ.slice y) (act k (of g)⁻¹ᵀ (real fun p => Y p.1 p.2)) = 0 by obtain e | ⟨t, e⟩ := slice_pullTest_cases U.datum Ψ y <;> simp [e, cellSum, this]
  obtain ⟨C, c⟩ := a.flat
  refine fourier_slice_eq_zero l fun y => (Test.mat_transform Ψ (of fun i j => 𝔸.vec _ y (i, j))).trans <| by_contra fun b => (c _ b w).elim fun i c =>
    ne (norm_le_zero_iff.1 (c.trans_eq (mul_eq_zero_of_right _ ?_)))
  rw [norm_eq_zero, ← e (fieldBasis n i)]
  congr 2
  refine (Matrix.map_mul (f := RingHom.fst ℝ 𝔸f)).trans (congrArg₂ _ rfl (Matrix.ext fun i j => ?_))
  rw [coe_units_inv]
  exact act_apply (of g)⁻¹ᵀ (real fun p => Y p.1 p.2) (i, j)

end Grand.Zero
