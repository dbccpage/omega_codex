import Gln.GaussianModel.AllRanks.GeneratingSeries.Schwartz

noncomputable section

namespace Grand.Series

open Limit Tube 𝔸 Filter Topology MeasureTheory
open Test (slide toComplex)
open Zeta (theta face)
open Zero (pullTest mapSlices cellSum straight)
open scoped SchwartzMap FourierTransform Classical

variable {n k M M' : ℕ} [HasField n] {P B : Type} {Ψ : Test (Fin n × Fin k) ℂ} {ψ : Test (Fin n) ℝ}

def snocEquiv : (Fin n × Fin k) ⊕ Fin n ≃ Fin n × Fin (k + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (·, .last k)
  invFun p := Fin.lastCases (.inr p.1) (fun c => .inl (p.1, c)) p.2
  left_inv := by rintro (p | i) <;> simp
  right_inv := fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp

def snocTest (Ψ : Test (Fin n × Fin k) ℂ) (ψ : Test (Fin n) ℝ) : Test (Fin n × Fin (k + 1)) ℂ := Test.reindex snocEquiv (Ψ.tensor (toComplex ψ))

theorem snocTest_apply (Ψ : Test (Fin n × Fin k) ℂ) (ψ x) : snocTest Ψ ψ x = Ψ (front x) * ψ (back x) := rfl

theorem level_snocTest (a : Ψ.level ∣ M) (b : ψ.level ∣ M) : (snocTest Ψ ψ).level ∣ M :=
  (Test.level_reindex_dvd _ _).trans (Test.level_tensor_dvd a ((Test.level_map_dvd _ _).trans b))

theorem snocTest_prod (φ : Fin k → Test (Fin n) ℝ) (ψ) : snocTest (prodTest φ) ψ = prodTest (Fin.snoc φ ψ) := Test.ext fun x => by
  simp only [snocTest_apply, prodTest_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; rfl

theorem Lin.snoc [Setting n P] {f : Test (Fin n × Fin (k + 1)) ℂ → Class P} (h : Lin M f) (l : ψ.level ∣ M) : Lin M fun Ψ => f (snocTest Ψ ψ) :=
  h.comp ⟨fun _ _ => by ext; simp [snocTest_apply, add_mul], fun _ _ => by ext; simp [snocTest_apply, mul_assoc]⟩ (level_snocTest · l) fun r =>
    ⟨2 ^ r * (toComplex ψ).seminorm r, mul_nonneg (by positivity) (Test.seminorm_nonneg _ _), fun _ =>
      (Test.seminorm_reindex_le _ _ r).trans ((Test.seminorm_tensor_le _ _ r).trans_eq (mul_right_comm ..))⟩

@[simp] theorem frac_zero {ι : Type} (M) : frac M (0 : ι → ℤ) = 0 := by ext; simp [frac]

theorem probe_false_eq_indicator_lattice (M) (y : Fin n → 𝔸f) : probe false M 0 y = if y ∈ lattice _ M then 1 else 0 := by simp [probe, coset]
theorem probe_true_eq_indicator_lattice_inv (M) (y : Fin n → 𝔸f) : probe true M 0 y = if y ∈ lattice _ (M : ℚ)⁻¹ then (M ^ n : ℂ)⁻¹ else 0 := by simp [probe, char, Prod.mk_zero_zero]
theorem testFunction_one (f) : probe (ι := Fin n) f 1 0 0 = 1 := by cases f <;> simp [probe_false_eq_indicator_lattice, probe_true_eq_indicator_lattice_inv]

variable (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ))

def lastFn (M : ℕ) : Test (Fin n) ℝ := fnOf f (Test.cell φ 0 M)

theorem level_lastFn (M) : (lastFn f φ M).level ∣ M := level_fnOf (Test.level_cell_dvd φ (zero_mem _) dvd_rfl) f

variable [NeZero M] [NeZero M']

theorem lastFn_apply (x) : (lastFn f φ M x : ℂ) = probe f M 0 (finite x) * (lastFn f φ 1).slice 0 (real x) := by
  obtain ⟨r, e⟩ : ∃ r : Euc (Fin n) → ℝ, ∀ M ≠ 0, ∀ x, (lastFn f φ M x : ℂ) = probe f M 0 (finite x) * r (real x) := by
    cases f
    · exact ⟨φ, fun M z x => by simp [lastFn, fnOf, Test.cell_apply, z, probe_false_eq_indicator_lattice, apply_ite Complex.ofReal]⟩
    obtain ⟨Φ, e⟩ : ∃ Φ : 𝓢(Euc (Fin n), ℂ), ∀ u, Φ u = φ u := ⟨φ.postcompCLM Complex.ofRealCLM, fun _ => rfl⟩
    refine ⟨fun u => (𝓕 Φ u).re, fun M z x => ?_⟩
    rw [lastFn, fnOf, cond_true, Test.mirror_apply,
      show toComplex (Test.cell φ 0 M) = Test.cell Φ 0 M by ext; simp [Test.cell_apply, z, e, apply_ite Complex.ofReal], Test.transform_cell, Test.smul_apply,
      Complex.smul_re, Test.cell_apply _ _ (by simpa), probe_true_eq_indicator_lattice_inv, sub_zero]
    split_ifs <;> simp
  rw [Test.slice_apply, e M (NeZero.ne M), e 1 one_ne_zero, finite_vec, real_vec, testFunction_one, one_mul]

theorem seminorm_lastFn (l) : (lastFn f φ M).seminorm l ≤ (lastFn f φ 1).seminorm l := by
  convert seminorm_columnRealImagPart (M := M) f 0 false (lastFn f φ 1) l
  ext x
  rw [columnRealImagPart, Test.map_apply, coe_tens_probe]
  exact congrArg Complex.re (lastFn_apply f φ x)

theorem act_lastFn (l : GL (Fin n) Zhat) : leftGL l • lastFn f φ M = lastFn f φ M := Test.ext fun x => Complex.ofReal_injective <| by
  have (y : Fin n → 𝔸f) (q : ℚ) := integralGL_mem_iff (k := .map Zhat.subtype l⁻¹) ⟨_, rfl⟩ (y := y) (q := q)
  rw [Test.act_apply, ← map_inv, leftGL, MonoidHom.mk'_apply, joinGL_mulVec, lastFn_apply, lastFn_apply f φ x, Units.val_one, Matrix.one_mulVec]
  cases f <;> simp only [probe_false_eq_indicator_lattice, probe_true_eq_indicator_lattice_inv, finite_vec, real_vec, this]

theorem exists_snocMap : ∃ S : 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin (k + 1)), ℂ),
    ∀ Φ u, S Φ u = Φ (WithLp.toLp 2 (front u)) * (lastFn f φ 1).slice 0 (WithLp.toLp 2 (back u)) := by
  obtain ⟨S, e⟩ : ∃ S : 𝓢(Euc (Fin n × Fin k), ℂ) → 𝓢(Euc (Fin n × Fin (k + 1)), ℂ),
      ∀ Φ u, S Φ u = Φ (WithLp.toLp 2 (front u)) * (lastFn f φ 1).slice 0 (WithLp.toLp 2 (back u)) :=
    ⟨fun Φ => (snocTest (Test.cell Φ 0 1) (lastFn f φ 1)).slice 0, fun Φ u => by
      rw [Test.slice_apply, snocTest_apply, Test.cell_apply _ _ one_ne_zero, ite_eq_left (by exact sub_mem (zero_mem _) (zero_mem _))]; rfl⟩
  exact ⟨⟨⟨S, fun _ _ => by ext; simp [e, add_mul]⟩, fun _ _ => by ext; simp [e, mul_assoc]⟩, e⟩

def snocMap := (exists_snocMap (k := k) f φ).choose

theorem slice_snoc (Ψ : Test (Fin n × Fin k) ℂ) (y) : (snocTest Ψ (lastFn f φ M)).slice y = probe f M 0 (back y) • snocMap f φ (Ψ.slice (front y)) :=
  SchwartzMap.ext fun u => by rw [Test.slice_apply, snocTest_apply, lastFn_apply, _root_.smul_apply, snocMap, (exists_snocMap f φ).choose_spec, mul_left_comm]; rfl

def torsOf {N : Window} (d : Datum n N) : ℂ := bif f then Nat.card d.tors else 1

theorem slice_pull_snoc (d : Datum n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) {y} (h : f = false → back y = 0) :
    (pullTest d (snocTest Ψ (lastFn f φ M))).slice y = (torsOf f d * probe f M 0 (back y)) • snocMap f φ ((pullTest d Ψ).slice (front y)) := by
  by_cases m : y ∈ lattice _ (M : ℚ)⁻¹
  swap
  · rw [Zero.slice_of_notMem (Zero.level_pullTest _ _) m]
    by_cases a : front y ∈ lattice _ (M : ℚ)⁻¹
    · rw [not_not.1 (mt (level_testFunction (NeZero.ne M) 0 f).support fun b : back y ∈ _ => m (mem_lattice.2 fun ⟨i, c⟩ =>
        c.lastCases (mem_lattice.1 b i) fun c => mem_lattice.1 a (i, c))), mul_zero, zero_smul]
    · rw [Zero.slice_of_notMem (Zero.level_pullTest _ _) a, map_zero, smul_zero]
  obtain ⟨z, rfl⟩ := Zero.exists_over.1 m
  have sum : ∑ a : d.tors, probe f M 0 ((Window.sym M).lift (d.cell.mulVec (fun i => (Window.sym M).residue (back z i)) + a.1)) =
      torsOf f d * probe f M 0 (back (Zero.divide M z)) := by
    cases f
    · have e (i) : back z i = 0 := by simpa [back, Zero.divide, NeZero.ne M] using congrFun (h rfl) i
      simp only [e, map_zero, ← Pi.zero_def, Matrix.mulVec_zero, zero_add]
      rw [Fintype.sum_eq_single (0 : d.tors)]
      · simp [h rfl, torsOf]
      · exact fun a ne => ite_eq_right fun c => ne (by simpa [← Pi.zero_def] using cell_eq (M := M) (A := 1) (a := a.1) (m := 0) (by simpa using c))
    · have a (a : (Window.sym M).Cell n) : (Window.sym M).lift a ∈ lattice _ (M : ℚ)⁻¹ := Zero.exists_over.2 ⟨_, (Zero.cellPoint_eq_over a).symm⟩
      simp [probe_true_eq_indicator_lattice_inv, a, torsOf, show back (Zero.divide M z) ∈ _ from Zero.exists_over.2 ⟨back z, rfl⟩]
  rw [← sum, Zero.slice_pullTest, show front (Zero.divide M z) = Zero.divide M (front z) from rfl, Zero.slice_pullTest, cellSum, cellSum, map_sum, Finset.sum_smul_sum,
    ← (Fin.snocEquiv fun _ => d.tors).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [slice_snoc]
  refine congrArg₂ (fun x y => probe f M 0 x • snocMap f φ (Ψ.slice y)) (congrArg (Test.cellPoint _) (funext fun i => ?_))
    (congrArg (Test.cellPoint _) (funext fun p => ?_)) <;> simp [front, back, Matrix.mulVec, dotProduct]

variable [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (T : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin (k + 1)), B))

theorem integral_testFunction (G : 𝓢(Euc (Fin n × Fin (k + 1)), B)) (t : Euc (Fin n × Fin k)) :
    ∫ v : Fin n → 𝔸, probe true M 0 (finite v) • G (WithLp.toLp 2 (adjoin (t.ofLp, (real v).ofLp))) = side true G t := by
  obtain ⟨g, e⟩ : ∃ g : 𝓢(Euc (Fin n), B), ∀ u, G (WithLp.toLp 2 (adjoin (t.ofLp, u))) = g (WithLp.toLp 2 u) :=
    ⟨(Test.fibre (vec t 0) (Test.reindex snocEquiv.symm (Test.cell G 0 1))).slice 0, fun u => by
      rw [Test.slice_apply, Test.fibre_apply, Test.reindex_apply, show _ ∘ snocEquiv.symm = vec (WithLp.toLp 2 (adjoin (t.ofLp, u))) 0 from ?_]
      · simp [Test.cell_apply]
      · exact funext fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp [snocEquiv]⟩
  have (v : Fin n → 𝔸) : probe true M 0 (finite v) • g (real v) = (M ^ n : ℝ)⁻¹ • Test.cell g 0 (M : ℚ)⁻¹ v := by
    rw [← Complex.coe_smul]; simp [probe_true_eq_indicator_lattice_inv, Test.cell_apply, NeZero.ne M]
  simp only [side, collapse, cond, e, WithLp.toLp_ofLp, this]
  rw [integral_smul, Test.integral_cell _ _ (by simp [NeZero.ne M]), ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).integral_comp']
  simp [NeZero.ne M]

theorem face_eq (d : Datum n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) (x : Fin n × Fin k → 𝔸) :
    face f (mapSlices T (pullTest d (snocTest Ψ (lastFn f φ M)))).mat (.of fun i c => x (i, c)) =
      torsOf f d • side f (T (snocMap f φ ((pullTest d Ψ).slice (finite x)))) (real x) := by
  have key (v : Fin n → 𝔸) (h : f = false → finite v = 0) : mapSlices T (pullTest d (snocTest Ψ (lastFn f φ M))) (adjoin (x, v)) =
      torsOf f d • probe f M 0 (finite v) • T (snocMap f φ ((pullTest d Ψ).slice (finite x))) (WithLp.toLp 2 (adjoin ((real x).ofLp, (real v).ofLp))) := by
    have a : finite (adjoin (x, v)) = adjoin (finite x, finite v) := map_adjoin Prod.snd x v
    have b : real (adjoin (x, v)) = WithLp.toLp 2 (adjoin ((real x).ofLp, (real v).ofLp)) := congrArg _ (map_adjoin Prod.fst x v)
    rw [Zero.mapSlices_apply, a, b, slice_pull_snoc f φ d Ψ (by simpa), front_adjoin_eq_fst, back_adjoin, map_smul, _root_.smul_apply, mul_smul]
  cases f
  · exact (key 0 fun _ => rfl).trans (by simp [probe_false_eq_indicator_lattice, side, collapse])
  · rw [← integral_testFunction (M := M), ← integral_smul]
    exact congrArg (integral volume) (funext fun v => key v nofun)

omit [CompleteSpace B] in
theorem face_straight (U : Chart n (.sym M)) (F : Test (Fin n × Fin (k + 1)) B) (X : Matrix (Fin n) (Fin k) 𝔸) :
    face f (straight U F).mat X = face f F.mat ((ratGL U.frame).1 * X) := by
  have e (v : Fin n → 𝔸) : (straight U F).mat (.of fun a => Fin.snoc (X a) (v a)) =
      F.mat (.of fun a => Fin.snoc (((ratGL U.frame).1 * X) a) ((ratGL U.frame).1.mulVec v a)) :=
    (Zero.mat_straight ..).trans <| congrArg _ <| Matrix.ext fun i c => by cases c using Fin.lastCases <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  cases f
  · simpa [face] using e 0
  · simpa [face, e] using integral_mulVec (ratGL U.frame) fun v => F.mat (.of fun a => Fin.snoc (((ratGL U.frame).1 * X) a) (v a))

theorem tendsto_face (U : Chart n (.sym M)) (d : Datum n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) {γ} (r : RamanujanBound.Cusp.compArch γ = 1) {L : ℕ → ℕ} [∀ e, NeZero (L e)]
    (top : Tendsto L atTop atTop) : Tendsto (fun e => torsOf f d • theta (mapSlices T (snocTest (spin U γ (pullTest d Ψ)) (lastFn f φ (L e)))).mat 1) atTop
      (𝓝 (theta (face f (straight U (mapSlices T (pullTest d (snocTest Ψ (lastFn f φ M))))).mat) γ)) := by
  obtain ⟨G, g⟩ := Zeta.exists_face f (mapSlices T (pullTest d (snocTest Ψ (lastFn f φ M))))
  rw [funext (face_straight f U _), ← g, ← funext (Zero.mat_straight U G), theta_straight, ← (hasSum_theta (spin U γ G)).tsum_eq]
  obtain ⟨Φ, e⟩ : ∃ Φ, spin U γ (pullTest d Ψ) = Φ := ⟨_, rfl⟩
  let h (y : Fin n × Fin k → 𝔸f) : ℂ := if y ∈ lattice _ (Φ.level : ℚ)⁻¹ then 1 else 0
  have one (y) : h y = 1 ∨ Φ.slice y = 0 := (em _).imp (fun m => ite_eq_left m) Φ.hasLevel.slice_eq_zero
  have := tendsto_side f (fun t => T (snocMap f φ (Φ.slice (ratToFinite t)))) (fun K => ⟨(mapSlices T (snocTest Φ (lastFn f φ 1))).seminorm K, fun t => by
      simpa [slice_snoc, testFunction_one] using Test.seminorm_le_iff.1 (le_refl ((mapSlices T (snocTest Φ (lastFn f φ 1))).seminorm K)) (adjoin (ratToFinite t, 0))⟩)
    (h := h) ⟨Φ.level_pos.ne', fun z => (ite_ne_right_iff.1 z).1, fun {y y'} e => if_congr (by rw [← sub_add_cancel y y', add_mem_cancel_left (lattice_le_inv _ e)]) rfl rfl⟩
    top (fun _ => NeZero.ne _) fun e => (hasSum_theta (mapSlices T (snocTest Φ (lastFn f φ (L e))))).congr_fun fun t => by
      rw [Zero.mapSlices_apply, slice_snoc, finite_rat, show front (ratToFinite t) = ratToFinite (front t) from rfl]
      rcases one (ratToFinite (front t)) with q | q <;> simp [q]
  rw [e]
  convert this.const_smul (torsOf f d) using 2
  rw [← tsum_const_smul'']
  refine tsum_congr fun t => congr($(slice_spin r U G (finite (rat t))) (real (rat t))).trans
    (Eq.trans (by rw [← g]; rfl) ((face_eq f φ T d Ψ (vec (real (rat t)) ((finiteGL (spinGL U γ))⁻¹.1.mulVec (ratToFinite t)))).trans ?_))
  rw [finite_vec, real_vec, ← slice_spin r, e]
  rcases one (ratToFinite t) with q | q
  · rw [q, one_smul]
  · cases f <;> simp [q, side, collapse]

end Grand.Series
