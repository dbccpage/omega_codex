import Gln.GaussianModel.ArthurParameters.BottSamelson.LoopGroup
import Gln.GaussianModel.ArthurParameters.BottSamelson.ProjectiveModel

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word
open scoped LaurentSeries PowerSeries
variable (w : List C.Node) (m m' : Gal R) {j d : ℕ} {s : C.Node} (f : R →+* S)

def step (j : ℕ) : SL(2, R) →* GL n R⸨X⸩ := w[j]?.elim 1 fun s => G.loopSL s.aff

def chamber : ℕ → GL n R⸨X⸩
  | 0 => 1
  | j + 1 => chamber j * G.step w j (m j)

abbrev last : GL n R⸨X⸩ := G.chamber w m w.length

@[simp] theorem chamber_zero : G.chamber w m 0 = 1 := rfl
theorem chamber_succ (l : j < w.length) : G.chamber w m (j + 1) = G.chamber w m j * G.loopSL w[j].aff (m j) := by simp [chamber, step, l]

theorem chamber_mem (j) : G.chamber w m j ∈ G.scheme _ := by
  induction j with
  | zero => exact one_mem _
  | succ j ih => rw [chamber, mul_mem_cancel_left ih, step]; cases w[j]? <;> simp [loopSL, affineRootSL2_mem_scheme]

variable {w m m'} in
theorem chamber_congr {w' : List C.Node} (h : ∀ i < j, w[i]? = w'[i]? ∧ m i = m' i) : G.chamber w m j = G.chamber w' m' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.forall_lt_succ_right] at h; simp only [chamber, step, ih h.1, h.2]

theorem chamber_append_left (w') (l : j ≤ w.length) : G.chamber (w ++ w') m j = G.chamber w m j :=
  G.chamber_congr fun _ p => ⟨List.getElem?_append_left (p.trans_le l), rfl⟩

theorem chamber_append (w' j) : G.chamber (w ++ w') m (w.length + j) = G.last w m * G.chamber w' (fun i => m (w.length + i)) j := by
  induction j with
  | zero => simp [chamber_append_left]
  | succ j ih => simp [← add_assoc, chamber, ih, step, List.getElem?_append_right, mul_assoc]

theorem map_chamber (j) : GeneralLinearGroup.map (Loop.map f) (G.chamber w m j) = G.chamber w (m.map f) j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [chamber, map_mul, ih, step]; cases w[j]? <;> simp [map_loopSL, Gal.map]

variable (ι) in
abbrev Degree := (ℕ → ℤ) × (ι → ℤ) × ℤ

def charDeg (j : ℕ) : (ι → ℤ) →+ Degree ι :=
  .mk' (fun μ => (fun i => μ ⬝ᵥ if i < j then w[i]?.elim 0 (·.aff.root.co) else 0, -μ, 0)) fun _ _ => by ext <;> simp [add_comm]

def rootDeg (j : ℕ) (a : C.AffRoot) : Degree ι := charDeg w j a.root.wt - a.level • (0, 0, 1)

def slope (j : ℕ) : Degree ι := w[j]?.elim 0 fun s => rootDeg w j s.aff

theorem charDeg_succ (j μ) : charDeg w (j + 1) μ = charDeg w j μ + (μ ⬝ᵥ w[j]?.elim 0 (·.aff.root.co)) • (Pi.single j 1, 0) := by
  refine Prod.ext (funext fun i => ?_) (by simp [charDeg])
  obtain l | rfl | l := lt_trichotomy i j
  exacts [by simp [charDeg, l, l.le, l.ne], by simp [charDeg], by simp [charDeg, l.not_gt, l.not_ge, l.ne']]

def shiftAt (χ : AddChar (Degree ι) R) (j : ℕ) : ι → Rˣ := fun i => (χ.val_isUnit (charDeg w j (Pi.single i 1))).unit

theorem unit_zpow {Γ : Type} [AddCommGroup Γ] (χ : AddChar Γ R) (g) (k : ℤ) : ((χ.val_isUnit g).unit ^ k).1 = χ (k • g) :=
  congr(($(map_zsmul (AddMonoidHom.mk' (fun g => Additive.ofMul (χ.val_isUnit g).unit) fun a b => Units.ext (χ.map_add_eq_mul a b)) k g)).toMul.1).symm

theorem char_shiftAt (χ : AddChar (Degree ι) R) (j μ) : char μ (shiftAt w χ j) = (χ.val_isUnit (charDeg w j μ)).unit :=
  char_eq μ ((AddMonoidHom.mk' (fun g => Additive.ofMul (χ.val_isUnit g).unit) fun a b => Units.ext (χ.map_add_eq_mul a b)).comp (charDeg w j))

theorem chamber_scale (χ : AddChar (Degree ι) R) (j) : G.chamber w (scale (degrees (slope w)) χ m) j =
    (G.loopTorus (shiftAt w χ 0))⁻¹ * GeneralLinearGroup.map (Loop.rotate (χ.val_isUnit (0, 0, 1)).unit) (G.chamber w m j) * G.loopTorus (shiftAt w χ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have succ : shiftAt w χ (j + 1) = shiftAt w χ j * fun i => (χ.val_isUnit (Pi.single j 1, 0)).unit ^ (w[j]?.elim 0 (·.aff.root.co) : ι → ℤ) i := by
      ext i; simp only [shiftAt, charDeg_succ, Pi.mul_apply, Units.val_mul, unit_zpow, IsUnit.unit_spec, χ.map_add_eq_mul, single_one_dotProduct]
    simp only [chamber, ih, map_mul, mul_assoc, mul_right_inj, step, succ]
    cases e : w[j]? with
    | none => simp [← Pi.one_def]
    | some s =>
      simp only [Option.elim, ← loopSL_diag, loopTorus_mul, rotate_loopSL, ← mul_assoc, ← map_mul, char_shiftAt]
      congr 2
      have inv (g) : (χ.val_isUnit g).unit⁻¹.1 = χ (-g) := by simpa using unit_zpow χ g (-1)
      have mul (a b) (c : R) : χ a * (χ b * c) = χ (a + b) * c ∧ χ a * c * χ b = χ (a + b) * c := by rw [χ.map_add_eq_mul]; constructor <;> ring
      have sl : slope w j = charDeg w j s.aff.root.wt - s.aff.level • (0, 0, 1) := by rw [slope, e]; rfl
      obtain ⟨δ, p⟩ : ∃ δ, ((0, 0, 1) : Degree ι) = δ := ⟨_, rfl⟩
      obtain ⟨ε, q⟩ : ∃ ε, ((Pi.single j 1, 0) : Degree ι) = ε := ⟨_, rfl⟩
      simp only [scale, degrees, sl, cons_val_zero, cons_val_one, p, q]
      apply SL2.ext <;> simp [← _root_.zpow_neg, unit_zpow, inv, mul, mul_comm (m j _ _)] <;> congr 2 <;> abel

def coef (j : ℕ) (m m' : Gal R) : R := w[j]?.elim 0 fun s => G.loopCoord s.aff ((G.chamber w m j)⁻¹ * G.chamber w m' j)

theorem map_coef (j) : f (G.coef w j m m') = G.coef w j (m.map f) (m'.map f) := by
  unfold coef; cases w[j]?
  exacts [map_zero f, by simp only [Option.elim, ← map_chamber, ← map_inv, ← map_mul, loopCoord_eq, map_coord]; rfl]

theorem step_iff (c : R) (m m' : SL(2, R)) : letI h := m⁻¹ * SL2.upper c * m'
    h 1 0 = 0 ∧ h 0 0 = 1 ↔ m 1 0 = m' 1 0 ∧ m 0 0 = m' 0 0 + c * m' 1 0 := by
  have := SL2.det_eq m
  simp only [SL2.mul_apply]; simp [adjugate_fin_two]; grind

variable {w m m'} in
theorem mem_proUnipotentIwahori_succ (l : j < w.length) (h : (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.ProUnipotentIwahori (loop R)) :
    (G.chamber w m (j + 1))⁻¹ * G.chamber w m' (j + 1) ∈ G.ProUnipotentIwahori (loop R) ↔ m j 1 0 = m' j 1 0 ∧ m j 0 0 = m' j 0 0 + G.coef w j m m' * m' j 1 0 := by
  simpa [chamber_succ, coef, l, mul_assoc] using (G.step_mem w[j] h (m j) (m' j)).2.trans (step_iff _ _ _)

variable {w m m'} in
theorem mem_proUnipotentIwahori_of_agree (h : Agree (G.coef w) j m m') : (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.ProUnipotentIwahori (loop R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Agree, Nat.forall_lt_succ_right] at h
    by_cases l : j < w.length
    exacts [(G.mem_proUnipotentIwahori_succ l (ih h.1)).2 h.2, by simpa [chamber, step, l] using ih h.1]

theorem loopCoord_conj (a : C.AffRoot) (z : ι → Rˣ) (ρ : Rˣ) (g) :
    G.loopCoord a ((G.loopTorus z)⁻¹ * GeneralLinearGroup.map (Loop.rotate ρ) g * G.loopTorus z) = (char (-a.root.wt) z * ρ ^ a.level).1 * G.loopCoord a g := by
  rw [loopCoord_eq, loopCoord_eq, ← smul_eq_mul (a := Units.val _), ← map_smul, ← sub_eq_zero, ← map_sub]
  refine G.coord_eq_zero _ fun b c e => ?_
  rw [← map_inv, loopTorus_eq, loopTorus_eq, ← e, neg_sub, sub_eq_add_neg (G.wt c), char_add]
  simp only [Units.val_mul, coe_map, coe_torus]
  simp; ring

variable (k : Type) [CommRing k]

def tower : Tower k ((ι → ℤ) × ℤ) where
  slope := slope w
  slope_eq_zero {j i} l := by unfold slope; cases w[j]? <;> simp [rootDeg, charDeg, l.not_gt]
  coef := G.coef w
  map_coef φ j m m' := G.map_coef w m m' φ.toRingHom j
  coef_eq_zero {R} _ _ j m m' h := by
    rw [coef, G.chamber_congr fun i l => ⟨rfl, h i l⟩]
    obtain _ | s := w[j]?
    exacts [rfl, by simpa using G.loopCoord_mul s (one_mem (G.ProUnipotentIwahori (loop R))) (one_mem _)]
  cocycle {R} _ _ j m m' m'' p q := by
    unfold coef
    obtain _ | s := w[j]?
    exacts [by simp, by simpa [mul_assoc] using G.loopCoord_mul s (G.mem_proUnipotentIwahori_of_agree p) (G.mem_proUnipotentIwahori_of_agree q)]
  coef_scale χ j m m' := by
    rw [coef, coef, slope]
    obtain _ | s := w[j]?
    · simp
    convert G.loopCoord_conj s.aff (shiftAt w χ j) (χ.val_isUnit (0, 0, 1)).unit ((G.chamber w m j)⁻¹ * G.chamber w m' j) using 1
    · simp [chamber_scale, mul_assoc]
    · simp only [Option.elim, Units.val_mul, char_shiftAt, unit_zpow, IsUnit.unit_spec, ← χ.map_add_eq_mul, rootDeg, map_neg, neg_sub, neg_add_eq_sub]

variable {k} [Algebra k R] {w m m'}

theorem same_iff (l : d ≤ w.length) : (G.tower w k).Same d m m' ↔ ∀ j ≤ d, (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.ProUnipotentIwahori (loop R) :=
  ⟨fun h _ p => G.mem_proUnipotentIwahori_of_agree (h.mono p), fun h j p => (G.mem_proUnipotentIwahori_succ (p.trans_le l) (h j p.le)).1 (h _ p)⟩

variable (w d m m') in
def SameChambers : Prop := ∀ j ≤ d, (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.I (loop R)

theorem sameChambers_iff (l : d ≤ w.length) :
    G.SameChambers w m m' d ↔ ∃ χ, (G.tower w k).Same d (scale (fun j a => plain _ d ((G.tower w k).γ j a)) χ m) m' := by
  have comp {d} (χ) : scale (fun j a => plain _ d ((G.tower w k).γ j a)) χ m = scale (degrees (slope w)) (χ.compAddMonoidHom (plain _ d)) m := by
    funext j; simp [scale, tower]
  have move {d} (χ : AddChar _ R) (j) : G.chamber w (scale (degrees (slope w)) (χ.compAddMonoidHom (plain _ d)) m) j =
      G.chamber w m j * G.loopTorus (shiftAt w (χ.compAddMonoidHom (plain _ d)) j) := by
    have p : shiftAt w (χ.compAddMonoidHom (plain _ d)) 0 = 1 := by ext; simp [shiftAt, charDeg, plain, ← Pi.zero_def]
    rw [chamber_scale, p, map_one, inv_one, one_mul]; congr 1
    ext; simp [plain, ← Pi.zero_def]
  simp only [G.same_iff l, comp, move, _root_.mul_inv_rev, mul_assoc]
  refine ⟨fun h => ?_, fun ⟨χ, h⟩ j p => (mul_mem_cancel_left (inv_mem (G.loopTorus_mem _))).1 (G.proUnipotentIwahori_le _ (h j p))⟩
  induction d with
  | zero => exact ⟨1, by simp [shiftAt, show shiftAt w ((1 : AddChar _ R).compAddMonoidHom (plain _ 0)) 0 = 1 by ext; simp [shiftAt]]⟩
  | succ d ih =>
    obtain ⟨χ, p⟩ := ih (by omega) fun j p => h j (by omega)
    set Z := shiftAt w (χ.compAddMonoidHom (plain _ d)) d
    have q := G.step_mem w[d] (p d le_rfl)
    set u := (G.loopTorus Z)⁻¹ * ((G.chamber w m d)⁻¹ * G.chamber w m' d)
    set a := SL2.twist (char w[d].aff.root.wt Z)⁻¹ (m d)
    have e : G.loopSL w[d].aff a = (G.loopTorus Z)⁻¹ * (G.loopSL w[d].aff (m d) * G.loopTorus Z) :=
      eq_inv_mul_of_mul_eq (by simp [loopTorus_mul, a, SL2.twist_twist])
    have zero := (q a (m' d)).1.1 (by simpa [e, u, mul_assoc, G.chamber_succ w _ l] using mul_mem (inv_mem (G.loopTorus_mem Z)) (h _ le_rfl))
    obtain ⟨z, unit⟩ : IsUnit ((a⁻¹ * SL2.upper (G.loopCoord w[d].aff u) * m' d) 0 0) :=
      .of_mul_eq_one _ (by simpa only [zero, mul_zero, sub_zero] using SL2.det_eq (a⁻¹ * SL2.upper (G.loopCoord w[d].aff u) * m' d))
    let ψ : AddChar (Fin (d + 1) → ℤ) R := ⟨fun g => χ (Fin.init g) * (z ^ g (.last d)).1, by simp [show Fin.init (0 : Fin (d + 1) → ℤ) = 0 from rfl], fun a b => by
      rw [show Fin.init (a + b) = Fin.init a + Fin.init b from rfl]; simp [χ.map_add_eq_mul, _root_.zpow_add]; ring⟩
    have old {j} (p : j ≤ d) (μ) : ψ (plain _ (d + 1) (charDeg w j μ)) = χ (plain _ d (charDeg w j μ)) := by simp [ψ, plain, charDeg, p.not_gt, Fin.init_def]
    refine ⟨ψ, fun j le => ?_⟩
    obtain le | rfl := Nat.of_le_succ le
    · convert p j le using 4; ext; exact old le _
    have : shiftAt w (ψ.compAddMonoidHom (plain _ (d + 1))) (d + 1) = Z * fun i => z ^ w[d].aff.root.co i := by
      ext i
      simp only [shiftAt, Z, Pi.mul_apply, Units.val_mul, IsUnit.unit_spec, AddChar.compAddMonoidHom_apply, charDeg_succ, map_add, ψ.map_add_eq_mul, old le_rfl]
      simp [ψ, plain, Fin.init_def, show d < w.length from l, Nat.ne_of_lt, ← Pi.zero_def]
    convert (q (a * SL2.diag z) (m' d)).2.2 ?_ using 1
    · simp [this, e, u, mul_assoc, G.chamber_succ w _ l, loopSL_diag]
    · rw [_root_.mul_inv_rev, mul_assoc _ a⁻¹, mul_assoc (SL2.diag z)⁻¹]
      generalize a⁻¹ * _ * m' d = h at zero unit
      simp only [SL2.mul_apply]; simp [zero, ← unit]

theorem exists_gallery (g : ℕ → GL n R⸨X⸩) (start : g 0 ∈ G.I (loop R))
    (adj : ∀ j (_ : j < w.length), ∃ h, ∃ i ∈ G.I (loop R), g (j + 1) = g j * G.affineRootSL2 (loop R) w[j].aff h * i) :
    ∃ m, ∀ j ≤ w.length, (G.chamber w m j)⁻¹ * g j ∈ G.I (loop R) := by
  suffices ∀ d ≤ w.length, ∃ m, ∀ j ≤ d, (G.chamber w m j)⁻¹ * g j ∈ G.I (loop R) from this _ le_rfl
  intro d l
  induction d with
  | zero => exact ⟨1, by simpa⟩
  | succ d ih =>
    obtain ⟨m, p⟩ := ih (by omega)
    obtain ⟨h, i, q, e⟩ := adj d l
    obtain ⟨h', i', q', e'⟩ := G.exists_affineRootSL2_mul_iwahori _ w[d] (p d le_rfl) h
    have old {j} (le : j ≤ d) : G.chamber w (Function.update m d (h'.map PowerSeries.constantCoeff)) j = G.chamber w m j :=
      G.chamber_congr fun i p => by simp [(p.trans_le le).ne]
    refine ⟨Function.update m d (h'.map PowerSeries.constantCoeff), fun j le => ?_⟩
    obtain le | rfl := Nat.of_le_succ le
    · rw [old le]; exact p j le
    convert mul_mem (mul_mem ((G.affineRootSL2_mem_iwahori_iff _ w[d] (m := ((h'.map PowerSeries.constantCoeff).map PowerSeries.C)⁻¹ * h')).2 ?_) q') q using 1
    · rw [map_mul, mul_assoc _ _ i', ← e']; simp [G.chamber_succ w _ l, old, e, loopSL, mul_assoc]
    · rw [Loop.t_dvd, SL2.mul_apply]; simp [adjugate_fin_two, mul_comm]

theorem pt_eq_iff {k : Type} [Field k] (M : (G.tower w k).Model d) (l : d ≤ w.length) {m m' : Gal k} :
    (M.coords m').pt = (M.coords m).pt ↔ G.SameChambers w m m' d := M.pt_eq_iff.trans (G.sameChambers_iff l).symm

theorem stays_iff (l : j < w.length) : (G.chamber w m j)⁻¹ * G.chamber w m (j + 1) ∈ G.I (loop R) ↔ m j 1 0 = 0 := by
  simp [chamber_succ, l, loopSL, affineRootSL2_mem_iwahori_iff, Loop.t_dvd]

end ArthurParameters.Chevalley
