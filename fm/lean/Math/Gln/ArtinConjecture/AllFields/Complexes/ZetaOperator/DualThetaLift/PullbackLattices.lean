import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p q n N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {a a' : GA K (n + 1)} {y y' : Mat K n (n + 1)}

def cols (a : GA K (n + 1)) : Mat K n (n + 1) := a.val.submatrix id Fin.castSucc

theorem begins_iff : Begins S a y ↔ idem S • cols a = idem S • y := .rfl
theorem cols_mul (g a : GA K (n + 1)) : cols (g * a) = g.val * cols a := rfl
theorem cols_levi (a : GA K (n + 1)) (m) : cols (a * levi m) = cols a * m.1.val :=
  Matrix.ext fun _ _ => by simp [cols, mul_apply, Fin.sum_univ_castSucc]
theorem cols_rad (a : GA K (n + 1)) (w) : cols (a * rad true w) = cols a :=
  Matrix.ext fun _ _ => by simp [cols, mul_apply, Fin.sum_univ_castSucc]
@[fun_prop] theorem continuous_cols : Continuous (cols : GA K (n + 1) → _) := Units.continuous_val.matrix_submatrix _ _

theorem mul_mul (y : Mat K n N) (g h : GA K n) : y * g.val * h.val = y * (g * h).val := Matrix.mul_assoc ..
theorem mul_mul' (y : Mat K n N) (g h : GA K N) : g.val * (h.val * y) = (g * h).val * y := (Matrix.mul_assoc ..).symm

theorem left (h : Begins S a y) (g : GA K (n + 1)) : Begins S (g * a) (g.val * y) := by
  rw [begins_iff, cols_mul, ← Matrix.mul_smul, begins_iff.1 h, Matrix.mul_smul]
theorem left_iff (g : GA K (n + 1)) : Begins S (g * a) (g.val * y) ↔ Begins S a y :=
  ⟨fun h => by simpa only [inv_mul_cancel_left, mul_mul', inv_mul_cancel, Units.val_one, Matrix.one_mul] using left h g⁻¹, (left · g)⟩
theorem right (h : Begins S a y) (x : GA K n) : Begins S (a * levi (x, 1)) (y * x.val) := by
  rw [begins_iff, cols_levi, ← Matrix.smul_mul, begins_iff.1 h, Matrix.smul_mul]
theorem of_part (h : Begins S a y) (e : part S a' = part S a) : Begins S a' y :=
  (congrArg (submatrix · id Fin.castSucc) (part_eq_iff.1 e)).trans h
theorem of_part' {x x' : GA K n} (h : Begins S a (y * x.val)) (e : part S x' = part S x) : Begins S a (y * x'.val) :=
  h.trans (by rw [← Matrix.mul_smul, ← part_eq_iff.1 e, Matrix.mul_smul])

theorem exists_iff (x : GA K n) : (∃ a, Begins S a (y * x.val)) ↔ ∃ a, Begins S a y :=
  ⟨fun ⟨_, h⟩ => ⟨_, by simpa only [mul_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] using right h x⁻¹⟩, fun ⟨_, h⟩ => ⟨_, right h x⟩⟩

theorem exists_inv (h : Begins S a y) : ∃ r : Mat K (n + 1) n, r * y = idem S • 1 := by
  refine ⟨idem S • a⁻¹.val.submatrix Fin.castSucc id, ?_⟩
  rw [Matrix.smul_mul, ← Matrix.mul_smul, ← h, Matrix.mul_smul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Units.inv_mul,
    submatrix_one _ (Fin.castSucc_injective n)]

theorem block {x : GA K n} (h : Begins S a y) (h' : Begins S a' (y * x.val)) (i) (j : Fin n) :
    (part S (a⁻¹ * a')).val i j.castSucc = (levi (part S x, 1)).val i j.castSucc := by
  have := congrFun₂ ((left h' a⁻¹).trans (left (right h x) a⁻¹).symm) i j
  rw [inv_mul_cancel_left] at this
  rw [show levi (part S x, 1) = part S (levi (x, 1)) by rw [part_levi, map_one]]
  exact congrArg (· + _) this

theorem exists_rad (h : Begins S a y) (h' : Begins S a' y) : ∃ w t, part S (a⁻¹ * a') = rad true w * levi (1, t) := by
  have b := block (x := 1) h (a' := a') (by simpa)
  obtain ⟨w, ⟨m, t⟩, e⟩ := (exists_rad_levi_iff true (g := part S (a⁻¹ * a'))).2 fun i => (b _ i).trans (levi_lc ..)
  rw [e] at b
  obtain rfl : m = 1 := GeneralLinearGroup.ext fun i j => by
    simpa [mul_apply, Fin.sum_univ_castSucc] using (b i.castSucc j).trans (levi_cc ..)
  exact ⟨w, t, e⟩

theorem part_mem {x : GA K n} (h : Begins S a y) (h' : Begins S a' (y * x.val)) (m : a⁻¹ * a' ∈ cong q K (n + 1)) : part S x ∈ cong q K n := by
  have b' := block (x := x⁻¹) h' (a' := a) (by simpa only [mul_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one])
  obtain ⟨int, one⟩ := mem_cong.1 (part_mem_cong S m)
  refine mem_cong.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa only [← map_inv, _root_.mul_inv_rev, inv_inv, b', levi_cc] using int i.castSucc j.castSucc
  · simpa only [Matrix.sub_apply, block h h', levi_cc, one_apply, Fin.castSucc_inj] using one i.castSucc j.castSucc

theorem levi_mem {x : GA K n} (m : x ∈ cong q K n) : levi (x, 1) ∈ cong q K (n + 1) := by
  obtain ⟨int, one⟩ := mem_cong.1 m
  simp only [Matrix.sub_apply, one_apply] at one
  rw [mem_cong, ← map_inv]
  simp only [Fin.forall_fin_succ', Matrix.sub_apply, levi_cc, levi_cl, levi_lc, levi_last_last, Prod.inv_mk, int, inv_one]
  simp [one_apply, one, fun i : Fin n => (Fin.castSucc_ne_last i).symm]

theorem conj_mem {k u : GA K N} (hk : k ∈ cong 1 K N) (hu : u ∈ cong q K N) : k * u * k⁻¹ ∈ cong q K N := by
  obtain ⟨k, -, rfl⟩ := hk
  obtain ⟨u, hu, rfl⟩ := hu
  exact ⟨k * u * k⁻¹, (MonoidHom.normal_ker _).conj_mem u hu k, by simp only [map_mul, map_inv]⟩

theorem exists_integral (h : Begins S a y) (e : GA K (n + 1)) : ∃ k ∈ cong 1 K (n + 1), ∃ x : GA K n, Begins S (e * k) (y * x.val) := by
  obtain ⟨b, hb, m⟩ := BorelIwasawa.iwasawa (e⁻¹ * a)
  obtain ⟨w, x, rfl⟩ := (exists_rad_levi_iff true (g := b)).2 fun i => hb (Fin.castSucc_lt_last i)
  refine ⟨_, m, x.1, ?_⟩
  rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, begins_iff, cols_levi, cols_rad, ← Matrix.smul_mul, begins_iff.1 h, Matrix.smul_mul]

theorem near (fin : S.Finite) (h : Begins S a y) {P : GA K (n + 1) → Prop} (hP : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ y' in 𝓝 y, ∃ g, P g ∧ idem S • y' = idem S • (g.val * y) := by
  obtain ⟨r, hr⟩ := exists_inv h
  obtain ⟨L, c, rel⟩ := Tr.exists_lift (N := n + 1) fin
  have one : (1 : Mat K (n + 1) (n + 1)) ∈ invOn (n + 1) S := Tr.Rel.invOn (g := 1) rfl
  have H : ∀ᶠ M in 𝓝 (1 : Mat K (n + 1) (n + 1)), ∃ g, P g ∧ Tr.Rel S M g := by
    rw [← map_nhds_subtype_coe_eq_nhds one ((Tr.isOpen_invOn fin).mem_nhds one), Filter.eventually_map]
    exact ((((continuous_part S).comp c).tendsto' ⟨1, one⟩ 1 (((part_eq_iff (y := 1)).2 (rel ⟨1, one⟩).symm).trans (map_one _))).eventually hP).mono
      fun M h => ⟨_, h, (rel M).congr (by simp [part_part])⟩
  refine ((Continuous.tendsto' (f := fun y' => 1 + (y' - y) * r) (by fun_prop) y 1 (by simp)).eventually H).mono fun y' ⟨g, hg, e⟩ => ⟨g, hg, ?_⟩
  rw [← Matrix.smul_mul, ← e, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, hr]
  simp [smul_smul, idem_sq, smul_sub]

theorem mix_mem (x b : GA K N) : b⁻¹ * mix S (x, b) ∈ lat p N S := by
  rw [Lat.mem, map_mul, Tr.part_mix', map_inv, inv_mul_cancel]; exact one_mem _

variable (p S) in
def bases (e : GA K (n + 1)) (y : Mat K n (n + 1)) (k : GA K (n + 1)) : Set (GA K n) :=
  {x | ∃ u ∈ cong p K (n + 1), Begins S (e * u * k) (y * x.val)}

variable (p S) in
def chosen (T : GA K (n + 1) → Set (GA K n)) (b : GA K n) : Set (GA K n) :=
  {x ∈ T (Classical.epsilon fun k => k ∈ cong 1 K (n + 1) ∧ (T k).Nonempty) | b⁻¹ * x ∈ lat p n S}

theorem thetaLat_eq (j) (z : Pt n (n + 1) K) : thetaLat X S j z = chosen p S (bases p S (X.emb j.g) z.2) z.1 := rfl

theorem bases_congr (e) (h : idem S • y' = idem S • y) : bases p S e y' = bases p S e y := by
  unfold bases Begins
  simp only [← Matrix.smul_mul, h]

theorem bases_move (e h : GA K (n + 1)) (g : GA K n) : bases p S (h * e) (h.val * y * g⁻¹.val) = fun k => g • bases p S e y k :=
  funext fun k => Set.ext fun x => by
    simp only [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem, bases, Set.mem_setOf_eq, mul_assoc, Matrix.mul_assoc, left_iff, smul_eq_mul, Units.val_mul]

theorem bases_left {e g : GA K (n + 1)} (m : e⁻¹ * g * e ∈ cong p K (n + 1)) : bases p S e (g.val * y) = bases p S e y :=
  funext fun k => Set.ext fun x => ((Equiv.mulLeft (e⁻¹ * g * e)).exists_congr fun u => (mul_mem_cancel_left m).symm.and (by
    simp only [Equiv.coe_mulLeft, mul_assoc, mul_inv_cancel_left, Matrix.mul_assoc, left_iff])).symm

theorem chosen_move (T : GA K (n + 1) → Set (GA K n)) (g b : GA K n) : chosen p S (fun k => g • T k) (g * b) = g • chosen p S T b := Set.ext fun x => by
  simp only [chosen, Pi.smul_apply, Set.smul_set_nonempty, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_setOf_eq, smul_eq_mul, _root_.mul_inv_rev, mul_assoc]

theorem mem_bases {e k} {x : GA K n} (hk : k ∈ cong 1 K (n + 1)) (h : x ∈ bases p S e y k) (x' : GA K n) :
    x' ∈ bases p S e y k ↔ part S (x⁻¹ * x') ∈ cong p K n := by
  obtain ⟨u, hu, h⟩ := h
  constructor
  · rintro ⟨u', hu', h'⟩
    refine part_mem h (a' := e * u' * k) (by rwa [mul_mul, mul_inv_cancel_left]) ?_
    convert conj_mem (inv_mem hk) (mul_mem (inv_mem hu) hu') using 1
    group
  · refine fun m => ⟨_, mul_mem hu (conj_mem hk (levi_mem m)), of_part' (x := x * part S (x⁻¹ * x')) ?_ (by simp [part_part])⟩
    simpa only [mul_assoc, inv_mul_cancel, mul_one, mul_mul] using right h (part S (x⁻¹ * x'))

theorem chosen_coset (h : Begins S a y) (e b) : ∃ x : GA K n, chosen p S (bases p S e y) b = x • (cong p K n : Set (GA K n)) := by
  obtain ⟨k, hk, x, hx⟩ := exists_integral h e
  obtain ⟨hk, x, hx⟩ := Classical.epsilon_spec (p := fun k => k ∈ cong 1 K (n + 1) ∧ (bases p S e y k).Nonempty)
    ⟨k, hk, x, 1, one_mem _, by rwa [mul_one]⟩
  refine ⟨mix S (x, b), Set.ext fun x' => ((mem_bases hk hx x').and Lat.mem).trans ?_⟩
  have (u : GA K n) : u ∈ cong p K n ↔ part S u ∈ cong p K n ∧ part Sᶜ u ∈ cong p K n :=
    ⟨fun h => ⟨part_mem_cong _ h, part_mem_cong _ h⟩, fun h => part_mul_compl S u ▸ mul_mem h.1 h.2⟩
  rw [mem_leftCoset_iff, SetLike.mem_coe, this (_ * x')]
  simp only [map_mul, map_inv, Tr.part_mix, Tr.part_mix']

theorem eventually_conj [Fact p.Prime] (e : GA K N) : ∀ᶠ g in 𝓝 1, e⁻¹ * g * e ∈ cong p K N :=
  (Continuous.tendsto' (f := fun g => e⁻¹ * g * e) (by fun_prop) 1 1 (by simp)).eventually (isOpen_cong.mem_nhds (one_mem _))

end ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
