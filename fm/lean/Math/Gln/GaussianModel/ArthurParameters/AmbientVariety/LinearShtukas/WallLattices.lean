import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Galleries
import Gln.GaussianModel.ArthurParameters.BottSamelson.HodgeLatticeDeterminantDegree

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Chevalley

open Matrix Cartan Finset
open scoped MatrixGroups

variable {ι n R Δ L Δ' L' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] {C : Cartan ι} (G : Chevalley C n)
  [CommRing Δ] [CommRing L] [Algebra Δ L] [CommRing Δ'] [CommRing L'] [Algebra Δ' L'] (D : Disc Δ L) (b : n) (s : C.Node) (d : n → ℤ) {g : GL n L}

def wall (a : n) : ℤ := ⌈s.point (G.wt a - G.wt b)⌉

theorem wall_bounds (a) : |G.wall b s a - G.depth b a| ≤ G.stride + 1 := by
  have h := G.exists_stride.choose_spec.2 s
  rw [← stride] at h
  have p := h b a
  rw [← neg_sub, map_neg, Int.ceil_neg] at p
  have := Int.ceil_le_floor_add_one (s.point (G.wt a - G.wt b))
  have := h a b
  rw [wall, depth, abs_le]; omega

theorem point_root : s.point s.aff.root.wt = s.aff.level := (sub_eq_zero.1 s.eval_point).symm

theorem wall_add {a a'} {i : ℤ} (e : G.wt a = G.wt a' + i • s.aff.root.wt) : G.wall b s a = G.wall b s a' + i * s.aff.level := by
  rw [wall, wall, ← Int.ceil_add_intCast, e, add_sub_right_comm, map_add, map_zsmul, point_root]; simp

def wallDeg : ℤ := (∑ a, (G.wall b s a - G.depth b a) • G.wt a) ⬝ᵥ s.aff.root.co

theorem two_mul_wallDeg : 2 * G.wallDeg b s = G.lineDeg b s := by
  obtain ⟨π, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ((det_apply _).symm.trans_ne (G.lift s.aff.root.refl : GL n ℤ).det_ne_zero)
  have e (a : n) := G.wt_lift _ _ _ (prod_ne_zero_iff.1 (right_ne_zero_of_smul ne) a (mem_univ a))
  let f (a : n) := (G.depthAt b s.refl a + G.depth b a - 2 * G.wall b s a) * (G.wt a ⬝ᵥ s.aff.root.co)
  have odd (a : n) : f (π a) = -f a := by
    have := G.wall_add b s (a := π a) (a' := a) (i := -(G.wt a ⬝ᵥ s.aff.root.co)) (by rw [e, Root.refl_wt, neg_smul, sub_eq_add_neg])
    have m : G.wt (π a) ⬝ᵥ s.aff.root.co = -(G.wt a ⬝ᵥ s.aff.root.co) := by simp [-zsmul_eq_mul, e, Root.refl_wt]; ring
    have r : G.wt (π a) ⬝ᵥ C.reg = G.wt a ⬝ᵥ C.reg - (G.wt a ⬝ᵥ s.aff.root.co) * (s.aff.root.wt ⬝ᵥ C.reg) := by simp [-zsmul_eq_mul, e, Root.refl_wt]
    simp [-zsmul_eq_mul, f, this, depthAt, depth, Root.refl_wt, m, r]; left; ring
  have : ∑ a, f a = 0 := by have := Equiv.sum_comp π f; simp only [odd, sum_neg_distrib] at this; omega
  rw [eq_comm, ← sub_eq_zero, ← this, wallDeg, lineDeg, sum_dotProduct, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [smul_dotProduct, smul_eq_mul]; ring

namespace Disc

def scale : GL n L := diagGL fun a => D.τ ^ d a

theorem scale_apply (d' : n → ℤ) (g : GL n L) (a b) : ((D.scale d)⁻¹ * g * D.scale d') a b = (D.τ ^ (d' b - d a)).1 * g a b := by
  simp only [scale, ← map_inv, Units.val_mul, coe_diagGL, mul_diagonal, diagonal_mul, _root_.zpow_sub, Pi.inv_apply]; ring

theorem zpow_mul_mem {i j : ℤ} {c : L} : (D.τ ^ i).1 * c ∈ D.pow j ↔ c ∈ D.pow (j - i) :=
  ⟨fun h => by simpa using D.mul_mem (m := j - i) (D.zpow_mem (-i)) h, fun h => D.mul_mem (D.zpow_mem i) h⟩

theorem bounded_conj : D.Bounded 0 ((D.scale d)⁻¹ * g * D.scale d) ↔ ∀ a b, g a b ∈ D.pow (d a - d b) := by
  simp only [Bounded, scale_apply, zpow_mul_mem]; simp

theorem within_scale : D.Within 1 (D.scale (G.depth b)) := by
  constructor <;> intro i j <;> simp only [scale, ← map_inv, coe_diagGL, diagonal_apply, Pi.inv_apply, ← _root_.zpow_neg] <;> split_ifs <;>
    first | exact zero_mem _ | exact D.pow_anti (by rw [depth]; omega) (D.zpow_mem _)

def num (l : ℕ) (g : GL n L) : Matrix n n Δ := g.1.map fun c => Function.invFun (algebraMap Δ L) (D.τ.1 ^ l * c)

variable {D} {l l' : ℕ}

theorem map_num (h : D.Bounded l g) : (D.num l g).map (algebraMap Δ L) = D.τ.1 ^ l • g.1 := Matrix.ext fun a b =>
  Function.invFun_eq (by simpa using D.mem_pow.1 (D.mul_mem (m := 0) (D.zpow_mem l) (h a b)))

theorem num_mul (h : D.Within l g) : D.num l g * D.num l g⁻¹ = D.t ^ (2 * l) • 1 := Matrix.map_injective D.injective <| by
  simp [-coe_units_inv, Matrix.map_mul, map_num h.1, map_num h.2, Matrix.map_smul', D.map_t, smul_smul, two_mul, pow_add]

theorem exists_integral (h : D.Bounded 0 g) (one : g.1.det = 1) : ∃ A : GL n Δ, A.map (algebraMap Δ L) = g := by
  have := map_num h
  rw [pow_zero, one_smul] at this
  exact ⟨SpecialLinearGroup.toGL ⟨D.num 0 g, D.injective (by simp [RingHom.map_det, this, one])⟩, Units.ext this⟩

theorem within_integral (A : GL n Δ) : D.Within 0 (A.map (algebraMap Δ L)) := ⟨fun _ _ => D.map_mem _, fun _ _ => D.map_mem _⟩

variable (D)

include D in
theorem gl_injective : Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap Δ L)) := Units.map_injective (Matrix.map_injective D.injective)

def act (g : GL n L) : GL n Δ := Function.invFun (GeneralLinearGroup.map (algebraMap Δ L)) ((D.scale d)⁻¹ * g * D.scale d)

theorem Hom.scale {D : Disc Δ L} {D' : Disc Δ' L'} {f φ} (M : D.Hom D' f φ) : GeneralLinearGroup.map φ (D.scale d) = D'.scale d := by
  ext; simp [Disc.scale, coe_diagGL, diagonal_apply, apply_ite φ, M.maps.zpow]

end Disc

def Keeps : Prop := ∀ g ∈ G.I D, ∀ a b, g a b ∈ D.pow (d a - d b)

theorem mem_I_depth : g ∈ G.I D ↔ g ∈ G.scheme L ∧ ∀ a b, g a b ∈ D.pow (G.depth b a) := G.mem_group (by simpa [Disc.gauge] using D.one_mem)

theorem keeps_depth : G.Keeps D (G.depth b) := fun _ m i j => D.pow_anti (by simp only [depth, sub_dotProduct]; omega) (((G.mem_I_depth D).1 m).2 i j)

theorem mem_I_of_keeps (m : g ∈ G.scheme L) (h : ∀ b i j, g i j ∈ D.pow (G.depth b i - G.depth b j)) : g ∈ G.I D :=
  (G.mem_I_depth D).2 ⟨m, fun a b => by simpa [show G.depth b b = 0 by simp [depth]] using h b a b⟩

theorem keeps_wall : G.Keeps D (G.wall b s) := fun _ m i j => D.pow_anti
  (sub_le_iff_le_add.2 (le_of_eq_of_le (by simp [wall]) (Int.ceil_add_le (s.point (G.wt i - G.wt j)) _)))
  (((G.mem_group (by simpa [Disc.ge, Disc.gauge] using D.one_mem)).1 (G.I_le_parahoric D s m)).2 i j)

theorem scale_wall_conj_affineRootSL2 (m) : (D.scale (G.wall b s))⁻¹ * G.affineRootSL2 D s.aff m * D.scale (G.wall b s) = .map (algebraMap Δ L) (G.sl s.aff.root m) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, map_sl]
  refine (Triple.diag_mul_sl _ (fun a a' ne => ?_) (fun a a' ne => ?_) _).symm
  · rw [G.wall_add b s (a' := a') (i := 1) (by simp [← G.wt_E _ a a' ne])]; group
  · rw [G.wall_add b s (a' := a') (i := -1) (by rw [neg_one_smul, ← (G.isTriple _).f.int a a' ne]; simp)]; group

variable {G D d}

theorem Keeps.map_act (k : G.Keeps D d) (m : g ∈ G.I D) : (D.act d g).map (algebraMap Δ L) = (D.scale d)⁻¹ * g * D.scale d :=
  Function.invFun_eq (D.exists_integral ((D.bounded_conj d).2 (k g m)) ((det_units_conj' ..).trans (G.det_eq_one m.1)))

theorem Disc.Hom.act {D' : Disc Δ' L'} {f φ} (M : D.Hom D' f φ) (m : g ∈ G.I D) : (D.act (G.depth b) g).map f = D'.act (G.depth b) (g.map φ) :=
  D'.gl_injective (by rw [← M.integral, (G.keeps_depth D b).map_act m, (G.keeps_depth D' b).map_act (M.maps.mem_group G m)]; simp [M.scale])

theorem Keeps.triangular (k : G.Keeps D d) {ρ : Δ →+* R} {z} (p : G.HasTorus D ρ g z) (t : ρ D.t = 0) {a b}
    (l : toLex (d a, G.wt a ⬝ᵥ C.reg) ≤ toLex (d b, G.wt b ⬝ᵥ C.reg)) : ρ (D.act d g a b) = (1 : Matrix n n R) a b * char (G.wt b) z := by
  have e : algebraMap Δ L (D.act d g a b) = _ := congr($(k.map_act p.mem) a b).trans (D.scale_apply ..)
  obtain ⟨u, m, y, rfl, h⟩ := p
  obtain rfl := funext h
  suffices D.t ^ 1 ∣ D.act d (u * G.affTorus D y) a b - (1 : Matrix n n Δ) a b * char (G.wt b) y by
    simpa [t, sub_eq_zero, one_apply, apply_ite ρ, ← map_char] using map_dvd ρ this
  rw [← D.map_mem_iff, map_sub, e]
  simp only [Prod.Lex.toLex_le_toLex] at l
  convert D.mul_mem (m := (1 : ℕ)) (D.mul_mem (m := 1) (D.zpow_mem (d b - d a)) (m.2 a b) (by simp only [sub_dotProduct]; omega)) (D.map_mem (char (G.wt b) y).1) using 1
  by_cases c : a = b <;> simp [c, one_apply, affTorus_eq, coe_torus, ← map_char, sub_mul, mul_assoc]

theorem prod_char (z : ι → Rˣ) (d : n → ℤ) (c : ℤ) : ∏ a, char (G.wt a) z ^ (c + d a) = char (∑ a, d a • G.wt a) z := by
  have : ∑ a, G.wt a = 0 := funext fun i => by simpa using G.sum_wt (Pi.single i 1)
  have e : ∑ a, d a • G.wt a = ∑ a, (c + d a) • G.wt a := by simp only [add_smul, sum_add_distrib, ← smul_sum, this, smul_zero, zero_add]
  exact e ▸ ((map_sum (charHom z) _ _).trans (sum_congr rfl fun _ _ => map_zsmul ..)).symm

end ArthurParameters.Chevalley
