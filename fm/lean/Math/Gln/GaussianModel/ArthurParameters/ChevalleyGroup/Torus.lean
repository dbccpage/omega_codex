import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RootSystem
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.IntegralSL2Representation

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (μ μ' ν : ι → ℤ) (z : ι → Rˣ) (f : R →+* S) (w : C.Weyl) (i : ι)

theorem coe_map (g : GL n R) : (GeneralLinearGroup.map f g).1 = g.1.map f := rfl

theorem map_injective' {f : R →+* S} (h : Function.Injective f) : Function.Injective (GeneralLinearGroup.map (n := n) f) :=
  fun _ _ e => Units.ext (map_injective h congr(($e).1))

def char : (ι → Rˣ) →* Rˣ := MonoidHom.mk' (fun z => ∏ i, z i ^ μ i) (by simp [mul_zpow, Finset.prod_mul_distrib])

@[simp] theorem char_zero : char 0 z = 1 := by simp [char]
theorem char_add : char (μ + μ') z = char μ z * char μ' z := by simp [char, _root_.zpow_add, Finset.prod_mul_distrib]
@[simp] theorem char_neg : char (-μ) z = (char μ z)⁻¹ := by simp [char]
@[simp] theorem char_single : char (Pi.single i 1) z = z i := by simp [char, Pi.single_apply]
theorem map_char : Units.map (f : R →* S) (char μ z) = char μ fun i => Units.map (f : R →* S) (z i) := by simp [char]

def charHom : (ι → ℤ) →+ Additive Rˣ := .mk' (fun μ => .ofMul (char μ z)) fun μ μ' => char_add μ μ' z

theorem char_eq (φ : (ι → ℤ) →+ Additive Rˣ) : char μ (fun i => (φ (Pi.single i 1)).toMul) = (φ μ).toMul := by
  conv_rhs => rw [pi_eq_sum_univ' μ, map_sum]
  simp only [map_zsmul]; rfl

@[simp] theorem char_zpow (z : Rˣ) : char μ (fun i => z ^ ν i) = z ^ (μ ⬝ᵥ ν) := by
  simpa using char_eq μ (.mk' (fun μ => .ofMul (z ^ (μ ⬝ᵥ ν))) (by simp [_root_.zpow_add]))

def weylAct : ι → Rˣ := fun i => char (w⁻¹.wt (Pi.single i 1)) z

@[simp] theorem char_weylAct : char μ (weylAct z w) = char (w⁻¹.wt μ) z := char_eq μ ((charHom z).comp w⁻¹.wt.toAddMonoidHom)

def torus : (ι → Rˣ) →* GL n R := diagGL.comp (MonoidHom.pi fun a => char (G.wt a))

theorem coe_torus : (G.torus z).1 = diagonal fun a => (char (G.wt a) z).1 := rfl
theorem coe_cochar (z : Rˣ) : (G.cochar ν z).1 = diagonal fun a => (z ^ (G.wt a ⬝ᵥ ν)).1 := rfl

theorem mem_of_wt (H : AddSubgroup (ι → ℤ)) (h : ∀ a, G.wt a ∈ H) (μ) : μ ∈ H :=
  (G.span_wt ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h) : ⊤ ≤ H.toIntSubmodule) trivial

variable {z} in
theorem char_mem (H : Subgroup Rˣ) (h : ∀ a, char (G.wt a) z ∈ H) (μ) : char μ z ∈ H := G.mem_of_wt (H.toAddSubgroup.comap (charHom z)) h μ

theorem torus_injective : Function.Injective (G.torus (R := R)) := (injective_iff_map_eq_one _).2 fun z e => funext fun i => by
  simpa using G.char_mem (z := z) ⊥ (fun a => by simpa [coe_torus] using congr(($e).1 a a)) (Pi.single i 1)

theorem cochar_eq (z : Rˣ) : G.cochar ν z = G.torus fun i => z ^ ν i := Units.ext (by simp only [coe_torus, coe_cochar, char_zpow])
@[simp] theorem cochar_zero (z : Rˣ) : G.cochar 0 z = 1 := Units.ext (by simp [coe_cochar])
theorem cochar_add (ν' z) : G.cochar (R := R) (ν + ν') z = G.cochar ν z * G.cochar ν' z := Units.ext (by simp [coe_cochar, _root_.zpow_add])
theorem cochar_neg (z : Rˣ) : G.cochar (-ν) z = (G.cochar ν z)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← cochar_add])

theorem map_torus (f : R →+* S) (z) : GeneralLinearGroup.map f (G.torus z) = G.torus fun i => Units.map f (z i) :=
  Units.ext (by simp [coe_map, coe_torus, ← map_char])

theorem map_cochar (z) : GeneralLinearGroup.map f (G.cochar ν z) = G.cochar ν (Units.map f z) := by simp [cochar_eq, map_torus]

def Moves (g : GL n R) : Prop := ∀ a b, g a b ≠ 0 → G.wt a = w.wt (G.wt b)

theorem moves_one : G.Moves 1 (1 : GL n R) := fun a b ne => sub_eq_zero.1 (Homog.diagonal (d := G.wt) _ a b ne)

namespace Moves
variable {G w} {g g' : GL n R} (h : G.Moves w g)
include h

theorem mul {v} (k : G.Moves v g') : G.Moves (w * v) (g * g') := fun a b ne => by
  obtain ⟨c, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [h a c (left_ne_zero_of_mul ne), k c b (right_ne_zero_of_mul ne)]; rfl

theorem mul_diagonal (φ : (ι → ℤ) → R) : g.1 * diagonal (fun a => φ (w.wt (G.wt a))) = diagonal (fun a => φ (G.wt a)) * g.1 := by
  ext a b
  by_cases e : g a b = 0
  · simp [e]
  · simp [h a b e, mul_comm]

theorem mul_torus : g * G.torus z = G.torus (weylAct z w) * g :=
  Units.ext (by simpa [coe_torus] using h.mul_diagonal fun μ => char μ (weylAct z w))

theorem torus_mul : G.torus z * g = g * G.torus (weylAct z w⁻¹) :=
  Units.ext (by simpa [coe_torus] using (h.mul_diagonal fun μ => char μ z).symm)

theorem mul_cochar (z : Rˣ) : g * G.cochar ν z = G.cochar (w.co ν) z * g :=
  Units.ext (by simpa [coe_cochar] using h.mul_diagonal fun μ => (z ^ (μ ⬝ᵥ w.co ν)).1)

theorem conj (k : G.Moves w⁻¹ g') {μ} {X : Matrix n n R} (p : Homog G.wt μ X) : Homog G.wt (w.wt μ) (g.1 * X * g'.1) := fun a b ne => by
  obtain ⟨c, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨d, -, ne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul ne)
  simp [h a d (left_ne_zero_of_mul ne'), ← p d c (right_ne_zero_of_mul ne'), k c b (right_ne_zero_of_mul ne)]
end Moves

theorem homog_e : Homog G.wt (C.A i) (G.e i) := fun a b ne => by simp [G.wt_e i a b ne]
theorem homog_f : Homog G.wt (-C.A i) (G.f i) := fun a b ne => by simp [G.wt_f i a b ne]

def simpleTriple : Triple n where
  h a := G.wt a i
  e := G.e i
  f := G.f i
  wt_e a b ne := by simp [G.wt_e i a b ne]
  wt_f a b ne := by simp [G.wt_f i a b ne]
  lie := by simp [G.lie]
  dvd_e := G.dvd_e i
  dvd_f := G.dvd_f i

def N : GL n R := (G.simpleTriple i).w

theorem moves_N : G.Moves (C.s i) (G.N i : GL n R) := fun a b ne => by
  let d (a : n) := (2 : ℤ) • G.wt a - G.wt a i • C.A i
  have e : Homog d 0 (G.e i) := fun a b ne => by simp [d, G.wt_e i a b ne]; module
  have f : Homog d 0 (G.f i) := fun a b ne => by simp [d, G.wt_f i a b ne]; module
  have p := ((e.exp 1).mul (f.exp (-1))).mul (e.exp 1) a b ne
  have q : G.wt a i = -G.wt b i := (G.simpleTriple i).h_w ne
  ext j
  have := congr_fun p j
  simp [d, q, Root.refl_wt] at this ⊢
  linarith

theorem moves_N_inv : G.Moves (C.s i)⁻¹ (G.N i : GL n R)⁻¹ := by
  have : (SL2.weyl : SL(2, R))⁻¹ = SL2.weyl * SL2.weyl * SL2.weyl := by apply SL2.ext <;> simp
  simpa [N, ← Triple.sl_weyl, ← map_inv, this] using ((G.moves_N (R := R) i).mul (G.moves_N i)).mul (G.moves_N i)

def symm : Chevalley C n where
  wt := -G.wt
  span_wt := by rw [← Set.neg_range', Submodule.span_neg, G.span_wt]
  e := G.f
  f := G.e
  wt_e i a b ne := by simp [G.wt_f i a b ne]; abel
  wt_f i a b ne := by simp [G.wt_e i a b ne]; abel
  lie i j := by rw [← neg_sub, G.lie]; by_cases h : i = j <;> simp [h, eq_comm]
  dvd_e := G.dvd_f
  dvd_f := G.dvd_e
  exists_form := let ⟨B, p, h⟩ := G.exists_form; ⟨B, p, fun i => by simpa [p.isHermitian.isSymm.eq] using congr($(h i)ᵀ).symm⟩

@[simp] theorem symm_symm : G.symm.symm = G := by simp [symm]

end ArthurParameters.Chevalley
