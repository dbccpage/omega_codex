import Gln.GaussianModel.Arakelov.Transfer.TruncatedSeries

noncomputable section
namespace Arakelov.Transfer
open MvPolynomial Filter
open Function hiding eval graph
open GaussianVarieties.Transfer (box mem_box box_mono)
open Fintype (card)
open scoped Polynomial
variable {k σ ν : Type} [Field k] [Fintype σ] [DecidableEq σ] [Fintype ν] {b b' : σ → ℕ} {n : ℕ}

instance instFiniteSubtypeMvPolynomialMemSubmoduleBox : Module.Finite k (box k b) :=
  Submodule.finiteDimensional_of_le ((box_mono fun j => Finset.single_le_sum (f := b) (s := .univ) (by simp) (by simp)).trans range_cube.ge)

theorem dim_box : dim (box k b) = ∏ j, (b j : ℝ) := by
  rw [dim, box, Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_congr (β := ∀ j, Fin (b j))
    ⟨fun m j => ⟨m.1 j, m.2 j⟩, fun p => ⟨Finsupp.equivFunOnFinite.symm (p ·), fun j => (p j).2⟩, fun _ => by simp, fun _ => rfl⟩]
  simp

theorem dim_map_sub {E E' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] {Y Z : Submodule k E} [Module.Finite k Z] (l : Y ≤ Z) (f : E →ₗ[k] E') :
    dim (Z.map f) - dim (Y.map f) ≤ dim Z - dim Y := by
  have := Submodule.finiteDimensional_of_le l
  linarith [dim_map_add Y f, dim_map_add Z f, dim_mono (inf_le_inf_right f.ker l)]

variable (k σ ν) in
abbrev Germ := MvPowerSeries σ (ν → k)

def plain : MvPolynomial σ k →ₐ[k] Germ k σ ν := (series k).comp (mapAlgHom (Algebra.ofId ..))
@[simp] theorem coeff_plain (G : MvPolynomial σ k) (m) (v : ν) : (plain G).coeff m v = G.coeff m := by simp [plain, coeff_map]
@[simp] theorem plain_X (j : σ) : plain (k := k) (ν := ν) (X j) = .X j := by simp [plain, series]

variable (k σ ν) in
structure Fibre where
  y : Germ k σ ν
  distinct : Injective y.constantCoeff
  integral : ∃ p : Fin (card ν) → MvPolynomial σ k, ∑ j, plain (p j) * y ^ j.1 = y ^ card ν

namespace Fibre
variable (Φ : Fibre k σ ν) {f g : Germ k σ ν}

def frame : (Fin (card ν) → MvPolynomial σ k) →ₗ[k] Germ k σ ν := ∑ j, .mulRight k (Φ.y ^ j.1) ∘ₗ plain.toLinearMap ∘ₗ .proj j
theorem frame_apply (p) : Φ.frame p = ∑ j, plain (p j) * Φ.y ^ j.1 := by simp [frame]
theorem frame_smul (G : MvPolynomial σ k) (p) : Φ.frame (G • p) = plain G * Φ.frame p := by simp [frame_apply, Finset.mul_sum, mul_assoc]
theorem frame_single (j G) : Φ.frame (Pi.single j G) = plain G * Φ.y ^ j.1 := by rw [frame_apply, Fintype.sum_eq_single j] <;> simp +contextual

theorem pow_mem (n : ℕ) : Φ.y ^ n ∈ Φ.frame.range := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain l | l := lt_or_ge n (card ν)
  · exact ⟨Pi.single ⟨n, l⟩ 1, by simp [frame_single]⟩
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  obtain ⟨p, e⟩ := Φ.integral
  rw [pow_add, ← e, Finset.sum_mul]
  exact sum_mem fun j _ => (ih (j + n) (by simp)).elim fun q e => ⟨p j • q, by rw [frame_smul, e, pow_add, mul_assoc]⟩

def order : Subalgebra k (Germ k σ ν) := Φ.frame.range.toSubalgebra (Φ.pow_mem 0) <| by
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  rw [frame_apply, frame_apply, Finset.sum_mul_sum]
  exact sum_mem fun i _ => sum_mem fun j _ => (Φ.pow_mem (i + j)).elim fun r e => ⟨(p i * q j) • r, by rw [frame_smul, e, map_mul]; ring⟩

theorem plain_mem (G) : plain G ∈ Φ.order := (Φ.pow_mem 0).elim fun p e => ⟨G • p, by simp [frame_smul, e]⟩

def regular : Subalgebra k (Germ k σ ν) where
  carrier := {g | ∃ h ∈ Φ.order, IsUnit h ∧ h * g ∈ Φ.order}
  algebraMap_mem' _ := ⟨1, by simp⟩
  mul_mem' := fun ⟨h, a, u, b⟩ ⟨h', a', u', b'⟩ => ⟨_, mul_mem a a', u.mul u', mul_mul_mul_comm h .. ▸ mul_mem b b'⟩
  add_mem' := fun ⟨h, a, u, b⟩ ⟨h', a', u', b'⟩ => ⟨_, mul_mem a a', u.mul u', by convert add_mem (mul_mem b a') (mul_mem a b') using 1; ring⟩

theorem order_le : Φ.order ≤ Φ.regular := fun _ m => ⟨1, by simpa⟩
theorem inv_mem (m : g ∈ Φ.regular) (e : g * f = 1) : f ∈ Φ.regular := m.elim fun h ⟨a, u, b⟩ => ⟨_, b, u.mul (.of_mul_eq_one _ e), by rwa [mul_assoc, e, mul_one]⟩

def cell (b : σ → ℕ) : Submodule k (Germ k σ ν) := (Submodule.pi .univ fun _ => box k b).map Φ.frame

instance {ι : Type} [Finite ι] : Module.Finite k (Submodule.pi .univ fun _ : ι => box k b) := .of_fg (Submodule.fg_pi fun _ => .of_finite)
instance : Module.Finite k (Φ.cell b) := by unfold cell; infer_instance

theorem cell_mono (l : ∀ j, b j ≤ b' j) : Φ.cell b ≤ Φ.cell b' := Submodule.map_mono (Submodule.pi_mono fun _ _ => box_mono l)

theorem dim_cell (l : ∀ j, b j ≤ b' j) : dim (Φ.cell b') - dim (Φ.cell b) ≤ card ν * (∏ j, (b' j : ℝ) - ∏ j, (b j : ℝ)) :=
  (dim_map_sub (Submodule.pi_mono fun _ _ => box_mono l) _).trans (by simp [dim_pi, dim_box, mul_sub])

theorem eventually_mul (m : g ∈ Φ.order) : ∀ᶠ c in atTop, ∀ n b, ∀ f ∈ Φ.cell b, f * g ^ n ∈ Φ.cell (b · + c * n) := by
  choose q e using fun j : Fin (card ν) => (Φ.order.mul_mem (Φ.pow_mem j) m : _ ∈ Φ.frame.range)
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => eventually_ge_atTop (q j i).totalDegree] with c le n b f m
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨p, m, h⟩ := ih
    rw [pow_succ, ← mul_assoc, ← h, frame_apply, Finset.sum_mul]
    refine sum_mem fun j _ => ⟨p j • q j, fun i _ => ?_, by rw [frame_smul, e, mul_assoc]⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (p j)]
    exact mul_mem_box (m j trivial) fun l _ => by linarith [degreeOf_le_totalDegree (q j i) l, le j i]

theorem exists_hull (m : g ∈ Φ.regular) : ∃ c, ∀ n b, ∃ Z : Submodule k (Germ k σ ν), Module.Finite k Z ∧
    dim Z = dim (Φ.cell (b · + c * n)) ∧ ∀ j ≤ n, ∀ f ∈ Φ.cell b, f * g ^ j ∈ Z := by
  obtain ⟨_, x, ⟨h, rfl⟩, y⟩ := m
  obtain ⟨c, x, y⟩ := ((Φ.eventually_mul x).and (Φ.eventually_mul y)).exists
  refine ⟨c, fun n b => ⟨(Φ.cell (b · + c * n)).map (.mulRight k (h ^ n)⁻¹.1), inferInstance, dim_map _ fun _ _ => (Units.mul_left_eq_zero _).1, fun j l f m => ?_⟩⟩
  obtain ⟨i, rfl⟩ := exists_add_of_le l
  exact ⟨_, Φ.cell_mono (fun _ => by linarith) (x i _ _ (y j b f m)), (Units.mul_inv_eq_iff_eq_mul _).2 (by simp; ring)⟩

theorem eq_zero_of_dvd {m : ℕ} {F : (Jet (ν → k) σ m)[X]} (b : F ∈ polyDegreeLTCoeffIn ((cut k m).comp plain).toLinearMap.range (card ν * n))
    (d : (.X - .C (cut k m Φ.y)) ^ n ∣ F) : F = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ν → Jet (ν → k) σ m →+* Jet k σ m, ∀ v f, φ v (cut k m f) = cut k m (f.map (Pi.evalRingHom _ v)) :=
    ⟨fun v => Ideal.quotientMap _ (MvPowerSeries.map (Pi.evalRingHom _ v)) fun f h e l => congr($(h e l) v), fun _ _ => rfl⟩
  choose G e using (mem_polyDegreeLTCoeffIn.1 b).2
  replace e (j) : cut k m (plain (G j)) = F.coeff j := e j
  have coeff (v j) : (F.map (φ v)).coeff j = cut k m (series k (G j)) := by rw [Polynomial.coeff_map, ← e, hφ]; congr 1
  suffices ∀ v, F.map (φ v) = 0 from Polynomial.ext fun j => (e j).symm.trans <| cut_eq_zero.2 fun p l => funext fun v => by
    simpa using cut_eq_zero.1 ((coeff v j).symm.trans congr(($(this v)).coeff j)) p l
  intro v
  nontriviality (Jet k σ m)
  by_contra z
  refine (Polynomial.monic_prod_of_monic .univ _ fun v _ => monic_pow (φ v (cut k m Φ.y)) n).not_dvd_of_natDegree_lt z ?_ (Fintype.prod_dvd_of_coprime (fun a b ne => ?_) fun a => ?_)
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_pow .., Polynomial.natDegree_lt_iff_degree_lt z]
    simpa using Polynomial.degree_map_le.trans_lt (mem_coeffSubspace_top.1 (polyDegreeLTCoeffIn_mono le_top le_rfl b))
  · refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_).pow
    rw [hφ, hφ, ← map_sub]
    exact .map _ (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simpa [sub_eq_zero] using Φ.distinct.ne ne))
  · rw [show F.map (φ v) = F.map (φ a) from Polynomial.ext fun _ => by rw [coeff, coeff]]; simpa using Polynomial.map_dvd (φ a) d

end Fibre
end Arakelov.Transfer
