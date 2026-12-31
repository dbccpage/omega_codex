import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.FoxCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
noncomputable section
open Filter Topology Matrix
namespace ArtinSoluble.L.Crys.Site.Loc
open Chars FoxCalculus₃
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ₀ : S.X} {n m : ℕ}
local notation "𝗋" => IsJet.r (C := C) (A := A)

scoped instance compactH (u : S.ι) : CompactSpace (S.H u) := isCompact_iff_compactSpace.1 (S.K u).fixingSubgroup_isClosed.isCompact

theorem hol_int {u} {V : Type} [NormedAddCommGroup V] [NormedSpace C V] [FiniteDimensional C V] (μ : Meas p C (S.H u)) {f : S.H u → V} (c : Continuous f) :
    Hol fun χ : S.X => μ.int fun g => (χ (S.π u g) : C) • f g := fun U hU => UnifLim.approx (.of_approx 1 fun ε h => by
  obtain ⟨a, ha⟩ := μ.approx (f := fun (χ : U) g => (χ.1 (S.π u g) : C) • f g) (fun g => Metric.equicontinuousAt_iff_right.2 fun ε h => by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos h) ‖f g‖
    filter_upwards [Metric.continuous_iff'.1 c g _ (half_pos h),
      (((map_continuous (S.π u)).mul_const (S.π u g)⁻¹).tendsto' g 1 (mul_inv_cancel _)).eventually (hU.equi δ d)] with x a b χ
    refine (dist_triangle_left _ _ ((χ.1 (S.π u x) : C) • f g)).trans_lt ((add_lt_add (lt_of_le_of_lt ?_ l) ?_).trans_eq (add_halves ε))
    · rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]; gcongr
      simpa [sub_mul] using norm_mul_le_of_le (b χ χ.2) (norm_eq_one χ.1 (S.π u g)).le
    · rwa [dist_smul₀, norm_eq_one, one_mul, dist_comm]) (fun g => ⟨‖f g‖, fun χ => by rw [norm_smul, norm_eq_one, one_mul]⟩) h
  refine ⟨fun χ => ∑ g ∈ a.coeff.support, (χ (S.π u g) : C) • a.coeff g • f g,
    (Hol.sum _ (fun g _ => (Hol.apply _).smul (.const _)) U hU).unif, fun χ m => ?_⟩
  simpa only [pair, smul_comm (a.coeff _) (_ : C), one_mul] using ha ⟨χ, m⟩)

variable (S) in
theorem eps_eq (u g) : (S.eps (S.π u g) : C) = algebraMap ℚ_[p] C (FoxCalculus₃.eps g) := (S.eps_eq u g).trans (congrFun ((Padic.denseRange_ratCast p).equalizer
  ((continuous_algebraMap (PadicAlgCl p) C).comp (continuous_algebraMap ℚ_[p] _)) (continuous_algebraMap ℚ_[p] C) (funext fun q => by simp)) _)

variable (S) in
theorem pres' (u) (F : Type) [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F] :
    Nonempty (FoxCalculus₃.Pres p (2 * S.a u) fun g : S.H u => algebraMap ℚ_[p] F (FoxCalculus₃.eps g)) := by
  rw [← S.degree, IntermediateField.finrank_eq_fixingSubgroup_index]; exact nonempty_pres F (S.K u).fixingSubgroup_isOpen

variable (S) in
theorem pres (u) : Nonempty (FoxCalculus₃.Pres p (2 * S.a u) fun g => (S.eps (S.π u g) : C)) := by simpa only [eps_eq] using pres' S u C

theorem isChar (u) (χ : S.X) : IsChar p fun g => (χ (S.π u g) : C) := ⟨by simp, (continuous_val χ).comp (S.π u).continuous, fun g =>
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε h => by
    obtain ⟨r, -, r1, m⟩ := exists_ball χ
    exact (eventually_pow_mem_ball p C .univ r1 h).mono fun k h => by simpa [dist_eq_norm] using h χ m (S.π u g) trivial⟩

def tw (b : S.β) (χ : S.X) (g : S.H b.1) : A := (χ (S.π b.1 g) : C) • (S.ψ b g : A)
def tw₀ (b : S.β) (χ : S.X) (g : S.H b.1) : C := χ (S.π b.1 g) * S.ψ₀ b g

@[simp] theorem r_tw (b : S.β) (χ g) : 𝗋 (tw b χ g) = tw₀ b χ g := map_smul 𝗋 _ _

theorem isChar₀ (b : S.β) (χ) : IsChar p (tw₀ b χ) := (S.toral b).elim fun η h => by
  unfold tw₀ ψ₀; simp only [h]; exact isChar b.1 (χ * η)

theorem isChar_tw (b : S.β) (χ) : IsChar p (tw b χ) := by
  refine ⟨fun _ _ => by simp only [tw, map_mul, Units.val_mul, smul_mul_smul_comm], (isChar b.1 χ).cont.smul (Units.continuous_val.comp (S.ψ b).continuous), fun g => ?_⟩
  have := S.charZero
  have ne : S.ψ₀ b g ≠ 0 := ((S.ψ b g).isUnit.map 𝗋).ne_zero
  obtain ⟨x, ⟨N, hN⟩, e⟩ : ∃ x : A, IsNilpotent x ∧ S.ψ₀ b g • (x + 1) = S.ψ b g :=
    ⟨(S.ψ₀ b g)⁻¹ • (S.ψ b g : A) - 1, IsJet.nil (C := C) _ (by rw [map_sub, map_one, map_smul, sub_eq_zero]; exact inv_mul_cancel₀ ne), by simp [ne]⟩
  obtain ⟨f, c, hf⟩ : ∃ f : C → A, Continuous f ∧ ∀ m : ℕ, f m = (x + 1) ^ m := by
    refine ⟨fun z => ∑ j ∈ .range N, ((descPochhammer C j).eval z / j.factorial) • x ^ j, by fun_prop, fun m => ?_⟩
    simp only [← Nat.cast_choose_eq_descPochhammer_div, add_pow]
    exact Finset.sum_congr_of_eq_on_inter (fun j _ h => by simp [Nat.choose_eq_zero_of_lt (show m < j by simpa using h)])
      (fun j _ h => by simp [pow_eq_zero_of_le (show N ≤ j by simpa using h) hN]) fun j _ _ => by simp [Nat.cast_smul_eq_nsmul, mul_comm]
  rw [← one_smul C (1 : A)]
  refine (((isChar₀ b χ).lim g).smul ((c.tendsto' 0 1 (by simpa using hf 0)).comp (tendsto_p p C))).congr fun k => ?_
  rw [Function.comp, hf, tw, tw₀, mul_smul, ψ₀, map_pow (S.ψ b), Units.val_pow_eq_pow_val, map_pow 𝗋, ← smul_pow]; exact congrArg (_ • · ^ _) e

theorem r_int (b : S.β) (μ : Meas p C (S.H b.1)) (χ) : 𝗋 (μ.int (tw b χ)) = μ.int (tw₀ b χ) :=
  (μ.map (isChar_tw b χ).cont (𝗋).toLinearMap).symm.trans (congrArg _ (funext (r_tw b χ)))

theorem base_ne (h : χ₀ ∈ S.clean) (b : S.β) : tw₀ b χ₀ (S.base b.1) - 1 ≠ 0 :=
  sub_ne_zero.2 fun e => S.base_ne χ₀ h b ((congrArg IsOfFinOrder e).mpr .one)

variable {P : BallNeighbourhood χ₀}

theorem reg_int (b : S.β) (μ : Meas p C (S.H b.1)) : P.Reg fun χ => μ.int (tw b χ) := .of_hol (hol_int μ (Units.continuous_val.comp (S.ψ b).continuous))

theorem reg_dot {R : Type} [NormedCommRing R] [NormedAlgebra C R] {a y : S.X → Fin n → R} (h : ∀ i, P.Reg (a · i)) (k : ∀ i, P.Reg (y · i)) :
    P.Reg fun χ => a χ ⬝ᵥ y χ := .sum _ fun i _ => (h i).mul (k i)

theorem reg_inverse {f : S.X → A} (h : P.Reg f) (ne : 𝗋 (f χ₀) ≠ 0) : P.Reg (fun χ => Ring.inverse (f χ)) ∧ ∀ᶠ χ in P.ballZariskiNhds, Ring.inverse (f χ) * f χ = 1 := by
  have := IsNoetherianRing.of_finite C A
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have r : P.Reg fun χ => 𝗋 (f χ) := reg_linear h (𝗋).toLinearMap
  obtain ⟨g, k, e⟩ : ∃ g : S.X → A, P.Reg g ∧ ∀ᶠ χ in P.ballZariskiNhds, f χ * g χ = 1 := by
    refine ⟨fun χ => (𝗋 (f χ))⁻¹ • ∑ j ∈ .range N, (1 - (𝗋 (f χ))⁻¹ • f χ) ^ j,
      (r.inv ne).smul (.sum _ fun j _ => (P.regularFunctions₂ A).pow_mem ((BallNeighbourhood.Reg.const 1).sub ((r.inv ne).smul h)) j), (r.ne ne).mono fun χ ne => ?_⟩
    rw [mul_smul_comm, ← smul_mul_assoc]; nth_rw 1 [← sub_sub_cancel 1 (_ • f χ)]; rw [mul_neg_geom_sum, sub_eq_self]
    exact hN.le (Ideal.pow_mem_pow (mem_nilradical.2 (IsJet.nil (C := C) _ (by simp [ne]))) N)
  exact ⟨k.congr (e.mono fun _ e => (Ring.inverse_unit (.mkOfMulEqOne _ _ e)).symm), e.mono fun _ e => Ring.inverse_mul_cancel _ (.of_mul_eq_one _ e)⟩

variable (χ₀ m) in
def Free (Z : S.X → (Fin n → A) → Prop) (Z₀ : S.X → (Fin n → C) → Prop) : Prop := ∃ (g : Fin m → Fin n) (κ : Fin m → S.X → Fin n → A), ∀ P : BallNeighbourhood χ₀,
  (∀ k j, P.Reg (κ k · j)) ∧ ∀ᶠ χ in P.ballZariskiNhds, (∀ k, Z χ (κ k χ)) ∧ (∀ l k, κ k χ (g l) = if l = k then 1 else 0) ∧
    (∀ c, Z χ c → c = ∑ k, c (g k) • κ k χ) ∧ ∀ c, Z₀ χ c → c = ∑ k, c (g k) • red C (κ k χ)

theorem eliminate {R : Type} [CommRing R] {a c : Fin n → R} {κ : Fin (m + 1) → Fin n → R} {y : _ → R} {i u} (h : c = ∑ k, y k • κ k) (z : a ⬝ᵥ c = 0)
    (e : u * (a ⬝ᵥ κ i) = 1) : c = ∑ k, y (i.succAbove k) • (κ (i.succAbove k) - (a ⬝ᵥ κ (i.succAbove k) * u) • κ i) := by
  subst h
  simp only [Fin.sum_univ_succAbove _ i, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at z
  simp only [Fin.sum_univ_succAbove _ i, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul]
  linear_combination (norm := module) (u * z - y i * e) • κ i

theorem r_dot (a y : Fin n → A) : 𝗋 (a ⬝ᵥ y) = red C a ⬝ᵥ red C y := by simp [dotProduct]

theorem Free.cut {Z Z₀} (h : Free χ₀ (m + 1) Z Z₀) (sub : ∀ χ x y (t : A), Z χ x → Z χ y → Z χ (x - t • y)) (a : S.X → Fin n → A)
    (ha : ∀ (P : BallNeighbourhood χ₀) j, P.Reg (a · j)) (c) (hc : Z₀ χ₀ c) (ne : red C (a χ₀) ⬝ᵥ c ≠ 0) :
    Free χ₀ m (fun χ c => Z χ c ∧ a χ ⬝ᵥ c = 0) fun χ c => Z₀ χ c ∧ red C (a χ) ⬝ᵥ c = 0 := by
  obtain ⟨g, κ, h⟩ := h
  obtain ⟨i, ne⟩ : ∃ i, 𝗋 (a χ₀ ⬝ᵥ κ i χ₀) ≠ 0 := by
    contrapose! ne; rw [(BallNeighbourhood.self (h Classical.ofNonempty).2).2.2.2 c hc]; simp [dotProduct_sum, ← r_dot, ne]
  refine ⟨g ∘ i.succAbove, fun k χ => κ (i.succAbove k) χ - (a χ ⬝ᵥ κ (i.succAbove k) χ * Ring.inverse (a χ ⬝ᵥ κ i χ)) • κ i χ, fun P => ?_⟩
  obtain ⟨r, h⟩ := h P
  obtain ⟨ri, e⟩ := reg_inverse (reg_dot (ha P) (r i)) ne
  refine ⟨fun k j => (r _ j).sub (((reg_dot (ha P) (r _)).mul ri).mul (r i j)), ?_⟩
  filter_upwards [h, e] with χ ⟨h1, h2, h3, h4⟩ e
  refine ⟨fun k => ⟨sub _ _ _ _ (h1 _) (h1 _), by simp [mul_assoc, e]⟩, by simp [h2], fun c h => eliminate (κ := (κ · χ)) (h3 c h.1) h.2 e, fun c h =>
    (eliminate (i := i) (u := 𝗋 (Ring.inverse (a χ ⬝ᵥ κ i χ))) (h4 c h.1) h.2 (by rw [← r_dot, ← map_mul, e, map_one])).trans (by ext; simp [r_dot])⟩

theorem red_rel (b : S.β) {ε : S.H b.1 → C} (D : FoxCalculus₃.Pres p n ε) (χ) : red C (D.rel (tw b χ)) = D.rel (tw₀ b χ) := funext fun _ => r_int b _ χ
theorem red_fox_twist (b : S.β) {ε : S.H b.1 → C} (D : FoxCalculus₃.Pres p n ε) (χ g) : red C (D.foxDerivative₃ (tw b χ) g) = D.foxDerivative₃ (tw₀ b χ) g := funext fun _ => r_int b _ χ

theorem basis (h : χ₀ ∈ S.clean) {b : S.β} (k : ∃ g, χ₀ (S.π b.1 g) * S.ψ₀ b g ≠ S.eps (S.π b.1 g)) : Nonempty (S.Basis b χ₀) := by
  obtain ⟨D⟩ := pres S b.1
  obtain ⟨c, ne⟩ := not_forall.1 (mt (dotProduct_eq_zero_iff.trans (D.rel_eq_zero (isChar₀ b χ₀))).1 (Function.ne_iff.2 k))
  have f : Free (n := 2 * S.a b.1 + 2) χ₀ (2 * S.a b.1 + 1 + 1) (fun _ _ => True) fun _ _ => True :=
    ⟨id, fun k _ l => if l = k then 1 else 0, fun P => ⟨fun _ _ => .const _, .of_forall fun χ => by simp [funext_iff]⟩⟩
  have cb := D.fox_dotProduct_of_cocycle (isChar₀ b χ₀) (isChar₀ b χ₀).cob
  obtain ⟨g, κ, H⟩ := (f.cut (by simp) (fun χ => D.rel (tw b χ)) (fun _ _ => reg_int b _) c trivial (by rwa [red_rel])).cut
    (by simp +contextual) (fun χ => D.foxDerivative₃ (tw b χ) (S.base b.1)) (fun _ _ => reg_int b _) ((tw₀ b χ₀ · - 1) ∘ D.x)
    ⟨trivial, by rw [red_rel, cb.1]⟩ (by rw [red_fox_twist, cb.2]; exact base_ne h b)
  simp only [true_and, red_rel, red_fox_twist] at H
  refine ⟨D.x ∘ g, fun k χ g => D.foxDerivative₃ (tw b χ) g ⬝ᵥ κ k χ, fun P k => ⟨fun g => reg_dot (fun _ => reg_int b _) ((H P).1 k), ?_⟩, fun P => ?_, fun P => ?_, fun P => ?_⟩ <;>
    filter_upwards [(H P).2] with χ ⟨h1, h2, h3, h4⟩
  · have := (D.cocycle_foxDerivative_dotProduct (isChar_tw b χ) (h1 k).1).1; exact ⟨this.1, (h1 k).2, this.2⟩
  · exact fun l k => ((D.cocycle_foxDerivative_dotProduct (isChar_tw b χ) (h1 k).1).2 _).trans (h2 l k)
  · refine fun c m => have e := D.fox_dotProduct_of_cocycle (isChar_tw b χ) ⟨m.1, m.2.2⟩; funext fun x => ?_
    rw [← e.2 x, h3 _ ⟨e.1, (e.2 _).trans m.2.1⟩]; simp [dotProduct_sum]
  · refine fun c m => have e := D.fox_dotProduct_of_cocycle (isChar₀ b χ) ⟨m.1, m.2.2⟩; funext fun x => ?_
    rw [← e.2 x, h4 _ ⟨e.1, (e.2 _).trans m.2.1⟩]; simp [dotProduct_sum, r_dot, red_fox_twist]

end ArtinSoluble.L.Crys.Site.Loc
