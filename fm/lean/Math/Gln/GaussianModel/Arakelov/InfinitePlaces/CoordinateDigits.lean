import Gln.GaussianModel.Arakelov.InfinitePlaces.RationalExpansion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch.Chart
open Matrix Filter GaussianVarieties Finset
open Arakelov.Transfer hiding value Chart
open Arakelov.Eigen (basis basis_mul)
open GaussianVarieties.Transfer (cube)
open Fintype (card)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Blocks} {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {d w n : ℕ} (C : Chart σ X) (B : Digit.Frame X d)

def inv := C.𝔣.exists_inverse.2.choose.submatrix id (Fintype.equivFin C.ν)
theorem inv_tame (a b) : C.inv a b ∈ tame Qbar σ := C.𝔣.exists_inverse.2.choose_spec.1 ..
theorem mul_inv : basis C.𝔣 1 * C.inv = 1 := by simp [basis, inv, ← submatrix_mul _ _ _ _ _ Function.bijective_id, C.𝔣.exists_inverse.2.choose_spec.2]
theorem inv_mul (z) : C.inv * basis C.𝔣 z = diagonal (branch · z) := by rw [← one_mul z, ← basis_mul, ← mul_assoc, mul_eq_one_comm.1 C.mul_inv]; simp

def coords : X.A →ₗ[Qbar] C.ν → MvPowerSeries σ Qbar := C.inv.vecMulLinear.restrictScalars _ ∘ₗ .pi (branch · |>.toLinearMap) ∘ₗ .mulLeft _ C.t ∘ₗ C.hom.toLinearMap
theorem coords_apply (f) : C.coords f = (branch · (C.t * C.hom f)) ᵥ* C.inv := rfl
def co (w) := jets w ∘ₗ C.coords
def times (w f) := toeplitz w (basis C.𝔣 (C.hom f)) * toeplitz w C.inv

theorem coords_basis (f z) : C.coords f ᵥ* basis C.𝔣 z = (branch · (z * C.t * C.hom f)) := by ext1; simp [coords_apply, inv_mul, vecMul_diagonal]; ring
theorem co_basis (f z) : C.co w f ᵥ* toeplitz w (basis C.𝔣 z) = jet w (z * C.t * C.hom f) := (jets_vecMul ..).trans (congrArg _ (C.coords_basis f z))
theorem co_times (f g) : C.co w f ᵥ* C.times w g = C.co w (f * g) := by
  simp only [co, times, LinearMap.comp_apply, ← vecMul_vecMul, jets_vecMul, coords_basis]; rw [coords_apply, map_mul C.hom, mul_rotate, mul_assoc]
theorem times_basis (f z) : C.times w f * toeplitz w (basis C.𝔣 z) = toeplitz w (basis C.𝔣 (z * C.hom f)) := by rw [times, toeplitz_mul, toeplitz_mul, mul_assoc, inv_mul, basis_mul, mul_comm]

theorem exists_polynomials : ∃ K, ∀ n, ∀ f ∈ X.deg (deg X n), ∃ p : _ → MvPolynomial σ Qbar, C.𝔣.frame p = C.t * C.hom f ∧ C.coords f = (p <| Fintype.equivFin _ · : _ → MvPowerSeries σ Qbar) ∧
    ∀ j, ∀ m ∈ (p j).support, m.degree < K * (n + 1) := C.le.elim fun K h => ⟨card σ * K + 1, fun n f m => (h n f m).imp fun p h => ⟨h.2, by
  rw [coords_apply, ← h.2, show (branch · (C.𝔣.frame p)) = (fun x => (p (Fintype.equivFin _ x) : MvPowerSeries σ Qbar)) ᵥ* basis C.𝔣 1 from funext fun x => by
    simp only [C.𝔣.frame_apply, map_sum, ← (Fintype.equivFin C.ν).sum_comp, vecMul, dotProduct, map_mul]
    congr! 2; ext; simp [branch, plain, series, MvPolynomial.coeff_map]; simp [basis, Fibre.vandermonde, branch], vecMul_vecMul, mul_inv, vecMul_one], fun j m i => by
  grw [Finsupp.degree_eq_sum, sum_le_card_nsmul _ _ _ fun t _ => (h.1 j trivial i t).le]; simp [add_mul, mul_assoc]⟩⟩

theorem t_mem : C.t ∈ C.𝔣.regular := have ⟨_, e, _⟩ := C.exists_polynomials.choose_spec 0 _ (mon_mem 0 _); C.𝔣.order_le ⟨_, e.trans (by simp [C.one])⟩

def embed (w n : ℕ) := of fun v => C.co w (B.vec (deg X n) v)

theorem digits_embed : Digits₂ (I := ℕ × ℕ) (·.2) fun p => C.embed B p.1 p.2 := by
  obtain ⟨K, h⟩ := C.exists_polynomials
  have t := C.t_mem
  let φ (x) : X.A →+* tame Qbar σ := ((branch x).comp C.hom).toRingHom.codRestrict _ fun f => IsTame.map (C.𝔣.tame (C.regular f)) (Pi.evalRingHom _ x)
  let I := Σ p : ℕ × ℕ, B.V (deg X p.2) × C.ν × (σ → Fin p.1)
  have k := Digits.series (u := fun i : I => i.1.2) (m := fun i => if (cube _ i.2.2.2).degree < K * (i.1.2 + 1) then cube _ i.2.2.2 else 0) (Digits.finset_sum (s := univ) fun x _ =>
    ((Digits.const ⟨_, IsTame.map (C.𝔣.tame t) (Pi.evalRingHom _ x)⟩).mul ((B.vec_digits (fun i : I => i.2.1) (short_deg .refl)).map (φ x))).mul
      (.cases (f := fun y _ => ⟨_, C.inv_tame x y⟩) (fun _ => .const _) fun i : I => i.2.2.1)) ⟨K, fun _ => by dsimp only; split_ifs with l; exacts [l.le, by simp]⟩
  refine digits₂_iff.2 ((k.ite (p := fun i => (cube _ i.2.2.2).degree < K * (i.1.2 + 1)) (.const 0)).congr fun i => ?_)
  split_ifs with l
  · simp [embed, co, jets, coords_apply, vecMul, dotProduct]; rfl
  obtain ⟨p, -, e, s⟩ := h _ _ (B.vec_mem _ i.2.1)
  simpa [embed, co, jets, e, eq_comm] using mt (s (Fintype.equivFin _ i.2.2.1) _) l

theorem exists_back (basis : B.IsBasis) [Digit.Standard X] [Digit.IsFlatProjectiveOverPID X] : ∃ (K : ℕ) (A : ∀ w n, Matrix (C.ν × (σ → Fin w)) (B.V (deg X n)) Qbar),
    (Digits₂ (I := ℕ × ℕ) (·.2) fun p => A p.1 p.2) ∧ ∀ w n, K * (n + 1) ≤ w → C.embed B w n * A w n = 1 := by
  obtain ⟨⟨K, poly⟩, L, F, digits, ge⟩ := And.intro C.exists_polynomials C.ge
  let G (w n H) (x : C.ν × (σ → Fin w)) := if (cube w x.2).degree < K * (n + 1) then F (H, Fintype.equivFin _ x.1, cube w x.2) else 0
  have sum {w n H f} (m : f ∈ X.deg (deg X n)) (l : K * (n + 1) ≤ w) (big : L * (K * (n + 1)) ≤ H) : letI g := ∑ x, C.co w f x • G w n H x; g ∈ X.deg (deg X H) ∧ C.hom g = C.c * C.t * C.hom f := by
    have ge (j) {m : σ →₀ ℕ} (l : m.degree < K * (n + 1)) := ge H j m ((Nat.mul_le_mul_left _ l).trans big)
    obtain ⟨p, frame, eq, small⟩ := poly n f m
    refine ⟨sum_mem fun x _ => Submodule.smul_mem _ _ (by unfold G; split_ifs with l; exacts [(ge _ l).1, zero_mem _]), ?_⟩
    rw [mul_assoc, ← frame, C.𝔣.frame_apply, map_sum, Fintype.sum_prod_type, mul_sum]
    refine Fintype.sum_equiv (Fintype.equivFin _) _ _ fun x => ?_
    rw [(p _).as_sum, map_sum, sum_mul, mul_sum]
    have co (m) : C.co w f (x, m) = (p (Fintype.equivFin _ x)).coeff (cube w m) := by simp [co, jets, eq]
    refine (sum_filter_of_ne (p := (cube w · ∈ (p (Fintype.equivFin _ x)).support)) (by simp +contextual [co])).symm.trans (sum_of_injOn (cube w) (fun _ _ _ _ e => funext fun j => Fin.ext congr($e j)) ?_ ?_ ?_)
    · exact fun _ m => (mem_filter.1 m).2
    · exact fun m i n => have e : cube w (fun j => ⟨m j, (m.le_degree j).trans_lt ((small _ m i).trans_le l)⟩) = m := Finsupp.ext fun _ => rfl
        (n ⟨_, mem_filter.2 ⟨mem_univ _, e.symm ▸ i⟩, e⟩).elim
    intro m i; have l := small _ _ (mem_filter.1 i).2
    simp only [G, l, ite_true, map_smul, (ge _ l).2, co, C.𝔣.frame_single, ← mul_smul_comm _ C.c, ← smul_mul_assoc]; rw [← map_smul, MvPolynomial.smul_monomial]; simp
  obtain ⟨H, g, mem, val⟩ : ∃ H, ∃ g ∈ X.deg (deg X H), C.hom g = C.c * C.t * C.hom (Jets.mon e 0 fun _ => 0) := ⟨_, _, sum (mon_mem ..) le_rfl le_rfl⟩
  have add (a b) : deg X a + deg X b = deg X (a + b) := (unit_add ..).symm
  have smul (k a : ℕ) : k • deg X a = deg X (k * a) := smul_deg ..
  have top := X.mul_mem mem (mon_mem 0 fun _ => 1) (add H 1)
  obtain ⟨E, left, few⟩ := Digit.exists_left_inverse B (Field.toIsField _) (z := ⟨_, _, top⟩) <| mem_nonZeroDivisors_iff_left.2 fun f z => by
    classical
    refine (DirectSum.sum_support_decompose X.deg f).symm.trans (sum_eq_zero fun a _ => C.inj (Subtype.prop _) ((C.unit.2.mul C.unit.1).mul_right_eq_zero.1 ?_))
    simpa [show _ * f = 0 from z, val, C.one] using congrArg C.hom (DirectSum.coe_decompose_mul_add_of_left_mem X.deg (b := f) (j := a) top).symm
  let k (n) := L * (K * (n + 1))
  have short : Short (I := ℕ × ℕ) (·.2) (k ·.2) := ⟨L * K, fun _ => (mul_assoc ..).ge⟩
  let g' (n) := deg X (n + (k n + 1) * (H + 1))
  have big : Digit.ShortDeg (I := ℕ × ℕ) (·.2) (g' ·.2) := short_deg ⟨1 + (L * K + 1) * (H + 1), fun p => by simp only [k]; ring_nf; omega⟩
  have := B.cardHasFewDigits_of_shortDeg big
  refine ⟨K, fun w n => (of fun x v => B.cov (g' n) v (G w n (n + H + (k n + 1)) x * g ^ k n)) * E (deg X n) (g' n) (k n + 1), 
    Digits₂.mul ?_ (few _ _ _ _ _ (short_deg .refl) big (short.add (.const 1))), fun w n l => ?_⟩
  · let I := Σ p : ℕ × ℕ, (C.ν × (σ → Fin p.1)) × B.V (g' p.2)
    refine digits₂_iff.2 (B.cov_digits (fun i : I => i.2.2) (big.comp Sigma.fst) (.mul ?_ (.power g (short.comp Sigma.fst))))
    exact (((digits.comp fun i : I => (i.1.2 + H + (k i.1.2 + 1), Fintype.equivFin _ i.2.1.1, if (cube _ i.2.1.2).degree < K * (i.1.2 + 1) then cube _ i.2.1.2 else 0)).unit
      ((((Short.refl.add (.const H)).add (short.add (.const 1))).comp Sigma.fst).add ⟨K, fun _ => by dsimp only; split_ifs with l; exacts [l.le, by simp]⟩)).ite
        (p := fun i => (cube _ i.2.1.2).degree < K * (i.1.2 + 1)) (.const 0)).congr (by simp +contextual [G])
  rw [← Matrix.mul_assoc, show C.embed B w n * _ = B.mat _ (g' n) ((g * Jets.mon e 0 fun _ => 1) ^ (k n + 1)) from ?_, left _ _ _ (by rw [smul, add])]
  · ext; simp [Digit.Frame.mat, basis _, one_apply, eq_comm]
  ext u v
  obtain ⟨a, b⟩ := sum (H := n + H + (k n + 1)) (B.vec_mem _ u) l (by unfold k; omega)
  have := sub_eq_zero.1 (C.inj (sub_mem a (X.mul_mem (X.mul_mem (B.vec_mem _ u) mem (add ..)) (SetLike.pow_mem_graded (k n + 1) (mon_mem 0 fun _ => 1)) (by rw [smul, add, mul_one])))
    (by rw [map_sub, b]; simp [val, C.one, mul_comm]))
  simp only [mul_apply, embed, of_apply, ← smul_eq_mul (α := Qbar), ← map_smul, ← map_sum, ← smul_mul_assoc, ← sum_mul, this]
  exact congrArg (B.cov _ v) (show _ = B.vec _ u * _ by ring)

end Arakelov.Arch.Chart
