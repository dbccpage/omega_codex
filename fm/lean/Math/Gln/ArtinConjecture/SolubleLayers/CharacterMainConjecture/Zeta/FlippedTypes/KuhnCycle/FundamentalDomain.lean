import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.Hecke
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.KuhnCycle
open NumberField NumberField.Units Function Cones Matrix
variable {K R : Type} [Field K] [NumberField K] [Field R] [CharZero R] {n : ℕ}

theorem kuhn_cycle (B : (Fin n → Fin n → ℤ) → R) (z : n = 0 → ∀ v, B v = 0) (inv : ∀ m v, B (m + v ·) = B v) :
    ∑ i : Fin (n + 1), ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) * ((-1) ^ i.1 * B (kuhn 0 π ∘ i.succAbove)) = 0 := by
  rcases n with _ | n
  · simp [z]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fintype.sum_eq_zero (α := Fin n) _ fun j => ?_, zero_add, add_eq_zero_iff_neg_eq, ← Finset.sum_neg_distrib]
  · refine Fintype.sum_equiv (.mulRight (finRotate _)) _ _ fun π => ?_
    have : B (kuhn 0 (π * finRotate _) ∘ Fin.castSucc) = B (kuhn 0 π ∘ Fin.succ) := by
      rw [← inv (Pi.single (π 0) 1)]
      refine congrArg B (funext fun i => funext <| (π * finRotate _).surjective.forall.2 fun k => ?_)
      rw [Pi.add_apply, Function.comp_apply, kuhn_apply]
      cases k using Fin.lastCases <;> simp [kuhn_apply, i.is_le]
    rcases neg_one_pow_eq_or R n with s | s <;> simp [this, pow_succ, s]
  · rw [← CharZero.neg_eq_self_iff, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (.mulRight (.swap j.castSucc j.succ)) _ _ fun π => ?_
    rw [← neg_mul]
    refine congrArg₂ _ (by simp [j.castSucc_lt_succ.ne]) (congrArg _ (congrArg B (funext fun i =>
      funext <| (π * .swap j.castSucc j.succ).surjective.forall.2 fun k => ?_)))
    have := j.castSucc.succ.succAbove_ne i
    simp only [Function.comp, Equiv.coe_mulRight]
    generalize j.castSucc.succ.succAbove i = i at this
    rw [kuhn_apply, Equiv.Perm.mul_apply, kuhn_apply, Equiv.swap_apply_def]
    clear inv z; grind

theorem sum_cons {G : Type} [Group G] [Fintype G] (T : (Fin (n + 1) → G) → R) (h : ∀ g k, T (g * k ·) = T k) :
    ∑ k, T (vecCons 1 k) = (∑ k, T k) / Nat.card G := by
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Finset.sum_congr rfl fun (g : G) _ =>
    (Fintype.sum_equiv (.mulLeft fun _ => g) (fun k => T (vecCons 1 k)) _ fun k => ?_).symm]
  · simp
  · rw [← h g]; congr 1; ext i; cases i using Fin.cases <;> simp

variable [Fintype (torsion K)]

theorem exists_cut (w : Pl K) : ∃ (M : ℕ) (χ : K → ℤ), 0 < M ∧ (∀ x x', w.valuation K (x - x') ≤ w.valuation K M → χ x = χ x') ∧
    ∀ x, w.valuation K x = 1 → ∑ ζ : torsion K, χ (x / ζ.1) = 1 := by
  classical
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ, 0 < M ∧ ∀ a b : torsion K, w.valuation K ((a.1 : K)⁻¹ - (b.1 : K)⁻¹) ≤ w.valuation K M → a = b := by
    obtain ⟨γ, h⟩ := Finite.exists_ge fun a : torsion K × torsion K => (w.valuation K ((a.1.1 : K)⁻¹ - (a.2.1 : K)⁻¹)).log
    refine (HeckeSeries₂.exists_nat_small w (WithZero.exp_ne_zero (a := γ))).imp fun M k => ⟨k.1, fun a b l => ?_⟩
    exact Subtype.ext (coe_injective K (inv_injective (sub_eq_zero.1 (by_contra fun n =>
      (l.trans_lt k.2).not_ge ((WithZero.le_log_iff_exp_le ((w.valuation K).ne_zero_iff.2 n)).1 (h (a, b)))))))
  obtain ⟨Q, q, hq⟩ : ∃ (Q : Type) (q : K → Q), ∀ x y, q x = q y ↔ w.valuation K (x - y) ≤ w.valuation K M :=
    ⟨K ⧸ (w.valuation K).leAddSubgroup (w.valuation K M), _, fun _ _ => QuotientAddGroup.eq_iff_sub_mem⟩
  have : Nonempty Q := ⟨q 0⟩
  choose! r hr using fun (s : Set Q) (h : ∃ x, x ∈ s) => h
  let O (x : K) := Set.range fun ζ : torsion K => q (x / ζ.1)
  refine ⟨M, fun x => if q x = r (O x) then 1 else 0, M0, fun x y h => ?_, fun x hx => ?_⟩
  · have : O x = O y := congrArg Set.range (funext fun ζ => by rwa [hq, ← sub_div, map_div₀, valuation_integerUnit_eq_one, div_one])
    simp only [this, (hq _ _).2 h]
  have o : ∀ ζ : torsion K, O (x / ζ.1) = O x := fun ζ =>
    Eq.trans (congrArg Set.range (funext fun _ => by simp [div_div])) ((mul_left_surjective ζ).range_comp _)
  obtain ⟨a, ha⟩ := hr (O x) (Set.range_nonempty _)
  simp only [o, ← ha]
  rw [Fintype.sum_eq_single a fun b n => if_neg fun e => n (hM _ _ (by
    rwa [hq, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, _root_.map_mul, hx, one_mul] at e)), if_pos rfl]

def piece (χ f : K → ℂ) (s : Fin n → (𝓞 K)ˣ) (x : K) : ℂ := (∏ i, χ (x / s i)) * f x

def tw (k : Fin n → torsion K) (g : Fin n → (𝓞 K)ˣ) (i : Fin n) : (𝓞 K)ˣ := g i * k i

theorem tw_mul (ζ : torsion K) (k) (g : Fin n → _) : tw (ζ * k ·) g = (ζ.1 * tw k g ·) := funext fun _ => mul_left_comm ..

variable {χ f m : K → ℂ} (inv : ∀ (γ : (𝓞 K)ˣ) x, m γ * f (γ * x) = f x)
include inv

theorem piece_mul (γ : (𝓞 K)ˣ) (s : Fin n → _) (x) : m γ * piece χ f (γ * s ·) (γ * x) = piece χ f s x := by
  rw [piece, mul_left_comm, inv]; simp only [NumberField.Units.coe_mul, mul_div_mul_left _ _ (coe_ne_zero γ), piece]

variable (one : ∀ x, f x ≠ 0 → ∀ γ : (𝓞 K)ˣ, ∑ ζ : torsion K, χ (x / (γ * ζ : (𝓞 K)ˣ)) = 1)
include one

theorem sum_cob {η : (Fin n → ℤ) → (𝓞 K)ˣ} (add : ∀ a b, η (a + b) = η a * η b) (β : List (𝓞 K)ˣ → (K → ℂ) →+ R) (z : β [] = 0)
    (h : ∀ (γ : (𝓞 K)ˣ) t f, β (t.map (γ * ·)) f = β t fun x => m γ * f (γ * x)) :
    ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) *
      ∑ k, Z.K.cob (β · (piece χ f (tw (vecCons 1 k) (η ∘ kuhn 0 π)))) (.ofFn (tw (vecCons 1 k) (η ∘ kuhn 0 π))) = 0 := by
  let B (g : Fin n → (𝓞 K)ˣ) := (∑ k, β (.ofFn (tw k g)) (piece χ f (tw k g))) / Nat.card (torsion K)
  have eq : ∀ {a b} γ (s : Fin a → _) (t : Fin b → _), β (.ofFn (γ * s ·)) (piece χ f (γ * t ·)) = β (.ofFn s) (piece χ f t) := fun γ s t => by
    rw [List.ofFn_comp' s (γ * ·), h]; simp only [piece_mul inv]
  have key : ∀ g : Fin (n + 1) → _, ∑ k, Z.K.cob (β · (piece χ f (tw (vecCons 1 k) g))) (.ofFn (tw (vecCons 1 k) g)) =
      ∑ i : Fin (n + 1), (-1) ^ i.1 * B (g ∘ i.succAbove) := fun g => by
    rw [sum_cons (fun k => Z.K.cob (β · (piece χ f (tw k g))) (.ofFn (tw k g))) fun ζ k => by simp only [tw_mul, Z.K.cob_ofFn, eq]]
    simp only [Z.K.cob_ofFn, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc, ← (Fin.insertNthEquiv _ i).sum_comp, Fintype.sum_prod_type_right]
    refine congrArg _ (congrArg (· / _) (Finset.sum_congr rfl fun k _ => ?_))
    simp only [tw, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, ← map_sum]
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : f x = 0; · simp [piece, hx]
    simp only [Finset.sum_apply, piece, Fin.prod_univ_succAbove _ i, tw, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same, ← Finset.sum_mul, one x hx, one_mul, Function.comp]
  simp only [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine kuhn_cycle (fun v => B (η ∘ v)) (by rintro rfl; simp [B, z]) fun a v => congrArg (· / _) (Finset.sum_congr rfl fun k _ => ?_)
  rw [show tw k (η ∘ (a + v ·)) = (η a * tw k (η ∘ v) ·) from funext fun _ => by simp only [tw, Function.comp, add, mul_assoc], eq]

omit inv
variable {Φ : Fin (n + 1) → K →+* ℂ} {e e' : Fin (n + 1) → ℕ}

theorem sum_theta (inv : ∀ (γ : (𝓞 K)ˣ) x, invMon Φ e e' γ * f (γ * x) = f x) (adm : ∀ s : Fin (n + 1) → _, Adm (em Φ) (piece χ f s))
    (g : Fin (n + 1) → _) {h} (pos : h ∈ orth _) : ∑ k, theta (em Φ) e (e + e' + 1) (piece χ f (tw (vecCons 1 k) g)) h =
      theta (em Φ) e (e + e' + 1) f h / Nat.card (torsion K) := by
  rw [sum_cons (fun k => theta (em Φ) e (e + e' + 1) (piece χ f (tw k g)) h) fun ζ k => ?_]
  · refine congrArg (· / _) ((Summable.tsum_finsetSum fun k _ => (adm (tw k g)).summable _ _ pos).symm.trans (tsum_congr fun x => ?_))
    simp only [piece, ← Finset.sum_mul, tw]
    by_cases hx : f x = 0; · simp [hx]
    rw [← Fintype.prod_sum fun i (ζ : torsion K) => χ (x / (g i * ζ : (𝓞 K)ˣ))]
    simp only [one x hx, Finset.prod_const_one, one_mul]
  · rw [theta, ← (un ζ.1).mulLeft.tsum_eq, tw_mul]
    refine tsum_congr fun x => ?_
    rw [← piece_mul inv ζ.1 (tw k g), Units.mulLeft_apply, coe_integerUnit, thetaTerm_eq₂, thetaTerm_eq₂, nu_mul, nu_tors, one_mul, invMon_mul]; ring

omit one in
theorem gauss_eq (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℂ) (f : K → ℂ) : (Z.K.gauss (fun i => .diagonal fun σ => V i σ) fun l u =>
    extend (fun x σ => Φ σ x) (fun x => c * f x) 0 l * ∏ σ, u σ ^ e σ * star (l σ) ^ e' σ) =
      c * (V.det * ∫ t in orth _, theta (em Φ) e (e + e' + 1) f (t ᵥ* V)) := by
  simp only [← MeasureTheory.integral_const_mul, theta, ← tsum_mul_left]
  refine congrArg (MeasureTheory.integral _) (funext fun t => ?_)
  have inj : Injective fun x σ => Φ σ x := fun _ _ e => (Φ 0).injective (congrFun e 0)
  rw [Z.K.gaussAt, ← inj.tsum_eq (support_subset_iff'.2 fun l hl => by simp [extend_apply' _ _ _ hl])]
  have a : ∀ l : _ → ℂ, (∑ i, (t i : ℂ) • diagonal fun σ => (V i σ : ℂ)) *ᵥ l = fun σ => (t ᵥ* V) σ * l σ := fun l => by
    ext; simp [sum_mulVec, smul_mulVec, mulVec_diagonal, vecMul, dotProduct, Finset.sum_mul, mul_assoc]
  have b : ∀ l : _ → ℂ, (of fun i => (diagonal fun σ => (V i σ : ℂ)) *ᵥ l).det = (∏ σ, l σ) * Complex.ofRealHom V.det := fun l => by
    rw [RingHom.map_det, ← det_mul_row]; congr 1; ext; simp [mulVec_diagonal, mul_comm]
  refine tsum_congr fun x => ?_
  rw [inj.extend_apply, Z.K.herm, a, b]
  simp only [dotProduct, ← Finset.sum_neg_distrib, Complex.exp_sum, tm, Pi.add_apply, Pi.one_apply, pow_add, pow_one, mul_pow,
    Finset.prod_mul_distrib, Pi.star_apply, em_apply, Complex.ofRealHom_eq_coe]
  ring

end ArtinSoluble.C.Zeta.Flip.KuhnCycle
