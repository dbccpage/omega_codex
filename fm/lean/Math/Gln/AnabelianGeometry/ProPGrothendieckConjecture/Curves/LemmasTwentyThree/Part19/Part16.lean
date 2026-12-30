import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part31

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
@[ext] structure TwistedSumTriple (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p
instance lgH_mul (p : ℕ) : Mul (TwistedSumTriple p) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z - 2 * a.y * b.x⟩⟩
instance lgH_one (p : ℕ) : One (TwistedSumTriple p) := ⟨⟨0, 0, 0⟩⟩
instance lgH_inv (p : ℕ) : Inv (TwistedSumTriple p) := ⟨fun a => ⟨-a.x, -a.y, -a.z - 2 * a.y * a.x⟩⟩
instance lgH_grp (p : ℕ) : Group (TwistedSumTriple p) := Group.ofLeftAxioms
  (fun a b c => TwistedSumTriple.ext (add_assoc _ _ _) (add_assoc _ _ _) (show a.z + b.z - 2 * a.y * b.x + c.z - 2 * (a.y + b.y) * c.x = a.z + (b.z + c.z - 2 * b.y * c.x) - 2 * a.y * (b.x + c.x) by ring))
  (fun a => TwistedSumTriple.ext (zero_add _) (zero_add _) (show 0 + a.z - 2 * 0 * a.x = a.z by ring))
  (fun a => TwistedSumTriple.ext (neg_add_cancel _) (neg_add_cancel _) (show -a.z - 2 * a.y * a.x + a.z - 2 * -a.y * a.x = 0 by ring))
def twistedTripleGroupEquivProd (p : ℕ) : TwistedSumTriple p ≃ ZMod p × ZMod p × ZMod p := ⟨fun a => (a.x, a.y, a.z), fun a => ⟨a.1, a.2.1, a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_coboundary_cupProduct_of_free {P : Type} [Group P] [TopologicalSpace P] {n : ℕ} {y : Fin (n + 2) → P} (fe : A.IsFreeProPOn₂ p y) (u v : P →* Multiplicative (ZMod p)) (cu : Continuous u) (cv : Continuous v) :
    ∃ e : P → ZMod p, ∀ a b, e (a * b) = e a + e b - 2 * (v a).toAdd * (u b).toAdd := by
  have : Finite (TwistedSumTriple p) := .of_equiv _ (twistedTripleGroupEquivProd p).symm
  obtain ⟨ρ, ⟨l, o⟩, -⟩ := fe.2 (TwistedSumTriple p) (.of_card (n := 3) (by rw [Nat.card_congr (twistedTripleGroupEquivProd p)]; simp; ring)) fun i => ⟨(u (y i)).toAdd, (v (y i)).toAdd, 0⟩
  replace o : ∀ i, ρ (y i) = ⟨(u (y i)).toAdd, (v (y i)).toAdd, 0⟩ := congrFun o
  let f1 : TwistedSumTriple p →* Multiplicative (ZMod p) := .mk' (fun a => ofAdd a.x) fun _ _ => rfl
  let f2 : TwistedSumTriple p →* Multiplicative (ZMod p) := .mk' (fun a => ofAdd a.y) fun _ _ => rfl
  have P1 : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have e1 : f1.comp ρ = u := (fe.2 _ P1 (u ∘ y)).unique ⟨l.comp f1, funext fun i => show ofAdd (ρ (y i)).x = _ by rw [o]; rfl⟩ ⟨(IsLocallyConstant.iff_continuous _).2 cu, rfl⟩
  have e2 : f2.comp ρ = v := (fe.2 _ P1 (v ∘ y)).unique ⟨l.comp f2, funext fun i => show ofAdd (ρ (y i)).y = _ by rw [o]; rfl⟩ ⟨(IsLocallyConstant.iff_continuous _).2 cv, rfl⟩
  refine ⟨fun a => (ρ a).z, fun a b => ?_⟩
  rw [← e1, ← e2]
  show (ρ (a * b)).z = _
  rw [map_mul]
  rfl
theorem symplecticSum_eq_zero_of_kills_cusps {P : Type} [Group P] [TopologicalSpace P] {h k N : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) P) (σ : Fin (N + 2) ≃ Fin k ⊕ Fin h ⊕ Fin h) (p2 : p ≠ 2) (t : P →* P) (tc : ∀ i, t (T.c i (ofAdd 1)) = 1)
    (u v : P →* Multiplicative (ZMod p)) (cu : Continuous u) (cv : Continuous v) (tu : ∀ x, u (t x) = u x) (tv : ∀ x, v (t x) = v x) :
    ∑ i, ((u (T.a i)).toAdd * (v (T.b i)).toAdd - (u (T.b i)).toAdd * (v (T.a i)).toAdd) = 0 := by
  obtain ⟨e, h⟩ := exists_coboundary_cupProduct_of_free (Fe_cusps_succ_and_surface_generators T σ) u v cu cv
  have := two_mul_symplecticSum_add_sum_cusps_eq_zero u v e h (t ∘ T.a) (t ∘ T.b) (fun k => t (T.c k (ofAdd 1))) (by simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ] using congrArg t T.one) (by simp [tc])
  have n2 : (2 : ZMod p) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast o)))
  simpa [tu, tv, tc, n2, show e 1 = 0 by simpa using h 1 1] using this
theorem exists_cochain_bounding_product_of_layer {G : Type} [Group G] (s τ : G →* Multiplicative ℤ_[p]) (σ : G) (hσ : s σ = ofAdd 1) (a : G → ℤ_[p])
    (ad : ∀ x y, (p : ℤ_[p]) ∣ (s x).toAdd → (p : ℤ_[p]) ∣ (s y).toAdd → a (x * y) = a x + a y)
    (rel : ∀ d, (p : ℤ_[p]) ∣ (s d).toAdd → (p : ℤ_[p]) ∣ a (σ⁻¹ * d * σ) - a d - (τ d).toAdd) :
    ∃ (u v : G →* Multiplicative (ZMod p)) (e : G → ZMod p), (∀ x, (u x).toAdd = PadicInt.toZMod (s x).toAdd) ∧ (∀ x, (v x).toAdd = PadicInt.toZMod (τ x).toAdd - PadicInt.toZMod (τ σ).toAdd * PadicInt.toZMod (s x).toAdd) ∧
      (∀ x y, e (x * y) = e x + e y - 2 * (v x).toAdd * (u y).toAdd) ∧ ∀ d, s d = 1 → a d = 0 → e d = 0 := by
  have km : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let m : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := PadicInt.toZMod.toAddMonoidHom.toMultiplicative
  let u : G →* Multiplicative (ZMod p) := m.comp s
  let c : ZMod p := PadicInt.toZMod (τ σ).toAdd
  let v : G →* Multiplicative (ZMod p) := .mk' (fun x => ofAdd (PadicInt.toZMod (τ x).toAdd - c * PadicInt.toZMod (s x).toAdd)) fun x y => by
    rw [← ofAdd_add]; exact congrArg ofAdd (by simp only [map_mul, toAdd_mul, map_add]; ring)
  have hu : ∀ x, (u x).toAdd = PadicInt.toZMod (s x).toAdd := fun _ => rfl
  have hv : ∀ x, (v x).toAdd = PadicInt.toZMod (τ x).toAdd - c * PadicInt.toZMod (s x).toAdd := fun _ => rfl
  have g1 : ∀ x, u x = 1 ↔ (p : ℤ_[p]) ∣ (s x).toAdd := fun x => (km _).symm
  have vσ : v σ = 1 := toAdd.injective (by simp [hv, hσ, c])
  have uσ : (u σ).toAdd = 1 := by simp [hu, hσ]
  choose! q hq using fun (x : ℤ_[p]) (h : (p : ℤ_[p]) ∣ x) => h
  let K : G → ZMod p := fun d => PadicInt.toZMod (q (s d).toAdd)
  have K1 : ∀ x y, u x = 1 → u y = 1 → K (x * y) = K x + K y := fun x y a b => by
    change PadicInt.toZMod (q _) = PadicInt.toZMod (q _) + PadicInt.toZMod (q _)
    rw [← map_add]
    refine congrArg _ (mul_left_cancel₀ p0 ?_)
    rw [mul_add, ← hq _ ((g1 x).1 a), ← hq _ ((g1 y).1 b), ← hq _ ((g1 _).1 (by simp [a, b]))]
    simp
  let A : G → ZMod p := fun d => PadicInt.toZMod (a d) - PadicInt.toZMod (a (σ ^ p)) * K d
  have A1 : ∀ x y, u x = 1 → u y = 1 → A (x * y) = A x + A y := fun x y a b => by
    simp only [A, K1 x y a b, ad x y ((g1 x).1 a) ((g1 y).1 b), map_add]; ring
  have A2 : ∀ d, u d = 1 → A (σ⁻¹ * d * σ) = A d + (v d).toAdd := fun d o => by
    have := (km _).1 (rel d ((g1 d).1 o))
    have k : K (σ⁻¹ * d * σ) = K d := by simp [K]
    have z : PadicInt.toZMod (s d).toAdd = 0 := (km _).1 ((g1 d).1 o)
    simp only [map_sub] at this
    simp only [A, k, hv, z]
    linear_combination this
  have up : u (σ ^ p) = 1 := toAdd.injective (by simp [uσ])
  have A3 : A (σ ^ p) = 0 := by
    have : K (σ ^ p) = 1 := by
      have := hq _ ((g1 _).1 up)
      rw [map_pow, hσ, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at this
      simp only [K, map_pow, hσ, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
      rw [mul_left_cancel₀ p0 (this.symm.trans (mul_one _).symm), map_one]
    simp [A, this]
  have A0 : A 1 = 0 := by simpa using A1 1 1 (map_one _) (map_one _)
  have A4 : ∀ (N : ℕ) d, u d = 1 → A ((σ ^ N)⁻¹ * d * σ ^ N) = A d + N * (v d).toAdd := fun N d o => by
    induction N with
    | zero => simp
    | succ N i =>
      rw [show (σ ^ (N + 1))⁻¹ * d * σ ^ (N + 1) = σ⁻¹ * ((σ ^ N)⁻¹ * d * σ ^ N) * σ by rw [pow_succ]; group, A2 _ (by simp [o]), i]
      simp; ring
  have A5 : ∀ (j : ℕ) d, u d = 1 → A (((σ ^ p) ^ j)⁻¹ * d) = A d := fun j d o => by
    have h1 : ∀ j : ℕ, A ((σ ^ p) ^ j) = 0 := fun j => by
      induction j with
      | zero => simpa using A0
      | succ j i => rw [pow_succ, A1 _ _ (by simp [up]) up, i, A3, add_zero]
    have h2 := A1 (((σ ^ p) ^ j)⁻¹) ((σ ^ p) ^ j) (by simp [up]) (by simp [up])
    rw [inv_mul_cancel, A0, h1, add_zero] at h2
    rw [A1 _ _ (by simp [up]) o, ← h2, zero_add]
  let E : G → ZMod p := fun x => A ((σ ^ (u x).toAdd.val)⁻¹ * x)
  have ud : ∀ (N : ℕ) x, (N : ZMod p) = (u x).toAdd → u ((σ ^ N)⁻¹ * x) = 1 := fun N x o => toAdd.injective (by simp [uσ, o])
  have W : ∀ (N : ℕ) x, (N : ZMod p) = (u x).toAdd → A ((σ ^ N)⁻¹ * x) = E x := fun N x o => by
    have e : N = (u x).toAdd.val + p * (N / p) := by rw [← o, ZMod.val_natCast, Nat.mod_add_div]
    have := A5 (N / p) ((σ ^ (u x).toAdd.val)⁻¹ * x) (ud _ x (by simp))
    refine (congrArg A ?_).trans this
    conv_lhs => rw [e]
    rw [pow_add, pow_mul, mul_inv_rev, mul_assoc]
  refine ⟨u, v, fun x => -2 * E x, hu, hv, fun x y => ?_, fun d o z => ?_⟩
  · have := W ((u x).toAdd.val + (u y).toAdd.val) (x * y) (by simp)
    rw [show (σ ^ ((u x).toAdd.val + (u y).toAdd.val))⁻¹ * (x * y) = (σ ^ (u y).toAdd.val)⁻¹ * ((σ ^ (u x).toAdd.val)⁻¹ * x) * σ ^ (u y).toAdd.val * ((σ ^ (u y).toAdd.val)⁻¹ * y) by rw [pow_add]; group,
      A1 _ _ (by simp [ud _ x (by simp : (((u x).toAdd.val : ℕ) : ZMod p) = _)]) (ud _ y (by simp)), A4 _ _ (ud _ x (by simp))] at this
    have w : (v ((σ ^ (u x).toAdd.val)⁻¹ * x)).toAdd = (v x).toAdd := by simp [vσ]
    rw [w, ZMod.natCast_zmod_val] at this
    linear_combination (-2 : ZMod p) * this.symm
  · have u1 : u d = 1 := by simp [u, o]
    have : q 0 = 0 := (mul_eq_zero.1 (hq 0 (dvd_zero _)).symm).resolve_left p0
    simp [E, u1, A, K, o, z, this]
end ProPGrothendieck.CurveTowers.W
