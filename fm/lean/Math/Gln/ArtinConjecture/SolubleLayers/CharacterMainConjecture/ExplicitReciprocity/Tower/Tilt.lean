import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Tilt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

variable (p) in
structure TiltData where
  T : Type
  [field : NormedField T]
  [char : CharP T p]
  [perfect : PerfectRing T p]
  s : T →*₀ ℂ_[p]
  norm : ∀ x, ‖s x‖ = ‖x‖
  add : P.Bdry.Tilting.AddMod p s
  surj : P.Bdry.Tilting.Surj p s
attribute [instance] TiltData.field TiltData.char TiltData.perfect

variable (p) in
def tiltData : TiltData p := Classical.choice <|
  let ⟨T, _, _, _, s, a, b, c⟩ := P.Bdry.Tilting.exists_tilt (LF.norm_p p ℂ_[p]); ⟨⟨T, s, a, b, c⟩⟩

variable (p) in
abbrev TiltCp : Type := (tiltData p).T
def sharp : TiltCp p →*₀ ℂ_[p] := (tiltData p).s
@[simp] theorem norm_sharp (x : TiltCp p) : ‖sharp x‖ = ‖x‖ := (tiltData p).norm x

theorem sharp_add (x y : TiltCp p) : ‖sharp (x + y) - sharp x - sharp y‖ ≤ ‖(p : ℂ_[p])‖ * max ‖x‖ ‖y‖ := by
  rw [LF.norm_p, ← norm_sharp x, ← norm_sharp y]; exact (tiltData p).add x y

variable (p) in
theorem mixed : Mixed p 2 ℂ_[p] := ⟨le_rfl, LF.p_ne p _, LF.norm_p_lt p _⟩

instance : IsUltrametricDist (TiltCp p) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
  rw [← norm_sharp]
  exact nle (nle ((sharp_add x y).trans (mul_le_of_le_one_left (by positivity) (mixed p).lt.le)) (by simp)) (by simp)

variable {x y : TiltCp p} {u v : ℂ_[p]} {r : ℝ}

def CongruentModP (x : TiltCp p) (u : ℂ_[p]) : Prop := ‖x‖ ≤ 1 ∧ ‖sharp x - u‖ ≤ ‖(p : ℂ_[p])‖

namespace CongruentModP
theorem self (h : ‖x‖ ≤ 1) : CongruentModP x (sharp x) := ⟨h, by simp⟩
theorem zero : CongruentModP (0 : TiltCp p) 0 := by simp [CongruentModP]
theorem one : CongruentModP (1 : TiltCp p) 1 := by simp [CongruentModP]
theorem le_iff (h : CongruentModP x u) (hr : ‖(p : ℂ_[p])‖ ≤ r) : ‖x‖ ≤ r ↔ ‖u‖ ≤ r := by
  rw [← norm_sharp]; exact ⟨nle (norm_sub_rev _ u ▸ h.2.trans hr), nle (h.2.trans hr)⟩
theorem le (h : CongruentModP x u) : ‖u‖ ≤ 1 := (h.le_iff (mixed p).lt.le).1 h.1
theorem right (h : CongruentModP x u) (e : ‖u - v‖ ≤ ‖(p : ℂ_[p])‖) : CongruentModP x v := ⟨h.1, norm_sub_le_trans_ultrametric₂ h.2 e⟩
theorem add (h : CongruentModP x u) (k : CongruentModP y v) : CongruentModP (x + y) (u + v) :=
  ⟨norm_add_le_of_le_ultrametric₄ h.1 k.1, norm_sub_le_trans_ultrametric₂ (b := sharp x + sharp y) (by rw [← sub_sub]; exact (sharp_add x y).trans (mul_le_of_le_one_right (norm_nonneg _) (max_le h.1 k.1)))
    (by rw [add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ h.2 k.2)⟩
theorem sub (h : CongruentModP x u) (k : CongruentModP y v) : CongruentModP (x - y) (u - v) := ⟨norm_sub_le_of_le_ultrametric₂ h.1 k.1, by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_sub_le_of_le_ultrametric₂ h.2 ((self (norm_sub_le_of_le_ultrametric₂ h.1 k.1)).add k).2); rw [sub_add_cancel]; ring⟩
theorem mul (h : CongruentModP x u) (k : CongruentModP y v) : CongruentModP (x * y) (u * v) := ⟨nmul h.1 k.1, by rw [map_mul]; exact norm_mul_sub_mul_le (self h.1).le k.le h.2 k.2⟩
theorem pow (h : CongruentModP x u) (n : ℕ) : CongruentModP (x ^ n) (u ^ n) := ⟨npow h.1 n, by rw [map_pow]; exact (norm_pow_sub_pow_le₂ (self h.1).le h.le n).trans h.2⟩
theorem dist (h : CongruentModP x u) (k : CongruentModP y u) : ‖x - y‖ ≤ ‖(p : ℂ_[p])‖ := ((h.sub k).le_iff le_rfl).2 (by simp)
theorem left (h : CongruentModP x u) (e : ‖y - x‖ ≤ ‖(p : ℂ_[p])‖) : CongruentModP y u := by
  simpa using h.add (y := y - x) (v := 0) ⟨e.trans (mixed p).lt.le, by simpa [norm_sharp]⟩
end CongruentModP

theorem norm_frobenius_le_one (h : ‖x‖ ≤ 1) (l : ℤ) : ‖frobeniusZPow p l x‖ ≤ 1 := by rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
theorem norm_frobenius_lt_one (h : ‖x‖ < 1) (l : ℤ) : ‖frobeniusZPow p l x‖ < 1 := by rw [norm_frobeniusIterate]; exact Real.rpow_lt_one (norm_nonneg _) h (zpow_pos pR0 _)
theorem sharp_lt (h : ‖x‖ < 1) (l : ℤ) : ‖sharp (frobeniusZPow p l x)‖ < 1 := by rw [norm_sharp]; exact norm_frobenius_lt_one h l

theorem root_le (n : ℕ) : ‖frobeniusZPow p (-n) x - frobeniusZPow p (-n) y‖ ≤ ‖(p : ℂ_[p])‖ ↔ ‖x - y‖ ≤ ‖(p : ℂ_[p])‖ ^ p ^ n := by
  rw [← map_sub, ← pow_le_pow_iff_left₀ (n := p ^ n) (norm_nonneg _) (norm_nonneg _) q_ne, ← norm_pow, frobenius_pow_prime_pow]; simp

theorem root_succ (n : ℕ) (x : TiltCp p) : frobeniusZPow p (-(n + 1 : ℕ)) x ^ p = frobeniusZPow p (-n) x := by rw [← frobenius_one_eq_pow, frobenius_frobenius]; simp

variable (p) in
theorem small : Tendsto (fun n : ℕ => ‖(p : ℂ_[p])‖ ^ p ^ n) atTop (𝓝 0) :=
  pow_tendsto (norm_nonneg _) (mixed p).lt (pow_right_strictMono₀ hp.1.one_lt)

theorem tilt_ext {u : ℕ → ℂ_[p]} (h : ∀ n : ℕ, CongruentModP (frobeniusZPow p (-n) x) (u n)) (k : ∀ n : ℕ, CongruentModP (frobeniusZPow p (-n) y) (u n)) : x = y :=
  eq_of_norm_sub_le_zero (ge_of_tendsto' (small p) fun n => (root_le n).1 ((h n).dist (k n)))

theorem exists_roots {u : ℕ → ℂ_[p]} (h : ∀ n, u (n + 1) ^ p = u n) : ∃ x, ∀ n : ℕ, sharp (frobeniusZPow p (-n) x) = u n :=
  ((tiltData p).surj u h).imp fun x hx n => by
    rw [← hx]; refine congrArg sharp (P.Bdry.Tilting.root_eq_iff_eq_pow.2 ?_).symm
    rw [frobenius_pow_prime_pow]; simp

theorem sharp_surj (u : ℂ_[p]) : ∃ x, sharp x = u := by
  choose d hd using fun u : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq u hp.1.pos
  obtain ⟨x, hx⟩ := exists_roots (u := fun n => d^[n] u) fun n => by rw [Function.iterate_succ_apply', hd]
  exact ⟨_, hx 0⟩

theorem exists_cg (h : ‖u‖ ≤ 1) : ∃ x : TiltCp p, CongruentModP x u := by
  obtain ⟨x, rfl⟩ := sharp_surj u
  exact ⟨x, .self (norm_sharp x ▸ h)⟩

instance completeT : CompleteSpace (TiltCp p) := by
  have M := mixed p
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖(p : ℂ_[p])‖ ^ p ^ n) (fun _ => pow_pos M.pos _) fun u hu => ?_
  simp only [dist_eq_norm] at hu
  have h1 n l := CongruentModP.self (norm_frobenius_le_one (p := p) ((hu 0 n 0 n.zero_le le_rfl).le.trans (by simpa using M.lt.le)) l)
  choose z hz hz' using fun n : ℕ => exists_lim_pow (u := fun k => sharp (frobeniusZPow p (-n) (u (k + n) - u 0))) M.pos.le M.lt (shift_mono 1) fun k => by
    have e := ((h1 (k + n) _).left ((root_le (x := u (k + 1 + n) - u 0) (k + n)).2 (by simpa using (hu _ (k + 1 + n) _ (by omega) le_rfl).le))).2
    have := (M.pow_sub (h1 _ _).le (h1 _ _).le e (le_refl k)).trans (mul_le_mul_of_nonneg_left e (by positivity))
    rwa [← map_pow, ← map_pow sharp, frobenius_pow_prime_pow, frobenius_pow_prime_pow, show (k : ℤ) + -(k + n : ℕ) = -n by omega] at this
  replace hz (n : ℕ) := (tendsto_add_atTop_iff_nat (f := fun k => sharp (frobeniusZPow p (-n) (u k - u 0))) n).1 (hz n)
  obtain ⟨x, hx⟩ := exists_roots (u := z) fun n => tendsto_nhds_unique (((hz (n + 1)).pow p).congr fun k => by rw [← map_pow, root_succ]) (hz n)
  refine ⟨u 0 + x, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) (small p))⟩
  have := (h1 n (-n)).right (v := z n) (by rw [norm_sub_rev]; simpa using hz' n 0)
  rw [← hx] at this
  rw [← sub_sub, ← root_le]
  exact this.dist (.self (norm_sharp (p := p) _ ▸ this.le))

theorem sharp_ext (h : ∀ n : ℕ, sharp (frobeniusZPow p (-n) x) = sharp (frobeniusZPow p (-n) y)) : x = y := (tiltData p).add.ext fun n => by
  have e (x : TiltCp p) : P.Bdry.Tilting.rt p n x = frobeniusZPow p (-n) x := P.Bdry.Tilting.root_eq_iff_eq_pow.2 (by rw [frobenius_pow_prime_pow]; simp)
  rw [e, e]; exact h n

theorem CongruentModP.root {n : ℕ} {l : ℤ} (h : CongruentModP (frobeniusZPow p (l - n) x) u) : ‖sharp (frobeniusZPow p l x) - u ^ p ^ n‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have := (mixed p).pow_sub (CongruentModP.self h.1).le h.le h.2 (le_refl n)
  rw [← map_pow, frobenius_pow_prime_pow, add_sub_cancel] at this
  exact this.trans (mul_le_of_le_one_right (by positivity) (h.2.trans (mixed p).lt.le))

variable (p) in
theorem exists_norm_frobenius_sub_le (l : ℤ) (h : 0 < r) : ∃ δ > 0, ∀ x y : TiltCp p, ‖x - y‖ ≤ δ → ‖frobeniusZPow p l x - frobeniusZPow p l y‖ ≤ r :=
  ⟨r ^ ((p : ℝ) ^ l)⁻¹, by positivity, fun x y e => by
    rwa [← map_sub, norm_frobeniusIterate, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) h.le (zpow_pos pR0 _)]⟩

variable (p) in
theorem sharp_small (l : ℤ) (h : 0 < r) : ∃ δ > 0, ∀ x y : TiltCp p, ‖y‖ ≤ 1 → ‖x - y‖ ≤ δ → ‖sharp (frobeniusZPow p l x) - sharp (frobeniusZPow p l y)‖ < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (mixed p).lt
  obtain ⟨δ, h0, hδ⟩ := exists_norm_frobenius_sub_le p (l - n) (mixed p).pos
  refine ⟨δ, h0, fun x y hy e => ?_⟩
  have := ((CongruentModP.self (norm_frobenius_le_one hy _)).left (hδ x y e)).root.trans_lt hn
  rwa [← map_pow, frobenius_pow_prime_pow, add_sub_cancel] at this

variable (p) in
def PrimeFieldClosureInTilt : Subring (TiltCp p) where
  carrier := {ω | ∀ᶠ n : ℕ in atTop, ω ^ p ^ n.factorial = ω}
  zero_mem' := .of_forall fun _ => zero_pow q_ne
  one_mem' := .of_forall fun _ => one_pow _
  add_mem' a b := (a.and b).mono fun _ h => by rw [add_pow_char_pow, h.1, h.2]
  mul_mem' a b := (a.and b).mono fun _ h => by rw [mul_pow, h.1, h.2]
  neg_mem' a := a.mono fun _ h => by rw [← iterateFrobenius_def, map_neg, iterateFrobenius_def, h]

theorem frobenius_mem_Fb (h : x ∈ PrimeFieldClosureInTilt p) (l : ℤ) : frobeniusZPow p l x ∈ PrimeFieldClosureInTilt p := Eventually.mono h fun _ h => by rw [← map_pow, h]
theorem inv_mem_algClosurePrimeField (h : x ∈ PrimeFieldClosureInTilt p) : x⁻¹ ∈ PrimeFieldClosureInTilt p := Eventually.mono h fun _ h => by rw [inv_pow, h]
theorem norm_le_one_of_mem_algClosurePrimeField (h : x ∈ PrimeFieldClosureInTilt p) : ‖x‖ ≤ 1 :=
  (Eventually.exists h).elim fun n h => LF.norm_le_of_pow_eq (Nat.one_lt_pow n.factorial_ne_zero hp.1.one_lt) h
theorem norm_eq_one_of_mem_Fb (h : x ∈ PrimeFieldClosureInTilt p) (h0 : x ≠ 0) : ‖x‖ = 1 :=
  (norm_le_one_of_mem_algClosurePrimeField h).antisymm ((inv_le_one₀ (norm_pos_iff.2 h0)).1 (norm_inv x ▸ norm_le_one_of_mem_algClosurePrimeField (inv_mem_algClosurePrimeField h)))
theorem sharp_mem_completedUnramifiedIntegers (h : x ∈ PrimeFieldClosureInTilt p) : sharp x ∈ CompletedUnramifiedIntegers p K := (Eventually.exists h).elim fun n e =>
  ⟨Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨_, n.factorial_pos, by rw [← map_pow, e]⟩)), (CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField h)).le⟩

theorem exists_teich {n : ℕ} (hn : 0 < n) (h : u ^ p ^ n = u) : ∃ ω ∈ PrimeFieldClosureInTilt p, ω ^ p ^ n = ω ∧ sharp ω = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hn
  obtain ⟨ω, hω⟩ := exists_roots (u := fun m => u ^ p ^ (k * m)) fun m => Eq.trans (by ring) (congrArg (· ^ p ^ (k * m)) h)
  have : ω ^ p ^ (k + 1) = ω := sharp_ext fun m => by rw [map_pow, map_pow, hω, pow_right_comm, h]
  exact ⟨ω, LF.eventually_pow_eq hn this, this, by simpa using hω 0⟩

open Polynomial
abbrev evalInTilt (x : TiltCp p) : (PrimeFieldClosureInTilt p)[X] →+* TiltCp p := eval₂RingHom (PrimeFieldClosureInTilt p).subtype x

theorem norm_eval_sub_coeff_zero_le (hx : ‖x‖ ≤ 1) (g : (PrimeFieldClosureInTilt p)[X]) : ‖evalInTilt x g - (g.coeff 0).1‖ ≤ ‖x‖ := by
  rw [coe_eval₂RingHom, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, Subring.subtype_apply, add_sub_cancel_right]
  exact norm_sum_le_of_le_ultrametric (norm_nonneg _) fun i _ => nmul (norm_le_one_of_mem_algClosurePrimeField (g.coeff _).2) (pow_succ x i ▸ nmul (npow hx _) le_rfl)

theorem exists_norm_eval_eq_norm_pow {g : (PrimeFieldClosureInTilt p)[X]} (h : g ≠ 0) : ∃ m : ℕ, ∀ x : TiltCp p, ‖x‖ < 1 → ‖evalInTilt x g‖ = ‖x‖ ^ m := by
  obtain ⟨q, e, hq⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 0
  generalize rootMultiplicity 0 g = m at e
  have h1 := norm_eq_one_of_mem_Fb (q.coeff 0).2 (by simpa [X_dvd_iff] using hq)
  refine ⟨m, fun x hx => ?_⟩
  rw [e, map_mul, norm_mul, neq ((norm_eval_sub_coeff_zero_le hx.le q).trans_lt (h1 ▸ hx)), h1]; simp

theorem exists_curve {ι : Type} [Finite ι] {u : ι → ℂ_[p]} (h : ∀ i, ‖u i‖ ≤ 1) : ∃ ϖ : TiltCp p, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ i, ∃ g, CongruentModP (evalInTilt ϖ g) (u i) := by
  have key (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (σ : Emb p L) :
      ∃ ϖ : TiltCp p, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ a, ‖σ a‖ ≤ 1 → ∃ g, CongruentModP (evalInTilt ϖ g) (σ a) := by
    obtain ⟨U⟩ := LF.nonempty_unif p L
    obtain ⟨ϖ, hϖ⟩ := sharp_surj (σ U.π)
    have e : ‖ϖ‖ = ‖U.π‖ := by rw [← norm_sharp, hϖ, LF.norm_emb]
    have h (n : ℕ) (a : L) (ha : ‖a‖ ≤ 1) : ∃ g b, ‖b‖ ≤ ‖U.π‖ ^ n ∧ CongruentModP (evalInTilt ϖ g) (σ (a + b)) := by
      induction n generalizing a with
      | zero => exact ⟨0, -a, by simpa, by simpa using CongruentModP.zero⟩
      | succ n ih =>
        obtain ⟨t, ⟨t1, t2⟩, -⟩ := LF.existsUnique_digit U ha
        obtain ⟨ω, ω1, -, ω2⟩ := exists_teich (u := σ t) (LF.f_pos U) (by rw [← map_pow, t1])
        obtain ⟨g, b, hb, hg⟩ := ih ((a - t) / U.π) (by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ t2) (norm_nonneg _))
        refine ⟨C ⟨ω, ω1⟩ + g * X, b * U.π, by rw [norm_mul, pow_succ]; gcongr, ?_⟩
        have := (CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField ω1)).add (hg.mul (.self (e.trans_le U.lt.le)))
        rw [ω2, hϖ, ← map_mul, ← map_add, add_mul, div_mul_cancel₀ _ U.ne, ← add_assoc, add_sub_cancel] at this
        simpa using this
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mixed p).pos U.lt
    refine ⟨ϖ, e ▸ norm_pos_iff.2 U.ne, e ▸ U.lt, fun a ha => ?_⟩
    obtain ⟨g, b, hb, hg⟩ := h n a (LF.norm_emb σ a ▸ ha)
    exact ⟨g, hg.right (by rw [map_add, add_sub_cancel_left, LF.norm_emb]; exact hb.trans hn.le)⟩
  choose a ha using fun i => (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (u i) (mixed p).pos
  simp only [dist_eq_norm'] at ha
  let L := IntermediateField.adjoin ℚ_[p] (Set.range a)
  have : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let _ : NormedAlgebra ℚ_[p] L := { L.algebra' with norm_smul_le := fun r x => norm_smul_le r x.1 }
  obtain ⟨ϖ, h0, h1, hϖ⟩ := key L ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp L.val)
  exact ⟨ϖ, h0, h1, fun i => (hϖ ⟨a i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    (nle ((ha i).trans (mixed p).lt).le (h i))).imp fun _ e => e.right (ha i).le⟩

theorem exists_residue (h : ‖u‖ ≤ 1) : ∃ ω ∈ PrimeFieldClosureInTilt p, ‖u - sharp ω‖ < 1 := by
  obtain ⟨ϖ, -, h1, hϖ⟩ := exists_curve fun _ : Unit => h
  obtain ⟨g, hg⟩ := hϖ ()
  exact ⟨_, (g.coeff 0).2, (((hg.sub (.self (norm_le_one_of_mem_algClosurePrimeField (g.coeff 0).2))).le_iff le_sup_left).1
    (le_max_of_le_right (norm_eval_sub_coeff_zero_le h1.le g))).trans_lt (max_lt (mixed p).lt h1)⟩
end ArtinSoluble.C.Rec.Tower₄
