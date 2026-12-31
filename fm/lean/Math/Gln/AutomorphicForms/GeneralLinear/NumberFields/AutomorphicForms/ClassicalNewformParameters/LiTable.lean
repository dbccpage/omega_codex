import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.DimensionTwoMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.DirichletCharacterData

open Filter Complex MeasureTheory
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.Converse.Prime X
namespace LiConductorTable
variable {p : Nat.Primes} {d e m : ℕ} {F G δ S : LG p → ℂ} {β γ β' : Multiset ℂ}

theorem sp_eq {z : ℂ} {n : ℕ} (h : ‖z‖ = ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2)) (j c) : sp (p : ℕ) j c z = (z / ‖z‖) ^ j * spinChar n c := by
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  rw [sp, show -2 * Real.logb (p : ℕ) ‖z‖ = n by rw [h, Real.logb_rpow (by linarith) p1.ne']; ring, Nat.floor_natCast]

theorem semi_unit (h : ∀ z ∈ β, ‖z‖ = 1) : Semi F β ↔ ∀ g (n : ℕ), WeilGroup.deg g.1 = n → F g = (β.map (· ^ n)).sum := by
  have e (n c) : β.map (sp (p : ℕ) n c) = β.map (· ^ n) := Multiset.map_congr rfl fun z m => by simp [sp, h z m, spinChar_zero]
  simp only [Semi, e, and_iff_right_iff_imp]
  exact fun _ z m => ⟨0, by simp [h z m]⟩

theorem eq_of_semi (c : IsChar d F) (h : Means F β) (s : Semi F γ) : β = γ := (means_unique c h ((s_semi p d F γ c).1.1 s).1).symm

theorem dim (c : IsChar d F) (h : Means F β) : ∃ n : ℂ → ℕ, (∀ z ∈ β, ‖z‖ = ((p : ℕ) : ℝ) ^ (-(n z : ℝ) / 2)) ∧
    ∫ τ, F (τ, 1) ∂prob (WeilGroup.inertia p) = ((β.map (n · + 1)).sum : ℕ) ∧ (β.map (n · + 1)).sum ≤ d ∧ ((β.map (n · + 1)).sum = d → Semi F β) := by
  choose! n hn using h.1
  have e : (β.map (sp (p : ℕ) 0 1)).sum = ((β.map (n · + 1)).sum : ℕ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z m => by simp [sp_eq (hn z m), spinChar_at_one])
  have k := (Mass.zero c h 1).trans e
  refine ⟨n, hn, k, ?_, fun s => (s_semi p d F β c).1.2 ⟨h, s ▸ e⟩⟩
  have := norm_integral_le_of_norm_le_const (μ := prob (WeilGroup.inertia p)) (.of_forall fun τ => c.norm_le (τ, 1))
  rw [k, norm_natCast, probReal_univ, mul_one] at this
  exact_mod_cast this

theorem mean_zero (c : IsChar d F) (h : Means F β) : ∫ τ, F (τ, 1) ∂prob (WeilGroup.inertia p) = 0 ↔ β = 0 := by
  obtain ⟨n, -, e, -⟩ := dim c h
  rw [e, Nat.cast_eq_zero, Multiset.sum_eq_zero_iff, Multiset.eq_zero_iff_forall_notMem]
  simp

theorem swan_le_of_codim_le (a : IsChar d F) (b : IsChar e G) (c : ℝ) (h : ∀ s, codim (WeilGroup.inertia p) G s ≤ c * codim (WeilGroup.inertia p) F s) :
    swanIntegral (WeilGroup.inertia p) G ≤ c * swanIntegral (WeilGroup.inertia p) F := by
  have r {F : LG p → ℂ} {d} (h : IsChar d F) := (s_codim p _ d F inertial_top (h.comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))).2.1
  rw [swanIntegral, swanIntegral, ← integral_const_mul]
  exact integral_mono (r b) ((r a).const_mul c) h

variable (t : Tri F δ S m)
include t

theorem Tri.inl : Tri (fun τ => F (τ, 1)) (fun τ => δ (τ, 1)) (fun τ => S (τ, 1)) m := t.comp (MonoidHom.inl _ _) (.prodMk_left 1)

theorem swan_det_le : swanIntegral (WeilGroup.inertia p) δ ≤ swanIntegral (WeilGroup.inertia p) F := by
  simpa using swan_le_of_codim_le t.hf t.hδ 1 fun s => (t.inl.det_le ((inertial_top (p := p)).filtration.compact s)).trans_eq (one_mul _).symm

theorem swan_symmetricPower_le (hm : 1 ≤ m) : swanIntegral (WeilGroup.inertia p) S ≤ m * swanIntegral (WeilGroup.inertia p) F :=
  swan_le_of_codim_le t.hf t.hS m fun s => t.inl.sym_le ((inertial_top (p := p)).filtration.compact s) hm

theorem two {x y : ℂ} (h : Means F {x, y}) : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Semi δ {x * y} ∧ Semi S (sym m {x, y}) := by
  obtain ⟨n, a, -, b, s⟩ := dim t.hf h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at b s
  have hx : ‖x‖ = 1 := by simp [a x (by simp), show n x = 0 by omega]
  have hy : ‖y‖ = 1 := by simp [a y (by simp), show n y = 0 by omega]
  have s := (semi_unit (by simp [hx, hy])).1 (s (by omega))
  have v (g : LG p) (k : ℕ) (e : WeilGroup.deg g.1 = k) : F g = x ^ k + y ^ k ∧ F (g ^ 2) = (x ^ k) ^ 2 + (y ^ k) ^ 2 :=
    ⟨by simp [s g k e], by simp [s (g ^ 2) (k * 2) (by simp [e, mul_comm]), pow_mul]⟩
  refine ⟨hx, hy, (semi_unit (by simp [hx, hy])).2 fun g k e => ?_, (semi_unit ?_).2 fun g k e => ?_⟩
  · have := t.sq g
    rw [(v g k e).1, (v g k e).2] at this
    simp only [Multiset.map_singleton, Multiset.sum_singleton, mul_pow]
    linear_combination this / 2
  · simp only [Symm.pair_range, Multiset.mem_map]
    rintro _ ⟨i, -, rfl⟩
    simp [hx, hy]
  · rw [t.sym g _ _ (v g k e).1 (v g k e).2, Symm.pair_range, Multiset.map_map]
    exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, mul_pow, ← pow_mul, mul_comm k]

theorem bound (h : Means F β) (h' : Means S β') (hm : 1 ≤ m) : artin (WeilGroup.inertia p) S β' ≤ m * artin (WeilGroup.inertia p) F β := by
  have s := swan_symmetricPower_le t hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c := (s_mass s_codim p 2 F β t.hf h).2.1
  have k : (m + 1 : ℝ) - β'.card ≤ m * (2 - β.card) := by
    obtain c | c | c : β.card = 0 ∨ β.card = 1 ∨ β.card = 2 := by omega
    · have : (0 : ℝ) ≤ β'.card := by positivity
      simp [c]; linarith
    · have := t.inl.one_le Fields.isCompact_inertia (mt (mean_zero t.hf h).1 (by rintro rfl; simp at c))
      have : (1 : ℝ) ≤ β'.card := by
        exact_mod_cast Multiset.card_pos.2 fun z => by rw [(mean_zero t.hS h').2 z] at this; norm_num at this
      simp [c]; linarith
    · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 c
      rw [eq_of_semi t.hS h' (two t h).2.2.2, Symm.pair_range]; simp
  simp only [artin, t.hS.map_one, t.hf.map_one, natCast_re]
  push_cast
  linarith

theorem none (γ) : 1 < artin (WeilGroup.inertia p) F 0 ∧ artin (WeilGroup.inertia p) δ γ < artin (WeilGroup.inertia p) F 0 := by
  have := swan_det_le t
  have := swan_nonneg t.hf
  have : (0 : ℝ) ≤ γ.card := by positivity
  simp only [artin, t.hδ.map_one, t.hf.map_one, natCast_re, Multiset.card_zero]
  push_cast
  constructor <;> linarith

theorem single {b : ℂ} (h : Means F {b}) (h' : Means δ γ) : ‖b‖ = 1 ∧ artin (WeilGroup.inertia p) F {b} = artin (WeilGroup.inertia p) δ γ ∨
    artin (WeilGroup.inertia p) F {b} = 1 ∧ γ = {(p : ℕ) * b ^ 2} := by
  obtain ⟨n, a, e, l, s⟩ := dim t.hf h
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.mem_singleton, forall_eq] at a e l s
  obtain c | c : n b = 0 ∨ n b = 1 := by omega
  · have f := t.inl.fix Fields.isCompact_inertia (mt (mean_zero t.hf h).1 (by simp))
    rw [mean_congr Fields.isCompact_inertia t.inl.hδ.continuous f, c] at e
    have w : swanIntegral (WeilGroup.inertia p) F = swanIntegral (WeilGroup.inertia p) δ := by
      rw [swanIntegral, swanIntegral]
      congr; ext s
      rw [codim, codim, mean_congr ((inertial_top (p := p)).filtration.compact s) t.inl.hδ.continuous fun σ m => f σ (up_le m), t.hf.map_one, t.hδ.map_one]
      congr 1; push_cast; ring
    refine .inl ⟨by simp [a, c], ?_⟩
    simp [artin, w, (mean_zero t.hδ h').1 (by simpa using e), t.hf.map_one, t.hδ.map_one]
    norm_num
  have s := s (by omega)
  rw [c] at a
  have p0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have q : ((p : ℕ) : ℝ) * ‖b‖ ^ 2 = 1 := by
    rw [a, ← Real.rpow_natCast, ← Real.rpow_mul p0.le]; norm_num [Real.rpow_neg_one, p0.ne']
  have u : (b / ‖b‖) ^ 2 = (p : ℕ) * b ^ 2 := by
    have q' : ((p : ℕ) : ℂ) * (‖b‖ : ℂ) ^ 2 = 1 := by exact_mod_cast q
    rw [div_pow, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left q', mul_comm]
  refine .inr ⟨by simp [artin, (s_semi p 2 F _ t.hf).2 s, t.hf.map_one]; norm_num, eq_of_semi t.hδ h' ((semi_unit (by simpa using q)).2 fun g k e => ?_)⟩
  have := t.sq g
  rw [s.2 g k e, s.2 (g ^ 2) (k * 2) (by simp [e, mul_comm])] at this
  have r : (g.2 ^ 2).1.re = 2 * g.2.1.re ^ 2 - 1 := by
    have := Quaternion.normSq_def' g.2.1
    rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere] at this
    simp [sq] at this ⊢
    linarith
  simp only [Multiset.map_singleton, Multiset.sum_singleton, sp_eq a, spinChar_one, Prod.pow_snd, r, ← u] at this ⊢
  push_cast at this
  linear_combination this / 2

omit t
theorem eqn (B : Base) {M : ℕ} (hM : M ≠ 0) {ψ : DirichletCharacter ℂ M} (h : ψ.IsPrimitive) : ∃ μ ε, HasRationalFunctionalEquation (fun l => if (l : ℕ) ∣ M then 0 else {ψ (l : ℕ)}) μ M ε := by
  have : NeZero M := ⟨hM⟩
  obtain rfl | l : M = 1 ∨ 1 < M := by omega
  · obtain ⟨β, μ, a, ε, D⟩ := B.exists_data Automorphic.isChar_one
    have e (p : Nat.Primes) : β p = {1} := eq_of_semi Automorphic.isChar_one (D.2.2.2 p).1 ((semi_unit (by simp)).2 (by simp))
    have z (p : Nat.Primes) : a p = 0 := by rw [(D.2.2.2 p).2, e, artin, show (1 : B.Z → ℂ) ∘ B.j p = 1 from rfl, swan_one_eq_zero]; simp
    refine ⟨μ, ε, ?_⟩
    convert D.2.1 with p
    · rw [ite_eq_right p.2.not_dvd_one, e, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
    · simp [z]
  · exact ⟨_, _, DirichletCharacterData.eqn l h⟩

end LiConductorTable
open LiConductorTable

theorem s_table (B : Base) (hm : B.St_match) : St_table B := by
  have good {N} (χ : DirichletCharacter ℂ N) (b) {p : ℕ} (hp : p.Prime) (h : ¬p ∣ N) := Symm.roots_good χ b (p := p) (((ZMod.isUnit_prime_iff_not_dvd hp).2 h).map χ).ne_zero
  have key {κ N} {χ : DirichletCharacter ℂ N} {f b e ξ} (h : Normal κ χ f b e ξ) (m) : ∃ φ δ S, Tri φ δ S m ∧ ∀ p : Nat.Primes, Tri (φ ∘ B.j p) (δ ∘ B.j p) (S ∘ B.j p) m ∧
      Means (φ ∘ B.j p) (roots χ b p) ∧ N.factorization p = artin (WeilGroup.inertia p) (φ ∘ B.j p) (roots χ b p) := by
    obtain ⟨ρ, -, r, -⟩ := B.form κ N χ f b h.toIsEigen
    obtain ⟨δ, S, t⟩ := exists_tri (Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩) m
    exact ⟨_, δ, S, t, fun p => ⟨t.comp (B.j p).toMonoidHom (B.j p).continuous, (hm.2 κ N χ f b e ξ ρ h r).2.2.2 p⟩⟩
  refine ⟨fun κ N χ f b e ξ h => ?_, fun κ N χ f b e ξ h m m1 => ?_⟩
  · obtain ⟨φ, δ, S, t, l⟩ := key h 1
    refine ⟨fun p hp => ?_, fun p hp d z hz => ?_⟩
    · have : NeZero N := ⟨h.pos.ne'⟩
      obtain ⟨γ, μ, a, ε, D⟩ := B.exists_data t.hδ
      obtain ⟨_, _, E⟩ := eqn B χ.conductor_ne_zero χ.primitiveCharacter_isPrimitive
      obtain ⟨e1, -, e3, -⟩ := eqnApi.uniq D.2.1 E (by
        have : ∀ᶠ q : Nat.Primes in cofinite, ¬(q : ℕ) ∣ N :=
          ((Set.finite_le_nat N).preimage Subtype.val_injective.injOn).subset fun q hq => Nat.le_of_dvd h.pos (not_not.1 hq)
        filter_upwards [this] with q d
        obtain ⟨x, y, -, u, v⟩ := good χ b q.2 d
        rw [ite_eq_right fun k => d (k.trans χ.conductor_dvd_level), eq_of_semi (l q).1.hδ (D.2.2.2 q).1 (two (l q).1 (v ▸ (l q).2.1)).2.2.1, u]
        simpa using (χ.primitiveCharacter_apply_of_isCoprime (a := (q : ℕ)) (Nat.isCoprime_iff_coprime.2 (q.2.coprime_iff_not_dvd.2 d))).symm)
      obtain ⟨pp, d, -⟩ := Nat.mem_primeFactors.1 hp
      have e1 : γ p = if p ∣ χ.conductor then 0 else {χ.primitiveCharacter p} := congrFun e1 ⟨p, pp⟩
      obtain ⟨m', e4⟩ := D.2.2.2 ⟨p, pp⟩
      obtain ⟨t', m, e5⟩ := l ⟨p, pp⟩
      have e6 := seven B t.hδ D e3 p pp
      have r := Symm.roots_bad χ b (p := p) (χ.map_nonunit fun u => (ZMod.isUnit_prime_iff_not_dvd pp).1 u d)
      simp only [r, e6] at m e4 e5
      by_cases z : b p = 0
      · rw [ite_eq_left z] at e5
        have := none t' (γ p)
        rw [← e4, ← e5, Nat.one_lt_cast, Nat.cast_lt] at this
        rwa [ite_eq_right this.2.ne', ite_eq_right this.1.ne']
      rw [ite_eq_right z] at m e5
      have := single t' m m'
      rw [← e4, ← e5, Nat.cast_eq_one, Nat.cast_inj] at this
      obtain ⟨n, k⟩ | ⟨k, g⟩ := this
      · rwa [ite_eq_left k]
      have g := e1.symm.trans g
      by_cases c : p ∣ χ.conductor
      · simp [c] at g
      rw [ite_eq_right (by rw [k, Nat.factorization_eq_zero_of_not_dvd c]; simp), ite_eq_left k]
      rw [ite_eq_right c] at g
      exact (Multiset.singleton_inj.1 g).symm
    · obtain ⟨x, y, -, -, v⟩ := good χ b hp d
      have := two (l ⟨p, hp⟩).1 (v ▸ (l ⟨p, hp⟩).2.1)
      simp only [v, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      exact hz.elim (· ▸ this.1) (· ▸ this.2.1)
  · obtain ⟨φ, δ, S, t, l⟩ := key h m
    obtain ⟨β, μ, a, ε, D⟩ := B.exists_data t.hS
    refine ⟨S, β, μ, a, ε, t.hS, D, fun p hp => ?_⟩
    obtain ⟨m', e4⟩ := D.2.2.2 ⟨p, hp⟩
    obtain ⟨t', k, e5⟩ := l ⟨p, hp⟩
    refine ⟨(e4.trans_le (bound t' k m' m1)).trans_eq (by rw [← e5]), fun d => ?_⟩
    obtain ⟨x, y, -, -, v⟩ := good χ b hp d
    rw [v]
    exact eq_of_semi t'.hS m' (two t' (v ▸ k)).2.2.2

end GeneralLinearForms.ClassicalNewforms
