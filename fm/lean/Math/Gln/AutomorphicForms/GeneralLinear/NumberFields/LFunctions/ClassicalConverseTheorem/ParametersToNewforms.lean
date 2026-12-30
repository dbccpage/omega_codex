import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.LocalTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FunctionalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Classes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.DilatedCoefficients

open Complex MeasureTheory Filter CongruenceSubgroup
open Automorphic (IsChar)
open scoped Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Conv
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.ClassicalNewforms.X
variable {B : Base} {κ : ArchimedeanType} {φ : B.Z → ℂ} {a : ℕ → ℝ} {D : Datum κ}

variable (B) in
def Irr (φ : B.Z → ℂ) : Prop := IsChar 2 φ ∧ B.Still φ ∧ ∀ χ : B.Z → ℂ, IsChar 1 χ → ∫ g : B.Z.ker, χ g * φ g ∂GaussianFoundations.Zeros.haar B.Z = 0
variable (B) in
def Par (φ : B.Z → ℂ) (D : Datum κ) (a : ℕ → ℝ) : Prop := Irr B φ ∧ B.Data φ D.β (κ.shifts D.e 1) a D.ε ∧ D.Q = ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p

theorem datum (hd : B.St_data) (i : Irr B φ) {β e ε} (he : e = 0 ∨ e = 1 ∧ κ.k = 0) (h : B.Data φ β (κ.shifts e 1) a ε) : ∃ D : Datum κ, Par B φ D a ∧ D.β = β ∧ D.e = e ∧ D.ε = ε := by
  obtain ⟨-, r, Λ, n, hr, h1, h2⟩ := (hd 2 φ _ _ _ _ i.1 h).2 i.2.1
  obtain rfl : r = 0 := by simpa [hr] using i.2.2 1 Automorphic.isChar_one
  exact ⟨⟨β, e, _, ε, he, h.2.1.pos, h.2.1.norm, Λ, n, h1, h2⟩, ⟨i, h, rfl⟩, rfl, rfl, rfl⟩

theorem loc {d} (h : IsChar d φ) (p : Nat.Primes) : IsChar d (φ ∘ B.j p) := h.comp (B.j p).toMonoidHom (B.j p).continuous

theorem art {p : Nat.Primes} {d} {F : LG p → ℂ} (h : IsChar d F) (β) : artin (QuaternionForms.WeilGroup.inertia p) F β = d - β.card + swanIntegral (QuaternionForms.WeilGroup.inertia p) F := by
  rw [artin, h.map_one, natCast_re]

theorem Par.card (h : Par B φ D a) (p : Nat.Primes) (z : a p = 0) : (D.β p).card = 2 := by
  have e := (h.2.1.2.2.2 p).2
  have := swan_nonneg (loc h.1.1 p)
  rw [z, artin, (loc h.1.1 p).map_one, natCast_re] at e
  exact (Classes.card_le D p.2).antisymm (by exact_mod_cast (by linarith : ((2 : ℕ) : ℝ) ≤ (D.β p).card))

theorem Par.prim (hd : B.St_data) (h28 : St_dir B) (h : Par B φ D a) {M : ℕ} (ψ : DirichletCharacter ℂ M) (hM : 1 < M) (hψ : ψ.IsPrimitive) :
    ∃ φ', ∃ D' : Datum κ, ∃ a', Par B φ' D' a' ∧ (∀ l : ℕ, l.Prime → ¬l ∣ M → D'.β l = (D.β l).map (ψ l * ·) ∧ a' l = a l) ∧ (κ.k = 0 → (-1) ^ D'.e = ψ (-1) * (-1) ^ D.e) ∧
      (M.Prime → a M = 0 → D'.β M = 0 ∧ a' M = 2) := by
  obtain ⟨χ, -, c, s, -, -, g, u⟩ := h28 M ψ hM hψ
  have i : Irr B (χ * φ) := ⟨c.mul h.1.1, fun t => by rw [Pi.mul_apply, s t, h.1.2.1 t]; rfl, fun χ' c' => by simpa [mul_assoc] using h.1.2.2 _ (c'.mul c)⟩
  obtain ⟨e, he, sh, sg⟩ := infinity D.parity ψ.even_or_odd h.2.1.2.2.1 g
  obtain ⟨β, μ, a', ε, h'⟩ := B.exists_data i.1
  obtain rfl := ((hd 2 _ _ _ _ _ i.1 h').2 i.2.1).1 _ sh
  obtain ⟨D', P, rfl, rfl, rfl⟩ := datum hd i he h'
  refine ⟨_, D', a', P, fun l hl n => ?_, sg, fun hl z => ?_⟩
  · obtain ⟨l, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    obtain ⟨m1, e1⟩ := h.2.1.2.2.2 l
    obtain ⟨m2, e2⟩ := h'.2.2.2 l
    obtain ⟨m3, e3⟩ := good (x := ψ (l : ℕ)) (loc c l) (by simpa [n] using (u l).1) m1
    have := means_unique (loc i.1 l) m3 m2
    refine ⟨this, ?_⟩
    rw [e1, e2, art (loc i.1 l), art (loc h.1.1 l), this, Multiset.card_map, ← e3]; rfl
  · obtain ⟨l, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = M := ⟨⟨M, hl⟩, rfl⟩
    obtain ⟨m, e0⟩ := u l
    obtain ⟨m2, e2⟩ := h'.2.2.2 l
    obtain ⟨m3, e3⟩ := bad (loc h.1.1 l) (unram (loc h.1.1 _) (h.2.1.2.2.2 _).1 (h.card _ z)).1 (by simpa using m)
    have := means_unique (loc i.1 l) m3 m2
    rw [art (loc c l)] at e0
    rw [show swanIntegral _ (χ ∘ B.j l) = 0 by simpa [hl.factorization_self] using e0, mul_zero] at e3
    refine ⟨this, ?_⟩
    rw [e2, art (loc i.1 l), this, show swanIntegral _ ((χ * φ) ∘ B.j l) = 0 from e3]; simp

theorem Par.twist (hd : B.St_data) (h28 : St_dir B) (h : Par B φ D a) (p j : ℕ) (ψ : DirichletCharacter ℂ (p ^ j)) (hp : p.Prime) :
    ∃ D' : Datum κ, (∃ φ' a', Par B φ' D' a') ∧ D.Twist D' p ψ := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have c {l : ℕ} (hl : l.Prime) (n : l ≠ p) : l.Coprime (p ^ j) := ((Nat.coprime_primes hl hp).2 n).pow_right j
  by_cases e : ψ = 1
  · subst e
    refine ⟨D, ⟨_, _, h⟩, fun l hl n => ?_, fun _ => ?_⟩
    · simp [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 (c hl n))]
    · rw [MulChar.one_apply isUnit_one.neg, one_mul]
  have := ψ.conductor_ne_zero
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one] at e
  obtain ⟨φ', D', a', P, u, s, -⟩ := h.prim hd h28 _ (by omega) ψ.primitiveCharacter_isPrimitive
  refine ⟨D', ⟨_, _, P⟩, fun l hl n => ?_, fun k => ?_⟩
  · rw [(u l hl fun d => hl.coprime_iff_not_dvd.1 (c hl n) (d.trans ψ.conductor_dvd_level)).1]
    simpa using congrArg (fun x => (D.β l).map (x * ·)) (ψ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.2 (c hl n)))
  · rw [s k]
    simpa using ψ.primitiveCharacter_apply_of_isCoprime (a := -1) isCoprime_one_left.neg_left

theorem Par.level (hd : B.St_data) (h28 : St_dir B) {N : ℕ} (hN : N ≠ 0) (h : Par B φ D (N.factorization ·)) : D.Level N := by
  refine ⟨h.2.2.trans (prod_fact hN), fun q hq n => ?_⟩
  have z := Nat.factorization_eq_zero_of_not_dvd n
  have c := h.card ⟨q, hq⟩ (by simp [z])
  refine ⟨c, (unram (loc h.1.1 ⟨q, hq⟩) (h.2.1.2.2.2 _).1 c).2, fun ψ e => ?_⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨φ', D', a', P, u, s, t⟩ := h.prim hd h28 ψ hq.one_lt
    (((Nat.dvd_prime hq).1 ψ.conductor_dvd_level).resolve_left (mt DirichletCharacter.eq_one_iff_conductor_eq_one.2 e))
  replace t := t hq (by simp [z])
  replace u := fun l (hl : l.Prime) (n : l ≠ q) => u l hl (mt (Nat.prime_dvd_prime_iff_eq hl hq).1 n)
  refine ⟨D', ⟨fun l hl n => (u l hl n).1, s⟩, ?_, t.1⟩
  have m := pow_ne_zero 2 hq.ne_zero
  rw [P.2.2, ← Nat.cast_pow, ← Nat.cast_mul, ← prod_fact (mul_ne_zero hN m), Nat.factorization_mul hN m, hq.factorization_pow]
  congr; ext l; congr 1
  by_cases n : l = q
  · simp [n, t.2, z]
  · simp [(u l l.2 n).2, n]

end Conv
open Conv

theorem s_conv (B : Base) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) (h8 : All St_hecke) (h11 : All St_eqn) (h13 : AtkinLehner) (h15 : B.St_data)
    (h23 : ForAllData St_series) (h26 : ForAllData BookerConverseModularity) (h27 : ForAllData St_cusps) (h28 : St_dir B) : St_conv B := fun κ ρ β e ε N hN he s i h => by
  obtain ⟨D, P, rfl, rfl, rfl⟩ := datum (φ := fun z => (ρ z).1.trace) h15 ⟨Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩, fun t => by simp only [s, map_one], fun χ => orth ρ s i⟩ he h
  have L := P.level h15 h28 hN.ne'
  obtain ⟨χ, h0, hχ⟩ := h26 κ D N L
  have v := h27 κ D {A | ∃ φ a, Par B φ A a} ⟨_, _, P⟩ (fun A ⟨φ, a, h⟩ => h.twist h15 h28) N hN fun γ m => by
    rw [h0 γ (Gamma1_in_Gamma0 N m), ((Gamma1_mem N γ).1 m).2.1, map_one, one_smul]
  have F := ((h4 κ N hN).1 χ _).2 ⟨v, h0⟩
  have x := (h23 κ D).1
  have c := ((h3 κ).1 _ _ x).1
  have E : IsEigen κ χ D.f fun p => (D.β p).sum := by
    refine ⟨hN, F, fun z => ?_, fun p hp n => ?_⟩
    · rw [z, ((h3 κ).1 _ _ Cusps.ex_zero).1] at c
      simpa [← c] using Classes.c_one D
    obtain ⟨F', r, -⟩ := h8 κ N χ hN _ p F hp
    obtain ⟨A, hA⟩ := (h3 κ).2
    refine Cusps.ex_uniq (hA _ (((h4 κ N hN).1 χ _).1 F').1 F'.act_up_one).1 (Cusps.ex_congr (Cusps.ex_smul _ x) fun m => mul_left_cancel₀ (sqrt_ne hp.pos) ?_)
    have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have q0 := sqrt_ne hp.pos
    have q2 : (√(p : ℝ) : ℂ) ^ 2 = p := by exact_mod_cast (sqrt_sq' p).symm
    rw [r, c, Classes.c_rec D hp, Classes.e2, ite_eq_left (L.2 p hp n).1, hχ p hp n, Classes.dl, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> rw [q2] <;> ring
  obtain ⟨M, ψ, g, b, e', ξ, Nm, al, -⟩ := h13.source E
  obtain ⟨u1, u2, u3, u4⟩ := s_uniq _ _ _ _ _ _ _ _ (h11 κ M ψ Nm.pos _ _ _ _ Nm).1 (WeakFunctionalEquation.of_eqn (Classes.datum_functionalEquation D)) (by
    refine (Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ al.and (eventually_gt_atTop N))).mono fun p ⟨k, l⟩ => ?_
    have n := Nat.not_dvd_of_pos_of_lt hN l
    obtain ⟨k1, k2⟩ := k p.2
    obtain ⟨c2, c1, -⟩ := L.2 p p.2 n
    obtain ⟨y, z, w⟩ := Multiset.card_eq_two.1 c2
    refine (Symm.roots_of ψ b (x := y) (y := z) (by simp [k1, w]) (by simp [k2, hχ p p.2 n, w])).trans ?_
    rw [← w]
    exact Multiset.filter_eq_self.2 fun t m o => by simpa [o] using c1 t m)
  obtain rfl : M = N := by exact_mod_cast u3.trans L.1
  obtain rfl : e' = D.e := by
    have := Nm.parity
    rcases κ with w | t
    · rw [he.resolve_right fun k => by simp only [ArchimedeanType.k] at k; omega]
      by_contra o
      obtain rfl : e' = 1 := by omega
      exact Nm.ne (by simpa [ArchimedeanType.refl, self_eq_neg] using this.2)
    · exact parity this.1 (by omega) u2
  exact ⟨ψ, g, b, ξ, Nm, u4.symm, fun p hp => congrFun u1 ⟨p, hp⟩⟩

end GeneralLinearForms.ClassicalNewforms
