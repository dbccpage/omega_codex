import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
namespace SimpleTraceFormula.Aux

theorem no_swap {P P' : Ideal Zb} [P.IsPrime] [P'.IsPrime] {β : Zb} (hP : β * (β - 1) ∈ P)
    (a1 : β ∈ P → β ∈ P' ∧ 1 - β ∈ P') (a2 : β - 1 ∈ P → β - 1 ∈ P' ∧ -β ∈ P') : False := by
  have h1 : (1 : Zb) ∉ P' := fun e => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 e)
  rcases (Ideal.IsPrime.mem_or_mem inferInstance hP) with e | e
  · obtain ⟨p, q⟩ := a1 e
    exact h1 (by simpa using P'.add_mem q p)
  · obtain ⟨p, q⟩ := a2 e
    refine h1 ?_
    have t := P'.neg_mem (P'.add_mem p q)
    have e3 : -(β - 1 + -β) = 1 := by ring
    rwa [e3] at t

theorem beta_ex {P : Ideal Zb} {N s : ℕ} (hN : (N : Zb) ∈ P) {δ : Qb} (h : δ ^ 2 = 1 - 8 * N * s) :
    ∃ β : Zb, (β : Qb) = (1 + δ) / 2 ∧ β * (β - 1) ∈ P := by
  have h2 : (2 : Qb) ≠ 0 := two_ne_zero
  let β₀ : Qb := (1 + δ) / 2
  have hβ : β₀ ^ 2 - β₀ + 2 * N * s = 0 := by
    simp only [β₀]; field_simp; ring_nf; rw [h]; ring
  have ib : IsIntegral ℤ β₀ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 * N * s : ℤ), ?_, ?_⟩
    · have : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 * N * s : ℤ) : Polynomial ℤ) =
        Polynomial.X ^ 2 + (- Polynomial.X + Polynomial.C (2 * N * s : ℤ)) := by ring
      rw [this]
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      simp only [Polynomial.degree_neg, Polynomial.degree_X]
      refine max_lt (by norm_num) (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      simpa using hβ
  obtain ⟨β, hb⟩ : ∃ β : Zb, algebraMap Zb Qb β = β₀ := ⟨⟨β₀, ib⟩, rfl⟩
  refine ⟨β, hb, ?_⟩
  have : β * (β - 1) = - (((2 * s : ℕ) : Zb) * (N : Zb)) := by
    apply RingOfIntegers.ext
    change algebraMap Zb Qb _ = algebraMap Zb Qb _
    rw [map_mul, map_sub, map_one, map_neg, map_mul, map_natCast, map_natCast, hb]
    push_cast
    linear_combination hβ
  rw [this]
  exact P.neg_mem (P.mul_mem_left _ hN)

theorem smul_beta {δ : Qb} {β : Zb} (hb : (β : Qb) = (1 + δ) / 2) {g : G} (hs : g δ = -δ) : g • β = 1 - β := by
  have h2 : (2 : Qb) ≠ 0 := two_ne_zero
  apply RingOfIntegers.ext
  change g (β : Qb) = algebraMap Zb Qb (1 - β)
  rw [map_sub, map_one]
  change g (β : Qb) = 1 - (β : Qb)
  rw [hb]
  simp only [map_div₀, map_add, map_one, hs, map_ofNat]
  field_simp; ring

theorem sq_cases {d : ℕ} {δ : Qb} (h : δ ^ 2 = -(d : Qb)) (g : G) : g δ = δ ∨ g δ = -δ := by
  have e : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, h]; simp only [map_neg, map_natCast]
  have : (g δ - δ) * (g δ + δ) = 0 := by ring_nf; rw [e]; ring
  rcases mul_eq_zero.1 this with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (eq_neg_of_add_eq_zero_left e)

theorem dec_fix {P : Ideal Zb} [P.IsMaximal] {d : ℕ} {δ : Qb} (h : δ ^ 2 = -(d : Qb)) {β : Zb}
    (hb : (β : Qb) = (1 + δ) / 2) (hP : β * (β - 1) ∈ P) {g : G} (hg : g ∈ Dec P) : g δ = δ := by
  have hg' : g • P = P := hg
  have stab : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    have := Ideal.smul_mem_pointwise_smul g x P hx
    rwa [hg'] at this
  refine (sq_cases h g).resolve_right fun hs => no_swap (P := P) (P' := P) hP (fun e => ⟨e, ?_⟩) fun e => ⟨e, ?_⟩
  · have := stab _ e; rwa [smul_beta hb hs] at this
  · have := stab _ e
    rw [smul_sub, smul_beta hb hs, smul_one] at this
    have e3 : 1 - β - 1 = -β := by ring
    rwa [e3] at this

theorem nat_sq {ℓ ℓ' : ℕ} (hp : ℓ.Prime) (hp' : ℓ'.Prime) (hne : ℓ ≠ ℓ') {r : ℚ} (h : r ^ 2 = ((ℓ * ℓ' : ℕ) : ℚ)) :
    False := by
  have : IsSquare ((ℓ * ℓ' : ℕ) : ℚ) := ⟨r, by rw [← h]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨c, hc⟩ := this
  have h1 : ℓ ∣ c * c := hc ▸ Dvd.intro _ rfl
  obtain ⟨e, rfl⟩ := (Nat.Prime.dvd_mul hp).1 h1 |>.elim id id
  have h2 : ℓ' = ℓ * (e * e) := by
    have : ℓ * ℓ' = ℓ * (ℓ * (e * e)) := by rw [hc]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h3 : ℓ ∣ ℓ' := h2 ▸ Dvd.intro _ rfl
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').1 h3)

theorem ex_quad (P : Ideal Zb) {N₀ : ℕ} (hN0 : 0 < N₀) (hN : (N₀ : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ (δ : Qb) (d : ℕ) (β : Zb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧ δ ∉ N ∧
      (β : Qb) = (1 + δ) / 2 ∧ β * (β - 1) ∈ P := by
  classical
  have : NeZero (8 * N₀) := ⟨by omega⟩
  have inf := Nat.infinite_setOfPred_prime_and_eq_mod (q := 8 * N₀) (a := -1) (by simp)
  have root : ∀ ℓ : ℕ, ∃ δ : Qb, δ ^ 2 = -(ℓ : Qb) := fun ℓ => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose δ hδ using root
  have bet : ∀ ℓ ∈ {p : ℕ | p.Prime ∧ (p : ZMod (8 * N₀)) = -1}, ∃ β : Zb,
      (β : Qb) = (1 + δ ℓ) / 2 ∧ β * (β - 1) ∈ P := by
    rintro ℓ ⟨hp, hm⟩
    have : ((ℓ + 1 : ℕ) : ZMod (8 * N₀)) = 0 := by push_cast; rw [hm]; ring
    obtain ⟨s, hs⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this
    refine beta_ex (N := N₀) (s := s) hN ?_
    rw [hδ]
    have : ((ℓ : Qb) + 1) = 8 * N₀ * s := by exact_mod_cast hs
    linear_combination -this
  by_contra hcon
  push Not at hcon
  have hin : ∀ ℓ ∈ {p : ℕ | p.Prime ∧ (p : ZMod (8 * N₀)) = -1}, δ ℓ ∈ N := fun ℓ hℓ => by
    by_contra hn
    obtain ⟨β, h1, h2⟩ := bet ℓ hℓ
    exact hcon (δ ℓ) ℓ β hℓ.1.pos (hδ ℓ) hn h1 h2
  have fi : (Gal N).FiniteIndex := ⟨by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  let c : ℕ → (G ⧸ Gal N → Prop) := fun ℓ C => C.out (δ ℓ) = δ ℓ
  obtain ⟨ℓ, hℓ, ℓ', hℓ', hne, he⟩ := inf.exists_ne_map_eq_of_mapsTo (f := c) (Set.mapsTo_univ _ _) Set.finite_univ
  have key : ∀ (g : G) (t : ℕ), t ∈ {p : ℕ | p.Prime ∧ (p : ZMod (8 * N₀)) = -1} →
      (c t (g : G ⧸ Gal N) ↔ g (δ t) = δ t) := fun g t ht => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Gal N) g
    have : (QuotientGroup.mk g : G ⧸ Gal N).out (δ t) = g (δ t) := by
      rw [e]
      change (g * h.1) (δ t) = _
      rw [AlgEquiv.mul_apply, mem_Gal.1 h.2 _ (hin t ht)]
    simp only [c, this]
  have fixed : ∀ g : G, g (δ ℓ * δ ℓ') = δ ℓ * δ ℓ' := fun g => by
    have e := (key g ℓ hℓ).symm.trans ((iff_of_eq (congrFun he _)).trans (key g ℓ' hℓ'))
    rw [map_mul]
    rcases sq_cases (hδ ℓ) g with a | a <;> rcases sq_cases (hδ ℓ') g with b | b
    · rw [a, b]
    · rw [a, e.1 a]
    · rw [e.2 b, b]
    · rw [a, b]; ring
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (mem_of_fixed (k := ⊥) fun g _ => fixed g)
  refine nat_sq hℓ.1 hℓ'.1 hne (r := r) ((algebraMap ℚ Qb).injective ?_)
  rw [map_pow, hr, map_natCast, mul_pow, hδ, hδ]
  push_cast; ring
end SimpleTraceFormula.Aux
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.Loc IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {x : Pt} {m : ℕ} [NeZero m]
instance fdSup (x : Pt) (m : ℕ) [NeZero m] : FiniteDimensional ℚ ↥(x.k ⊔ cyc m) :=
  IntermediateField.finiteDimensional_sup _ _
noncomputable def cyclotomicPoint (x : Pt) (m : ℕ) [NeZero m] : Pt := ptP (x.k ⊔ cyc m) inferInstance x.P x.max
theorem cyclotomicPoint_field : (cyclotomicPoint x m).k = x.k ⊔ cyc m := rfl
theorem le_cyclotomicPoint : x.IsLocalExtension (cyclotomicPoint x m) := ⟨le_sup_left, rfl⟩
theorem gal_cyclotomicPoint : Gal (cyclotomicPoint x m).k = Gal x.k ⊓ Gal (cyc m) := IntermediateField.fixingSubgroup_sup
theorem ep_commutator_eq_one (a b : G) : ClassFieldsTheory.R.ep m (a * b * a⁻¹ * b⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ClassFieldsTheory.R.ep m a) (ClassFieldsTheory.R.ep m b), mul_assoc, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel]
theorem cyclotomicPoint_abelian : x.Ab (cyclotomicPoint x m) := ClassFieldsTheory.I.loc_ab le_cyclotomicPoint ⟨le_sup_left, inferInstance, fun a ha b hb => by
  rw [gal_cyclotomicPoint]
  exact ⟨(Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).mul_mem ha hb) ((Gal x.k).inv_mem ha))
    ((Gal x.k).inv_mem hb), ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (ep_commutator_eq_one a b)⟩⟩
theorem inertia_le_decomposition_cyclotomicPoint (hm : ClassFieldsTheory.R.Out m x.P) : LocalInertiaGroup x.k x.P ≤ (cyclotomicPoint x m).D := fun g hg => by
  have := x.max
  refine ⟨Ideal.inertia_le_stabilizer _ hg.1, ?_⟩
  change g ∈ Gal (cyclotomicPoint x m).k
  rw [gal_cyclotomicPoint]
  exact ⟨hg.2, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia hm hg.1)⟩
theorem frob_rel {y : Pt} (h : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ y.D) {φ : G} (hφ : IsFrob x.k x.P φ) {g : G}
    (hg : g ∈ x.D) : ∃ j : ℤ, (φ ^ j)⁻¹ * g ∈ y.D := by
  obtain ⟨u, hu, h1⟩ := exists_mem_weilGroup_inv_mul_mem_gal y.k hg
  have h2 : u⁻¹ * g ∈ y.D := by rw [ab_D h]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (weilGroup_le_loc hu)) hg, h1⟩
  exact ⟨_, by simpa [mul_assoc] using mul_mem (hI (frob_dec hφ hu)) h2⟩
theorem frob_pow {n : ℕ} (hm : ClassFieldsTheory.R.Out m x.P) (hq : m ∣ GaloisComparison.qq x.k x.P ^ n - 1) (hq0 : 0 < GaloisComparison.qq x.k x.P)
    {φ : G} (hφ : IsFrob x.k x.P φ) : φ ^ n ∈ (cyclotomicPoint x m).D := by
  have := x.max
  have h1 := frob_loc hφ
  refine ⟨pow_mem h1.1 n, ?_⟩
  change φ ^ n ∈ Gal (cyclotomicPoint x m).k
  rw [gal_cyclotomicPoint]
  refine ⟨pow_mem h1.2 n, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (Units.ext ?_)⟩
  obtain ⟨c, hc⟩ := hq
  have e : GaloisComparison.qq x.k x.P ^ n = m * c + 1 := by have := Nat.one_le_pow n _ hq0; omega
  rw [map_pow, Units.val_pow_eq_pow_val, ClassFieldsTheory.R.modCyclotomicChar_frobenius hm hφ, ← Nat.cast_pow, e]
  simp
theorem cyc_data {n : ℕ} (hm : ClassFieldsTheory.R.Out m x.P) (hq : m ∣ GaloisComparison.qq x.k x.P ^ n - 1) (hq0 : 0 < GaloisComparison.qq x.k x.P)
    {f : x.K →+* (cyclotomicPoint x m).K} (hf : x.IsExt (cyclotomicPoint x m) f) :
    letI := f.toAlgebra; IsGalois x.K (cyclotomicPoint x m).K ∧ FiniteDimensional x.K (cyclotomicPoint x m).K ∧
      (∃ σ : (cyclotomicPoint x m).K ≃ₐ[x.K] (cyclotomicPoint x m).K, ∀ τ, τ ∈ Subgroup.zpowers σ) ∧
      ∀ g ∈ x.D, g ^ n ∈ (cyclotomicPoint x m).D := by
  letI := f.toAlgebra
  have hab : x.Ab (cyclotomicPoint x m) := cyclotomicPoint_abelian
  have hnor : ∀ g ∈ x.D, ∀ h ∈ (cyclotomicPoint x m).D, g * h * g⁻¹ ∈ (cyclotomicPoint x m).D := fun g hg h hh => by
    have := hab.2 g hg h (L.D_le hab.1 hh)
    simpa [mul_assoc] using mul_mem this hh
  obtain ⟨hG, r, rs, rk, -, -⟩ := ClassFieldsTheory.locGal x (cyclotomicPoint x m) hab.1 hnor f hf
  have := x.fd
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  have hφD : φ ∈ x.D := frob_loc hφ
  have key : ∀ g : x.D, ∃ j : ℤ, r g = r ⟨φ, hφD⟩ ^ j := fun g => by
    obtain ⟨j, hj⟩ := frob_rel hab.1 (inertia_le_decomposition_cyclotomicPoint hm) hφ g.2
    refine ⟨j, ?_⟩
    have : r ((⟨φ, hφD⟩ ^ j)⁻¹ * g) = 1 := (rk _).2 (by simpa using hj)
    rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at this
    exact this.symm
  refine ⟨hG, fin_ext hab.1.1 hf, ⟨r ⟨φ, hφD⟩, fun τ => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨g, rfl⟩ := rs τ
    obtain ⟨j, hj⟩ := key g
    exact hj ▸ Subgroup.zpow_mem_zpowers _ j
  · obtain ⟨j, hj⟩ := key ⟨g, hg⟩
    have h1 : r ⟨φ, hφD⟩ ^ n = 1 := by rw [← map_pow]; exact (rk _).2 (frob_pow hm hq hq0 hφ)
    have : r (⟨g, hg⟩ ^ n) = 1 := by
      rw [map_pow, hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
    simpa using (rk _).1 this
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain WeilDeligneTheory.F NumberField
namespace SimpleTraceFormula.Aux

structure Fd (x : Pt) (n m : ℕ) [NeZero m] (E M : Fld) (τ φ : G) : Prop where
  fE : FiniteDimensional ℚ E
  fM : FiniteDimensional ℚ M
  tc : ∀ f : E →+* ℝ, False
  go : GalOver E M
  ab : AbG E M
  hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal E ∧ ClassFieldsTheory.R.ep m g = 1
  le : x.k ≤ E
  D : x.D ≤ Gal E
  frob : IsFrob x.k x.P φ
  gen : ∀ g ∈ Gal E, ∃ j : ℤ, ClassFieldsTheory.R.ep m g = ClassFieldsTheory.R.ep m φ ^ j
  ord : orderOf (ClassFieldsTheory.R.ep m φ) = n
  nor : ∀ g ∈ Gal E, τ * g * τ⁻¹ ∈ Gal E ∧ τ⁻¹ * g * τ ∈ Gal E
  tk : τ ∈ Gal x.k
  sep : ∃ b : 𝓞 E, ¬ (algebraMap (𝓞 E) Zb b ∈ x.P ↔ algebraMap (𝓞 E) Zb b ∈ τ • x.P)

theorem out_q (x : Pt) {n m : ℕ} (hn : 0 < n) (hm : m = x.q ^ n - 1) : ClassFieldsTheory.R.Out m x.P := fun e => by
  have h1 := F.q_mem x
  have hq : 1 ≤ x.q ^ n := Nat.one_le_pow _ _ (by have := one_lt_residueCard₁₃ x.k x.P; unfold Pt.q; omega)
  have : ((m : ℕ) : Zb) + 1 = (x.q : Zb) ^ n := by
    rw [hm]; exact_mod_cast Nat.sub_add_cancel hq
  have h2 : (1 : Zb) ∈ x.P := by
    have h3 : (x.q : Zb) ^ n ∈ x.P := Ideal.pow_mem_of_mem _ h1 _ hn
    rw [← this] at h3
    exact (Ideal.add_mem_iff_right _ e).1 h3
  have := x.max
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h2)

theorem ord_q (x : Pt) {n m : ℕ} [NeZero m] (hn : 0 < n) (hm : m = x.q ^ n - 1) {φ : G}
    (hφ : IsFrob x.k x.P φ) : orderOf (ClassFieldsTheory.R.ep m φ) = n := by
  have := x.max
  have ho := out_q x hn hm
  have hv : (ClassFieldsTheory.R.ep m φ : ZMod m) = x.q := ClassFieldsTheory.R.modCyclotomicChar_frobenius ho hφ
  have h2 : 2 ≤ x.q := one_lt_residueCard₁₃ x.k x.P
  have hq : 1 ≤ x.q ^ n := Nat.one_le_pow _ _ (by omega)
  have key : ∀ i : ℕ, ClassFieldsTheory.R.ep m φ ^ i = 1 ↔ m ∣ x.q ^ i - 1 := fun i => by
    have hi : 1 ≤ x.q ^ i := Nat.one_le_pow _ _ (by omega)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hi, ← Units.val_eq_one, Units.val_pow_eq_pow_val, hv]
    push_cast
    exact sub_eq_zero.symm
  rw [orderOf_eq_iff hn]
  refine ⟨(key n).2 (by rw [← hm]), fun i hi h0 e => ?_⟩
  have h3 : m ≤ x.q ^ i - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow h0.ne' (by omega))) ((key i).1 e)
  have := Nat.pow_lt_pow_right (show 1 < x.q by omega) hi
  have h5 : 1 ≤ x.q ^ i := Nat.one_le_pow _ _ (by omega)
  omega

theorem ex_fd (x : Pt) {n m : ℕ} [NeZero m] (hn : 0 < n) (hm : m = x.q ^ n - 1) :
    ∃ E M τ φ, Fd x n m E M τ φ := by
  have := x.max
  have := x.fd
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  have ho := out_q x hn hm
  let H : Subgroup G := Gal x.k ⊓ (Subgroup.zpowers (ClassFieldsTheory.R.ep m φ)).comap (ClassFieldsTheory.R.ep m)
  have fkC : FiniteDimensional ℚ ↥(x.k ⊔ cyc m) := BrauerLocalSplitting.fdSup x m
  have hle : Gal (x.k ⊔ cyc m) ≤ H := fun g hg => ⟨(mem_Gal_sup.1 hg).1, by
    change ClassFieldsTheory.R.ep m g ∈ Subgroup.zpowers (ClassFieldsTheory.R.ep m φ)
    rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 (mem_Gal_sup.1 hg).2]; exact one_mem _⟩
  have hop : IsOpen (H : Set G) := Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  let Hc : ClosedSubgroup G := ⟨H, Subgroup.isClosed_of_isOpen _ hop⟩
  let E₁ : Fld := IntermediateField.fixedField H
  have gE₁ : Gal E₁ = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have l₁ : E₁ ≤ x.k ⊔ cyc m := ClassFieldsTheory.R.le_of_Gal (gE₁ ▸ hle)
  have fE₁ : FiniteDimensional ℚ E₁ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion l₁).toLinearMap (IntermediateField.inclusion l₁).injective
  obtain ⟨δ, d, β, d0, hδ, hnot, hb, hP⟩ := ex_quad x.P (by have := one_lt_residueCard₁₃ x.k x.P; unfold Pt.q; omega) (F.q_mem x) E₁
  let E₀ : Fld := IntermediateField.adjoin ℚ {δ}
  have fE₀ : FiniteDimensional ℚ E₀ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  let E : Fld := E₁ ⊔ E₀
  have fE : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  let M : Fld := E ⊔ cyc m
  have fC : FiniteDimensional ℚ (cyc m) := by
    have := fkC
    exact FiniteDimensional.of_injective (IntermediateField.inclusion (le_sup_right : cyc m ≤ x.k ⊔ cyc m)).toLinearMap
      (IntermediateField.inclusion (le_sup_right : cyc m ≤ x.k ⊔ cyc m)).injective
  have fM : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have gE : ∀ g, g ∈ Gal E ↔ g ∈ H ∧ g δ = δ := fun g => by
    rw [mem_Gal_sup, gE₁, mem_Gal_adjoin]
  have hδE : δ ∈ E := (le_sup_right : E₀ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ δ)
  have DE : x.D ≤ Gal E := fun g hg => by
    obtain ⟨j, hj⟩ := BrauerLocalSplitting.frob_rel BrauerLocalSplitting.le_cyclotomicPoint (BrauerLocalSplitting.inertia_le_decomposition_cyclotomicPoint ho) hφ hg
    have h1 : ((φ ^ j)⁻¹ * g : G) ∈ Gal (BrauerLocalSplitting.cyclotomicPoint x m).k := hj.2
    rw [BrauerLocalSplitting.gal_cyclotomicPoint] at h1
    have h2 := ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 h1.2
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h2
    refine (gE g).2 ⟨⟨hg.2, ?_⟩, dec_fix hδ hb hP hg.1⟩
    exact ⟨j, h2⟩
  obtain ⟨τ, hτ, hτδ⟩ : ∃ τ ∈ Gal E₁, τ δ ≠ δ := by
    by_contra hc
    push Not at hc
    exact hnot (mem_of_fixed hc)
  have τs : τ δ = -δ := (sq_cases hδ τ).resolve_left hτδ
  have nr : ∀ s ∈ H, ∀ g ∈ Gal E, s * g * s⁻¹ ∈ Gal E := fun s hs g hg => by
    have h1 := (gE g).1 hg
    refine (gE _).2 ⟨H.mul_mem (H.mul_mem hs h1.1) (H.inv_mem hs), ?_⟩
    have h2 : g (s⁻¹ δ) = s⁻¹ δ := by
      rcases sq_cases hδ s⁻¹ with e | e <;> rw [e]
      · exact h1.2
      · rw [map_neg, h1.2]
    simp only [AlgEquiv.mul_apply, h2]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal E ∧ ClassFieldsTheory.R.ep m g = 1 := fun g => by
    rw [mem_Gal_sup, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff]
  have hτH : τ ∈ H := gE₁ ▸ hτ
  refine ⟨E, M, τ, φ, fE, fM, fun f => ?_, ⟨le_sup_left, fun g hg h hh => ?_⟩,
    ⟨le_sup_left, fM, fun a ha b hb => ?_⟩, hM, ClassFieldsTheory.R.le_of_Gal fun g hg => ((gE g).1 hg).1.1, DE, hφ, fun g hg => ?_,
    ord_q x hn hm hφ, fun g hg => ⟨nr τ hτH g hg, by simpa using nr τ⁻¹ (H.inv_mem hτH) g hg⟩, hτH.1, ?_⟩
  · have e : (⟨δ, hδE⟩ : E) ^ 2 = -(d : E) := Subtype.ext (by simpa using hδ)
    have e2 := congrArg f e
    rw [map_pow, map_neg, map_natCast] at e2
    have h0 : (0 : ℝ) < d := by exact_mod_cast d0
    nlinarith [sq_nonneg (f ⟨δ, hδE⟩)]
  · obtain ⟨h1, h2⟩ := (hM h).1 hh
    refine (hM _).2 ⟨(Gal E).mul_mem ((Gal E).mul_mem hg h1) ((Gal E).inv_mem hg), ?_⟩
    rw [map_mul, map_mul, h2, mul_one, map_inv, mul_inv_cancel]
  · exact (hM _).2 ⟨(Gal E).mul_mem ((Gal E).mul_mem ((Gal E).mul_mem ha hb) ((Gal E).inv_mem ha)) ((Gal E).inv_mem hb),
      BrauerLocalSplitting.ep_commutator_eq_one a b⟩
  · obtain ⟨j, hj⟩ := ((gE g).1 hg).1.2
    exact ⟨j, hj.symm⟩
  · by_contra hc
    push Not at hc
    have hβE : (β : Qb) ∈ E := by
      rw [hb]
      exact E.div_mem (E.add_mem E.one_mem hδE) (by exact_mod_cast E.natCast_mem 2)
    let b₀ : 𝓞 E := ⟨⟨β, hβE⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E Qb).injective).1 β.2⟩
    have e₀ : algebraMap (𝓞 E) Zb b₀ = β := RingOfIntegers.ext rfl
    have e₁ : algebraMap (𝓞 E) Zb (b₀ - 1) = β - 1 := by rw [map_sub, map_one, e₀]
    have := x.max
    have : (τ • x.P).IsMaximal := max_smul τ x.max
    have tb := smul_beta hb τs
    refine no_swap (P := x.P) (P' := τ • x.P) hP (fun e => ⟨?_, ?_⟩) fun e => ⟨?_, ?_⟩
    · rw [← e₀]; exact (hc b₀).1 (e₀ ▸ e)
    · rw [← tb]; exact Ideal.smul_mem_pointwise_smul _ _ _ e
    · rw [← e₁]; exact (hc _).1 (e₁ ▸ e)
    · have := Ideal.smul_mem_pointwise_smul τ _ x.P e
      rw [smul_sub, tb, smul_one] at this
      have e3 : 1 - β - 1 = -β := by ring
      rwa [e3] at this
end SimpleTraceFormula.Aux
end
