import Gln.ArtinConjecture.AllFields.Assembly.SingleStage
import Gln.ArtinConjecture.AllFields.Assembly.DiamondCharacters
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {p : ℕ} [Fact p.Prime] {Y O : Type} [CommRing Y] [IsLocalRing Y] [IsNoetherianRing Y] [IsAdicComplete (maximalIdeal Y) Y]
  [Finite (ResidueField Y)] [Algebra ℤ_[p] Y] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O]
  [Module.Finite ℤ_[p] O]

structure IsSpec {R : Subalgebra ℤ_[p] Y} (r : R →ₐ[ℤ_[p]] O) : Prop where
  p_mem : (p : Y) ∈ maximalIdeal Y
  closed : ∀ y, (∀ m : ℕ, ∃ x ∈ R, y - x ∈ maximalIdeal Y ^ m) → y ∈ R
  cont : ∀ j : ℕ, ∃ m : ℕ, ∀ x : R, (x : Y) ∈ maximalIdeal Y ^ m → (p : O) ^ j ∣ r x

theorem exists_isSpec {G : Type} (a : G → Y) (b : G → O) (hp : (p : Y) ∈ maximalIdeal Y) (h : ∀ j : ℕ, ∃ m : ℕ,
    ∀ f : MvPolynomial G ℤ, MvPolynomial.aeval a f ∈ maximalIdeal Y ^ m → (p : O) ^ j ∣ MvPolynomial.aeval b f) :
    ∃ (R : Subalgebra ℤ_[p] Y) (r : R →ₐ[ℤ_[p]] O), IsSpec r ∧ ∀ g, ∃ h : a g ∈ R, r ⟨_, h⟩ = b g := by
  obtain ⟨R, r, cl, co, H⟩ := CompleteLocalCompactness.exists_ext (p := p) (maximalIdeal Y) (MvPolynomial.aeval (R := ℤ) a).toRingHom
    (MvPolynomial.aeval (R := ℤ) b).toRingHom hp h
  exact ⟨R, r, ⟨hp, cl, co⟩, fun g => by simpa using H (.X g)⟩

theorem IsSpec.ker_le {R : Subalgebra ℤ_[p] Y} {r : R →ₐ[ℤ_[p]] O} (hr : IsSpec r) {x : R} (hx : r x = 0) : (x : Y) ∈ maximalIdeal Y := by
  by_contra h
  refine one_ne_zero (CompleteLocalCompactness.sep (p := p) (O := O) fun j => ?_)
  obtain ⟨m, hm⟩ := hr.cont j
  obtain ⟨n, n0, h⟩ := CompleteLocalCompactness.unit_pow h m
  simpa [hx, n0] using hm (x ^ n - 1) h

theorem IsSpec.exists_lim {R : Subalgebra ℤ_[p] Y} {r : R →ₐ[ℤ_[p]] O} (hr : IsSpec r) {σ : Type} [Finite σ] (x : ℕ → σ → R)
    (hx : ∀ n i, r (x n i) = 0) : ∃ y : σ → R, (∀ i, r (y i) = 0) ∧ ∀ l, ∃ n ≥ l, ∀ i, ((y i - x n i : R) : Y) ∈ maximalIdeal Y ^ l := by
  choose y hy using fun i => CompleteLocalCompactness.exists_lim (Filter.hyperfilter ℕ) fun n => (x n i : Y)
  have mem (i) : y i ∈ R := hr.closed _ fun m => (hy i m).exists.elim fun n h => ⟨_, (x n i).2, h⟩
  refine ⟨fun i => ⟨_, mem i⟩, fun i => CompleteLocalCompactness.sep (p := p) fun j => ?_, fun l =>
    (((Filter.eventually_ge_atTop l).filter_mono Nat.hyperfilter_le_atTop).and (Filter.eventually_all.2 fun i => hy i l)).exists⟩
  obtain ⟨m, hm⟩ := hr.cont j
  obtain ⟨n, h⟩ := (hy i m).exists
  simpa only [map_sub, hx, sub_zero] using hm (⟨_, mem i⟩ - x n i) h

variable (K p) in
structure Aux (J : Type) where
  w : J ↪ Pl K
  ϖ : ∀ j, (Fv K (w j))ˣ
  τ : ∀ j, Loc.units (Fv K (w j))
  unif : ∀ j, Loc.IsUniformizer (ϖ j)
  gen : ∀ j u, u ^ p ≠ τ j

theorem exists_annihilator (odd : p ≠ 2) {R : Subalgebra ℤ_[p] Y} {r : R →ₐ[ℤ_[p]] O} (hr : IsSpec r) {c : Chr K N O}
    (hA : CompactOpen c.S c.A) {χ₀ : Chars K N R} (hχ : ∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, c.χ v i u = r (χ₀ v i u))
    {θ : Pl K × Fin N → O} {θ₀ : Pl K × Fin N → R} (hθ : ∀ x, x.1 ∉ c.S → θ x = r (θ₀ x)) {k : ℕ} (h : ∀ i ≥ k, c.Absent θ i)
    {J ι : Type} [Fintype J] (𝒰 : Ultrafilter ι) (Q : ι → Aux K p J)
    (deep : ∀ b : ℕ, ∀ᶠ m in (𝒰 : Filter ι), ∀ j, p ^ b ∣ Ideal.absNorm ((Q m).w j).asIdeal - 1)
    (η : J → Polynomial R) (hη : ∀ j i, r ((η j).coeff i) = 0) :
    ∃ (n : ℕ) (t : MvPolynomial (Pl K × Fin N) R), 0 < n ∧ (∀ x ∈ t.vars, x.1 ∉ c.S) ∧ MvPolynomial.eval θ₀ t ≠ 0 ∧
      ∀ l : ℕ, ∀ᶠ m in (𝒰 : Filter ι), ∀ (Λ : Type) [CommRing Λ] (π : R →+* Λ) (χ : Chars K N Λ),
        (∀ x : R, (x : Y) ∈ maximalIdeal Y ^ l → π x = 0) → (∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, χ v i u = π (χ₀ v i u)) →
        (∀ j i, (∃ a : ℕ, χ ((Q m).w j) i ^ p ^ a = 1) ∧ χ _ i ((Q m).τ j).1 = 1 + (η j).eval₂ π (χ _ i ((Q m).ϖ j))) →
        Null ((χ.on (c.S ∪ Finset.univ.map (Q m).w) fun _ => ⊤).op Λ
          ((MvPolynomial.C (n * ∏ j, disc fun i => χ _ i ((Q m).ϖ j)) * MvPolynomial.map π t) ^ n))
          (k + N * (c.S.card + Fintype.card J)) := by
  have := CompleteLocalCompactness.finite_residue p O
  have fin : r.toRingHom.Finite := .of_comp_finite (f := algebraMap ℤ_[p] R) (by
    rw [AlgHom.toRingHom_eq_coe, r.comp_algebraMap]; exact RingHom.finite_algebraMap.2 inferInstance)
  obtain ⟨g, T, var, ne, small⟩ := Chr.Absent.descend fin hχ hθ (D := Finset.Icc k (k + N * (c.S.card + Fintype.card J)))
    fun i hi => h i (Finset.mem_Icc.1 hi).1
  obtain ⟨n, g', n0, st⟩ := stage (N := N) (Fact.out : p.Prime) odd hA J k g
  have good (l : ℕ) : ∃ a : Fin (g' + 1) → R, (∀ i, r (a i) = 0) ∧
      ∀ᶠ m in (𝒰 : Filter ι), ∀ (Λ : Type) [CommRing Λ] (π : R →+* Λ) (χ : Chars K N Λ),
        (∀ x : R, (x : Y) ∈ maximalIdeal Y ^ l → π x = 0) → (∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, χ v i u = π (χ₀ v i u)) →
        (∀ j i, (∃ a : ℕ, χ ((Q m).w j) i ^ p ^ a = 1) ∧ χ _ i ((Q m).τ j).1 = 1 + (η j).eval₂ π (χ _ i ((Q m).ϖ j))) →
        Null ((χ.on (c.S ∪ Finset.univ.map (Q m).w) fun _ => ⊤).op Λ
          ((MvPolynomial.C (n * ∏ j, disc fun i => χ _ i ((Q m).ϖ j)) * MvPolynomial.map π (CompleteLocalCompactness.dist T a)) ^ n))
          (k + N * (c.S.card + Fintype.card J)) := by
    obtain ⟨Λ, _, _, _, q, surj, ker, nil⟩ := CompleteLocalCompactness.exists_quot R.val.toRingHom l
    have pnil : IsNilpotent (p : Λ) := by simpa using nil p hr.p_mem
    obtain ⟨b, st⟩ := st Λ pnil
    let I := (RingHom.ker r.toRingHom).map q
    have top : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal Λ).ne_top
      (Ideal.map_le_iff_le_comap.2 fun x hx => (nil x (hr.ker_le hx)).not_isUnit)
    choose s s0 hs using fun x : I => (Ideal.mem_map_iff_of_surjective q surj).1 x.2
    choose d hd using fun j => CompleteLocalCompactness.exists_one_add_pow (p := p) (x := (η j).map q) (by simpa using pnil.map Polynomial.C)
      (Polynomial.isNilpotent_iff.2 fun i => by rw [Polynomial.coeff_map]; exact nil _ (hr.ker_le (hη j i)))
    have pick {P : (Fin (g' + 1) → R) → ι → Prop} (h : ∀ᶠ m in (𝒰 : Filter ι), ∃ a : Fin (g' + 1) → I, P (fun i => s (a i)) m) :
        ∃ a : Fin (g' + 1) → R, (∀ i, r (a i) = 0) ∧ ∀ᶠ m in (𝒰 : Filter ι), P a m :=
      (𝒰.eventually_exists_iff.1 h).elim fun a h => ⟨_, fun i => s0 (a i), h⟩
    refine pick ?_
    have avoid (v : Pl K) : ∀ᶠ m in (𝒰 : Filter ι), ∀ j, v ≠ (Q m).w j :=
      (deep (Ideal.absNorm v.asIdeal)).mono fun m h j e => CompleteLocalCompactness.not_deep (p := p) v (by have := h j; rwa [← e] at this)
    filter_upwards [deep b, Filter.eventually_all.2 fun j => deep (d j + 1), c.S.eventually_all.2 fun v _ => avoid v,
      T.vars.eventually_all.2 fun x _ => avoid x.1] with m h1 h2 h3 h4
    choose e he using fun j => CompleteLocalCompactness.exists_char (h2 j j) ((Q m).gen j) (hd j)
    obtain ⟨f, hf, st⟩ := st I (fun v i => q.toMonoidHom.comp (χ₀ v i)) (MvPolynomial.map q T) (Q m).w (Q m).ϖ e top
      (fun i hi => small Λ q surj top _ (Finset.mem_Icc.2 ⟨le_self_add, Nat.add_le_add_left hi k⟩))
      fun j => ⟨fun h => h3 _ h j rfl, fun x hx => h4 x (MvPolynomial.vars_map _ _ hx) j, h1 j, (Q m).unif j, fun u => by
        obtain ⟨t, -, -, h⟩ := he j 0 u
        rw [h, ← Ideal.mem_map_C_iff]
        refine Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ _) (Ideal.mem_map_C_iff.2 fun i => ?_)
        rw [add_sub_cancel_left, Polynomial.coeff_map]
        exact Ideal.mem_map_of_mem q (hη j i)⟩
    obtain ⟨a, ha⟩ := CompleteLocalCompactness.exists_dist hf (MvPolynomial.map q T)
    refine ⟨a, fun Λ' _ π χ hπ hS hQ => ?_⟩
    obtain ⟨π, rfl⟩ : ∃ π' : Λ →+* Λ', π'.comp q = π :=
      ⟨q.liftOfSurjective surj ⟨π, fun x hx => hπ x (ker x hx)⟩, RingHom.liftOfRightInverse_comp _ _ _ _⟩
    have : MvPolynomial.map (π.comp q) (CompleteLocalCompactness.dist T fun i => s (a i)) = MvPolynomial.map π (Polynomial.aeval (MvPolynomial.map q T) f) := by
      rw [← MvPolynomial.map_map, CompleteLocalCompactness.map_dist q, ha]; simp only [hs]
    rw [this]
    refine st Λ' π χ hS fun j i u => ?_
    obtain ⟨⟨b, hb⟩, hτ⟩ := hQ j i
    obtain ⟨t, y, rfl, h⟩ := he j b u
    have : χ _ i y.1 ^ p ^ b = 1 := DFunLike.congr_fun hb y.1
    rw [h, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, map_mul, map_pow, map_pow, this, mul_one, hτ, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_map]
  choose x x0 good using good
  obtain ⟨a, a0, lim⟩ := hr.exists_lim x x0
  refine ⟨n, CompleteLocalCompactness.dist T a, n0, fun x hx => var x (CompleteLocalCompactness.vars_dist T a hx), fun e => pow_ne_zero g' ne ?_, fun l => ?_⟩
  · have := congrArg r e
    simp only [CompleteLocalCompactness.dist, map_add, map_sum, map_mul, MvPolynomial.eval_C, a0, zero_mul, Finset.sum_const_zero, add_zero, map_pow,
      map_zero] at this
    exact this
  · obtain ⟨l', le, near⟩ := lim l
    filter_upwards [good l'] with m H Λ _ π χ hπ
    have : MvPolynomial.map π (CompleteLocalCompactness.dist T a) = MvPolynomial.map π (CompleteLocalCompactness.dist T (x l')) := by
      rw [CompleteLocalCompactness.map_dist, CompleteLocalCompactness.map_dist]
      exact congrArg _ (funext fun i => (RingHom.sub_mem_ker_iff π).1 (hπ _ (near i)))
    rw [this]
    exact H Λ π χ fun x hx => hπ x (Ideal.pow_le_pow_right le hx)
end ArtinAllFields.Top
