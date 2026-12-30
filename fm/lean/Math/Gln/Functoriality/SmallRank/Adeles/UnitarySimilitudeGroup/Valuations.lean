import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {κ : Type} [Fintype κ]

lemma v_int (u : Pl k) (m : ℤ) : Valued.v ((m : Ew k u)) = u.intValuation (m : 𝓞 k) := by
  have e : ((m : ℤ) : Ew k u) = algebraMap k (Ew k u) (algebraMap (𝓞 k) k (m : 𝓞 k)) := by simp
  rw [e, v_alg, HeightOneSpectrum.valuation_of_algebraMap]

lemma v_int_eq_one {p : ℕ} (hp : p.Prime) {u : Pl k} (hpu : (p : 𝓞 k) ∈ u.asIdeal) (m : ℤ) :
    Valued.v ((m : Ew k u)) = 1 ↔ ¬ (p : ℤ) ∣ m := by
  rw [v_int, ← int_mem_iff hp hpu]
  constructor
  · intro h hm
    have := (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).2 hm
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
      (not_lt.1 fun h' => h ((HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).1 h'))

lemma rat_unit_iff {p : ℕ} (hp : p.Prime) {u : Pl k} (hpu : (p : 𝓞 k) ∈ u.asIdeal) (a : ℚ) :
    Valued.v ((a : Ew k u)) = 1 ↔ ¬ (p : ℤ) ∣ a.num ∧ ¬ (p : ℤ) ∣ (a.den : ℤ) := by
  have ea : (a : Ew k u) = (a.num : Ew k u) / ((a.den : ℤ) : Ew k u) := by
    rw [Rat.cast_def]; push_cast; rfl
  have cop : ¬ ((p : ℤ) ∣ a.num ∧ (p : ℤ) ∣ (a.den : ℤ)) := fun ⟨h1, h2⟩ => by
    have h1' : p ∣ a.num.natAbs := Int.ofNat_dvd_left.1 h1
    have h2' : p ∣ a.den := by exact_mod_cast h2
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1' a.reduced) h2')
  rw [ea, map_div₀]
  constructor
  · intro h
    by_cases h1 : (p : ℤ) ∣ a.num
    · have h2 : ¬ (p : ℤ) ∣ (a.den : ℤ) := fun h2 => cop ⟨h1, h2⟩
      rw [(v_int_eq_one hp hpu _).2 h2, div_one] at h
      exact absurd h ((v_int_eq_one hp hpu _).not.2 (not_not.2 h1))
    · refine ⟨h1, fun h2 => ?_⟩
      rw [(v_int_eq_one hp hpu _).2 h1, one_div, inv_eq_one] at h
      exact (v_int_eq_one hp hpu _).1 h h2
  · rintro ⟨h1, h2⟩
    rw [(v_int_eq_one hp hpu _).2 h1, (v_int_eq_one hp hpu _).2 h2, div_one]

lemma rat_unit_same {p : ℕ} (hp : p.Prime) {u w : Pl k} (hpu : (p : 𝓞 k) ∈ u.asIdeal)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) {a : ℚ} (ha : Valued.v ((a : Ew k w)) = 1) :
    Valued.v ((a : Ew k u)) = 1 :=
  (rat_unit_iff hp hpu a).2 ((rat_unit_iff hp hpw a).1 ha)

def PlacesOverPrimesBelow (F : Set (Pl k)) : Set (Pl k) :=
  {w | ∃ u ∈ F, ∃ q : ℕ, q.Prime ∧ (q : 𝓞 k) ∈ u.asIdeal ∧ (q : 𝓞 k) ∈ w.asIdeal}

lemma placesOverPrimesBelow_finite {F : Set (Pl k)} (hF : F.Finite) : (PlacesOverPrimesBelow F).Finite := by
  choose p hp hpu using fun u : Pl k => ex_prime u
  refine (hF.biUnion fun u _ => finite_over (k := k) (p u) (hp u)).subset ?_
  rintro w ⟨u, hu, q, hq, hqu, hqw⟩
  exact Set.mem_biUnion hu (show (p u : 𝓞 k) ∈ w.asIdeal from prime_uniq (hp u) hq (hpu u) hqu ▸ hqw)

lemma opp_notin {E₀ : Fld} {F : Set (Pl k)} {w u : Pl k} (hw : w ∉ PlacesOverPrimesBelow F) (h : Opp E₀ w u) : u ∉ F :=
  fun hu => hw (by obtain ⟨⟨q, hq, hqw, hqu⟩, -⟩ := h; exact ⟨u, hu, q, hq, hqu, hqw⟩)

lemma coord_tmul_one_sub_one (e : Module.Basis κ k B) (u : Pl k) (z : Ad k) (i : κ) :
    localBasisCoord e u (z ⊗ₜ[k] (1 : B) - 1) i = algebraMap k (Ew k u) (e.repr 1 i) * (z u - 1) := by
  rw [localBasisCoord, map_sub, localComponent_tmul, map_one, Algebra.TensorProduct.one_def, ← TensorProduct.sub_tmul,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

lemma valuation_repr_le_one_of_mem_lattice {e : Module.Basis κ k B} {u : Pl k} {x : LocalAlgebraAt B u} (hx : x ∈ localBasisLattice e u) (i : κ) :
    Valued.v ((e.baseChange (Ew k u)).repr x i) ≤ 1 := hx i

lemma Sm_sub_one_of_integral (e : Module.Basis κ k B) (F : Finset (Pl k)) {w : Pl k} (g : FiniteAdelicUnitaryGroup₄ B C) (hg : g ∈ LocalUnitarySubgroup₂ B C w)
    (h0 : (1 : LocalAlgebraAt B w) ∈ localBasisLattice e w) (h1 : pr B w g.1.1 ∈ localBasisLattice e w) (h2 : pr B w (g⁻¹).1.1 ∈ localBasisLattice e w)
    (hwF : w ∉ F) (hcF : conjPlace k w ∉ F) (he : ∀ i, (1 : Ew k (conjPlace k w)) ⊗ₜ[k] star (e i) ∈ localBasisLattice e (conjPlace k w)) :
    IsIntegralVanishingOn e F (g.1.1 - 1) := by
  intro u i
  by_cases hu : u = w
  · subst hu
    exact ⟨valuation_repr_le_one_of_mem_lattice (by rw [map_sub, map_one]; exact sub_mem h1 h0) i, fun h => absurd h hwF⟩
  by_cases hu' : u = conjPlace k w
  · subst hu'
    have hg' : pr B (conjPlace k w) g.1.1 = localDagger C rfl (pr B w (g⁻¹).1.1) := by
      rw [← pr_dagger_eq_localDagger C rfl, dagger_eq_inv_of_unitary, inv_inv]
    have h3 : pr B (conjPlace k w) g.1.1 ∈ localBasisLattice e (conjPlace k w) := hg' ▸ localDagger_mem_latW C e rfl he h2
    have h4 : (1 : LocalAlgebraAt B (conjPlace k w)) ∈ localBasisLattice e (conjPlace k w) := by
      have := localDagger_mem_latW C e rfl he h0
      rwa [localDagger_one] at this
    exact ⟨valuation_repr_le_one_of_mem_lattice (by rw [map_sub, map_one]; exact sub_mem h3 h4) i, fun h => absurd h hcF⟩
  · have : pr B u (g.1.1 - 1) = 0 := by rw [map_sub, map_one, (mem_localUnitarySubgroup_iff₂ C).1 hg u hu hu', sub_self]
    refine ⟨?_, fun _ => ?_⟩ <;> rw [localBasisCoord, this, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact (map_zero _).le.trans zero_le_one
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k]

lemma not_dvd_num_den_of_padicValRat_eq_zero {l : ℕ} (hl : l.Prime) {s : ℚ} (hs : s ≠ 0) (h : padicValRat l s = 0) :
    ¬ (l : ℤ) ∣ s.num ∧ ¬ (l : ℤ) ∣ (s.den : ℤ) := by
  have : Fact l.Prime := ⟨hl⟩
  have cop : ¬ ((l : ℤ) ∣ s.num ∧ (l : ℤ) ∣ (s.den : ℤ)) := fun ⟨h1, h2⟩ => by
    have h1' : l ∣ s.num.natAbs := Int.ofNat_dvd_left.1 h1
    have h2' : l ∣ s.den := by exact_mod_cast h2
    exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1' s.reduced) h2')
  have hn : s.num.natAbs ≠ 0 := by simpa using hs
  rw [padicValRat_def] at h
  constructor
  · intro h1
    have h2 : ¬ (l : ℤ) ∣ (s.den : ℤ) := fun h2 => cop ⟨h1, h2⟩
    have h2' : ¬ l ∣ s.den := fun h3 => h2 (by exact_mod_cast h3)
    have h3 := one_le_padicValNat_of_dvd hn (Int.ofNat_dvd_left.1 h1)
    rw [padicValNat.eq_zero_of_not_dvd h2', padicValInt] at h
    omega
  · intro h1
    have h2 : ¬ (l : ℤ) ∣ s.num := fun h2 => cop ⟨h2, h1⟩
    have h1' : l ∣ s.den := by exact_mod_cast h1
    have h3 := one_le_padicValNat_of_dvd s.den_nz h1'
    rw [padicValInt.eq_zero_of_not_dvd h2] at h
    omega

lemma v_pow_prime {l : ℕ} (hl : l.Prime) {u : Pl k} (hlu : (l : 𝓞 k) ∈ u.asIdeal) {q : ℚ} (hq : q ≠ 0) :
    Valued.v (q : Ew k u) = Valued.v (l : Ew k u) ^ (padicValRat l q) := by
  have : Fact l.Prime := ⟨hl⟩
  have l0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  set n := padicValRat l q
  have hp0 : (l : ℚ) ^ n ≠ 0 := zpow_ne_zero _ l0
  set s := q / (l : ℚ) ^ n
  have hs : s ≠ 0 := div_ne_zero hq hp0
  have hv : padicValRat l s = 0 := by
    rw [padicValRat.div hq hp0, padicValRat.zpow, padicValRat.self hl.one_lt]
    simp [n]
  have h1 := (rat_unit_iff hl hlu s).2 (not_dvd_num_den_of_padicValRat_eq_zero hl hs hv)
  have e : (q : Ew k u) = (s : Ew k u) * (l : Ew k u) ^ n := by
    have : q = s * (l : ℚ) ^ n := by simp [s, hp0]
    conv_lhs => rw [this]
    push_cast; rfl
  rw [e, map_mul, h1, one_mul, map_zpow₀]

lemma v_nat_out {l : ℕ} {u : Pl k} (hlu : (l : 𝓞 k) ∉ u.asIdeal) : Valued.v (l : Ew k u) = 1 := by
  have := v_int u (l : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]
  exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
    (not_lt.1 fun h' => hlu ((HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).1 h'))

lemma ball_open (u : Pl k) : IsOpen {a : Ew k u | Valued.v a < 1} := by
  have := Valued.isOpen_ball (Ew k u) 1
  convert this using 2
  ext x
  rw [Valuation.restrict_lt_iff_lt_embedding]
  simp
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k]

lemma open_near (u : Pl k) {c : Ew k u} (hc : c ≠ 0) :
    IsOpen {y : Ad k | Valued.v (y u - c) < Valued.v c} := by
  have hcont : Continuous fun y : Ad k => c⁻¹ * (y u - c) :=
    continuous_const.mul ((cont_eval u).sub continuous_const)
  have := (ball_open u).preimage hcont
  convert this using 1
  ext y
  have hv : Valued.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀]
  rw [inv_mul_lt_one₀ (zero_lt_iff.2 hv)]

theorem exists_rat_valuation_eq_rationalFiniteAdeles_unit (ν : (RationalFiniteAdeles k)ˣ) : ∃ q : ℚ, q ≠ 0 ∧ ∀ u : Pl k,
    Valued.v ((((ν : RationalFiniteAdeles k) : Ad k)) u) = Valued.v (q : Ew k u) := by
  set r : Ad k := ((ν : RationalFiniteAdeles k) : Ad k) with hr
  have hu : IsUnit r := (Units.map (RationalFiniteAdeles k).subtype.toMonoidHom ν).isUnit
  obtain ⟨h0, h1⟩ := FiniteAdeleRing.isUnit_iff.1 hu
  have hF₀ : {u : Pl k | ¬ Valued.v (r u) = 1}.Finite := h1
  set F₀ := {u : Pl k | ¬ Valued.v (r u) = 1}
  have hF := placesOverPrimesBelow_finite hF₀
  choose pr hpr hprU using fun u : Pl k => ex_prime u
  let P : Finset ℕ := hF₀.toFinset.image pr
  have hPp : ∀ l ∈ P, l.Prime := fun l hl => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hl
    exact hpr u
  let O : Set (Ad k) := ⋂ u ∈ PlacesOverPrimesBelow F₀, {y | Valued.v (y u - r u) < Valued.v (r u)}
  have hO : IsOpen O := hF.isOpen_biInter fun u _ => open_near u (h0 u)
  have hrO : r ∈ O := Set.mem_iInter₂.2 fun u _ => by
    rw [Set.mem_ofPred_eq, sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h0 u))
  obtain ⟨y, hyO, ⟨q₁, rfl⟩⟩ := mem_closure_iff.1 (ν : RationalFiniteAdeles k).2 O hO hrO
  have ey : ∀ u, (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) q₁) u = (q₁ : Ew k u) := fun u => by
    have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) q₁ = algebraMap k (Ad k) (q₁ : k) := by simp
    rw [this, ← ev_apply, AlgHom.commutes, map_ratCast]
  have hq₁ : ∀ u ∈ PlacesOverPrimesBelow F₀, Valued.v (q₁ : Ew k u) = Valued.v (r u) := fun u hu => by
    have := Set.mem_iInter₂.1 hyO u hu
    rw [Set.mem_ofPred_eq, ey] at this
    exact Valuation.map_eq_of_sub_lt _ this
  let q₀ : ℚ := ∏ l ∈ P, (l : ℚ) ^ (padicValRat l q₁)
  have q0 : q₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl =>
    zpow_ne_zero _ (by exact_mod_cast (hPp l hl).ne_zero)
  refine ⟨q₀, q0, fun u => ?_⟩
  have ev : Valued.v (q₀ : Ew k u) = ∏ l ∈ P, Valued.v (l : Ew k u) ^ (padicValRat l q₁) := by
    simp only [q₀]
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_zpow₀ _ _ _
  by_cases hF' : u ∈ PlacesOverPrimesBelow F₀
  · obtain ⟨u₁, h₁, q, hq, hq₁u, hqu⟩ := hF'
    have hup : pr u ∈ P := Finset.mem_image.2 ⟨u₁, hF₀.mem_toFinset.2 h₁, by
      rw [← prime_uniq (hpr u) hq (hprU u) hqu]
      exact (prime_uniq (hpr u₁) hq (hprU u₁) hq₁u).symm ▸ rfl⟩
    have hq₁0 : q₁ ≠ 0 := fun e => by
      have := hq₁ u ⟨u₁, h₁, q, hq, hq₁u, hqu⟩
      rw [e, Rat.cast_zero, map_zero] at this
      exact (Valuation.ne_zero_iff _).2 (h0 u) this.symm
    rw [ev, Finset.prod_eq_single (pr u) (fun l hl hne => ?_) (fun h => absurd hup h),
      ← v_pow_prime (hpr u) (hprU u) hq₁0, hq₁ u ⟨u₁, h₁, q, hq, hq₁u, hqu⟩]
    have hlu : (l : 𝓞 k) ∉ u.asIdeal := fun h => hne (prime_uniq (hpr u) (hPp l hl) (hprU u) h)
    rw [v_nat_out hlu, one_zpow]
  · have hu₁ : u ∉ F₀ := fun h => hF' ⟨u, h, pr u, hpr u, hprU u, hprU u⟩
    have h2 : Valued.v (r u) = 1 := not_not.1 hu₁
    rw [h2, ev, eq_comm]
    refine Finset.prod_eq_one fun l hl => ?_
    have hlu : (l : 𝓞 k) ∉ u.asIdeal := fun h => hF' (by
      obtain ⟨u₁, h₁, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨u₁, hF₀.mem_toFinset.1 h₁, pr u₁, hpr u₁, hprU u₁, h⟩)
    rw [v_nat_out hlu, one_zpow]
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
