import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.AdelicIdempotents
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.RationalValuationAtPlaces
open UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {D : Dat k}

theorem intM_cw_of_nsmul_mem {w : Pl k} (l : UnitaryShimuraModels.Loc D w) (δ : D.G) (n : ℕ) (hn : ∀ y ∈ D.Λ, n • δ • y ∈ D.Λ)
    (hw : (n : 𝓞 k) ∉ w.asIdeal) : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ) := by
  have h1 : l.ι 1 ∈ D.Λ := (l.ι_mem 1).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 := hn _ h1
  rw [l.smul_embedding_eq_localMatrix_mul, mul_one, ← map_nsmul, l.ι_mem] at h2
  intro i j
  have h3 := h2 i j
  rw [Matrix.smul_apply, nsmul_eq_mul, map_mul] at h3
  have hv : Valued.v (n : UnitaryShimuraModels.Kw w) = 1 := by
    have := v_eq_one (u := w) (x := (n : 𝓞 k)) hw
    simpa using this
  rwa [hv, one_mul] at h3

theorem good_of {w : Pl k} (l : UnitaryShimuraModels.Loc D w) (i : UnitaryShimuraModels.Lev D) (hn : (i.n : 𝓞 k) ∉ w.asIdeal)
    (ht : (i.t : 𝓞 k) ∉ w.asIdeal) (hm : (i.m : 𝓞 k) ∉ w.asIdeal) : l.Good i := by
  have key : ∀ a : ℕ, (a : 𝓞 k) ∉ w.asIdeal → ¬ l.p ∣ a := fun a ha ⟨c, hc⟩ => ha (by
    rw [hc]; push_cast; exact Ideal.mul_mem_right _ _ l.p_mem)
  refine ⟨key _ hn, key _ ht, fun s => ⟨(i.m : D.Z), ⟨?_, ?_⟩, ?_⟩⟩
  · rwa [map_natCast]
  · have hc : IsCoprime (i.m : ℤ) (l.p : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd l.prime).2 (key _ hm)).symm)
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨(a : D.Z), 0, (-b : ℤ), ?_⟩
    have h : ((a : D.Z)) * (i.m : D.Z) + (b : D.Z) * (l.p : D.Z) = 1 := by exact_mod_cast congrArg (Int.cast (R := D.Z)) hab
    push_cast
    linear_combination h
  · have : (((i.m : D.Z)) : D.O) = (i.m : D.O) := by simp
    rw [this, Nat.cast_smul_eq_nsmul]
    exact i.hx s

theorem exists_finset_good_and_intM (i : UnitaryShimuraModels.Lev D) (h : D.G) : ∃ R : Finset (Pl k), ∀ w ∉ R, ∀ l : UnitaryShimuraModels.Loc D w,
    l.Good i ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h) ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h⁻¹) := by
  obtain ⟨n₁, h₁, hn₁⟩ := D.G_commensurable h
  obtain ⟨n₂, h₂, hn₂⟩ := D.G_commensurable h⁻¹
  have hn0 : 0 < i.n := by have := i.hn; omega
  have ht0 : 0 < i.t := by have := i.ht; omega
  have hM : i.n * i.t * i.m * n₁ * n₂ ≠ 0 := by
    have := i.hm; positivity
  set M := i.n * i.t * i.m * n₁ * n₂ with hMd
  have hfin : {v : Pl k | (M : 𝓞 k) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {(M : 𝓞 k)}) (by simpa using hM)).subset fun v hv => by
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
  refine ⟨hfin.toFinset, fun w hw l => ?_⟩
  have hw' : (M : 𝓞 k) ∉ w.asIdeal := by simpa using hw
  have key : ∀ a : ℕ, a ∣ M → (a : 𝓞 k) ∉ w.asIdeal := fun a ⟨c, hc⟩ ha => hw' (by
    rw [hc]; push_cast; exact Ideal.mul_mem_right _ _ ha)
  refine ⟨good_of l i (key _ ?_) (key _ ?_) (key _ ?_), intM_cw_of_nsmul_mem l h n₁ hn₁ (key _ ?_), intM_cw_of_nsmul_mem l _ n₂ hn₂ (key _ ?_)⟩
  · exact ⟨i.t * i.m * n₁ * n₂, by rw [hMd]; ring⟩
  · exact ⟨i.n * i.m * n₁ * n₂, by rw [hMd]; ring⟩
  · exact ⟨i.n * i.t * n₁ * n₂, by rw [hMd]; ring⟩
  · exact ⟨i.n * i.t * i.m * n₂, by rw [hMd]; ring⟩
  · exact ⟨i.n * i.t * i.m * n₁, by rw [hMd]; ring⟩

theorem int_not_mem {u : Pl k} {p : ℕ} (hp : p.Prime) (hu : (p : 𝓞 k) ∈ u.asIdeal) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : (a : 𝓞 k) ∉ u.asIdeal := by
  intro hmem
  have hc : IsCoprime a (p : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_comm _ _ ▸ ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 ha |> Int.isCoprime_iff_gcd_eq_one.1)))
  obtain ⟨x, y, hxy⟩ := hc
  have h1 : ((x : 𝓞 k)) * (a : 𝓞 k) + (y : 𝓞 k) * (p : 𝓞 k) = 1 := by exact_mod_cast congrArg (Int.cast (R := 𝓞 k)) hxy
  have : (1 : 𝓞 k) ∈ u.asIdeal := h1 ▸ u.asIdeal.add_mem (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hu)
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem v_int_eq_one {u : Pl k} {p : ℕ} (hp : p.Prime) (hu : (p : 𝓞 k) ∈ u.asIdeal) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : Valued.v (algebraMap k (Ew k u) (a : k)) = 1 := by
  have := v_eq_one (int_not_mem hp hu a ha)
  simpa using this

theorem v_int_lt_one {u : Pl k} {p : ℕ} (hu : (p : 𝓞 k) ∈ u.asIdeal) (a : ℤ)
    (ha : (p : ℤ) ∣ a) : Valued.v (algebraMap k (Ew k u) (a : k)) < 1 := by
  obtain ⟨c, rfl⟩ := ha
  have hm : (((p : ℤ) * c : ℤ) : 𝓞 k) ∈ u.asIdeal ^ 1 := by
    rw [pow_one]; push_cast; exact Ideal.mul_mem_right _ _ hu
  have := v_mem_pow hm
  have h2 : Valued.v (algebraMap k (Ew k u) (((p : ℤ) * c : ℤ) : k)) ≤ WithZero.exp (-1 : ℤ) := by
    simpa using this
  refine lt_of_le_of_lt h2 ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem v_int_le_one (u : Pl k) (a : ℤ) : Valued.v (algebraMap k (Ew k u) (a : k)) ≤ 1 := by
  have := v_int u (a : 𝓞 k)
  simpa using this

theorem v_rat {w u : Pl k} {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) (hu : (p : 𝓞 k) ∈ u.asIdeal)
    (q : ℚ) (h : Valued.v (algebraMap k (Ew k w) (q : k)) = 1) : Valued.v (algebraMap k (Ew k u) (q : k)) = 1 := by
  have hq : ∀ v : Pl k, algebraMap k (Ew k v) (q : k) =
      algebraMap k (Ew k v) (q.num : k) / algebraMap k (Ew k v) ((q.den : ℤ) : k) := fun v => by
    rw [← map_div₀]; congr 1
    rw [Rat.cast_def]; simp
  have hcop : ¬ ((p : ℤ) ∣ q.num ∧ (p : ℤ) ∣ (q.den : ℤ)) := fun ⟨h1, h2⟩ => by
    have h1' : p ∣ q.num.natAbs := Int.natCast_dvd.1 h1
    have h2' : p ∣ q.den := Int.natCast_dvd_natCast.1 h2
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced h1' h2')
  have hd0 : ∀ v : Pl k, Valued.v (algebraMap k (Ew k v) (((q.den : ℤ)) : k)) ≠ 0 := fun v => by
    rw [Valuation.ne_zero_iff, map_ne_zero]; simp
  rw [hq w, map_div₀] at h
  have hdw := hd0 w
  by_cases h1 : (p : ℤ) ∣ q.num
  · exfalso
    have h2 : ¬ (p : ℤ) ∣ (q.den : ℤ) := fun h2 => hcop ⟨h1, h2⟩
    rw [v_int_eq_one hp hw _ h2, div_one] at h
    exact (v_int_lt_one hw _ h1).ne h
  · by_cases h2 : (p : ℤ) ∣ (q.den : ℤ)
    · exfalso
      rw [v_int_eq_one hp hw _ h1] at h
      have h3 := v_int_lt_one hw _ h2
      exact h3.ne ((div_eq_one_iff_eq hdw).1 h).symm
    · rw [hq u, map_div₀, v_int_eq_one hp hu _ h1, v_int_eq_one hp hu _ h2, div_one]

end UnitaryShimuraModels.RationalValuationAtPlaces
namespace UnitaryShimuraModels.Bd
theorem datumDictionaryFourthClause_holds : DatumDictionaryFourthClause := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b i h
  obtain ⟨R, hR⟩ := RationalValuationAtPlaces.exists_finset_good_and_intM i h
  exact ⟨R, fun w hw l _ _ => hR w hw l⟩

theorem pQv_holds : PQv := by
  intro k _ _ ν p w u hν hp hw hu _ h
  have hc : ∀ v : Pl k, Continuous (ev (E := k) v) := fun v => RestrictedProduct.continuous_eval v
  have hcl : ∀ v : Pl k, IsClopen {x : Ad k | Valued.v (ev (E := k) v x) = 1} := fun v => by
    have e : {x : Ew k v | Valued.v x = 1} = {x | (Valued.v : Valuation (Ew k v) _).restrict x = 1} := by
      ext x; exact (Valuation.restrict_eq_one_iff _).symm
    have h0 : IsClopen {x : Ew k v | Valued.v x = 1} := e ▸ Valued.isClopen_sphere (Ew k v) one_ne_zero
    exact h0.preimage (hc v)
  have hS : IsClosed {x : Ad k | Valued.v (ev (E := k) w x) = 1 → Valued.v (ev (E := k) u x) = 1} := by
    have : {x : Ad k | Valued.v (ev (E := k) w x) = 1 → Valued.v (ev (E := k) u x) = 1} =
        {x : Ad k | Valued.v (ev (E := k) w x) = 1}ᶜ ∪ {x : Ad k | Valued.v (ev (E := k) u x) = 1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]; tauto
    rw [this]
    exact (hcl w).2.isClosed_compl.union (hcl u).1
  have hsub : closure (((algebraMap k (Ad k)).comp (algebraMap ℚ k)).range : Set (Ad k)) ⊆
      {x : Ad k | Valued.v (ev (E := k) w x) = 1 → Valued.v (ev (E := k) u x) = 1} := by
    refine closure_minimal ?_ hS
    rintro _ ⟨q, rfl⟩ hq
    simp only [RingHom.comp_apply, AlgHom.commutes, eq_ratCast] at hq ⊢
    exact RationalValuationAtPlaces.v_rat hp hw hu q hq
  exact hsub hν h
end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

theorem valuation_intCast_eq_one_iff {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) (m : ℤ) :
    Valued.v ((m : Ew k w)) = 1 ↔ ¬ (p : ℤ) ∣ m := by
  have e : ((m : Ew k w)) = algebraMap k (Ew k w) ((m : 𝓞 k) : k) := by simp
  rw [e]
  constructor
  · intro h h'
    have h1 := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff hp hw m).2 h'
    have h2 := v_mem_pow (u := w) (x := (m : 𝓞 k)) (m := 1) (by simpa using h1)
    rw [h] at h2
    have : (WithZero.exp (-((1 : ℕ) : ℤ)) : WithZero (Multiplicative ℤ)) < 1 := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    exact absurd h2 (not_le.2 this)
  · intro h
    exact v_eq_one fun h' => h ((UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff hp hw m).1 h')

theorem rat_unit {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) {a : ℚ} (h : Valued.v (a : Ew k w) = 1) :
    ¬ p ∣ a.den ∧ ¬ (p : ℤ) ∣ a.num := by
  have hz : CharZero (Ew k w) := charZero_of_injective_algebraMap (algebraMap k (Ew k w)).injective
  have e : (a : Ew k w) * (a.den : Ew k w) = (a.num : Ew k w) := by
    exact_mod_cast congrArg (fun x : ℚ => (x : Ew k w)) (Rat.mul_den_eq_num a)
  have e2 : Valued.v ((a.den : ℤ) : Ew k w) = Valued.v ((a.num : Ew k w)) := by
    rw [← e, map_mul, h, one_mul]; simp
  have h1 := valuation_intCast_eq_one_iff (k := k) hp hw (a.den : ℤ)
  have h2 := valuation_intCast_eq_one_iff (k := k) hp hw a.num
  rw [e2] at h1
  have hcop : ¬ ((p : ℤ) ∣ a.num ∧ (p : ℤ) ∣ (a.den : ℤ)) := fun ⟨c1, c2⟩ => by
    have c1' : p ∣ a.num.natAbs := Int.natCast_dvd.1 c1
    have c2' : p ∣ a.den := Int.natCast_dvd_natCast.1 c2
    exact hp.one_lt.ne' (Nat.dvd_one.1 (a.reduced ▸ Nat.dvd_gcd c1' c2'))
  have h3 : ¬ (p : ℤ) ∣ (a.den : ℤ) ∧ ¬ (p : ℤ) ∣ a.num := by tauto
  exact ⟨fun h' => h3.1 (Int.natCast_dvd_natCast.2 h'), h3.2⟩

variable {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include hι hB hs

theorem IS_part {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h)))
    (HR : ∀ x ∈ AdelicLattice₃ b, h * (IR E₀ w • x) ∈ AdelicLattice₃ b) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice₃ b) :
    h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice₃ b := by
  have e : NonOppositePlacesIdempotent E₀ w l • x = PlaceIdempotent w • x + IR E₀ w • (NonOppositePlacesIdempotent E₀ w l • x) := ext_localComponent₂ fun u => by
    rw [map_add]
    simp only [PlaceIdempotent, IR, NonOppositePlacesIdempotent, pr_Ind_smul]
    by_cases h1 : u = w
    · subst h1
      simp [l.p_mem, not_opp_w b l hB hs]
    · by_cases h2 : UnitarySimilitudeShimura.Opp E₀ w u <;> by_cases h3 : (l.p : 𝓞 k) ∈ u.asIdeal <;> simp [h1, h2, h3]
  rw [e, mul_add]
  exact add_mem (integral_mul_placeIdempotent_smul_mem b l hι hA hx) (HR _ (act_IS b l hB hs x hx))

theorem gv_mul_mem_adelicLattice_of_atW {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (hg : UnitarySimilitudeShimura.AtW w g) (h1 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g)) (h2 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g⁻¹))
    {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice₃ b) : gv g * x ∈ AdelicLattice₃ b := by
  obtain ⟨t, ht, e⟩ := hg
  have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
  have ev' : gv g⁻¹ = (t⁻¹).1.1 := by
    change ((g.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((t.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val; rw [e]
  have hsup : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv g) = 1 := fun u hu ho => by
    rw [ev]
    exact ((mem_localUnitarySubgroup_iff₂ C).1 ht) u hu (by rintro rfl; exact ho (opp_cPl b l hB hs))
  have hsup' : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv g⁻¹) = 1 := fun u hu ho => by
    have := congrArg (pr B u) (groupVal_inv_mul g)
    rwa [map_mul, hsup u hu ho, mul_one, map_one] at this
  have hd : dag B (adc C) (gv g) = gv g⁻¹ := by rw [ev, ev']; exact dagger_eq_inv_of_unitary C t
  refine stab_h b l hι hB hs h1 (fun y hy => ?_) (fun y hy => ?_) hx
  · rw [hd]
    exact IS_part b l hι hB hs h2 (fun z hz => by
      rw [supp_fix hsup']; exact act_auxiliaryAdele b l hB hs z hz) hy
  · rw [supp_fix hsup]; exact act_auxiliaryAdele b l hB hs y hy

theorem st_of_atW {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (hg : UnitarySimilitudeShimura.AtW w g) (h1 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g)) (h2 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g⁻¹)) : StabilisesAdelicLattice b g := by
  refine ⟨fun x hx => gv_mul_mem_adelicLattice_of_atW b l hι hB hs hg h1 h2 hx, fun x hx => ?_⟩
  obtain ⟨t, ht, e⟩ := hg
  exact gv_mul_mem_adelicLattice_of_atW b l hι hB hs ⟨t⁻¹, inv_mem ht, by change (t.1)⁻¹ = (g.1)⁻¹; rw [e]⟩ h2 (by simpa using h1) hx

theorem gv_mul_mem_adelicLattice_of_isCz {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} {a : ℚ} (ha : Valued.v (a : Ew k w) = 1) (hc : UnitarySimilitudeShimura.IsOppositeCentral E₀ w a g) {x : Ad k ⊗[k] B}
    (hx : x ∈ AdelicLattice₃ b) : gv g * x ∈ AdelicLattice₃ b := by
  obtain ⟨z, e, hz⟩ := hc
  have ev : gv g = z ⊗ₜ[k] (1 : B) := e
  have hsup : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (z ⊗ₜ[k] (1 : B)) = 1 := fun u hu ho => by
    rw [localComponent_tmul, show z u = 1 by rw [hz, if_neg ho]]; rfl
  have hzw : pr B w (z ⊗ₜ[k] (1 : B)) = 1 := by
    rw [localComponent_tmul, show z w = 1 by rw [hz, if_neg (not_opp_w b l hB hs)]]; rfl
  obtain ⟨hu1, hu2⟩ := rat_unit l.prime l.p_mem ha
  rw [ev]
  refine stab_h b l hι hB hs (by rw [hzw, map_one]; exact intM_matrix_one) (fun y hy => ?_) (fun y hy => ?_) hx
  · rw [dagger_tmul₂, star_one, t1_smul]
    change C.c z • _ ∈ _
    have e1 : C.c z • (NonOppositePlacesIdempotent E₀ w l • y) = algebraMap k (Ad k) (a : k) • (NonOppositePlacesIdempotent E₀ w l • y) := ext_localComponent₂ fun u => by
      rw [localProj_smul (C.c z), localProj_smul (algebraMap k (Ad k) (a : k))]
      simp only [NonOppositePlacesIdempotent, pr_Ind_smul]
      split_ifs with h1
      · rw [c_apply C (cPl_cPl u), hz, if_pos ((opp_c b l hB hs u).2 h1), map_ratCast, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]
      · simp
    rw [e1]
    have hy' := act_IS b l hB hs y hy
    refine mem_adelicLattice_of_smul_mem₂ b ((a.den : ℕ) : D.Z) ?_ fun u hu => ?_
    · rw [show D.τ ((a.den : ℕ) : D.Z) = (a.den : 𝓞 k) from map_natCast _ _, smul_smul]
      have e2 : integerToAdele (a.den : 𝓞 k) * algebraMap k (Ad k) (a : k) = (a.num : Ad k) := by
        have : ((a.den : k)) * (a : k) = (a.num : k) := by
          exact_mod_cast congrArg (fun x : ℚ => (x : k)) (Rat.den_mul_eq_num a)
        simp only [integerToAdele, RingHom.comp_apply, map_natCast]
        have h3 := congrArg (algebraMap k (Ad k)) this
        simpa using h3
      rw [e2, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hy' _
    · rw [localProj_smul]
      have hden : (a.den : 𝓞 k) ∈ u.asIdeal := by
        rwa [show D.τ ((a.den : ℕ) : D.Z) = (a.den : 𝓞 k) from map_natCast _ _] at hu
      have hp : (l.p : 𝓞 k) ∉ u.asIdeal := fun hp => by
        have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hp (a.den : ℤ)).1 (by exact_mod_cast hden)
        exact hu1 (Int.natCast_dvd_natCast.1 this)
      simp only [NonOppositePlacesIdempotent, pr_Ind_smul]
      simp [hp]
  · rw [supp_fix hsup]; exact act_auxiliaryAdele b l hB hs y hy

theorem central_scalar_relation_inv {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} {a : ℚ} (ha : a ≠ 0) (hc : UnitarySimilitudeShimura.IsOppositeCentral E₀ w a g) : UnitarySimilitudeShimura.IsOppositeCentral E₀ w a⁻¹ g⁻¹ := by
  obtain ⟨z, e, hz⟩ := hc
  have hzz : z = UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a := FiniteAdeleRing.ext _ fun u => by
    rw [hz, UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite]
  have h1 := UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_mul_zO_inv (E₀ := E₀) w l.prime l.p_mem ha
  refine ⟨UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹, ?_, fun u => UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite _ _ _ _ _⟩
  change gv g⁻¹ = _
  have e2 : gv g * (UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹ ⊗ₜ[k] (1 : B)) = 1 := by
    change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * _ = _
    rw [e, hzz, Algebra.TensorProduct.tmul_mul_tmul, h1, one_mul]; rfl
  calc gv g⁻¹ = gv g⁻¹ * (gv g * (UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹ ⊗ₜ[k] (1 : B))) := by rw [e2, mul_one]
    _ = _ := by rw [← mul_assoc, groupVal_inv_mul, one_mul]

theorem st_of_isCz {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} {a : ℚ} (ha : Valued.v (a : Ew k w) = 1) (hc : UnitarySimilitudeShimura.IsOppositeCentral E₀ w a g) : StabilisesAdelicLattice b g := by
  have h0 : a ≠ 0 := fun h => by
    rw [h] at ha; simp at ha
  refine ⟨fun x hx => gv_mul_mem_adelicLattice_of_isCz b l hι hB hs ha hc hx, fun x hx => ?_⟩
  exact gv_mul_mem_adelicLattice_of_isCz b l hι hB hs (by rw [Rat.cast_inv, map_inv₀, ha, inv_one]) (central_scalar_relation_inv b l hι hB hs h0 hc) hx

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

omit [IsCMField k] in
theorem adj_int {m : Type} [Fintype m] [DecidableEq m] {X : Matrix m m (Ew k w)} (h : UnitaryShimuraModels.IsIntegralMatrix₅ X) :
    UnitaryShimuraModels.IsIntegralMatrix₅ X.adjugate := fun i j => by
  let O := (Valued.v : Valuation (Ew k w) _).integer
  let Y : Matrix m m O := fun i j => ⟨X i j, h i j⟩
  have e : X = (O.subtype).mapMatrix Y := by ext i j; rfl
  rw [e, ← RingHom.map_adjugate]
  exact (Y.adjugate i j).2

omit [IsCMField k] in
theorem int_scale {m : Type} [Fintype m] [DecidableEq m] {A Ai : Matrix m m (Ew k w)} (hm : A * Ai = 1) (hi : UnitaryShimuraModels.IsIntegralMatrix₅ Ai)
    {x : Ew k w} (hv : Valued.v (x * A.det) ≤ 1) : UnitaryShimuraModels.IsIntegralMatrix₅ (x • A) := by
  have h1 : Ai.adjugate = Ai.det • A := by
    calc Ai.adjugate = (A * Ai) * Ai.adjugate := by rw [hm, one_mul]
      _ = A * (Ai * Ai.adjugate) := mul_assoc _ _ _
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have h2 : A.det * Ai.det = 1 := by rw [← Matrix.det_mul, hm, Matrix.det_one]
  have h3 : x • A = (x * A.det) • Ai.adjugate := by
    rw [h1, smul_smul, mul_assoc, h2, mul_one]
  rw [h3]
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' hv (adj_int hi i j)

theorem qw_mem_asIdeal : (UnitarySimilitudeShimura.qw w : 𝓞 k) ∈ w.asIdeal := by
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, UnitarySimilitudeShimura.qw, Nat.card_eq_fintype_card]
  exact Nat.cast_card_eq_zero _

theorem residue_card_at_place_pos : 0 < UnitarySimilitudeShimura.qw w := by
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  exact Nat.card_pos

theorem exists_qw_eq_prime_pow {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) : ∃ n, UnitarySimilitudeShimura.qw w = p ^ n := by
  have hmax := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨r, _, n, hr, e⟩ := FiniteField.card' (𝓞 k ⧸ w.asIdeal)
  have h1 : (r : 𝓞 k) ∈ w.asIdeal := by
    have h2 : ((Fintype.card (𝓞 k ⧸ w.asIdeal) : ℕ) : 𝓞 k ⧸ w.asIdeal) = 0 := Nat.cast_card_eq_zero _
    rw [e, Nat.cast_pow] at h2
    have h3 := pow_eq_zero_iff (n.ne_zero) |>.1 h2
    rwa [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h3
  have h2 := UnitarySimilitudeShimura.AdelicSimilitudeGroup.prime_uniq hp hr hw h1
  exact ⟨n, by rw [UnitarySimilitudeShimura.qw, Nat.card_eq_fintype_card, e, h2]⟩

variable {ψ : Spl B D.N w} (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem mem_level_of_st_of_pr_eq_one (i : UnitaryShimuraModels.Lev D) (hg : l.Good i) {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (hst : StabilisesAdelicLattice b g)
    (hsup : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv g) = 1) : g ∈ b.K i := by
  rw [mem_K b]
  refine ⟨hst, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hG : ∀ x ∈ AdelicLattice₃ b, (gv g - 1) * x ∈ AdelicLattice₃ b := fun x hx => by
    rw [sub_mul, one_mul]; exact sub_mem (hst.1 x hx) hx
  have hz : ∀ u : Pl k, (u ≠ w ∧ ¬ UnitarySimilitudeShimura.Opp E₀ w u) → pr B u (gv g * b.eV y - b.eV y) = 0 := fun u hu => by
    rw [map_sub, map_mul, hsup u hu.1 hu.2, one_mul, sub_self]
  have key : ∀ z : D.Z, integerToAdele (D.τ z) • b.eV y ∈ AdelicLattice₃ b → (∀ u : Pl k, D.τ z ∈ u.asIdeal → u ≠ w ∧ ¬ UnitarySimilitudeShimura.Opp E₀ w u) →
      gv g * b.eV y - b.eV y ∈ AdelicLattice₃ b := fun z h1 h2 => by
    refine mem_adelicLattice_of_smul_mem₂ b z ?_ fun u hu => hz u (h2 u hu)
    have e : integerToAdele (D.τ z) • (gv g * b.eV y - b.eV y) = (gv g - 1) * (integerToAdele (D.τ z) • b.eV y) := by
      rw [sub_mul, one_mul, smul_sub, mul_smul_comm]
    rw [e]; exact hG _ h1
  have hn0 : 0 < i.n := lt_of_lt_of_le (by norm_num) i.hn
  rcases hy with ⟨j, rfl⟩ | ⟨s, rfl⟩
  · refine key ((i.n : ℕ) : D.Z) ?_ fun u hu => ?_
    · rw [show D.τ ((i.n : ℕ) : D.Z) = (i.n : 𝓞 k) from map_natCast _ _,
        show integerToAdele (i.n : 𝓞 k) = (i.n : Ad k) from map_natCast _ _, Nat.cast_smul_eq_nsmul, ← map_nsmul, eV_mem_adelicLattice_iff b,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0.ne'), one_smul]
      exact D.e_mem j
    · rw [show D.τ ((i.n : ℕ) : D.Z) = (i.n : 𝓞 k) from map_natCast _ _] at hu
      have hnp : ∀ v : Pl k, (l.p : 𝓞 k) ∈ v.asIdeal → v = u → False := fun v hv e => by
        subst e
        have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hv (i.n : ℤ)).1 (by exact_mod_cast hu)
        exact hg.1 (Int.natCast_dvd_natCast.1 this)
      exact ⟨fun e => hnp w l.p_mem e.symm, fun ho => hnp u ((opp_iff b l hB hs u).1 ho).1 rfl⟩
  · obtain ⟨c, ⟨hc1, c', b₁, b₂, hc⟩, hcy⟩ := hg.2.2 s
    refine key c ?_ fun u hu => ⟨?_, fun ho => ?_⟩
    · rw [← eV_Z b, eV_mem_adelicLattice_iff b]; exact hcy
    · rintro rfl; exact hc1 hu
    · obtain ⟨h1, h2⟩ := (opp_iff b l hB hs u).1 ho
      have h3 := congrArg D.τ hc
      simp only [map_add, map_mul, map_one, tau_p] at h3
      have h4 : (1 : 𝓞 k) ∈ u.asIdeal := by
        have h5 : D.τ c * D.τ c' ∈ u.asIdeal := Ideal.mul_mem_right _ _ hu
        rw [h3] at h5
        have h6 := u.asIdeal.sub_mem (u.asIdeal.sub_mem h5 (Ideal.mul_mem_right (D.τ b₁) _ h2))
          (Ideal.mul_mem_right (D.τ b₂) _ h1)
        convert h6 using 1; ring
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h4)

theorem pr_gv_eq_one_of_atW {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (hg : UnitarySimilitudeShimura.AtW w g) (u : Pl k) (hu : u ≠ w) (ho : ¬ UnitarySimilitudeShimura.Opp E₀ w u) : pr B u (gv g) = 1 := by
  obtain ⟨t, ht, e⟩ := hg
  have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
  rw [ev]
  exact ((mem_localUnitarySubgroup_iff₂ C).1 ht) u hu (by rintro rfl; exact ho (opp_cPl b l hB hs))

theorem goodAt (hL : b.IsLoc l ψ) (i : UnitaryShimuraModels.Lev D) (hg : l.Good i) : UnitarySimilitudeShimura.GoodAt E₀ (b.K i) ψ := by
  obtain ⟨g₀, hι⟩ := hL.2
  refine ⟨fun δ hδ => ?_, fun δ h1 h2 h3 => ?_, fun a δ ha hc => ?_⟩
  · obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
    have := intM_cw_of_stabilises l hδ₀.1
    rw [hL.1 δ₀] at this
    exact this
  · exact mem_level_of_st_of_pr_eq_one b l hB hs i hg (st_of_atW b l hι hB hs h1 h2 h3) (pr_gv_eq_one_of_atW b l hB hs h1)
  · refine mem_level_of_st_of_pr_eq_one b l hB hs i hg (st_of_isCz b l hι hB hs ha hc) fun u hu ho => ?_
    obtain ⟨z, e, hz⟩ := hc
    change pr B u ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = 1
    rw [e, localComponent_tmul, hz, if_neg ho]; rfl

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w}
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem Fr_part (hL : b.IsLoc l ψ) {δ c : D.G} (a : ℕ) (hAt : UnitarySimilitudeShimura.AtW w (b.eG δ)) (hi : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ⁻¹))
    (hdet : Valued.v (l.cw δ).det = WithZero.exp (a : ℤ))
    (hc : UnitarySimilitudeShimura.IsOppositeCentral E₀ w (((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹) (b.eG c)) : l.FrT (δ * c) a ∧ l.cw (δ * c) = l.cw δ := by
  obtain ⟨g₀, hι⟩ := hL.2
  have hq0 : (0 : ℚ) < (UnitarySimilitudeShimura.qw w : ℚ) ^ a := pow_pos (Nat.cast_pos.2 residue_card_at_place_pos) a
  have hqi : ((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹ ≠ 0 := (inv_pos.2 hq0).ne'
  set qi : ℚ := ((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹ with hqid
  obtain ⟨n, hn⟩ := exists_qw_eq_prime_pow (w := w) l.prime l.p_mem
  set g := b.eG δ with hg
  set cc := b.eG c with hcc
  have hsupg := pr_gv_eq_one_of_atW b l hB hs hAt
  obtain ⟨z, ez, hz⟩ := id hc
  have evc : gv cc = z ⊗ₜ[k] (1 : B) := ez
  have hzw : z w = 1 := by rw [hz, if_neg (not_opp_w b l hB hs)]
  have hcw1 : pr B w (gv cc) = 1 := by rw [evc, localComponent_tmul, hzw]; rfl
  have hsupc : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv cc) = 1 := fun u _ ho => by
    rw [evc, localComponent_tmul, hz, if_neg ho]; rfl
  have hcw : l.cw c = 1 := by
    rw [hL.1 c]; change ψ (pr B w (gv cc)) = 1; rw [hcw1, map_one]
  have e2 : l.cw (δ * c) = l.cw δ := by rw [map_mul, hcw, mul_one]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e2⟩
  ·
    intro y hy
    obtain ⟨t₂, et, ht₂⟩ := central_scalar_relation_inv b l hι hB hs hqi hc
    have evi : gv cc⁻¹ = t₂ ⊗ₜ[k] (1 : B) := et
    obtain ⟨t, ht, e⟩ := hAt
    have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
    have ev' : gv g⁻¹ = (t⁻¹).1.1 := by change ((g.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [← e]; rfl
    have hd : dag B (adc C) (gv g⁻¹) = gv g := by
      rw [ev', ev]
      have := dagger_eq_inv_of_unitary C t⁻¹
      rwa [inv_inv] at this
    have hx : gv (b.eG (δ * c))⁻¹ = t₂ • gv g⁻¹ := by
      rw [map_mul, mul_inv_rev, groupVal_mul, evi, t1_smul]
    have hsupi : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv g⁻¹) = 1 := fun u hu ho => by
      have := congrArg (pr B u) (groupVal_inv_mul g)
      rwa [map_mul, hsupg u hu ho, mul_one, map_one] at this
    have ht₂w : t₂ w = 1 := by rw [ht₂, if_neg (not_opp_w b l hB hs)]
    have hh : pr B w (t₂ • gv g⁻¹) = pr B w (gv g⁻¹) := by rw [localProj_smul, ht₂w, one_smul]
    have hcwi : ψ (pr B w (gv g⁻¹)) = l.cw δ⁻¹ := by
      rw [hL.1 δ⁻¹, map_inv]; rfl
    have hcwδ : ψ (pr B w (gv g)) = l.cw δ := by rw [hL.1 δ]; rfl
    rw [← eV_mem_adelicLattice_iff b, act_gv' b, hx]
    refine stab_h b l hι hB hs (by rw [hh, hcwi]; exact hi) (fun x hx' => ?_) (fun x hx' => ?_) ((eV_mem_adelicLattice_iff b _).2 hy)
    · rw [adjoint_smul, hd, smul_mul_assoc, ← mul_smul_comm]
      set qn : ℕ := UnitarySimilitudeShimura.qw w ^ a with hqn
      have e3 : C.c t₂ • (NonOppositePlacesIdempotent E₀ w l • x) = (qn : Ad k) • (NonOppositePlacesIdempotent E₀ w l • x) := ext_localComponent₂ fun u => by
        rw [localProj_smul, localProj_smul, localProj_smul, localProj_smul]
        simp only [NonOppositePlacesIdempotent, Ind_apply]
        split_ifs with h1
        · rw [c_apply C (cPl_cPl u), ht₂, if_pos ((opp_c b l hB hs u).2 h1), map_ratCast, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
          congr 1
          simp [hqid, hqn]
        · simp
      rw [e3, mul_smul_comm, ← smul_mul_assoc]
      refine IS_part b l hι hB hs ?_ (fun y' hy' => ?_) hx'
      · have hm : l.cw δ * l.cw δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [localProj_smul, map_smul, hcwδ, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
        refine int_scale hm hi ?_
        rw [map_mul, hdet]
        have hv : Valued.v ((qn : ℕ) : Ew k w) ≤ WithZero.exp (-(a : ℤ)) := by
          have h1 := v_mem_pow (u := w) (x := ((UnitarySimilitudeShimura.qw w : ℕ) : 𝓞 k) ^ a) (m := a) (Ideal.pow_mem_pow qw_mem_asIdeal a)
          simpa [hqn] using h1
        calc _ ≤ WithZero.exp (-(a : ℤ)) * WithZero.exp (a : ℤ) := mul_le_mul_left hv _
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · rw [smul_mul_assoc, supp_fix hsupg, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (act_auxiliaryAdele b l hB hs y' hy') _
    · rw [supp_fix fun u hu ho => by rw [localProj_smul, ht₂, if_neg ho, hsupi u hu ho, one_smul]]
      exact act_auxiliaryAdele b l hB hs x hx'
  · rw [triv_iff b l hB hs]
    intro u hu ho
    rw [map_mul, groupVal_mul, map_mul, hsupg u hu ho, hsupc u hu ho, one_mul]
  · obtain ⟨ν, hν⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_unitarySimilitudes_iff.1 (b.eG (δ * c)).2
    have hun : dag B (adc C) (gv g) * gv g = 1 := by
      obtain ⟨t, ht, e⟩ := hAt
      have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
      rw [ev]; exact (mem_U C).1 t.2
    have e3 : dag B (adc C) (gv (b.eG (δ * c))) * gv (b.eG (δ * c)) = (C.c z * z) ⊗ₜ[k] (1 : B) := by
      rw [map_mul, groupVal_mul, adjointInvolution_mul, mul_assoc, ← mul_assoc (dag B (adc C) (gv g)), hun, one_mul, ← hcc, evc, dagger_tmul₂,
        Algebra.TensorProduct.tmul_mul_tmul, star_one, mul_one]
      rfl
    have hzz : z = UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem qi := FiniteAdeleRing.ext _ fun u => by
      rw [hz, UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite]
    have hnu := UnitarySimilitudeShimura.AdelicSimilitudeGroup.nu_eq (C := C) hB hs l.prime l.p_mem qi
    have e4 : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) = 1 + algebraMap k (Ad k) ((qi - 1 : ℚ) : k) * UnitarySimilitudeShimura.AdelicSimilitudeGroup.eP l.p := by
      rw [← hnu, ← hzz]; exact t1_inj (hν.symm.trans e3)
    refine sim_of b (inv_pos.2 hq0) ν (UnitarySimilitudeShimura.AdelicSimilitudeGroup.sim_iff.2 hν) fun u => ?_
    rw [e4, ad_add, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.primeIdempotent_apply, show ((1 : Ad k) u) = 1 from rfl]
    by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
    · rw [if_pos hp, mul_one]; simp [hqid]; rfl
    · rw [if_neg hp, mul_zero, add_zero, map_one]
      have hv1 : Valued.v ((l.p : ℕ) : Ew k u) = 1 := by
        have := v_eq_one hp
        simpa using this
      change 1 = Valued.v ((qi : ℚ) : Ew k u)
      rw [hqid]
      simp [hn, hv1]
  · rw [e2]; exact hdet

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

theorem act_of_isIntegerLimit {a : Ad k} (ha : IsIntegerLimit a) : Act b a := fun x hx => by
  choose m r hr e using fun n : ℕ => ha (n !) (Nat.factorial_pos n)
  have hT : Tendsto (fun n => (m n : Ad k)) atTop (𝓝 a) := by
    have h0 : Tendsto (fun n => ((n ! : ℕ) : Ad k) * r n) atTop (𝓝 0) := fun S hS => by
      have : ∀ᶠ c in 𝓝 (0 : Ad k), ∀ y ∈ (finiteIntegralAdeles k : Set (Ad k)), c * y ∈ S :=
        (hat_cpt (E := k)).eventually_forall_of_forall_eventually fun y _ => by
          have hc := (continuous_mul (M := Ad k)).tendsto (0, y)
          exact hc.eventually (by simpa using hS)
      have h2 : ∀ᶠ n : ℕ in atTop, ((n ! : ℕ) : Ad k) * r n ∈ S :=
        ((nat_tend (k := k)).eventually this).mono fun n h => h _ (hr n)
      exact h2
    have := h0.const_sub a
    rw [sub_zero] at this
    exact this.congr fun n => by rw [← e n]; ring
  refine act_lim b hT (Eventually.of_forall fun n => ?_)
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem hx _

theorem conj_eq_self_of_mem_QA {a : Ad k} (ha : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) : C.c a = a := by
  have hcl : IsClosed {x : Ad k | C.c x = x} := isClosed_eq (cont_c C) continuous_id
  have : (UnitarySimilitudeShimura.RationalFiniteAdeles k : Set (Ad k)) ⊆ {x : Ad k | C.c x = x} := closure_minimal (by
    rintro _ ⟨r, rfl⟩
    have := c_rat (C := C) r
    simpa using this) hcl
  exact this ha

variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem exists_lev {N : ℕ} (hN : 0 < N) : ∃ i : UnitaryShimuraModels.Lev D, l.Good i ∧
    ∀ δ ∈ i.K, ∀ x ∈ AdelicLattice₃ b, ∃ y ∈ AdelicLattice₃ b, (gv (b.eG δ) - 1) * (IR E₀ w • x) = N • y := by
  choose x hx hEt using fun j : Fin (2 * D.g) => EtR b l hB hs (b.eV ((N : ℚ)⁻¹ • D.e j))
  obtain ⟨n₅, h4, hp5⟩ : ∃ n₅ : ℕ, 4 ≤ n₅ ∧ ¬ l.p ∣ n₅ := by
    by_cases h5 : l.p = 5
    · exact ⟨7, by norm_num, by rw [h5]; norm_num⟩
    · exact ⟨5, by norm_num, fun h => h5 ((Nat.prime_dvd_prime_iff_eq l.prime (by norm_num)).1 h)⟩
  have hq : ∀ j, N • ((N : ℚ)⁻¹ • D.e j) = D.e j := fun j => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]
  let i : UnitaryShimuraModels.Lev D := ⟨n₅, n₅, 2 * D.g, N, x, by omega, h4, hN, fun j => by
    rw [← eV_mem_adelicLattice_iff b, map_nsmul, hx, ← Nat.cast_smul_eq_nsmul (Ad k), smul_comm, Nat.cast_smul_eq_nsmul, ← map_nsmul, hq]
    exact act_auxiliaryAdele b l hB hs _ ((eV_mem_adelicLattice_iff b _).2 (D.e_mem j))⟩
  refine ⟨i, ⟨hp5, hp5, hEt⟩, fun δ hδ x₀ hx₀ => ?_⟩
  obtain ⟨hst, -, h3⟩ := hδ
  have hSt := (stab_iff b δ).1 hst
  have hG : ∀ z ∈ AdelicLattice₃ b, (gv (b.eG δ) - 1) * z ∈ AdelicLattice₃ b := fun z hz => by
    rw [sub_mul, one_mul]; exact sub_mem (hSt.1 z hz) hz
  obtain ⟨y, rfl⟩ := b.eV.surjective x₀
  have hy : y ∈ D.Λ := (eV_mem_adelicLattice_iff b _).1 hx₀
  obtain ⟨c, z, hz, e⟩ := D.e_span N y hN hy
  let y₁ : Ad k ⊗[k] B := ∑ j, c j • b.eV (x j) + IR E₀ w • b.eV z
  have e1 : N • y₁ = IR E₀ w • b.eV y := by
    have h1 : ∀ j, N • b.eV (x j) = IR E₀ w • b.eV (D.e j) := fun j => by
      rw [hx, ← Nat.cast_smul_eq_nsmul (Ad k), smul_comm, Nat.cast_smul_eq_nsmul, ← map_nsmul, hq]
    rw [e, map_add, map_sum, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, h1, map_zsmul, smul_comm]
    · rw [map_nsmul, smul_comm]
  refine ⟨(gv (b.eG δ) - 1) * y₁, ?_, ?_⟩
  · simp only [y₁, mul_add, Finset.mul_sum]
    refine add_mem (sum_mem fun j _ => ?_) (hG _ (act_auxiliaryAdele b l hB hs _ ((eV_mem_adelicLattice_iff b _).2 hz)))
    rw [mul_smul_comm]
    refine zsmul_mem ?_ _
    have := h3 j
    rw [← eV_mem_adelicLattice_iff b, map_sub, eV_smul_eq_gv_mul b] at this
    rw [sub_mul, one_mul]; exact this
  · rw [← mul_smul_comm, e1]

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem c_IS : C.c (NonOppositePlacesIdempotent E₀ w l) = IO E₀ w := by
  rw [← conj_IO_eq_IS b l hB hs]; exact C.invol _

theorem act_inv {m : ℤ} (hm : Valued.v ((m : ℚ) : Ew k w) = 1) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice₃ b) :
    algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) • (IO E₀ w • x) ∈ AdelicLattice₃ b := by
  have hm' : ¬ (l.p : ℤ) ∣ m := by
    have := (rat_unit (k := k) l.prime l.p_mem hm).2
    simpa using this
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    have h0 : m = 0 := by exact_mod_cast h
    exact hm' (h0 ▸ dvd_zero _)
  have hx' := act_secondAuxiliaryAdele b l hB hs x hx
  refine mem_adelicLattice_of_smul_mem₂ b (m : D.Z) ?_ fun u hu => ?_
  · have e : integerToAdele (D.τ (m : D.Z)) * algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) = 1 := by
      have h1 : integerToAdele (D.τ (m : D.Z)) = algebraMap k (Ad k) (((m : ℚ)) : k) := by simp [integerToAdele]
      rw [h1, ← map_mul, ← Rat.cast_mul, mul_inv_cancel₀ hm0]; simp
    rw [smul_smul, e, one_smul]; exact hx'
  · rw [localProj_smul, IO, pr_Ind_smul, if_neg, smul_zero]
    intro ho
    have h1 := ((opp_iff b l hB hs u).1 ho).1
    have h2 : (m : 𝓞 k) ∈ u.asIdeal := by simpa using hu
    exact hm' ((UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime h1 m).1 h2)

include hι in
set_option maxHeartbeats 2000000 in
theorem est {n₁ Md : ℕ} (hn₁ : 0 < n₁) (hMd : ∀ x ∈ AdelicLattice₃ b, Md • dag B (adc C) x ∈ AdelicLattice₃ b) {g₂ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}
    (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hν : dag B (adc C) (gv g₂) * gv g₂ = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B))
    (hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = 1) (hw : pr B w (gv g₂) = 1)
    {y y' : Ad k ⊗[k] B} (hy : y ∈ AdelicLattice₃ b) (hy' : y' ∈ AdelicLattice₃ b)
    (h1 : IR E₀ w • (gv g₂ - 1) = (Md * n₁) • y) (h2 : IR E₀ w • (gv g₂⁻¹ - 1) = (Md * n₁) • y') :
    ∃ m : ℤ, Valued.v ((m : ℚ) : Ew k w) = 1 ∧ ∀ c : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C, UnitarySimilitudeShimura.IsOppositeCentral E₀ w (m : ℚ) c →
      ∃ Y ∈ AdelicLattice₃ b, gv (c⁻¹ * g₂) - 1 = n₁ • Y := by
  obtain ⟨M, hM, hMl⟩ := exM b
  set G := gv g₂ with hG
  set Gi := gv g₂⁻¹ with hGi
  set nu : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hnu
  have hZ : IsIntegerLimit nu := isIntegerLimit_of_valued_le_one (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 fun u => (hv u).le
  have hN₃ : 0 < M * n₁ * l.p := by have := l.prime.pos; positivity
  obtain ⟨m, r, hr, e⟩ := hZ _ hN₃
  have hvm : Valued.v ((m : ℚ) : Ew k w) = 1 := by
    have e1 := congrArg (fun x : Ad k => x w) e
    simp only [ad_sub, ad_mul] at e1
    have hc1 : ((m : Ad k)) w = (m : Ew k w) := by rw [← ev_apply, map_intCast]
    have hc2 : (((M * n₁ * l.p : ℕ) : Ad k)) w = ((M * n₁ * l.p : ℕ) : Ew k w) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply _ _
    rw [hc1, hc2] at e1
    have hlt : Valued.v (((M * n₁ * l.p : ℕ) : Ew k w) * r w) < Valued.v (nu w) := by
      rw [hv w, map_mul]
      have h3 : Valued.v ((M * n₁ * l.p : ℕ) : Ew k w) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
        have := v_mem_pow (u := w) (x := ((M * n₁ * l.p : ℕ) : 𝓞 k)) (m := 1) (by
          rw [pow_one]; push_cast; exact Ideal.mul_mem_left _ _ l.p_mem)
        simpa using this
      calc _ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) * 1 := mul_le_mul' h3 (hr w)
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    have e2 : (m : Ew k w) = nu w - ((M * n₁ * l.p : ℕ) : Ew k w) * r w := by rw [← e1]; ring
    have e3 : ((m : ℚ) : Ew k w) = (m : Ew k w) := by simp
    rw [e3, e2, Valuation.map_sub_eq_of_lt_left _ hlt, hv w]
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    rw [h] at hvm; simp at hvm
  have hrQ : r ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := by
    have e1 : r = algebraMap k (Ad k) ((((M * n₁ * l.p : ℕ) : ℚ)⁻¹ : ℚ) : k) * (nu - (m : Ad k)) := by
      have h3 := nat_inv_mul (k := k) hN₃
      have h4 : (((((M * n₁ * l.p : ℕ) : ℚ)⁻¹ : ℚ)) : k) = (((M * n₁ * l.p : ℕ) : k))⁻¹ := by simp
      rw [h4, e, ← mul_assoc, h3, one_mul]
    rw [e1]
    exact mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (sub_mem (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 (intCast_mem _ _))
  have hrA : Act b r := act_of_isIntegerLimit b (isIntegerLimit_of_valued_le_one hrQ hr)
  have hnA : Act b nu := act_of_isIntegerLimit b hZ
  refine ⟨m, hvm, fun c hc => ?_⟩
  obtain ⟨t, et, ht⟩ := central_scalar_relation_inv b l hι hB hs hm0 hc
  have evi : gv c⁻¹ = t ⊗ₜ[k] (1 : B) := et
  have htw : t w = 1 := by rw [ht, if_neg (not_opp_w b l hB hs)]
  set a : Ad k := algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) with ha
  have ham : a * (m : Ad k) = 1 := by
    have h1 : (m : Ad k) = algebraMap k (Ad k) (((m : ℚ)) : k) := by simp
    rw [h1, ha, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hm0]; simp
  have hGG : G * Gi = 1 := groupVal_mul_inv g₂
  have d1 : dag B (adc C) G = nu • Gi := by
    calc dag B (adc C) G = dag B (adc C) G * (G * Gi) := by rw [hGG, mul_one]
      _ = nu • Gi := by rw [← mul_assoc, hν, t1_smul]
  have d2 : G = nu • dag B (adc C) Gi := by
    have := congrArg (dag B (adc C)) d1
    rwa [adjointInvolution_adjointInvolution, adjoint_smul, conj_eq_self_of_mem_QA (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2] at this
  have hwi : pr B w Gi = 1 := by
    have := congrArg (pr B w) hGG
    rwa [map_mul, hw, one_mul, map_one] at this
  have Isd : NonOppositePlacesIdempotent E₀ w l • (Gi - 1) = (Md * n₁) • (NonOppositePlacesIdempotent E₀ w l • y') := by
    have e1 : NonOppositePlacesIdempotent E₀ w l • (Gi - 1) = NonOppositePlacesIdempotent E₀ w l • (IR E₀ w • (Gi - 1)) := ext_localComponent₂ fun u => by
      simp only [NonOppositePlacesIdempotent, IR, pr_Ind_smul]
      by_cases hu : u = w
      · subst hu
        simp [map_sub, hwi]
      · by_cases h3 : UnitarySimilitudeShimura.Opp E₀ w u <;> simp [hu, h3]
    rw [e1, h2, smul_comm]
  set y₃ : Ad k ⊗[k] B := Md • dag B (adc C) (NonOppositePlacesIdempotent E₀ w l • y') with hy₃d
  have hy₃ : y₃ ∈ AdelicLattice₃ b := hMd _ (act_IS b l hB hs _ hy')
  have hIad : ∀ x : Ad k ⊗[k] B, IO E₀ w • dag B (adc C) x = dag B (adc C) (NonOppositePlacesIdempotent E₀ w l • x) := fun x => by
    rw [adjoint_smul, c_IS b l hB hs]
  have hdg : IO E₀ w • dag B (adc C) (Gi - 1) = n₁ • y₃ := by
    rw [hIad, Isd, map_nsmul, hy₃d, smul_smul, mul_comm]
  have hIy : IO E₀ w • y₃ = y₃ := by
    have hI : NonOppositePlacesIdempotent E₀ w l * NonOppositePlacesIdempotent E₀ w l = NonOppositePlacesIdempotent E₀ w l := by rw [NonOppositePlacesIdempotent, Ind_mul]; exact Ind_congr fun u => by tauto
    rw [hy₃d, smul_comm, hIad, smul_smul, hI]
  have hIaG : IO E₀ w • G = nu • (IO E₀ w • (1 : Ad k ⊗[k] B)) + n₁ • (nu • y₃) := by
    have e1 : dag B (adc C) Gi = 1 + dag B (adc C) (Gi - 1) := by rw [map_sub, dagger_one]; abel
    calc IO E₀ w • G = IO E₀ w • (nu • (1 + dag B (adc C) (Gi - 1))) := by rw [← e1, ← d2]
      _ = nu • (IO E₀ w • (1 : Ad k ⊗[k] B)) + nu • (IO E₀ w • dag B (adc C) (Gi - 1)) := by
        simp only [smul_add]
        rw [smul_comm (IO E₀ w) nu, smul_comm (IO E₀ w) nu]
      _ = _ := by rw [hdg, smul_comm nu n₁]
  have hgv : gv (c⁻¹ * g₂) = t • G := by rw [groupVal_mul, evi, t1_smul]
  set Z := t • G - 1 with hZd
  have pw : PlaceIdempotent w • Z = 0 := ext_localComponent₂ fun u => by
    rw [PlaceIdempotent, pr_Ind_smul, map_zero]; split_ifs with hu
    · subst hu; rw [hZd, map_sub, localProj_smul, htw, one_smul, hw, map_one, sub_self]
    · rfl
  have pr₁ : IR E₀ w • Z = IR E₀ w • (G - 1) := ext_localComponent₂ fun u => by
    simp only [IR, pr_Ind_smul]; split_ifs with hu
    · rw [hZd, map_sub, map_sub, localProj_smul, ht, if_neg hu.2, one_smul]
    · rfl
  have po : IO E₀ w • Z = a • (IO E₀ w • G) - IO E₀ w • (1 : Ad k ⊗[k] B) := ext_localComponent₂ fun u => by
    rw [map_sub, localProj_smul a]
    simp only [IO, pr_Ind_smul]
    split_ifs with hu
    · rw [hZd, map_sub, localProj_smul, ht, if_pos hu, ha, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]
    · simp
  have eZ : Z = IO E₀ w • Z + IR E₀ w • Z := by
    calc Z = (PlaceIdempotent w + IO E₀ w + IR E₀ w) • Z := by rw [sum_pieces b l hB hs, one_smul]
      _ = _ := by rw [add_smul, add_smul, pw, zero_add]
  set Y₂ : Ad k ⊗[k] B := (a * r * (M : Ad k)) • (IO E₀ w • (1 : Ad k ⊗[k] B)) with hY₂d
  have hY₂ : Y₂ ∈ AdelicLattice₃ b := by
    have e1 : Y₂ = a • (IO E₀ w • (r • (M • (1 : Ad k ⊗[k] B)))) := by
      rw [hY₂d, ← Nat.cast_smul_eq_nsmul (Ad k) M]
      simp only [smul_smul]
      congr 1; ring
    rw [e1]; exact act_inv b l hB hs hvm (hrA _ hMl)
  set Y₃ : Ad k ⊗[k] B := a • (IO E₀ w • (nu • y₃)) with hY₃d
  have hY₃ : Y₃ ∈ AdelicLattice₃ b := act_inv b l hB hs hvm (hnA _ hy₃)
  have e₂ : Y₃ = a • (nu • y₃) := by rw [hY₃d, smul_comm (IO E₀ w) nu, hIy]
  have key1 : (a * nu - 1) • (IO E₀ w • (1 : Ad k ⊗[k] B)) = (n₁ * l.p) • Y₂ := by
    have k0 : a * nu - 1 = ((n₁ * l.p : ℕ) : Ad k) * (a * r * (M : Ad k)) := by
      push_cast at e ⊢
      linear_combination a * e + ham
    rw [k0, mul_smul, ← hY₂d, Nat.cast_smul_eq_nsmul]
  have e₃ : IO E₀ w • Z = (n₁ * l.p) • Y₂ + n₁ • Y₃ := by
    rw [po, hIaG, ← key1, e₂, smul_add, smul_smul, sub_smul, one_smul, smul_comm a n₁]
    abel
  have hfin : Z = n₁ • (l.p • Y₂ + Y₃ + Md • y) := by
    rw [eZ, e₃, pr₁, h1, smul_add, smul_add, smul_smul n₁ l.p, smul_smul n₁ Md, mul_comm n₁ Md]
  exact ⟨l.p • Y₂ + Y₃ + Md • y, add_mem (add_mem (nsmul_mem hY₂ _) hY₃) (nsmul_mem hy _), by rw [hgv]; exact hfin⟩

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w}
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

set_option maxHeartbeats 1000000 in
theorem good_sub (hL : b.IsLoc l ψ) {K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (hK : IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)))
    (hG : UnitarySimilitudeShimura.GoodAt E₀ K₁ ψ) : ∃ i : UnitaryShimuraModels.Lev D, l.Good i ∧ b.K i ≤ K₁ := by
  obtain ⟨g₀, hι⟩ := hL.2
  have hI : Topology.IsInducing (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => (gv x, gv x⁻¹)) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.isInd
  obtain ⟨M, hM, hMl⟩ := exM b
  have hU1 : (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) ∈ 𝓝 (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) := hK.mem_nhds (one_mem K₁)
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hU1
  obtain ⟨T, hT, hTU⟩ := hU1
  have hT' : T ∈ 𝓝 ((1 : Ad k ⊗[k] B), (1 : Ad k ⊗[k] B)) := by simpa [groupVal_one] using hT
  obtain ⟨T₁, h₁, T₂, h₂, hTT⟩ := mem_nhds_prod_iff.1 hT'
  have hS : {y : Ad k ⊗[k] B | 1 + y ∈ T₁ ∩ T₂} ∈ 𝓝 0 := by
    have hc : Continuous fun y : Ad k ⊗[k] B => 1 + y := by fun_prop
    have h3 : (T₁ ∩ T₂) ∈ 𝓝 ((fun y : Ad k ⊗[k] B => 1 + y) 0) := by
      simp only [add_zero]; exact inter_mem h₁ h₂
    exact hc.continuousAt.preimage_mem_nhds h3
  obtain ⟨n₀, hn₀⟩ := (eventually_smul_adelicLattice_mem b nat_tend hS).exists
  have hn₁ : 0 < n₀ ! := Nat.factorial_pos _
  set n₁ := n₀ ! with hn₁d
  have hn₀' : ∀ y ∈ AdelicLattice₃ b, 1 + n₁ • y ∈ T₁ ∩ T₂ := fun y hy => by
    have := hn₀ y hy
    rwa [Nat.cast_smul_eq_nsmul] at this
  obtain ⟨Md, hMd0, hMd⟩ := den_cpt (AdelicLattice₃ b) (isOpen_adelicLattice₂ b) (fun x => by
    obtain ⟨n, hn, h⟩ := D.tors (b.eV.symm x)
    exact ⟨n, hn, by rw [mem_Lh', map_nsmul]; exact h⟩) ((isCompact_adelicLattice₂ b).image (cont_groupAlgebraAdjoint (B := B) C))
  have hMd' : ∀ x ∈ AdelicLattice₃ b, Md • dag B (adc C) x ∈ AdelicLattice₃ b := fun x hx => hMd _ ⟨x, hx, rfl⟩
  obtain ⟨i, hgood, hi⟩ := exists_lev b l hB hs (N := M * (Md * n₁)) (by positivity)
  have hIR : ∀ δ ∈ i.K, ∃ y ∈ AdelicLattice₃ b, IR E₀ w • (gv (b.eG δ) - 1) = (Md * n₁) • y := fun δ hδ => by
    obtain ⟨y, hy, e⟩ := hi δ hδ _ hMl
    refine ⟨y, hy, nsmul_cancel hM ?_⟩
    have e' : M • (IR E₀ w • (gv (b.eG δ) - 1)) = (M * (Md * n₁)) • y := by
      rw [← e, mul_smul_comm, mul_smul_comm, mul_one, smul_comm]
    rw [e', mul_smul]
  refine ⟨i, hgood, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  change b.eG δ ∈ K₁
  set g := b.eG δ with hg
  have hst := hδ.1
  have hStg := (stab_iff b δ).1 hst
  obtain ⟨ν, hνs, hνv⟩ := sim_to b one_pos (stab_sim b hst)
  have hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = 1 := fun u => by
    rw [hνv u, Rat.cast_one, map_one]
  obtain ⟨a, hInc, -, -, -⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.splitW (C := C) w ψ (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs)
  set g₁ := a (UnitarySimilitudeShimura.cwG ψ g) with hg₁d
  have hAt := (hInc (UnitarySimilitudeShimura.cwG ψ g)).1
  have hcw := (hInc (UnitarySimilitudeShimura.cwG ψ g)).2
  have i1 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g) := by
    have := intM_cw_of_stabilises l hst; rw [hL.1 δ] at this; exact this
  have i2 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g⁻¹) := by
    have := intM_cw_of_stabilises l (δ := δ⁻¹) fun y => by rw [← hst, smul_inv_smul]
    rw [hL.1 δ⁻¹, map_inv] at this; exact this
  have j1 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g₁) := by
    have : UnitarySimilitudeShimura.cw ψ g₁ = UnitarySimilitudeShimura.cw ψ g := congrArg Units.val hcw
    rw [this]; exact i1
  have j2 : UnitaryShimuraModels.IsIntegralMatrix₅ (UnitarySimilitudeShimura.cw ψ g₁⁻¹) := by
    have : UnitarySimilitudeShimura.cw ψ g₁⁻¹ = UnitarySimilitudeShimura.cw ψ g⁻¹ := by
      have h3 : UnitarySimilitudeShimura.cwG ψ g₁⁻¹ = UnitarySimilitudeShimura.cwG ψ g⁻¹ := by rw [map_inv, map_inv, hcw]
      exact congrArg Units.val h3
    rw [this]; exact i2
  have hg₁K : g₁ ∈ K₁ := hG.2.1 g₁ hAt j1 j2
  have hg₁St := st_of_atW b l hι hB hs hAt j1 j2
  have hsup₁ := pr_gv_eq_one_of_atW b l hB hs hAt
  have hsup₁' : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv g₁⁻¹) = 1 := fun u hu ho => by
    have := congrArg (pr B u) (groupVal_inv_mul g₁)
    rwa [map_mul, hsup₁ u hu ho, mul_one, map_one] at this
  set g₂ := g₁⁻¹ * g with hg₂
  have hw₂ : pr B w (gv g₂) = 1 := UnitarySimilitudeShimura.AdelicSimilitudeGroup.localComponent_eq_one_of_splitComponentGL_eq_one ψ (by rw [hg₂, map_mul, map_inv, hcw, inv_mul_cancel])
  obtain ⟨y, hy, e1⟩ := hIR δ hδ
  obtain ⟨y', hy', e2⟩ := hIR δ⁻¹ (inv_mem hδ)
  rw [map_inv] at e2
  have e1' : IR E₀ w • (gv g₂ - 1) = (Md * n₁) • y := by
    rw [← e1]
    refine ext_localComponent₂ fun u => ?_
    simp only [IR, pr_Ind_smul]
    split_ifs with hu
    · rw [map_sub, map_sub, hg₂, groupVal_mul, map_mul, hsup₁' u hu.1 hu.2, one_mul]
    · rfl
  have e2' : IR E₀ w • (gv g₂⁻¹ - 1) = (Md * n₁) • y' := by
    rw [← e2]
    refine ext_localComponent₂ fun u => ?_
    simp only [IR, pr_Ind_smul]
    split_ifs with hu
    · rw [map_sub, map_sub, hg₂, mul_inv_rev, inv_inv, groupVal_mul, map_mul, hsup₁ u hu.1 hu.2, mul_one]
    · rfl
  have hun : dag B (adc C) (gv g₁⁻¹) * gv g₁⁻¹ = 1 := by
    obtain ⟨t, ht, e⟩ := hAt
    have ev' : gv g₁⁻¹ = (t⁻¹).1.1 := by change ((g₁.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [← e]; rfl
    rw [ev']; exact (mem_U C).1 (t⁻¹).2
  have hνG : dag B (adc C) (gv g₂) * gv g₂ = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
    rw [hg₂, groupVal_mul, adjointInvolution_mul, mul_assoc, ← mul_assoc (dag B (adc C) (gv g₁⁻¹)), hun, one_mul]
    exact UnitarySimilitudeShimura.AdelicSimilitudeGroup.sim_iff.1 hνs
  obtain ⟨m, hvm, H⟩ := est b l hι hB hs hn₁ hMd' ν hνG hv hw₂ hy hy' e1' e2'
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    rw [h] at hvm; simp at hvm
  obtain ⟨c, hc, -, -⟩ := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.existsUnique_isOppositeCentral (B := B) (C := C) hB w (m : ℚ) hs hm0).2
  have hcK : c ∈ K₁ := hG.2.2 _ c hvm hc
  obtain ⟨Y, hY, eY⟩ := H c hc
  set g₃ := c⁻¹ * g₂ with hg₃
  have hSt₃ : StabilisesAdelicLattice b g₃ := StabilisesAdelicLattice.mul b (StabilisesAdelicLattice.inv b (st_of_isCz b l hι hB hs hvm hc)) (StabilisesAdelicLattice.mul b (StabilisesAdelicLattice.inv b hg₁St) hStg)
  have e3 : gv g₃ = 1 + n₁ • Y := by rw [← eY]; abel
  have e4 : gv g₃⁻¹ = 1 + n₁ • (-(gv g₃⁻¹ * Y)) := by
    have h5 := groupVal_inv_mul g₃
    rw [e3, mul_add, mul_one, mul_smul_comm] at h5
    rw [smul_neg, ← h5]; abel
  have hK₃ : g₃ ∈ K₁ := by
    refine hTU (hTT ⟨?_, ?_⟩)
    · change gv g₃ ∈ T₁; rw [e3]; exact (hn₀' Y hY).1
    · change gv g₃⁻¹ ∈ T₂; rw [e4]; exact (hn₀' _ (neg_mem (hSt₃.2 Y hY))).2
  have hfin : g = g₁ * (c * g₃) := by
    rw [hg₃, hg₂]; group
  rw [hfin]
  exact mul_mem hg₁K (mul_mem hcK hK₃)

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels

theorem pelDatumDictionary_holds₂ : PELDatumDictionary := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D _ b hB
  refine ⟨fun i => ⟨Bd.K_open b i, Bd.K_cpt b i⟩, fun i U hU => Bd.K_small b i hU,
    fun δ c hc => ⟨Bd.sim_to b hc, fun ⟨ν, h1, h2⟩ => Bd.sim_of b hc ν h1 h2⟩,
    fun i h => Bd.datumDictionaryFourthClause_holds k E₀ B C φ₀ D b i h, fun w l ψ hL hs =>
    ⟨Bd.triv_iff b l hB hs, Bd.inN_iff_inN_eG b l hB hs Bd.pQv_holds hL,
      fun a hst h1 h2 h3 => Bd.inN_of_inP b l hB hs hL a hst h1 h2 h3,
      fun δ c a h1 h2 h3 h4 => Bd.Fr_part b l hB hs hL a h1 h2 h3 h4,
      fun i hg => Bd.goodAt b l hB hs hL i hg, fun K₁ hK hG => Bd.good_sub b l hB hs hL hK hG,
      fun ψ' => Bd.changeOfSplitting_holds₂ k B C D.N w ψ ψ' (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs)⟩⟩

end UnitaryShimuraModels
end
end
