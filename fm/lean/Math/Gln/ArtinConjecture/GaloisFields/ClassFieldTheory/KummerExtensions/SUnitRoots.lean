import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.ClassGroupAndUnits
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.FrobeniusInertiaGalois₂ IsDedekindDomain
open scoped NumberField Pointwise nonZeroDivisors
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SUnitsClassRepresentatives
variable {p : ℕ} [Fact p.Prime]

theorem stable_pPlaces (F : Subgroup (𝔾 p)) : IsStable F (pPlaces p) := fun g _ w hw => by
  show (g • w).char = _
  rw [Place.char_smul]; exact hw

theorem exists_S (hS : ArtinGalois.ReciprocityTheoremAssembly.SIn) (F : LimitField p) (hF : IsFixedField F.toSubgroup) (u : Place p)
    (S₀ : Set (Place p)) (hu : ArtinGalois.ReciprocityTheoremAssembly.Tame u) (h₀ : IsPrimeSet F S₀) (hfix : ∀ v ∈ S₀, v.IsFixed)
    (hu₀ : u ∉ S₀) : ∃ S, ArtinGalois.ReciprocityTheoremAssembly.IsClassGroupGeneratingSet F S ∧ S₀ ⊆ S ∧ u ∉ S := by
  obtain ⟨k, hk, hmem⟩ := field_of F hF
  obtain ⟨r, gu, hgu, rfl⟩ := fixed_decomp hS hu.1
  choose I hI hIr using class_rep (pr k r)
  let T : Set QPlace := {v | ∃ c, (I c : Ideal (𝓞 k)) ≤ pr k v}
  refine ⟨S₀ ∪ pPlaces p ∪ primesOf F.toSubgroup (Place.ofQ p '' T), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro g hg w ((h | h) | ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inl (Or.inl (h₀.stable g hg w h))
    · exact Or.inl (Or.inr (stable_pPlaces _ g hg w h))
    · exact Or.inr ⟨a, ha, g * b, mul_mem hg hb, mul_smul g b a⟩
  · have hD : (⋃ c : ClassGroup (𝓞 k), {n : ℕ | n ∣ Ideal.absNorm (I c : Ideal (𝓞 k))}).Finite := by
      refine Set.finite_iUnion fun c =>
        (Nat.divisors (Ideal.absNorm (I c : Ideal (𝓞 k)))).finite_toSet.subset fun n hn => ?_
      exact Nat.mem_divisors.2 ⟨hn, fun h => nonZeroDivisors.ne_zero (I c).2 (Ideal.absNorm_eq_zero_iff.1 h)⟩
    refine ((h₀.finite.union (Set.finite_singleton (Filter.Germ.const p))).union
      (hD.image Filter.Germ.const)).subset ?_
    rintro _ ⟨w, ((h | h) | ⟨a, ⟨v, ⟨c, hc⟩, rfl⟩, b, hb, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨w, h, rfl⟩)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨v.char, Set.mem_iUnion.2 ⟨c, ?_⟩, by rw [Place.char_smul, char_ofQ]⟩
      have h1 := hc (Ideal.absNorm_mem (I c : Ideal (𝓞 k)))
      rw [pr, nat_mem_under] at h1
      exact (v.natCast_mem_iff _).1 h1
  · exact fun w hw => Or.inl (Or.inr hw)
  · rintro w ((h | h) | ⟨a, ⟨v, -, rfl⟩, b, hb, rfl⟩)
    · exact hfix w h
    · exact ⟨p, h⟩
    · exact ⟨v.char, by rw [Place.char_smul, char_ofQ]⟩
  · intro l hl hlS
    obtain ⟨q, g, hg, rfl⟩ := fixed_decomp hS hl.1
    have hgF : g ∈ F := hF g hg
    have hq : ∀ c, ¬ (I c : Ideal (𝓞 k)) ≤ pr k q := fun c h =>
      hlS (Or.inr ⟨_, ⟨q, ⟨c, h⟩, rfl⟩, g, hgF, rfl⟩)
    let P : (Ideal (𝓞 k))⁰ := ⟨pr k q, mem_nonZeroDivisors_of_ne_zero (primeUnder_ne_bot₂ q)⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (ClassGroup.mk0 P)⁻¹ := ⟨_, rfl⟩
    have h1 : ClassGroup.mk0 (P * I c) = 1 := by rw [map_mul, hI, hc, mul_inv_cancel]
    obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff (P * I c).2).1 h1
    replace hx : pr k q * (I c : Ideal (𝓞 k)) = Ideal.span {x} := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.2 rfl, ← Ideal.zero_eq_bot, mul_eq_zero] at hx
      exact hx.elim (primeUnder_ne_bot₂ q) (nonZeroDivisors.ne_zero (I c).2)
    refine ⟨((x : k) : Qb), ⟨fun h hh => mem_Gal.1 ((hmem h).1 hh) _ (x : k).2, by simpa using hx0,
      fun v hv => unitAt_int fun hxv => ?_⟩, fun v hv => ?_⟩
    · have hle : pr k q * (I c : Ideal (𝓞 k)) ≤ pr k v := by
        rw [hx, Ideal.span_singleton_le_iff_mem]; exact hxv
      rcases (maximal_ideal_aux v).isPrime.mul_le.1 hle with h | h
      · obtain ⟨σ, hσ, e⟩ := exists_smul_eq_of_primeBelow_eq ((maximal_ideal_aux q).eq_of_le (maximal_ideal_aux v).ne_top h)
        refine hv (Or.inr ⟨ofAbsGaloisRat p σ * g⁻¹, mul_mem ((hmem _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat])) (inv_mem hgF), ?_⟩)
        rw [mul_smul, inv_smul_smul, ofQ_smul, e]
      · exact hv (Or.inl (Or.inr ⟨_, ⟨v, ⟨c, h⟩, rfl⟩, 1, one_mem _, one_smul _ _⟩))
    · obtain ⟨h, hh, e⟩ := hv
      rw [smul_smul] at e
      have e2 := smul_ofQ_eq e
      have hP : pr k v = pr k q := by rw [← e2, primeUnder_smul ((hmem _).1 (mul_mem hh hgF))]
      have hxP : x ∈ pr k v := by
        rw [hP]
        exact Ideal.mul_le_left (hx ▸ Ideal.mem_span_singleton_self x : x ∈ pr k q * (I c : Ideal (𝓞 k)))
      refine ⟨intAt_int v x, intAt_inv_not hxP hx0, fun y hy hi hn => ?_⟩
      have hyk : y ∈ k := mem_of_fixed fun σ hσ => by
        have := hy (ofAbsGaloisRat p σ) ((hmem _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat]))
        rwa [toAbsGaloisRat_ofAbsGaloisRat] at this
      obtain ⟨a, b, hb, eab⟩ := intAt_frac (y := (⟨y, hyk⟩ : k)) hi
      have eab' : y * ((b : k) : Qb) = ((a : k) : Qb) := congrArg Subtype.val eab
      have haP : a ∈ pr k v := by
        by_contra ha
        have ha0 : ((a : k) : Qb) ≠ 0 := (unitAt_int ha).1
        have hy0 : y ≠ 0 := fun h => ha0 (by rw [← eab', h, zero_mul])
        refine hn ⟨hy0, hi, intAt_div (a := b) ha ?_⟩
        rw [← eab', inv_mul_cancel_left₀ hy0]
      obtain ⟨d, hd, hdP⟩ := SetLike.not_le_iff_exists.1 (hq c)
      rw [hP] at hb haP
      have hm : a * d ∈ Ideal.span {x} := hx ▸ Ideal.mul_mem_mul haP hd
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 hm
      refine intAt_div (a := a') (b := b * d) ?_ ?_
      · rw [hP]
        exact fun h => ((maximal_ideal_aux q).isPrime.mem_or_mem h).elim hb hdP
      · have h1 : ((a' : k) : Qb) * ((x : k) : Qb) = ((a : k) : Qb) * ((d : k) : Qb) :=
          congrArg (fun z : 𝓞 k => ((z : k) : Qb)) ha'
        have h2 : ((x : k) : Qb) ≠ 0 := by simpa using hx0
        rw [ringOfIntegers_coe_mul₃, IntermediateField.coe_mul, div_mul_eq_mul_div, div_eq_iff h2, h1, ← eab', mul_assoc]
  · exact fun w hw => Or.inl (Or.inl hw)
  · rintro ((h | h) | ⟨_, ⟨v, ⟨c, hc⟩, rfl⟩, b, hb, e⟩)
    · exact hu₀ h
    · exact hu.2 h
    · have hgF : gu ∈ F := hF gu hgu
      rw [← inv_smul_eq_iff, smul_smul] at e
      have := smul_ofQ_eq e
      apply hIr c
      rwa [← this, primeUnder_smul ((hmem _).1 (mul_mem (inv_mem hgF) hb))]

theorem exists_roots (hS : ArtinGalois.ReciprocityTheoremAssembly.SIn) (F : LimitField p) (hF : IsFixedField F.toSubgroup)
    (S : Set (Place p)) (hSs : IsPrimeSet F S) (n : ℕ) :
    ∃ M : LimitField p, IsFixedField M.toSubgroup ∧ ∀ g ∈ M, ArtinGalois.ReciprocityTheoremAssembly.FixRoots F S n g := by
  obtain ⟨k, hk, hmem⟩ := field_of F hF
  let T : Set (HeightOneSpectrum (𝓞 k)) := {P | ∃ v, Place.ofQ p v ∈ S ∧ pr k v = P.asIdeal}
  have hT : T.Finite := by
    have hL : {l : ℕ | l.Prime ∧ (Filter.Germ.const l) ∈ Place.char '' S}.Finite :=
      (hSs.finite.preimage (fun a _ b _ h => Filter.Germ.const_inj.1 h)).subset fun l h => h.2
    let N : ℕ := ∏ l ∈ hL.toFinset, l
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (hL.mem_toFinset.1 hl).1.ne_zero
    refine (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 k)}) (by simpa using hN)).subset ?_
    rintro P ⟨v, hv, e⟩
    change P.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← e, pr, nat_mem_under, v.natCast_mem_iff]
    exact Finset.dvd_prod_of_mem id (hL.mem_toFinset.2 ⟨v.char_prime, _, hv, char_ofQ v⟩)
  obtain ⟨s, hs, hsx⟩ := fg_units T hT
  have hm : 0 < p ^ n := pow_pos (Fact.out (p := p.Prime)).pos n
  let R : Set Qb := ⋃ z ∈ insert 1 s, {y : Qb | y ^ p ^ n = ((z : kˣ) : k)}
  have hR : R.Finite := (hs.insert 1).biUnion fun z _ =>
    (Polynomial.nthRootsFinset (p ^ n) (((z : kˣ) : k) : Qb)).finite_toSet.subset
      fun y hy => (Polynomial.mem_nthRootsFinset hm _).2 hy
  let L := IntermediateField.adjoin ℚ R
  have : Finite R := hR.to_subtype
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have key : ∀ z ∈ Subgroup.closure s, ∀ y : Qb, y ^ p ^ n = ((z : kˣ) : k) → y ∈ L := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      exact fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_insert_of_mem _ hz) hy)
    | one =>
      exact fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_insert _ _) hy)
    | mul a b _ _ iha ihb =>
      intro y hy
      obtain ⟨y₁, h₁⟩ := IsAlgClosed.exists_pow_nat_eq (((a : k) : Qb)) hm
      have ha0 : ((a : k) : Qb) ≠ 0 := by simp
      have hy1 : y₁ ≠ 0 := fun h => ha0 (by rw [← h₁, h, zero_pow hm.ne'])
      have h2 : (y / y₁) ^ p ^ n = ((b : k) : Qb) := by
        rw [div_pow, h₁, hy, Units.val_mul, IntermediateField.coe_mul, mul_div_cancel_left₀ _ ha0]
      simpa [hy1] using L.mul_mem (ihb _ h2) (iha _ h₁)
    | inv a _ iha =>
      intro y hy
      simpa using L.inv_mem (iha y⁻¹ (by rw [inv_pow, hy]; simp))
  refine ⟨LimitField.ofField p L, fun g hg => ?_, fun g hg y hy => ?_⟩
  · change toAbsoluteGalois p g ∈ L.fixingSubgroup
    rw [hg]; exact one_mem _
  · have hg' : toAbsoluteGalois p g ∈ L.fixingSubgroup := hg
    obtain ⟨hi, h0, hu⟩ := hy
    have hyk : y ^ p ^ n ∈ k := mem_of_fixed fun σ hσ => by
      have := hi (ofAbsGaloisRat p σ) ((hmem _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat]))
      rwa [toAbsGaloisRat_ofAbsGaloisRat] at this
    let x : kˣ := Units.mk0 ⟨_, hyk⟩ fun h => h0 (congrArg Subtype.val h)
    have hx : x ∈ Subgroup.closure s := hsx x fun P hP => by
      obtain ⟨Q, hQ, eQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃) P.asIdeal (by
        rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 k) AlgebraicIntegers₃)).1 (FaithfulSMul.algebraMap_injective _ _)]
        exact bot_le)
      let v : QPlace := ⟨Q, hQ⟩
      have ev : pr k v = P.asIdeal := eQ
      have hv := hu v fun h => hP ⟨v, h, ev⟩
      have bound : ∀ z : k, ArtinGalois.ReciprocityTheoremAssembly.IntAt v (z : Qb) → P.valuation k z ≤ 1 := fun z hz => by
        obtain ⟨a, b, hb, e⟩ := intAt_frac hz
        rw [ev] at hb
        have := congrArg (P.valuation k) e
        rw [map_mul, (P.valuation_eq_one_iff_notMem (K := k)).2 hb, mul_one] at this
        exact this ▸ P.valuation_le_one a
      refine le_antisymm (bound _ hv.2.1) ?_
      have h2 := bound ((x⁻¹ : kˣ) : k) (by simpa [x] using hv.2.2)
      rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x.ne_zero))] at h2
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg' y (key x hx y rfl)

end ArtinGaloisProofs.SUnitsClassRepresentatives

theorem ArtinGalois.ReciprocityTheoremAssembly.r11_2S_holds : ArtinGalois.ReciprocityTheoremAssembly.SUnitRootFieldExists := by
  intro hS p _ F hF
  exact ⟨fun u S₀ hu h₀ hfix hu₀ => ArtinGaloisProofs.SUnitsClassRepresentatives.exists_S hS F hF u S₀ hu h₀ hfix hu₀,
    fun S hSs _ n => ArtinGaloisProofs.SUnitsClassRepresentatives.exists_roots hS F hF S hSs n⟩
