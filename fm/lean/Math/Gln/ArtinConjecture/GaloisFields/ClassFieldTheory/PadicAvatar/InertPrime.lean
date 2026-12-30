import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.AdelicConjugation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open CharactersWithLocalConditions
open AdelicSymplecticBasics (Fv toV)
variable {K : Type} [Field K] [NumberField K]

theorem exists_stable (c : K ≃+* K) (hc : ∀ x, c (c x) = x) (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) :
    ∃ w : RamanujanSelberg.Pl K, (∀ x : 𝓞 K, x ∈ w.asIdeal → RingOfIntegers.mapRingHom c.toRingHom x ∈ w.asIdeal) ∧
      ∀ l ∈ B, (l : 𝓞 K) ∉ w.asIdeal := by
  let cA : K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := c) fun q => by simp
  let ρ : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let S : IntermediateField ℚ K := IntermediateField.fixedField (Subgroup.zpowers cA)
  have hS : ∀ x, c x = x → x ∈ S := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨n, rfl⟩ := hg
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 (show cA • x = x from hx)) n)
  letI : Algebra K Qb := ρ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K Qb := IsScalarTower.of_algebraMap_eq fun q => (ρ.commutes q).symm
  let g : G := cA.liftNormal Qb
  have hg : ∀ x, g (ρ x) = ρ (c x) := fun x => cA.liftNormal_commutes Qb x
  have hfd : FiniteDimensional ℚ ρ.fieldRange :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField ρ).toLinearEquiv
  have hGal : GalOver (S.map ρ) ρ.fieldRange := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_
      rintro _ ⟨x, rfl⟩
      have ha' : ∀ y, c y = y → a⁻¹ (ρ y) = ρ y := fun y hy =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.inv_mem _ ha) _ ⟨y, hS y hy, rfl⟩
      have h1 : (a⁻¹ (ρ x) - ρ x) * (a⁻¹ (ρ x) - ρ (c x)) = 0 := by
        have e1 := ha' (x + c x) (by rw [map_add, hc, add_comm])
        have e2 := ha' (x * c x) (by rw [map_mul, hc, mul_comm])
        have e3 : a⁻¹ ((ρ x - ρ x) * (ρ x - ρ (c x))) = 0 := by simp
        simp only [map_add, map_mul] at e1 e2
        linear_combination (a⁻¹ (ρ x)) * e1 - e2
      have h2 : ∃ z, a⁻¹ (ρ x) = ρ z := by
        rcases mul_eq_zero.1 h1 with h | h
        exacts [⟨x, sub_eq_zero.1 h⟩, ⟨c x, sub_eq_zero.1 h⟩]
      obtain ⟨z, hz⟩ := h2
      show a (b (a⁻¹ (ρ x))) = ρ x
      have hb' : b (ρ z) = ρ z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hb _ ⟨z, rfl⟩
      rw [hz, hb', ← hz]
      exact a.apply_symm_apply _
  have hgk : g ∈ CharactersWithLocalConditions.Gal (S.map ρ) := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    show g (ρ x) = ρ x
    rw [hg]
    exact congrArg ρ ((IntermediateField.mem_fixedField_iff _ x).1 hx cA (Subgroup.mem_zpowers _))
  obtain ⟨P, hP, hPB, -, φ, hφ, hφN⟩ := EllipticTateModule.L.cheb (S.map ρ) ρ.fieldRange hfd hGal g hgk B hB
  have hφc : ∀ x, φ (ρ x) = ρ (c x) := fun x => by
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hφN _ ⟨x, rfl⟩
    rw [AlgEquiv.mul_apply] at h1
    change φ⁻¹ (g (ρ x)) = ρ x at h1
    rw [hg] at h1
    exact (congrArg φ h1).symm.trans (φ.apply_symm_apply _)
  let r : 𝓞 K →+* Zb := RingOfIntegers.mapRingHom ρ.toRingHom
  have hne : P.comap r ≠ ⊥ := fun h0 => by
    have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    have hz : P.under ℤ ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    have : (n : 𝓞 K) ∈ P.comap r := by
      rw [Ideal.mem_comap, map_intCast]
      simpa [Ideal.under, Ideal.mem_comap] using hn
    rw [h0, Ideal.mem_bot] at this
    exact hn0 (by exact_mod_cast this)
  haveI := hP.isPrime
  let w : RamanujanSelberg.Pl K := ⟨P.comap r, inferInstance, hne⟩
  refine ⟨w, fun x hx => ?_, fun l hl h => hPB l hl (by simpa [w, Ideal.mem_comap] using h)⟩
  have hq : Nat.card (𝓞 (S.map ρ) ⧸ P.under (𝓞 (S.map ρ))) ≠ 0 := fun h0 => by
    have h1 := hφ.2 0
    rw [h0, smul_zero, pow_zero, zero_sub, neg_mem_iff] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have e : φ • r x = r (RingOfIntegers.mapRingHom c.toRingHom x) := RingOfIntegers.ext (hφc (x : K))
  have h1 := hφ.2 (r x)
  rw [e] at h1
  show r (RingOfIntegers.mapRingHom c.toRingHom x) ∈ P
  have h2 := P.add_mem h1 (P.pow_mem_of_mem (show r x ∈ P from hx) _ (Nat.pos_of_ne_zero hq))
  rwa [sub_add_cancel] at h2

theorem exists_inert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : K ≃+* K) (hc : ∀ x, c (c x) = x)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (hcz : c ζ = ζ⁻¹) :
    ∃ (w : RamanujanSelberg.Pl K) (π : K) (t : ℕ), (∀ x : 𝓞 K, x ∈ w.asIdeal → RingOfIntegers.mapRingHom c.toRingHom x ∈ w.asIdeal) ∧
      (p : 𝓞 K) ∉ w.asIdeal ∧ c π = π ∧ 0 < t ∧ ‖toV w π‖ = ((t : ℝ) ^ 2)⁻¹ ∧ p ∣ t + 1 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨w, hw, hwB⟩ := exists_stable c hc {p, 2} (by simp [hpp, Nat.prime_two])
  have hpw : (p : 𝓞 K) ∉ w.asIdeal := hwB p (by simp)
  have h2w : ((2 : ℕ) : 𝓞 K) ∉ w.asIdeal := hwB 2 (by simp)
  let cr : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom c.toRingHom
  have hcr : ∀ x, cr (cr x) = x := fun x => RingOfIntegers.ext (hc x)
  let z : 𝓞 K := ⟨ζ, hζ.isIntegral hpp.pos⟩
  have hz : IsPrimitiveRoot z p := IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ RingOfIntegers.coe_injective
  have hzc : z * cr z = 1 := RingOfIntegers.ext (by
    show ζ * c ζ = 1
    rw [hcz, mul_inv_cancel₀ (hζ.ne_zero hpp.ne_zero)])
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  let F := 𝓞 K ⧸ w.asIdeal
  let m : 𝓞 K →+* F := Ideal.Quotient.mk w.asIdeal
  let cb : F →+* F := Ideal.Quotient.lift w.asIdeal (m.comp cr) fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (hw x hx)
  have hcb : ∀ x, cb (m x) = m (cr x) := fun x => rfl
  have hcb2 : ∀ a, cb (cb a) = a := fun a => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hcb, hcb, hcr]
  have hzF : IsPrimitiveRoot (m z) p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime
    (by rw [← map_pow, hz.pow_eq_one, map_one]) fun h => hpw (Ideal.Quotient.eq_zero_iff_mem.1 (by
      have := congrArg m (hz.geom_sum_eq_zero hpp.one_lt)
      simp [h] at this
      simpa using this)))
  have hzc' : m z * m (cr z) = 1 := by rw [← map_mul, hzc, map_one]
  have hns : cb (m z) ≠ m z := fun h => by
    have h2 : m z ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [← h]; exact hzc'
    have := Nat.le_of_dvd two_pos (hzF.dvd_of_pow_eq_one 2 h2)
    exact hp2 (le_antisymm this hpp.two_le)
  let η : 𝓞 K := z - cr z
  have hη : cb (m η) = -m η := by rw [hcb, ← map_neg, map_sub cr, hcr, neg_sub]
  have hη0 : m η ≠ 0 := fun h => hns (by
    rw [map_sub, sub_eq_zero] at h
    exact (hcb z).trans h.symm)
  have h20 : (2 : F) ≠ 0 := fun h => h2w (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact_mod_cast h))
  let S : Subfield F := RingHom.eqLocusField cb (RingHom.id F)
  have hSm : ∀ a, a ∈ S ↔ cb a = a := fun a => Iff.rfl
  let t := Nat.card S
  have hbij : Function.Bijective fun ab : S × S => (ab.1 : F) + ab.2 * m η := by
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
      simp only at h
      rw [hSm] at ha hb ha' hb'
      have h' := congrArg cb h
      simp only [map_add, map_mul, ha, hb, ha', hb', hη] at h'
      have ea : a = a' := mul_left_cancel₀ h20 (by linear_combination h + h')
      subst ea
      have eb : b = b' := mul_right_cancel₀ hη0 (add_left_cancel h)
      subst eb; rfl
    · intro x
      refine ⟨(⟨(x + cb x) / 2, ?_⟩, ⟨(x - cb x) / (2 * m η), ?_⟩), ?_⟩
      · rw [hSm, map_div₀, map_add, hcb2, map_ofNat, add_comm]
      · rw [hSm, map_div₀, map_sub, hcb2, map_mul, map_ofNat, hη, mul_neg, div_neg, ← neg_div, neg_sub]
      · simp only
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hη0, ← add_div, div_eq_iff h20]
        ring
  have hq : Nat.card F = t ^ 2 := by rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_prod, sq]
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite S
  have ht : 1 < t := Finite.one_lt_card
  have hdvd : p ∣ t ^ 2 - 1 := by
    rw [← hq, Nat.card_eq_fintype_card]
    exact hzF.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hzF.ne_zero hpp.ne_zero))
  have hndvd : ¬ p ∣ t - 1 := fun h => by
    have e : m z ^ (t - 1) = 1 := (hzF.pow_eq_one_iff_dvd _).2 h
    have e2 : m z ^ t = m z := by rw [← Nat.sub_add_cancel ht.le, pow_succ, e, one_mul]
    let R := (Finset.univ.filter fun a : F => a ^ t = a)
    have sub : ((Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ : Finset F) ⊆ R := fun a ha => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show (b : F) ^ t = b
      rw [← SubmonoidClass.coe_pow, show t = Fintype.card S from Nat.card_eq_fintype_card, FiniteField.pow_card]
    have card : R.card ≤ t := by
      refine le_trans (Polynomial.card_le_degree_of_subset_roots (p := Polynomial.X ^ t - Polynomial.X) fun a ha => ?_)
        (le_of_eq (FiniteField.X_pow_card_sub_X_natDegree_eq F ht))
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F ht)]
      simp [(Finset.mem_filter.1 ha).2, sub_eq_zero]
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]; exact card)
    have hzR : m z ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, e2⟩
    rw [← eq] at hzR
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hzR
    exact hns (hb ▸ b.2)
  have hpt : p ∣ t + 1 := by
    have : t ^ 2 - 1 = (t + 1) * (t - 1) := by rw [← Nat.sq_sub_sq t 1, one_pow]
    exact (hpp.dvd_mul.1 (this ▸ hdvd)).resolve_right hndvd
  have hqv : SymplecticTransfer.qv w = (t : ℝ) ^ 2 := by rw [SymplecticTransfer.residueCard_eq_card_quotient₂]; exact_mod_cast hq
  have hqp := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 K, ‖toV w (x : K)‖ = (SymplecticTransfer.qv w)⁻¹ := by
    have hu : ‖(SymplecticTransfer.unif w).val‖ ≤ 1 := by rw [SymplecticTransfer.norm_unif]; exact inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
    obtain ⟨a, ha⟩ := SymplecticTransfer.exists_int_approx hu hqp
    refine ⟨a, ?_⟩
    rw [norm_sub_rev] at ha
    rw [← SymplecticTransfer.norm_unif] at ha ⊢
    simpa using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := toV w (a : K) - (SymplecticTransfer.unif w).val)
      (y := (SymplecticTransfer.unif w).val) ha.ne |>.trans (max_eq_right ha.le)
  have hxw : x ∈ w.asIdeal := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ x).1 (by rw [hx]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  have hle : ∀ y : 𝓞 K, y ∈ w.asIdeal → ‖toV w (y : K)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := fun y hy =>
    (SymplecticTransfer.norm_lt_one_iff _).1 ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ y).2 hy)
  let u : 𝓞 K := x + cr x
  let u' : 𝓞 K := η * (x - cr x)
  have huw : u ∈ w.asIdeal := add_mem hxw (hw x hxw)
  have huw' : u' ∈ w.asIdeal := Ideal.mul_mem_left _ _ (sub_mem hxw (hw x hxw))
  have key : ‖toV w (u : K)‖ = (SymplecticTransfer.qv w)⁻¹ ∨ ‖toV w (u' : K)‖ = (SymplecticTransfer.qv w)⁻¹ := by
    by_contra! hcon
    have a1 := (hle u huw).lt_of_ne hcon.1
    have a2 := (hle u' huw').lt_of_ne hcon.2
    have n1 : ‖toV w (η : K)‖ = 1 :=
      (FinitePlace.norm_eq_one_iff_notMem K w η).2 fun h => hη0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have n2 : ‖toV w (((2 : ℕ) : 𝓞 K) : K)‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem K w _).2 h2w
    have e : η * u + u' = ((2 : ℕ) : 𝓞 K) * (η * x) := by simp only [u, u']; push_cast; ring
    have e' := congrArg (fun y : 𝓞 K => ‖toV w (y : K)‖) e
    simp only [map_add, map_mul, norm_mul, n1, n2, hx, one_mul] at e'
    refine (lt_irrefl _) (e' ▸ SymplecticTransfer.norm_add_lt_of_lt_local ?_ a2)
    rwa [norm_mul, n1, one_mul]
  have hηc : cr η = -η := by simp only [η]; rw [map_sub, hcr, neg_sub]
  rcases key with h | h
  · refine ⟨w, u, t, hw, hpw, ?_, zero_lt_one.trans ht, h.trans (by rw [hqv]), hpt⟩
    exact congrArg (fun y : 𝓞 K => (y : K)) (show cr u = u by simp only [u]; rw [map_add, hcr, add_comm])
  · refine ⟨w, u', t, hw, hpw, ?_, zero_lt_one.trans ht, h.trans (by rw [hqv]), hpt⟩
    exact congrArg (fun y : 𝓞 K => (y : K)) (show cr u' = u' by
      simp only [u']; rw [map_mul, hηc, map_sub, hcr]; ring)

end ArtinGaloisProofs.LocalIdeleConjugation
