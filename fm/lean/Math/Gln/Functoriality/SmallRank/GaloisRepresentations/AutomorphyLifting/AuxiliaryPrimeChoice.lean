import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {m l : ℕ} [Fact l.Prime] {k N E₀ : Fld} {P : Ideal Zb} {H : Subgroup G}

noncomputable def modCyclotomicCharacter (l : ℕ) [Fact l.Prime] : G →* (ZMod l)ˣ :=
  (Units.map (PadicInt.toZMod (p := l)).toMonoidHom).comp
    ((cyclotomicCharacter Qb l).comp (MulSemiringAction.toRingAut G Qb))

lemma modCyclotomicCharacter_spec₂ (g : G) {z : Qb} (hz : z ^ l = 1) : g z = z ^ (modCyclotomicCharacter l g : ZMod l).val := by
  have h := cyclotomicCharacter.spec l (n := 1) g.toRingEquiv z (by simpa using hz)
  refine h.trans ?_
  set c : ℤ_[l] := (cyclotomicCharacter Qb l g.toRingEquiv).val
  have h1 : PadicInt.toZMod (c - ((PadicInt.toZModPow 1 c).val : ℤ_[l])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]),
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp
  rw [map_sub, map_natCast, sub_eq_zero] at h1
  have h2 : (modCyclotomicCharacter l g : ZMod l) = PadicInt.toZMod c := rfl
  rw [h2, h1, ZMod.val_natCast, ← pow_eq_pow_mod _ hz]

lemma modCyclotomicCharacter_eq₂ {g : G} {n : ℕ} (h : ∀ z : Qb, z ^ l = 1 → g z = z ^ n) : (modCyclotomicCharacter l g : ZMod l) = n := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have h1 := (modCyclotomicCharacter_spec₂ g hζ.pow_eq_one).symm.trans (h ζ hζ.pow_eq_one)
  have h2 := (hζ.isUnit (Fact.out : l.Prime).ne_zero).unit_spec
  rw [← h2, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, ← orderOf_units, h2, ← hζ.eq_orderOf] at h1
  rw [← ZMod.natCast_zmod_val (modCyclotomicCharacter l g : ZMod l), (ZMod.natCast_eq_natCast_iff _ _ _).2 h1]

lemma modCyclotomicCharacter_one {g : G} (h : g ∈ Gal (cyc l)) : modCyclotomicCharacter l g = 1 :=
  Units.ext (by simpa using modCyclotomicCharacter_eq₂ (n := 1) fun z hz => by simpa using mem_Gal_cyc.1 h z hz)

lemma modCyclotomicCharacter_frob (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (h : IsFrob k P φ) :
    (modCyclotomicCharacter l φ : ZMod l) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := modCyclotomicCharacter_eq₂ fun z hz => by
  have l0 := (Fact.out : l.Prime).ne_zero
  let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero l0) (hz ▸ isIntegral_one)⟩
  have hy : y ^ l = 1 := NumberField.RingOfIntegers.ext hz
  have := kummer_eq hl (y := y ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k))) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (Nat.pos_of_ne_zero l0)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) (h.2 y)
  exact congrArg (fun x : Zb => (x : Qb)) this

lemma card_pow (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (h : (p : Zb) ∈ P) : ∃ f, 1 ≤ f ∧ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = p ^ f := by
  have := nf k
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  let _ := Ideal.Quotient.field (P.under (𝓞 k))
  have : CharP (𝓞 k ⧸ P.under (𝓞 k)) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, nat_mem_under]; exact h)
  obtain ⟨f, -, e⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) p
  exact ⟨f, f.2, by rw [Nat.card_eq_fintype_card, e]⟩

lemma mem_padicClosureIntegers_iff_norm_le_one₂ {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl
lemma res_zero {x : Ol l} (h : ‖(x : Ql l)‖ < 1) : IsLocalRing.residue (Ol l) x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rw [← PadicAlgCl.valuation_coe] at h; exact_mod_cast h
instance : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (IsLocalRing.residue (Ol l))]
  refine res_zero ?_
  have : ((l : Ol l) : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one)

lemma eps_res (g : G) : ∃ e : Ol l, (e : Ql l) = eps l g ∧
    IsLocalRing.residue (Ol l) e = ZMod.castHom (dvd_refl l) (kl l) (modCyclotomicCharacter l g) := by
  set c : ℤ_[l] := (cyclotomicCharacter Qb l g.toRingEquiv).val
  have h0 : eps l g = ((c : ℚ_[l]) : Ql l) := rfl
  refine ⟨⟨eps l g, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [h0, PadicAlgCl.norm_extends]; exact c.2)⟩, rfl, ?_⟩
  have h2 : (modCyclotomicCharacter l g : ZMod l) = PadicInt.toZMod c := rfl
  rw [← ZMod.natCast_zmod_val (modCyclotomicCharacter l g : ZMod l), map_natCast,
    ← map_natCast (IsLocalRing.residue (Ol l)), ← sub_eq_zero, ← map_sub]
  refine res_zero ?_
  have h1 : c - ((modCyclotomicCharacter l g : ZMod l).val : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, h2, sub_self]
  have h3 := PadicInt.mem_nonunits.1 h1
  rw [PadicInt.norm_def, ← PadicAlgCl.norm_extends] at h3
  convert h3 using 2
  generalize (modCyclotomicCharacter l g : ZMod l).val = n
  simp [h0]

lemma Flag.roots {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (h : Flag H ρ χ) {g : G} (hg : g ∈ H)
    (ho : orderOf (modCyclotomicCharacter l g) = m) (hm : 0 < m) : ∃ β z : kl l, β ≠ 0 ∧ orderOf z = m ∧
      ∀ j : ℕ, (red ρ g).val.charpoly.IsRoot (β * z ^ j) := by
  obtain ⟨-, X, h⟩ := h
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have cp : (ρ g).val.charpoly.map (algebraMap (Ol l) (Ql l)) = (gen ρ g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have cr : (ρ g).val.charpoly.map (IsLocalRing.residue (Ol l)) = (red ρ g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have rt : ∀ i : Fin m, ∃ a : Ol l, (a : Ql l) = χ g * (eps l g ^ i.val)⁻¹ ∧
      (red ρ g).val.charpoly.IsRoot (IsLocalRing.residue _ a) := fun i => by
    have h1 : (gen ρ g).val.charpoly.IsRoot (χ g * (eps l g ^ i.val)⁻¹) := by
      rw [← Matrix.charpoly_units_conj X, ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul,
        Matrix.charpoly_of_isUpperTriangular _ (h g hg).1, Polynomial.isRoot_prod]
      exact ⟨i, Finset.mem_univ _, by simp only [(h g hg).2 i]; simp⟩
    rw [← cp, Polynomial.IsRoot, Polynomial.eval_map] at h1
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Ol l) (K := Ql l)
      ⟨_, Matrix.charpoly_monic _, h1⟩
    rw [← ha, Polynomial.eval₂_at_apply, map_eq_zero_iff _ inj] at h1
    exact ⟨a, ha, by rw [← cr, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      h1, map_zero]⟩
  obtain ⟨b, hb, hb'⟩ := rt ⟨0, hm⟩
  have oz : orderOf (IsLocalRing.residue (Ol l) e)⁻¹ = m := by
    rw [he', ← map_inv₀, ← Units.val_inv_eq_inv_val, ← ho, ← orderOf_inv, ← orderOf_units]
    exact orderOf_injective (ZMod.castHom (dvd_refl l) (kl l)).toMonoidHom (RingHom.injective _) _
  have e0 : IsLocalRing.residue (Ol l) e ≠ 0 := by rw [he', map_ne_zero]; exact Units.ne_zero _
  refine ⟨IsLocalRing.residue _ b, (IsLocalRing.residue _ e)⁻¹, fun h0 => ?_, oz, fun j => ?_⟩
  · rw [h0, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hb'
    have := Matrix.det_eq_sign_charpoly_coeff (red ρ g).val
    rw [hb', mul_zero] at this
    exact (Matrix.isUnits_det_units (red ρ g)).ne_zero this
  · obtain ⟨a, ha, ha'⟩ := rt ⟨j % m, Nat.mod_lt _ hm⟩
    have : a * e ^ (j % m) = b := inj (by
      simp only [map_mul, map_pow]
      change (a : Ql l) * (e : Ql l) ^ _ = (b : Ql l)
      rw [ha, hb, he, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (eps_ne g))]; simp)
    rw [← pow_mod_orderOf, oz, ← this, map_mul, map_pow, inv_pow, mul_inv_cancel_right₀
      (pow_ne_zero _ e0)]
    exact ha'

lemma ImaginaryQuadratic.nml (h : ImaginaryQuadratic E₀) : IsGaloisOverRat₂ E₀ := fun g x hx => by simpa using h.conj g⁻¹ hx

lemma exists_over {p : ℕ} (hp : p.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P := by
  obtain ⟨P, a, b⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb)
    (Ideal.span {(p : ℤ)}) (P_max := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.1 hp).irreducible) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int (algebraMap ℤ Zb))]; exact bot_le)
  have : (p : ℤ) ∈ P.comap (algebraMap ℤ Zb) := b.ge (Ideal.mem_span_singleton_self _)
  exact ⟨P, a, by simpa using this⟩

lemma pick_t (hc : ChebDen) (hE : ImaginaryQuadratic E₀) (hm : m.Prime) (h2 : m ≠ 2) {s p : ℕ} (hs : 1 ≤ s)
    (hp : p.Prime) {𝓛 𝓛' : Set ℕ} (h : HasDirichletDensityOne 𝓛) (h' : HasDirichletDensityOne 𝓛') (n : ℕ) :
    ∃ t : ℕ, t.Prime ∧ t ∈ 𝓛 ∧ t ∈ 𝓛' ∧ n < t ∧ t ≡ 1 [MOD m ^ s] ∧
      (¬ ∃ x : ZMod t, x ^ m = (p : ZMod t)) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P → Dec P ≤ Gal E₀ := by
  have : NeZero (m ^ s) := ⟨pow_ne_zero _ hm.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (m ^ s)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hm.pos
  obtain ⟨d, δ, -, hδ, e⟩ := id hE
  obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := @exists_normal
    (E₀ ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {α})
    (fd_sup (fd_sup hE.fd (fd_adjoin ζ)) (fd_adjoin α))
  simp only [sup_le_iff, IntermediateField.adjoin_simple_le_iff] at hΩ
  obtain ⟨⟨a1, a2⟩, a3⟩ := hΩ
  have a0 : δ ∈ Ω := a1 (e ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
  have := nf Ω
  have : IsGalois ℚ Ω := (InfiniteGalois.normal_iff_isGalois Ω).1 ⟨fun x hx g => nΩ g x hx⟩
  obtain ⟨σ, s1, -, s3⟩ := ImprimitiveImage.t94 Ω m s p d ⟨δ, a0⟩ ⟨ζ, a2⟩ ⟨α, a3⟩ hm h2 hs hp
    (Subtype.ext (by simpa using hδ))
    (IsPrimitiveRoot.of_map_of_injective (f := Ω.val) (by simpa using hζ) Ω.val.injective)
    (Subtype.ext (by simpa using hα))
  obtain ⟨t, tp, t1, t2, tl, tu, P, hP, tP, φ, f1, f2⟩ :=
    pick hc fΩ nΩ (σ.liftNormal Qb) h h' (n + m + p)
  have hφ : ∀ x : Ω, φ x = σ x := fun x => by
    have h1 := congrArg φ (mem_Gal.1 f2 x x.2)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h1
    exact h1.symm.trans (σ.liftNormal_commutes Qb x)
  obtain ⟨b1, b2⟩ := s3 t tp (by omega) (by omega) ⟨P.under (𝓞 Ω), inferInstance,
    (nat_mem_under Ω P t).2 tP, fun x => by
      have h1 := f1.2 (algebraMap (𝓞 Ω) Zb x)
      rw [card_bot tp hP tP] at h1
      rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow]
      convert h1 using 2
      exact NumberField.RingOfIntegers.ext (hφ x).symm⟩
  refine ⟨t, tp, t1, t2, by omega, b1, b2, dec_all hE.nml tp hP tP
    (dec_le hE.fd hP ((tu P hP tP).trans (Gal_anti a1)) f1 ?_)⟩
  rw [e, mem_Gal_adjoin]
  exact (hφ ⟨δ, a0⟩).trans (congrArg Subtype.val s1)

end AutomorphyLiftingStatement
