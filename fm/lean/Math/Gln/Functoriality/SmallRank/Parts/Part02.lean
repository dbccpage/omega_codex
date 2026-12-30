import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.UnitsModPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.DistinctConjugates
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A
noncomputable section
namespace PolarisedDeformation.hg
lemma exists_addMonoidHom_zmod_apply_eq_one {V : Type} [AddCommGroup V] {r : ℕ} [Fact r.Prime] (hV : ∀ x : V, r • x = 0) {v : V} (hv : v ≠ 0) :
    ∃ f : V →+ ZMod r, f v = 1 := by
  have : Module (ZMod r) V := AddCommGroup.zmodModule hV
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod r) V, f v ≠ 0 := by
    by_contra hn
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod r) v).1 fun f => by
      by_contra e; exact hn ⟨f, e⟩)
  exact ⟨((f v)⁻¹ • f).toAddMonoidHom, by simp [hf]⟩
lemma chQ {Q : Type} [CommGroup Q] {r : ℕ} (hr : r.Prime) (hV : ∀ q : Q, q ^ r = 1) {b : Q} (hb : b ≠ 1) :
    ∃ g : Q →* Multiplicative (ZMod r), g b = Multiplicative.ofAdd 1 := by
  have := Fact.mk hr
  obtain ⟨f, hf⟩ := exists_addMonoidHom_zmod_apply_eq_one (V := Additive Q) (r := r) (fun x => congrArg Additive.ofMul (hV x.toMul))
    (v := Additive.ofMul b) (fun e => hb (congrArg Additive.toMul e))
  exact ⟨{ toFun := fun q => Multiplicative.ofAdd (f (Additive.ofMul q))
           map_one' := by simp
           map_mul' := fun a b => by simp }, by simp [hf]⟩
lemma exists_character_zmod {X : Type} [CommGroup X] {r : ℕ} (hr : r.Prime) (T : Subgroup X) (hT : ∀ a, a ^ r ∈ T)
    {b : X} (hb : b ∉ T) :
    ∃ lam : X →* Multiplicative (ZMod r), (∀ t ∈ T, lam t = 1) ∧ lam b = Multiplicative.ofAdd 1 := by
  obtain ⟨g, hg⟩ := chQ (Q := X ⧸ T) hr (fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 (hT a))
    (b := (b : X ⧸ T)) (fun e => hb ((QuotientGroup.eq_one_iff _).1 e))
  refine ⟨g.comp (QuotientGroup.mk' T), fun t ht => ?_, hg⟩
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 ht, map_one]

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
lemma exists_unit_not_pow_mod_principal {r : ℕ} (hr : r.Prime) (hq : r ∣ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) - 1)
    (fin : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :
    ∃ u ∈ CompletionUnits v, ∀ c ∈ CompletionUnits v, ∀ s ∈ PrincipalUnits₅ v (-1), u ≠ c ^ r * s := by
  let O := v.adicCompletionIntegers K
  let k := IsLocalRing.ResidueField O
  have cu : Nat.card kˣ = Nat.card k - 1 := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have := Fact.mk hr
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := kˣ) r (cu ▸ hq)
  have ni : ¬ Function.Injective (fun t : kˣ => t ^ r) := fun h => by
    have e : (fun t : kˣ => t ^ r) z = (fun t : kˣ => t ^ r) 1 := by
      simp [← hz, pow_orderOf_eq_one]
    have := h e
    rw [this, orderOf_one] at hz
    exact hr.one_lt.ne hz
  obtain ⟨t, ht⟩ : ∃ t : kˣ, ∀ c : kˣ, c ^ r ≠ t := by
    by_contra hn
    push Not at hn
    exact ni (Finite.injective_iff_surjective.2 hn)
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (t : k)
  have yu : IsUnit y := by
    by_contra hn
    exact t.ne_zero (hy ▸ (IsLocalRing.residue_eq_zero_iff y).2 hn)
  have int := HeightOneSpectrum.adicCompletionIntegers.integers K v
  have yv : Valued.v ((y : O) : FinitePlaceCompletion v) = 1 := int.isUnit_iff_valuation_eq_one.1 yu
  have y0 : ((y : O) : FinitePlaceCompletion v) ≠ 0 := fun e => by simp [e] at yv
  refine ⟨Units.mk0 _ y0, mem_completionUnits_iff_valued.2 yv, fun c hc s hs e => ?_⟩
  let c' : O := ⟨c, (mem_completionUnits_iff_valued.1 hc).le⟩
  let s' : O := ⟨s, hs.1.le⟩
  have cu' : IsUnit c' := int.isUnit_iff_valuation_eq_one.2 (mem_completionUnits_iff_valued.1 hc)
  have ey : y = c' ^ r * s' := Subtype.ext (congrArg Units.val e)
  have rs : IsLocalRing.residue O s' = 1 := by
    have : ¬ IsUnit (s' - 1) := fun hu => by
      have h1 := int.isUnit_iff_valuation_eq_one.1 hu
      have h2 : Valued.v (((s' - 1 : O) : FinitePlaceCompletion v)) ≤ exp (-1 : ℤ) := hs.2
      rw [show Valued.v (((s' - 1 : O) : FinitePlaceCompletion v)) = 1 from h1, ← exp_zero, exp_le_exp] at h2
      omega
    have := (IsLocalRing.residue_eq_zero_iff (s' - 1)).2 this
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hc0 : IsLocalRing.residue O c' ≠ 0 := fun e0 =>
    (IsLocalRing.residue_eq_zero_iff c').1 e0 cu'
  refine ht (Units.mk0 _ hc0) (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hy, ey, map_mul, rs, mul_one]

lemma mem_inertia_of_ord_reciprocity_eq_zero (h : CFT) (x : WeilDeligneTheory.Pt) {w : x.W} (hw : od (weilReciprocityMap x w) = 0) : (w : G) ∈ LocalInertiaGroup x.k x.P := by
  have d0 : deg x.k x.P w = 0 := by
    have := ord_weilReciprocityMap h x w
    rw [hw] at this
    omega
  have := isDeg_deg w.2
  rw [d0] at this
  exact isDeg_zero.1 this

theorem locCh (h : CFT) (x : WeilDeligneTheory.Pt) : ∃ φ : G, IsFrob x.k x.P φ ∧
    (∀ d : ℕ, 0 < d → ∃ ψ : x.D →* Multiplicative (ZMod d),
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : x.D, (g : G) ∈ Gal N → ψ g = 1) ∧
      (∀ g : x.D, (g : G) ∈ LocalInertiaGroup x.k x.P → ψ g = 1) ∧
      ∀ g : x.D, (g : G) = φ → ψ g = Multiplicative.ofAdd 1) ∧
    (∀ r : ℕ, r.Prime → x.q ≡ 1 [MOD r] → ∃ ψ : x.D →* Multiplicative (ZMod r),
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : x.D, (g : G) ∈ Gal N → ψ g = 1) ∧
      (∃ g : x.D, (g : G) ∈ LocalInertiaGroup x.k x.P ∧ ψ g = Multiplicative.ofAdd 1) ∧
      ∀ g : x.D, (g : G) = φ → ψ g = 1) := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨w₀, e₀⟩ := rec_surj h x π⁻¹
  have oi : od π⁻¹ = -1 := by rw [← zpow_neg_one, completion_ord_zpow, hπ]; rfl
  have dg : deg x.k x.P w₀ = 1 := by
    have := ord_weilReciprocityMap h x w₀
    rw [e₀, oi] at this
    omega
  have fr : IsFrob x.k x.P (w₀ : G) := by
    have := isDeg_deg w₀.2
    rw [dg] at this
    exact frob_iff.2 this
  have gw : ∀ g : x.D, (g : G) = w₀ → g = weilGroupInclusion x w₀ := fun g e => Subtype.ext e
  refine ⟨w₀, fr, fun d hd => ?_, fun r hr hq => ?_⟩
  · have := NeZero.mk hd.ne'
    let lam : x.Kˣ →* Multiplicative (ZMod d) := MonoidHom.mk'
      (fun a => Multiplicative.ofAdd (((-od a : ℤ)) : ZMod d)) fun a b => by
        rw [completion_ord_mul, neg_add, Int.cast_add, ofAdd_add]
    have oT : IsOpen (lam.ker : Set x.Kˣ) := Subgroup.isOpen_mono (H₁ := CompletionUnits x.v) (fun a ha => by
      have : od a = 0 := ha
      simp [MonoidHom.mem_ker, lam, this]) (isOpen_completionUnits x.v)
    obtain ⟨ψ, y, le, y1, -, y3⟩ := exists_galoisCharacter_of_local h x oT inferInstance lam fun t ht => ht
    refine ⟨ψ, ⟨y.k, y.fd, fun g hg => y1 g ((ab_D le).ge ⟨g.2, hg⟩)⟩, fun g hg => ?_, fun g e => ?_⟩
    · have hw : (g : G) ∈ x.W := localInertiaGroup_le_weilGroup hg
      have e := y3 ⟨g, hw⟩
      have d0 := (isDeg_zero.2 hg).deg_eq
      rw [show weilGroupInclusion x ⟨g, hw⟩ = g from rfl] at e
      rw [e]
      have := ord_weilReciprocityMap h x ⟨g, hw⟩
      simp only [d0] at this
      simp [lam, this]
    · rw [gw g e, y3, e₀]
      simp [lam, oi]
  · have hf : Nat.card (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.k)) = x.q := ClassFieldsTheory.LT.card_q x
    have q2 := ClassFieldsTheory.LT.two_le x
    obtain ⟨u, hu, hn⟩ := exists_unit_not_pow_mod_principal (v := x.v) hr
      (by rw [hf]; exact (Nat.modEq_iff_dvd' (by omega)).1 hq.symm)
      (Nat.finite_of_card_ne_zero (by rw [hf]; omega))
    have nT : u ∉ TT π r (-1) := fun m => by
      obtain ⟨c, hc, s, hs, e⟩ := TT_u hπ m hu
      exact hn c hc s hs e
    obtain ⟨lam, l1, l2⟩ := exists_character_zmod hr (TT π r (-1)) (fun a => TT_pow a) nT
    obtain ⟨ψ, y, le, y1, -, y3⟩ := exists_galoisCharacter_of_local h x TT_open (unitSubgroup_finiteIndex hπ) lam l1
    obtain ⟨w, rfl⟩ := rec_surj h x u
    refine ⟨ψ, ⟨y.k, y.fd, fun g hg => y1 g ((ab_D le).ge ⟨g.2, hg⟩)⟩,
      ⟨weilGroupInclusion x w, mem_inertia_of_ord_reciprocity_eq_zero h x hu, by rw [y3, l2]⟩, fun g e => ?_⟩
    rw [gw g e, y3, e₀, map_inv, l1 π (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers π))), inv_one]

end PolarisedDeformation.hg
