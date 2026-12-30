import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem fix_root {N : ℕ} {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) : σ z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z (subset_adjoin _ _ hz)

theorem gal_cyclotomic_fixes_root_two_mul_of_odd {N : ℕ} (hN : Odd N) {σ : G} (hσ : σ ∈ Gal (cyc N)) {c : Qb} (hc : c ^ (2 * N) = 1) :
    σ c = c := by
  have h1 : (c ^ 2) ^ N = 1 := by rw [← pow_mul]; exact hc
  have h2 : σ c ^ 2 = c ^ 2 := by rw [← map_pow]; exact fix_root hσ h1
  have h3 : (c ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hc
  have h4 : σ (c ^ N) = c ^ N := by
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h3) with h | h <;> simp [h]
  have hc0 : c ≠ 0 := fun h => by
    have hN0 : 2 * N ≠ 0 := by have := hN.pos; omega
    rw [h, zero_pow hN0] at hc; exact zero_ne_one hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · exfalso
    rw [map_pow, h, hN.neg_pow] at h4
    have : (2 : Qb) * c ^ N = 0 := by linear_combination -h4
    simp [hc0] at this

def IsOverCyclotomicGaloisAnyRank (N : ℕ) (g : GK) : Prop := ∃ σ ∈ Gal (cyc N), Over g σ ∧ ∃ z : Qb, z ^ N = 1 ∧ g tt = kc z * tt

theorem Gm_one (N : ℕ) : IsOverCyclotomicGaloisAnyRank N 1 := ⟨1, one_mem _, fun _ => rfl, 1, one_pow _, by simp [constEmbedding_one₂]⟩

theorem Gm_mul {N : ℕ} {g h : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) (hh : IsOverCyclotomicGaloisAnyRank N h) : IsOverCyclotomicGaloisAnyRank N (g * h) := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  obtain ⟨σ', hσ', ho', z', hz', ht'⟩ := hh
  refine ⟨σ * σ', mul_mem hσ hσ', fun x => ?_, z * z', by rw [mul_pow, hz, hz', one_mul], ?_⟩
  · show g (h (kc x)) = _
    rw [ho', ho]; rfl
  · show g (h tt) = _
    rw [ht', map_mul, ho, ht, fix_root hσ hz', constEmbedding_mul₂]; ring

theorem Gm_inv {N : ℕ} {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) : IsOverCyclotomicGaloisAnyRank N g⁻¹ := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  have hov : Over g⁻¹ σ⁻¹ := fun x => by
    show g.symm _ = _
    rw [RingEquiv.symm_apply_eq, ho]
    show _ = kc (σ (σ⁻¹ x))
    simp
  refine ⟨σ⁻¹, inv_mem hσ, hov, z⁻¹, by rw [inv_pow, hz, inv_one], ?_⟩
  have hz0 : z ≠ 0 := fun h => by
    rw [h, show kc 0 = 0 by simp [constEmbedding_eq_algebraMap], zero_mul, map_eq_zero_iff _ g.injective] at ht
    exact transc (ht ▸ isAlgebraic_zero)
  show g.symm tt = _
  rw [RingEquiv.symm_apply_eq, map_mul, ho, ht, ← mul_assoc, ← constEmbedding_mul₂, map_inv₀, fix_root hσ hz,
    inv_mul_cancel₀ hz0, constEmbedding_one₂, one_mul]

theorem Geo_gm {N : ℕ} {h : GK} (hh : Geo h) : IsOverCyclotomicGaloisAnyRank N h :=
  ⟨1, one_mem _, hh.1, 1, one_pow _, by rw [hh.2, constEmbedding_one₂, one_mul]⟩

theorem geometric_automorphism_transfer {h : GK} (hh : MoretBaillyTheory.Geo h) : Geo h := ⟨fun x => hh (C x), hh X⟩

theorem Geo_mul {g h : GK} (hg : Geo g) (hh : Geo h) : Geo (g * h) :=
  ⟨fun x => by show g (h _) = _; rw [hh.1, hg.1]; rfl, by show g (h tt) = _; rw [hh.2, hg.2]⟩

theorem Geo_inv {g : GK} (hg : Geo g) : Geo g⁻¹ :=
  ⟨fun x => by show g.symm _ = _; rw [RingEquiv.symm_apply_eq, hg.1]; rfl,
    by show g.symm _ = _; rw [RingEquiv.symm_apply_eq, hg.2]⟩

theorem Geo_one : Geo 1 := ⟨fun _ => rfl, rfl⟩

theorem Geo_pow {g : GK} (hg : Geo g) (k : ℕ) : Geo (g ^ k) := by
  induction k with
  | zero => exact Geo_one
  | succ k ih => rw [pow_succ]; exact Geo_mul ih hg

structure IsOpenMultiplicativeFunctionAnyRank {A : Type} [CommGroup A] (N : ℕ) (L : GK → A) : Prop where
  mul : ∀ g h, IsOverCyclotomicGaloisAnyRank N g → IsOverCyclotomicGaloisAnyRank N h → L (g * h) = L g * L h
  opn : ∃ S : Finset Kb, ∀ g, IsOverCyclotomicGaloisAnyRank N g → (∀ y ∈ S, g y = y) → L g = 1

section HL
variable {A : Type} [CommGroup A] {N : ℕ} {L : GK → A} (hL : IsOpenMultiplicativeFunctionAnyRank N L)
include hL
theorem IsOpenMultiplicativeFunctionAnyRank.one : L 1 = 1 := by
  have := hL.mul 1 1 (Gm_one N) (Gm_one N)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)
theorem IsOpenMultiplicativeFunctionAnyRank.inv {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) : L g⁻¹ = (L g)⁻¹ := by
  have := hL.mul g g⁻¹ hg (Gm_inv hg)
  rw [mul_inv_cancel, hL.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem IsOpenMultiplicativeFunctionAnyRank.conj {g h : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) (hh : IsOverCyclotomicGaloisAnyRank N h) : L (g * h * g⁻¹) = L h := by
  rw [hL.mul _ _ (Gm_mul hg hh) (Gm_inv hg), hL.mul _ _ hg hh, hL.inv hg]
  exact mul_inv_cancel_comm _ _
theorem IsOpenMultiplicativeFunctionAnyRank.pow {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) (k : ℕ) : L (g ^ k) = L g ^ k := by
  induction k with
  | zero => simpa using hL.one
  | succ k ih =>
    have hk : IsOverCyclotomicGaloisAnyRank N (g ^ k) := by
      clear ih; induction k with
      | zero => exact Gm_one N
      | succ k ih => rw [pow_succ]; exact Gm_mul ih hg
    rw [pow_succ, hL.mul _ _ hk hg, ih, pow_succ]
end HL

abbrev rA (a : Kb ≃ₐ[Qb] Kb) : GK := a.toRingEquiv

theorem exists_kummer_cover_trivialising {A : Type} [CommGroup A] {N : ℕ} {L : GK → A} (kum : KummerCoversOfLine) (hL : IsOpenMultiplicativeFunctionAnyRank N L) (Z : Finset Qb)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ Z → ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L h = 1) :
    ∃ (M : ℕ) (y : Qb → Kb), 0 < M ∧ (∀ a ∈ Z, y a ^ M = tt - algebraMap Qb Kb a) ∧
      ∀ h, Geo h → (∀ a ∈ Z, h (y a) = y a) → L h = 1 := by
  obtain ⟨S, hS⟩ := hL.opn
  have hG : ∀ g : Kb ≃ₐ[Qb] Kb, g tt = tt → Geo (rA g) := fun g hg => ⟨over_alg g, hg⟩
  let H : Subgroup (Kb ≃ₐ[Qb] Kb) :=
    { carrier := {g | g tt = tt ∧ L (rA g) = 1}
      one_mem' := ⟨rfl, hL.one⟩
      mul_mem' := fun {a b} ha hb => ⟨by
          show a (b tt) = tt
          rw [hb.1, ha.1], by
          have : rA (a * b) = rA a * rA b := rfl
          rw [this, hL.mul _ _ (Geo_gm (hG a ha.1)) (Geo_gm (hG b hb.1)), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨by
          show a.symm tt = tt
          rw [AlgEquiv.symm_apply_eq, ha.1], by
          have : rA a⁻¹ = (rA a)⁻¹ := rfl
          rw [this, hL.inv (Geo_gm (hG a ha.1)), ha.2, inv_one]⟩ }
  have hpi : ∀ g : Kb ≃ₐ[Qb] Kb, g ∈ GaloisGroupFixing Qb Kb tt → g tt = tt := fun g hg => hg
  obtain ⟨M, y, hM, hy, hfix⟩ := kum Qb Kb tt H S Z transc alg_tt (fun g hg => hg.1) (fun g hg h hh => by
      have h1 := hG g (hpi g hg)
      have h2 := hG h (hpi h hh)
      have hc : rA (g * h * g⁻¹ * h⁻¹) = rA g * rA h * (rA g)⁻¹ * (rA h)⁻¹ := rfl
      refine ⟨?_, ?_⟩
      · exact (Geo_mul (Geo_mul (Geo_mul h1 h2) (Geo_inv h1)) (Geo_inv h2)).2
      · rw [hc, hL.mul _ _ (Gm_mul (Gm_mul (Geo_gm h1) (Geo_gm h2)) (Gm_inv (Geo_gm h1)))
          (Gm_inv (Geo_gm h2)), hL.conj (Geo_gm h1) (Geo_gm h2), hL.inv (Geo_gm h2), mul_inv_cancel])
    (fun g hg hfix => ⟨hpi g hg, hS _ (Geo_gm (hG g (hpi g hg))) hfix⟩)
    (fun a O ha hO g hg => by
      obtain ⟨p, rfl⟩ := exists_place_of_isPlaceOver₄ hO
      exact ⟨hpi g hg.1, hun a p ha _ (hG g (hpi g hg.1)) hg.2.1⟩)
  refine ⟨M, y, hM, hy, fun h hh hf => ?_⟩
  exact (hfix (toAlg h hh.1) hh.2 hf).2

def StabilisesValuationRingAnyRank (O : ValuationSubring Kb) (g : GK) : Prop := ∀ z, g z ∈ O ↔ z ∈ O
section Stb
variable {O : ValuationSubring Kb}
theorem Stb_one : StabilisesValuationRingAnyRank O 1 := fun _ => Iff.rfl
theorem Stb_mul {g h : GK} (hg : StabilisesValuationRingAnyRank O g) (hh : StabilisesValuationRingAnyRank O h) : StabilisesValuationRingAnyRank O (g * h) := fun z =>
  (hg (h z)).trans (hh z)
theorem Stb_inv {g : GK} (hg : StabilisesValuationRingAnyRank O g) : StabilisesValuationRingAnyRank O g⁻¹ := fun z => by
  rw [← hg (g⁻¹ z)]
  show g (g.symm z) ∈ O ↔ _
  rw [RingEquiv.apply_symm_apply]
theorem Stb_pow {g : GK} (hg : StabilisesValuationRingAnyRank O g) (k : ℕ) : StabilisesValuationRingAnyRank O (g ^ k) := by
  induction k with
  | zero => exact Stb_one
  | succ k ih => rw [pow_succ]; exact Stb_mul ih hg
end Stb

theorem geo_pol {h : GK} (hh : Geo h) (q : Qb[X]) : h (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb q := by
  rw [← aeval_tt]
  have h1 := Polynomial.aeval_algHom_apply ((toAlg h hh.1 : Kb ≃ₐ[Qb] Kb) : Kb →ₐ[Qb] Kb) tt q
  have h2 : ((toAlg h hh.1 : Kb ≃ₐ[Qb] Kb) : Kb →ₐ[Qb] Kb) tt = tt := hh.2
  rw [h2] at h1
  exact h1.symm

theorem ratio_const {h : GK} {y f : Kb} {m : ℕ} (hm : 0 < m) (hy0 : y ≠ 0) (hy : y ^ m = f) (hf : h f = f) :
    ∃ c : Qb, c ^ m = 1 ∧ h y = kc c * y := by
  have hx : (h y / y) ^ m = 1 := by
    rw [div_pow, ← map_pow, hy, hf, ← hy]
    exact div_self (pow_ne_zero _ hy0)
  obtain ⟨c, hc⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) hm hx
  refine ⟨c, constEmbedding_inj₂ ?_, ?_⟩
  · rw [constEmbedding_pow₂, constEmbedding_one₂]; exact (congrArg (· ^ m) hc).trans hx
  · show h y = algebraMap Qb Kb c * y
    rw [hc]; field_simp

theorem fix_unit {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) {h : GK} (hh : Geo h) (hs : StabilisesValuationRingAnyRank p.O h) {y f : Kb} {m : ℕ}
    (hm : 0 < m) (hy : y ^ m = f) (hf : h f = f) (hv : p.O.valuation y = 1) : h y = y := by
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨c, -, hc⟩ := ratio_const hm hy0 hy hf
  obtain ⟨ht, hal⟩ := root_facts (a := a) one_pos (pow_one (tt - algebraMap Qb Kb a))
  have hin := KummerLagrangeResolvent.inertia_of_stab (tt - algebraMap Qb Kb a) ht p.O (alg_mem p) (sub_nonunit p)
    (toAlg h hh.1) hs ((p.O.valuation_le_one_iff _).1 hv.le)
  rw [toAlg_apply, hc, ValuationSubring.mem_nonunits_iff] at hin
  have h1 : kc c * y - y = algebraMap Qb Kb (c - 1) * y := by
    rw [map_sub, map_one, sub_mul, one_mul]; rfl
  rw [h1, map_mul, hv, mul_one] at hin
  have h2 := KummerLagrangeResolvent.const_nonunit p.O (alg_mem p) ((ValuationSubring.mem_nonunits_iff _).2 hin)
  rw [hc, sub_eq_zero.1 h2, constEmbedding_one₂, one_mul]

theorem tot {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) {w : Kb} {M : ℕ} (hM : 0 < M) (hw : w ^ M = tt - algebraMap Qb Kb a)
    {ξ : Qb} (hξ : ξ ^ M = 1) : ∃ g : GK, Geo g ∧ StabilisesValuationRingAnyRank p.O g ∧ g w = kc ξ * w := by
  have hξ0 : ξ ≠ 0 := fun h => by
    rw [h, zero_pow hM.ne'] at hξ; exact zero_ne_one hξ
  obtain ⟨ht, hal⟩ := root_facts hM hw
  obtain ⟨g, hg, hs⟩ := KummerLagrangeResolvent.exists_stab ht hξ0 p.O (alg_mem p) (root_nonunit p.O hM hw (sub_nonunit p))
  refine ⟨rA g, ⟨over_alg g, ?_⟩, hs, hg⟩
  have h1 : g (w ^ M) = w ^ M := by
    rw [map_pow, hg, mul_pow, ← map_pow, hξ, map_one, one_mul]
  rw [hw, map_sub, AlgEquiv.commutes] at h1
  exact sub_left_injective h1

theorem cyc_eq {N : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) : cyc N = ℚ⟮ζ⟯ := by
  haveI : NeZero N := ⟨hN.ne'⟩
  apply le_antisymm
  · refine adjoin_le_iff.2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem (mem_adjoin_simple_self ℚ ζ) i
  · exact adjoin_simple_le_iff.2 (subset_adjoin _ _ hζ.pow_eq_one)

theorem root_in_cyc {N : ℕ} (hN : Odd N) {ρ : Qb} {m : ℕ} (hm : 0 < m) (hρ : ρ ^ m = 1) (hc : ρ ∈ cyc N) :
    ρ ^ (2 * N) = 1 := by
  have hN0 : 0 < N := hN.pos
  haveI : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  rw [cyc_eq hζ hN0] at hc
  haveI : IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {N} ℚ _
  have hz' : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) N := by
    exact IsPrimitiveRoot.of_map_of_injective (f := (algebraMap ℚ⟮ζ⟯ Qb)) hζ (algebraMap ℚ⟮ζ⟯ Qb).injective
  have hfin : IsOfFinOrder (⟨ρ, hc⟩ : ℚ⟮ζ⟯) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Subtype.ext (by simpa using hρ)⟩
  obtain ⟨r, -, hr⟩ := hz'.exists_pow_or_neg_mul_pow_of_isOfFinOrder hN hfin
  have hz1 : ζ ^ N = 1 := hζ.pow_eq_one
  have hρ' : ρ = ζ ^ r ∨ ρ = -ζ ^ r := by
    rcases hr with h | h
    · exact Or.inl (by simpa using congrArg (algebraMap ℚ⟮ζ⟯ Qb) h)
    · exact Or.inr (by simpa using congrArg (algebraMap ℚ⟮ζ⟯ Qb) h)
  rcases hρ' with h | h
  · rw [h, ← pow_mul, mul_comm r, mul_assoc, mul_comm 2, mul_assoc, pow_mul, hz1, one_pow]
  · rw [h, neg_pow, Even.neg_one_pow (by simp), one_mul, ← pow_mul, mul_comm r, mul_assoc, mul_comm 2,
      mul_assoc, pow_mul, hz1, one_pow]

theorem mem_cyc_of_fix {N : ℕ} {ρ : Qb} (h : ∀ σ ∈ Gal (cyc N), σ ρ = ρ) : ρ ∈ cyc N := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (cyc N)]
  exact fun σ => h σ σ.2

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

section
variable {A : Type} [CommGroup A] {N : ℕ} {L : GK → A}

theorem order_bound (hN : Odd N) (hL : IsOpenMultiplicativeFunctionAnyRank N L) (p : MoretBaillyTheory.PlaceOverPoint₂ (1 : Qb)) {w : Kb} {M : ℕ} (hM : 0 < M)
    (hw : w ^ M = tt - algebraMap Qb Kb 1) (hw0 : w ≠ 0) {ξ : Qb} (hξ : IsPrimitiveRoot ξ M)
    {Gg : GK} (hG : Geo Gg) (hGs : StabilisesValuationRingAnyRank p.O Gg) (hGw : Gg w = kc ξ * w)
    (key : ∀ h k, Geo h → StabilisesValuationRingAnyRank p.O h → h w = kc (ξ ^ k) * w → L h = L Gg ^ k) :
    L Gg ^ (2 * N) = 1 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  set c₀ := L Gg with hc₀
  have hcM : c₀ ^ M = 1 := by
    have := key 1 M Geo_one Stb_one (by rw [hξ.pow_eq_one, constEmbedding_one₂, one_mul]; rfl)
    rw [hL.one] at this
    exact this.symm
  have hσ : ∀ σ ∈ Gal (cyc N), ∃ k, σ ξ = ξ ^ k ∧ c₀ ^ k = c₀ := by
    intro σ hσ
    obtain ⟨g, hov, ht, hd, -⟩ := exists_decomposition_element_over p σ 1 one_ne_zero (by simp)
    have hgt : g tt = tt := by rw [ht, constEmbedding_one₂, one_mul]
    have hgm : IsOverCyclotomicGaloisAnyRank N g := ⟨σ, hσ, hov, 1, one_pow _, ht⟩
    have hgs : StabilisesValuationRingAnyRank p.O g := hd.1
    have hov' : ∀ x, g⁻¹ (kc x) = kc (σ⁻¹ x) := fun x => by
      show g.symm _ = _
      rw [RingEquiv.symm_apply_eq, hov]
      show _ = kc (σ (σ⁻¹ x))
      simp
    have hgi : g⁻¹ tt = tt := by
      show g.symm tt = tt
      rw [RingEquiv.symm_apply_eq, hgt]
    have hh : Geo (g * Gg * g⁻¹) := by
      refine ⟨fun x => ?_, ?_⟩
      · show g (Gg (g⁻¹ (kc x))) = kc x
        rw [hov', hG.1, hov]
        show kc (σ (σ⁻¹ x)) = _
        simp
      · show g (Gg (g⁻¹ tt)) = tt
        rw [hgi, hG.2, hgt]
    have hhs : StabilisesValuationRingAnyRank p.O (g * Gg * g⁻¹) := Stb_mul (Stb_mul hgs hGs) (Stb_inv hgs)
    have hσξ : (σ ξ) ^ M = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one hσξ
    refine ⟨k, hk.symm, ?_⟩
    have hfw : (g⁻¹ w) ^ M = tt - algebraMap Qb Kb 1 := by
      rw [← map_pow, hw, map_sub, hgi]
      congr 1
      have := hov' 1
      rw [map_one] at this
      simpa [constEmbedding_eq_algebraMap] using this
    have hw'0 : g⁻¹ w ≠ 0 := by
      intro h0
      exact hw0 ((map_eq_zero_iff _ (g⁻¹).injective).1 h0)
    have hratio : (g⁻¹ w / w) ^ M = 1 := by
      rw [div_pow, hfw, hw]
      exact div_self (by rw [← hw]; exact pow_ne_zero _ hw0)
    obtain ⟨d, hd'⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) hM hratio
    have hd2 : g⁻¹ w = kc d * w := by
      show _ = algebraMap Qb Kb d * w
      rw [hd']; field_simp
    have hact : (g * Gg * g⁻¹) w = kc (ξ ^ k) * w := by
      show g (Gg (g⁻¹ w)) = _
      have h1 : g (g⁻¹ w) = w := by
        show g (g.symm w) = w
        exact g.apply_symm_apply w
      have h2 : kc (σ d) * g w = w := by
        rw [hd2, map_mul, hov] at h1
        exact h1
      have hg1 : ∀ x, Gg (kc x) = kc x := fun x => hG.1 x
      rw [hd2, map_mul, hg1, hGw, map_mul, map_mul, hov, hov, ← hk]
      linear_combination (kc (ξ ^ k)) * h2
    have := key _ k hh hhs hact
    rw [hL.conj hgm (Geo_gm hG)] at this
    exact this.symm
  set m := orderOf c₀ with hm
  have hmM : m ∣ M := orderOf_dvd_of_pow_eq_one hcM
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  obtain ⟨e, he⟩ := hmM
  have hρ : IsPrimitiveRoot (ξ ^ e) m := hξ.pow hM (by rw [he, mul_comm])
  have hfix : ξ ^ e ∈ cyc N := by
    refine mem_cyc_of_fix fun σ hs => ?_
    obtain ⟨k, hk, hck⟩ := hσ σ hs
    have h1 : k ≡ 1 [MOD m] := by
      have : c₀ ^ k = c₀ ^ 1 := by rw [hck, pow_one]
      exact (pow_eq_pow_iff_modEq).1 this
    rw [map_pow, hk, ← pow_mul, mul_comm, pow_mul, pow_eq_pow_mod k hρ.pow_eq_one, h1, ← pow_eq_pow_mod 1 hρ.pow_eq_one,
      pow_one]
  have h2 := root_in_cyc hN hm0 hρ.pow_eq_one hfix
  exact orderOf_dvd_iff_pow_eq_one.1 (hρ.dvd_of_pow_eq_one _ h2)

theorem alg_sub (a : Qb) : algebraMap Qb[X] Kb (X - C a) = tt - algebraMap Qb Kb a := by
  rw [map_sub]; rfl

def fq (N : ℕ) : Qb[X] := -(∑ i ∈ Finset.range N, (X : Qb[X]) ^ i)

theorem cofactor_mul_sub_one_eq_one_sub_pow (N : ℕ) : algebraMap Qb[X] Kb (fq N) * (tt - algebraMap Qb Kb 1) = 1 - tt ^ N := by
  rw [← alg_sub, ← map_mul]
  have h : fq N * (X - C 1) = 1 - X ^ N := by
    have := geom_sum_mul (X : Qb[X]) N
    rw [fq, map_one]
    linear_combination -this
  rw [h, map_sub, map_one, map_pow]
  rfl

theorem cofactor_eval_one_ne_zero {N : ℕ} (hN : 0 < N) : (fq N).eval 1 ≠ 0 := by
  simp only [fq, eval_neg, eval_finset_sum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, neg_ne_zero]
  exact Nat.cast_ne_zero.2 hN.ne'

theorem inertia_char (kum : KummerCoversOfLine) (hN : Odd N) (hL : IsOpenMultiplicativeFunctionAnyRank N L) (ι : Qb → A)
    (hι : ∀ x y : Qb, x ^ (2 * N) = 1 → y ^ (2 * N) = 1 → ι (x * y) = ι x * ι y)
    (hsurj : ∀ ξ : Qb, IsPrimitiveRoot ξ (2 * N) → ∀ c : A, c ^ (2 * N) = 1 → ∃ b : ℕ, c = ι ξ ^ b)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → StabilisesValuationRingAnyRank p.O h → L h = 1)
    {y : Kb} (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) (p : MoretBaillyTheory.PlaceOverPoint₂ (1 : Qb)) :
    ∃ b : ℕ, ∀ h c, Geo h → StabilisesValuationRingAnyRank p.O h → h y = kc c * y → L h = ι c ^ b := by
  have hN0 : 0 < N := hN.pos
  have h2N : 0 < 2 * N := by omega
  obtain ⟨M₁, y₀, hM₁, hy₀, hfix₀⟩ := exists_kummer_cover_trivialising kum hL (nthRootsFinset N (1 : Qb))
    (fun a p ha h hh hs => hun a p (fun h1 => ha ((mem_nthRootsFinset hN0 _).2 h1)) h hh hs)
  have hex : ∀ a : Qb, ∃ v : Kb, v ^ (2 * N) = y₀ a := fun a =>
    IsAlgClosed.exists_pow_nat_eq _ h2N
  choose v hv using hex
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 * N * M₁ := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  haveI : NeZero M := ⟨hM.ne'⟩
  have hvM : ∀ a : Qb, a ^ N = 1 → v a ^ M = tt - algebraMap Qb Kb a := fun a ha => by
    rw [hMdef, pow_mul, hv]
    exact hy₀ a ((mem_nthRootsFinset hN0 _).2 ha)
  have hfix : ∀ h, Geo h → (∀ a : Qb, a ^ N = 1 → h (v a) = v a) → L h = 1 := fun h hh hf =>
    hfix₀ h hh fun a ha => by
      rw [← hv, map_pow, hf a ((mem_nthRootsFinset hN0 _).1 ha)]
  obtain ⟨w, hwdef⟩ : ∃ w, w = v 1 := ⟨_, rfl⟩
  have hw : w ^ M = tt - algebraMap Qb Kb 1 := by rw [hwdef]; exact hvM 1 (one_pow N)
  have hne : tt - algebraMap Qb Kb 1 ≠ 0 := fun h0 => by
    have := sub_eq_zero.1 h0
    exact transc (this ▸ isAlgebraic_algebraMap 1)
  have hw0 : w ≠ 0 := fun h0 => hne (by rw [← hw, h0, zero_pow hM.ne'])
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  obtain ⟨Gg, hG, hGs, hGw⟩ := tot p hM hw hξ.pow_eq_one
  have hpow : ∀ k : ℕ, (Gg ^ k) w = kc (ξ ^ k) * w := by
    intro k
    induction k with
    | zero => simp [constEmbedding_one₂]
    | succ k ih =>
      rw [pow_succ, pow_succ, constEmbedding_mul₂]
      show (Gg ^ k) (Gg w) = _
      rw [hGw, map_mul, ih, (Geo_pow hG k).1]
      show kc _ * _ = _
      simp only [AlgEquiv.one_apply] at *
      ring
  have key : ∀ h k, Geo h → StabilisesValuationRingAnyRank p.O h → h w = kc (ξ ^ k) * w → L h = L Gg ^ k := by
    intro h k hh hs hk
    have hGk := Geo_pow hG k
    have hh' : Geo ((Gg ^ k)⁻¹ * h) := Geo_mul (Geo_inv hGk) hh
    have hs' : StabilisesValuationRingAnyRank p.O ((Gg ^ k)⁻¹ * h) := Stb_mul (Stb_inv (Stb_pow hGs k)) hs
    have hfixed : L ((Gg ^ k)⁻¹ * h) = 1 := by
      refine hfix _ hh' fun a ha => ?_
      by_cases ha1 : a = 1
      · rw [ha1, ← hwdef]
        show (Gg ^ k).symm (h w) = w
        rw [hk, ← hpow]
        exact RingEquiv.symm_apply_apply _ _
      · refine fix_unit p hh' hs' hM (hvM a ha) (by rw [← alg_sub]; exact geo_pol hh' _) ?_
        refine val_root _ hM (hvM a ha) ?_
        rw [← alg_sub]
        refine val_pol p _ ?_
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.2 (Ne.symm ha1)
    have h1 : h = (Gg ^ k) * ((Gg ^ k)⁻¹ * h) := (mul_inv_cancel_left _ _).symm
    rw [h1, hL.mul _ _ (Geo_gm hGk) (Geo_gm hh'), hfixed, mul_one, hL.pow (Geo_gm hG)]
  have hc := order_bound hN hL p hM hw hw0 hξ hG hGs hGw key
  have hξ₂ : IsPrimitiveRoot (ξ ^ M₁) (2 * N) := hξ.pow hM (by rw [hMdef]; ring)
  obtain ⟨b, hb⟩ := hsurj _ hξ₂ _ hc
  have hι1 : ι 1 = 1 := by
    have := hι 1 1 (one_pow _) (one_pow _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have hιp : ∀ (x : Qb) (i : ℕ), x ^ (2 * N) = 1 → ι (x ^ i) = ι x ^ i := fun x i hx => by
    induction i with
    | zero => simpa using hι1
    | succ i ih =>
      rw [pow_succ, hι _ _ (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]) hx, ih, pow_succ]
  refine ⟨b, fun h c hh hs hc' => ?_⟩
  obtain ⟨d, hd, hdw⟩ := ratio_const hM hw0 hw (by rw [← alg_sub]; exact geo_pol hh _)
  obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one hd
  have hLk := key h k hh hs (by rw [hk]; exact hdw)
  obtain ⟨u, hudef⟩ : ∃ u, u = y / w ^ M₁ := ⟨_, rfl⟩
  have hu : u ^ (2 * N) = algebraMap Qb[X] Kb (fq N) := by
    rw [hudef, div_pow, hy, ← pow_mul', ← hMdef, hw, ← cofactor_mul_sub_one_eq_one_sub_pow]
    exact mul_div_cancel_right₀ _ hne
  have hvu := val_root _ h2N hu (val_pol p _ (cofactor_eval_one_ne_zero hN0))
  have hfu : h u = u := fix_unit p hh hs h2N hu (geo_pol hh _) hvu
  have hyu : y = u * w ^ M₁ := by
    rw [hudef]; field_simp
  have hact : h y = kc ((ξ ^ M₁) ^ k) * y := by
    calc h y = h (u * w ^ M₁) := by rw [← hyu]
      _ = u * (h w) ^ M₁ := by rw [map_mul, map_pow, hfu]
      _ = u * (kc (ξ ^ k) * w) ^ M₁ := by rw [hdw, hk]
      _ = kc ((ξ ^ M₁) ^ k) * (u * w ^ M₁) := by
        rw [mul_pow, ← constEmbedding_pow₂, pow_right_comm]; ring
      _ = _ := by rw [← hyu]
  have hck : c = (ξ ^ M₁) ^ k := constEmbedding_inj₂ (mul_right_cancel₀ hy0 (hc'.symm.trans hact))
  rw [hLk, hb, hck, hιp _ _ hξ₂.pow_eq_one, ← pow_mul, ← pow_mul, mul_comm]

end
end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

def ky (y : Kb) (g : GK) : Qb := if h : ∃ c : Qb, g y = kc c * y then h.choose else 1

section
variable {N : ℕ} {y : Kb}

theorem gm_fix {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) : g (1 - tt ^ N) = 1 - tt ^ N := by
  obtain ⟨σ, -, -, z, hz, ht⟩ := hg
  rw [map_sub, map_one, map_pow, ht, mul_pow, ← constEmbedding_pow₂, hz, constEmbedding_one₂, one_mul]

theorem kummerCocycle_eq_of_apply (hy0 : y ≠ 0) {g : GK} {c : Qb} (h : g y = kc c * y) : ky y g = c := by
  have he : ∃ c : Qb, g y = kc c * y := ⟨c, h⟩
  rw [ky, dif_pos he]
  exact constEmbedding_inj₂ (mul_right_cancel₀ hy0 (he.choose_spec.symm.trans h))

theorem kummerCocycle_spec₃ (hN0 : 0 < N) (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) :
    (ky y g) ^ (2 * N) = 1 ∧ g y = kc (ky y g) * y := by
  obtain ⟨c, hc, hgc⟩ := ratio_const (by omega) hy0 hy (gm_fix hg)
  rw [kummerCocycle_eq_of_apply hy0 hgc]
  exact ⟨hc, hgc⟩

theorem kummerCocycle_mul₃ (hN : Odd N) (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) {g h : GK} (hg : IsOverCyclotomicGaloisAnyRank N g)
    (hh : IsOverCyclotomicGaloisAnyRank N h) : ky y (g * h) = ky y g * ky y h := by
  obtain ⟨c1, h1⟩ := kummerCocycle_spec₃ hN.pos hy hy0 hg
  obtain ⟨c2, h2⟩ := kummerCocycle_spec₃ hN.pos hy hy0 hh
  refine kummerCocycle_eq_of_apply hy0 ?_
  obtain ⟨σ, hσ, ho, -⟩ := hg
  show g (h y) = _
  rw [h2, map_mul, ho, h1, gal_cyclotomic_fixes_root_two_mul_of_odd hN hσ c2, constEmbedding_mul₂]
  ring

theorem exists_T {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (p₁ : MoretBaillyTheory.PlaceOverPoint₂ (1 : Qb)) (ha : a ≠ 0) :
    ∃ T : GK, Over T 1 ∧ T tt = kc a⁻¹ * tt ∧ ∀ z, T z ∈ p.O ↔ z ∈ p₁.O := by
  have := alg_tt
  obtain ⟨T₀, hT₀⟩ := KummerLagrangeResolvent.auto_ext transc (inv_ne_zero ha)
  let O' : ValuationSubring Kb := p.O.comap ((rA T₀ : Kb ≃+* Kb) : Kb →+* Kb)
  have hmem : ∀ z, z ∈ O' ↔ T₀ z ∈ p.O := fun z => ValuationSubring.mem_comap
  have hpl : IsPlaceOver Qb Kb tt 1 O' := by
    refine ⟨fun c => ?_, ?_, ?_⟩
    · rw [hmem, AlgEquiv.commutes]; exact alg_mem p c
    · rw [hmem, hT₀]; exact mul_mem (alg_mem p _) (tt_mem p)
    · rw [← ValuationSubring.mem_nonunits_iff]
      refine O'.mem_nonunits_iff_or.2 (Or.inr ?_)
      rw [hmem, map_inv₀, map_sub, hT₀, AlgEquiv.commutes]
      have h1 : algebraMap Qb Kb a⁻¹ * tt - algebraMap Qb Kb 1 =
          algebraMap Qb Kb a⁻¹ * (tt - algebraMap Qb Kb a) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ ha]
      rw [h1]
      have h2 := KummerLagrangeResolvent.nonunits_mul p.O (alg_mem p a⁻¹) (sub_nonunit p)
      rcases p.O.mem_nonunits_iff_or.1 h2 with h | h
      · exfalso
        rcases mul_eq_zero.1 h with h | h
        · exact inv_ne_zero ha ((map_eq_zero_iff _ (algebraMap Qb Kb).injective).1 h)
        · exact transc (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap a)
      · exact h
  obtain ⟨p', hp'⟩ := exists_place_of_isPlaceOver₄ hpl
  obtain ⟨h, hh, hm, -⟩ := MoretBaillyTheory.ValuationIntegrality.conj (MoretBaillyTheory.placeExtension_holds Qb).2.1 p₁ p'
  have hG := geometric_automorphism_transfer hh
  refine ⟨(rA T₀) * h, fun x => ?_, ?_, fun z => ?_⟩
  · show T₀ (h (kc x)) = _
    rw [hG.1]; exact T₀.commutes x
  · show T₀ (h tt) = _
    rw [hG.2, hT₀]; rfl
  · show T₀ (h z) ∈ p.O ↔ _
    rw [← hmem, ← hp', hm]

variable {A : Type} [CommGroup A] {L : GK → A}

theorem geo_char (kum : KummerCoversOfLine) (hN : Odd N) (hL : IsOpenMultiplicativeFunctionAnyRank N L) (ι : Qb → A)
    (hι : ∀ x y : Qb, x ^ (2 * N) = 1 → y ^ (2 * N) = 1 → ι (x * y) = ι x * ι y)
    (hsurj : ∀ ξ : Qb, IsPrimitiveRoot ξ (2 * N) → ∀ c : A, c ^ (2 * N) = 1 → ∃ b : ℕ, c = ι ξ ^ b)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → StabilisesValuationRingAnyRank p.O h → L h = 1)
    (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) :
    ∃ b : ℕ, ∀ h c, Geo h → h y = kc c * y → L h = ι c ^ b := by
  have hN0 := hN.pos
  have h2N : 0 < 2 * N := by omega
  obtain ⟨p₁⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 1
  obtain ⟨b, hb⟩ := inertia_char kum hN hL ι hι hsurj hun hy hy0 p₁
  have hι1 : ι 1 = 1 := by
    have := hι 1 1 (one_pow _) (one_pow _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  let L' : GK → A := fun g => L g * (ι (ky y g) ^ b)⁻¹
  have hL' : IsOpenMultiplicativeFunctionAnyRank N L' := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · show L (g * h) * (ι (ky y (g * h)) ^ b)⁻¹ = L g * (ι (ky y g) ^ b)⁻¹ * (L h * (ι (ky y h) ^ b)⁻¹)
      rw [hL.mul _ _ hg hh, kummerCocycle_mul₃ hN hy hy0 hg hh,
        hι _ _ (kummerCocycle_spec₃ hN0 hy hy0 hg).1 (kummerCocycle_spec₃ hN0 hy hy0 hh).1, mul_pow, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · obtain ⟨S, hS⟩ := hL.opn
      refine ⟨insert y S, fun g hg hf => ?_⟩
      have h1 : g y = kc 1 * y := by rw [constEmbedding_one₂, one_mul]; exact hf y (Finset.mem_insert_self _ _)
      show L g * (ι (ky y g) ^ b)⁻¹ = 1
      rw [hS g hg fun z hz => hf z (Finset.mem_insert_of_mem hz), kummerCocycle_eq_of_apply hy0 h1, hι1]
      simp
  have hun' : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ (∅ : Finset Qb) → ∀ h, Geo h →
      (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L' h = 1 := by
    intro a p _ h hh hs
    by_cases ha : a ^ N = 1
    · have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, zero_pow hN0.ne'] at ha; exact zero_ne_one ha
      obtain ⟨T, hT1, hT2, hT3⟩ := exists_T p p₁ ha0
      have hTg : IsOverCyclotomicGaloisAnyRank N T := ⟨1, one_mem _, hT1, a⁻¹, by rw [inv_pow, ha, inv_one], hT2⟩
      have hc : ∀ x, T (kc x) = kc x := fun x => hT1 x
      have hci : ∀ x, T⁻¹ (kc x) = kc x := fun x => by
        show T.symm _ = _
        rw [RingEquiv.symm_apply_eq, hc]
      have hti : ∀ z, T (T⁻¹ z) = z := fun z => T.apply_symm_apply z
      have hti2 : T⁻¹ (kc a⁻¹ * tt) = tt := by
        rw [← hT2]; exact T.symm_apply_apply tt
      have hG1 : Geo (T⁻¹ * h * T) := by
        refine ⟨fun x => ?_, ?_⟩
        · show T⁻¹ (h (T (kc x))) = kc x
          rw [hc, show h (kc x) = kc x from hh.1 x, hci]
        · show T⁻¹ (h (T tt)) = tt
          rw [hT2, map_mul, show h (kc a⁻¹) = kc a⁻¹ from hh.1 _, hh.2, hti2]
      have hS1 : StabilisesValuationRingAnyRank p₁.O (T⁻¹ * h * T) := fun z => by
        show T⁻¹ (h (T z)) ∈ p₁.O ↔ _
        rw [← hT3, hti, hs, hT3]
      have h1 : L' (T⁻¹ * h * T) = 1 := by
        show L _ * (ι (ky y _) ^ b)⁻¹ = 1
        rw [hb _ _ hG1 hS1 (kummerCocycle_spec₃ hN0 hy hy0 (Geo_gm hG1)).2]
        exact mul_inv_cancel _
      have h2 := hL'.conj (Gm_inv hTg) (Geo_gm hh)
      rw [inv_inv, h1] at h2
      exact h2.symm
    · have hv : p.O.valuation y = 1 := by
        refine val_root _ h2N hy ?_
        have : (1 : Kb) - tt ^ N = algebraMap Qb[X] Kb (1 - X ^ N) := by
          rw [map_sub, map_one, map_pow]; rfl
        rw [this]
        refine val_pol p _ ?_
        simp only [eval_sub, eval_one, eval_pow, eval_X]
        exact sub_ne_zero.2 (Ne.symm ha)
      have hf := fix_unit p hh hs h2N hy (gm_fix (Geo_gm hh)) hv
      have h1 : h y = kc 1 * y := by rw [constEmbedding_one₂, one_mul]; exact hf
      show L h * (ι (ky y h) ^ b)⁻¹ = 1
      rw [hun a p ha h hh hs, kummerCocycle_eq_of_apply hy0 h1, hι1]
      simp
  obtain ⟨_, _, _, _, hall⟩ := exists_kummer_cover_trivialising kum hL' ∅ hun'
  refine ⟨b, fun h c hh hc => ?_⟩
  have h1 : L h * (ι (ky y h) ^ b)⁻¹ = 1 := hall h hh (by simp)
  rw [kummerCocycle_eq_of_apply hy0 hc] at h1
  exact mul_inv_eq_one.1 h1
end

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

section rs
variable {p : ℕ} [Fact p.Prime]

theorem rootOfUnity_mem_integers {z : Ql p} {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) : z ∈ Ol p :=
  ((Ol p).valuation_le_one_iff _).1 (val_root (Ol p) hm h (map_one _)).le

theorem residueMap_of_mem₂ {x : Ql p} (h : x ∈ Ol p) : rs p x = IsLocalRing.residue (Ol p) ⟨x, h⟩ := dif_pos h

theorem residueMap_coe_eq_residue (a : Ol p) : rs p (a : Ql p) = IsLocalRing.residue (Ol p) a := by
  rw [residueMap_of_mem₂ a.2]

theorem residueMap_mul_of_mem {x y : Ql p} (hx : x ∈ Ol p) (hy : y ∈ Ol p) : rs p (x * y) = rs p x * rs p y := by
  rw [residueMap_of_mem₂ hx, residueMap_of_mem₂ hy, residueMap_of_mem₂ (mul_mem hx hy), ← map_mul]
  rfl

theorem residueMap_one₃ : rs p (1 : Ql p) = 1 := by
  rw [residueMap_of_mem₂ (one_mem _)]
  exact map_one _

theorem residueMap_pow_of_mem {x : Ql p} (hx : x ∈ Ol p) (m : ℕ) : rs p (x ^ m) = rs p x ^ m := by
  induction m with
  | zero => simpa using residueMap_one₃
  | succ m ih => rw [pow_succ, pow_succ, residueMap_mul_of_mem (pow_mem hx m) hx, ih]

variable (j : Qb →+* Ql p)

abbrev io (x : Qb) : kl p := rs p (j x)

theorem j_mem {x : Qb} {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) : j x ∈ Ol p :=
  rootOfUnity_mem_integers hm (by rw [← map_pow, h, map_one])

theorem rootReduction_mul₂ {x y : Qb} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (hx : x ^ m = 1) (hy : y ^ m' = 1) :
    io j (x * y) = io j x * io j y := by
  rw [io, map_mul, residueMap_mul_of_mem (j_mem j hm hx) (j_mem j hm' hy)]

theorem rootReduction_pow₂ {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) (i : ℕ) : io j (x ^ i) = io j x ^ i := by
  rw [io, map_pow, residueMap_pow_of_mem (j_mem j hm hx)]

theorem rootReduction_one₂ : io j 1 = 1 := by rw [io, map_one, residueMap_one₃]

theorem rootReduction_ne_zero₂ {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : io j x ≠ 0 := fun h => by
  have := rootReduction_pow₂ j hm hx m
  rw [hx, rootReduction_one₂, h, zero_pow hm.ne'] at this
  exact one_ne_zero this

theorem eq_one_of_rootReduction_eq_one₂ {x : Qb} {m : ℕ} (hm : 0 < m) (hp : ¬ p ∣ m) (hx : x ^ m = 1) (h1 : io j x = 1) : x = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range m, x ^ i = 0 := by
    have := mul_neg_geom_sum x m
    rw [hx, sub_self] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h
  have hjm := j_mem j hm hx
  have hs' : ∑ i ∈ Finset.range m, (⟨j x, hjm⟩ : Ol p) ^ i = 0 := by
    apply Subtype.ext
    have := congrArg j hs
    rw [map_sum, map_zero] at this
    simpa using this
  have h2 := congrArg (IsLocalRing.residue (Ol p)) hs'
  rw [map_sum, map_zero] at h2
  have h3 : IsLocalRing.residue (Ol p) ⟨j x, hjm⟩ = 1 := by rw [← residueMap_of_mem₂ hjm]; exact h1
  simp only [map_pow, h3, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  exact hp ((CharP.cast_eq_zero_iff (kl p) p m).1 h2)

theorem isPrimitiveRoot_rootReduction₂ {ξ : Qb} {m : ℕ} (hm : 0 < m) (hp : ¬ p ∣ m) (hξ : IsPrimitiveRoot ξ m) :
    IsPrimitiveRoot (io j ξ) m := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← rootReduction_pow₂ j hm hξ.pow_eq_one, hξ.pow_eq_one, rootReduction_one₂]
  · rw [← rootReduction_pow₂ j hm hξ.pow_eq_one] at hl
    exact hξ.dvd_of_pow_eq_one l (eq_one_of_rootReduction_eq_one₂ j hm hp (by
      rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]) hl)

def iu (x : Qb) : (kl p)ˣ := if h : io j x ≠ 0 then Units.mk0 _ h else 1

theorem coe_rootReductionUnit₂ {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : (iu j x : kl p) = io j x := by
  rw [iu, dif_pos (rootReduction_ne_zero₂ j hm hx)]; rfl

theorem rootReductionUnit_mul₂ {x y : Qb} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (hx : x ^ m = 1) (hy : y ^ m' = 1) :
    iu j (x * y) = iu j x * iu j y := by
  apply Units.ext
  have hxy : (x * y) ^ (m * m') = 1 := by
    rw [mul_pow, pow_mul, hx, one_pow, one_mul, mul_comm, pow_mul, hy, one_pow]
  rw [coe_rootReductionUnit₂ j (by positivity) hxy, Units.val_mul, coe_rootReductionUnit₂ j hm hx, coe_rootReductionUnit₂ j hm' hy, rootReduction_mul₂ j hm hm' hx hy]

theorem exists_eq_rootReductionUnit_pow₂ {m : ℕ} (hm : 0 < m) (hp : ¬ p ∣ m) {ξ : Qb} (hξ : IsPrimitiveRoot ξ m) {c : (kl p)ˣ}
    (hc : c ^ m = 1) : ∃ b : ℕ, c = iu j ξ ^ b := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have h1 : (c : kl p) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
  obtain ⟨b, -, hb⟩ := (isPrimitiveRoot_rootReduction₂ j hm hp hξ).eq_pow_of_pow_eq_one h1
  refine ⟨b, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit₂ j hm hξ.pow_eq_one, hb]
end rs

section dg
variable {n : ℕ} {k : Type} [Field k]

def diagonalEntryUnit₂ (g : GL (Fin n) k) (i : Fin n) : kˣ := if h : g.val i i ≠ 0 then Units.mk0 _ h else 1

theorem Dgl_mul_apply {g h : GL (Fin n) k} (hg : IsDiagonalGL g) (i l : Fin n) :
    (g * h).val i l = g.val i i * h.val i l := by
  show (g.val * h.val) i l = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => by rw [hg i b hb.symm, zero_mul]) (by simp)]

theorem Dgl_mul {g h : GL (Fin n) k} (hg : IsDiagonalGL g) (hh : IsDiagonalGL h) : IsDiagonalGL (g * h) := fun i l hil => by
  rw [Dgl_mul_apply hg, hh i l hil, mul_zero]

theorem Dgl_ne {g : GL (Fin n) k} (hg : IsDiagonalGL g) (i : Fin n) : g.val i i ≠ 0 := fun h0 => by
  have h1 : (g * g⁻¹).val i i = 1 := by rw [mul_inv_cancel]; simp
  rw [Dgl_mul_apply hg, h0, zero_mul] at h1
  exact zero_ne_one h1

theorem coe_diagonalEntryUnit₂ {g : GL (Fin n) k} (hg : IsDiagonalGL g) (i : Fin n) : (diagonalEntryUnit₂ g i : k) = g.val i i := by
  rw [diagonalEntryUnit₂, dif_pos (Dgl_ne hg i)]; rfl

theorem diagonalEntryUnit_mul₂ {g h : GL (Fin n) k} (hg : IsDiagonalGL g) (hh : IsDiagonalGL h) (i : Fin n) :
    diagonalEntryUnit₂ (g * h) i = diagonalEntryUnit₂ g i * diagonalEntryUnit₂ h i := by
  apply Units.ext
  rw [coe_diagonalEntryUnit₂ (Dgl_mul hg hh)]
  show (g * h).val i i = (diagonalEntryUnit₂ g i : k) * (diagonalEntryUnit₂ h i : k)
  rw [coe_diagonalEntryUnit₂ hg, coe_diagonalEntryUnit₂ hh, Dgl_mul_apply hg]

theorem Dgl_one : IsDiagonalGL (1 : GL (Fin n) k) := fun i l hil => by
  show (1 : Matrix _ _ k) i l = 0
  simp [hil]

theorem diagUnit_one (i : Fin n) : diagonalEntryUnit₂ (1 : GL (Fin n) k) i = 1 := by
  apply Units.ext
  rw [coe_diagonalEntryUnit₂ Dgl_one]
  simp

theorem isDiagonal_of_commute_diagonal_injective {A : GL (Fin n) k} {d : Fin n → k} (hd : Function.Injective d) {B : GL (Fin n) k}
    (hB : B.val = Matrix.diagonal d) (hc : A * B = B * A) : IsDiagonalGL A := fun i l hil => by
  have h1 : (A * B).val i l = (B * A).val i l := by rw [hc]
  have h2 : (A.val * B.val) i l = (B.val * A.val) i l := h1
  rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
  have h3 : A.val i l * (d l - d i) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact h
  · exact absurd (hd (sub_eq_zero.1 h)).symm hil
end dg

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem K0_le (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  refine sum_mem fun i _ => pow_mem ?_ _
  exact subset_adjoin _ _ hz

theorem fd_cyc {N : ℕ} (hN : 0 < N) : FiniteDimensional ℚ (cyc N) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  rw [cyc_eq hζ hN]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)

theorem fd_K0 {N : ℕ} (hN : 0 < N) (n u : ℕ) : FiniteDimensional ℚ (K0 N n u) := by
  haveI := fd_cyc hN
  exact Module.Finite.of_injective (IntermediateField.inclusion (K0_le N n u)).toLinearMap
    (IntermediateField.inclusion (K0_le N n u)).injective

theorem Gal_le (N n u : ℕ) : Gal (cyc N) ≤ Gal (K0 N n u) := Gal_anti (K0_le N n u)

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

theorem reductionGL_mul₂ (A B : GL (Fin n) (Ol p)) : rd (A * B) = rd A * rd B := map_mul _ _ _
theorem reductionGL_one₂ : rd (1 : GL (Fin n) (Ol p)) = 1 := map_one _

theorem memPowersMod_one_of_parameter (hpar : IsDworkParameterAnyRank N n u) : MemPowersMod N n u 1 := ⟨0, hpar.np.pos, by simp⟩

theorem actsOnRootsOfUnityByPow_one_of_mem_gal (hpar : IsDworkParameterAnyRank N n u) {σ : G} (hσ : σ ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N σ 1 := fun z hz => by
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  rw [ZMod.val_one, pow_one]
  exact fix_root hσ hz

theorem Gm_G0 (hpar : IsDworkParameterAnyRank N n u) {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) : ScalesParameterByRootOfUnity N n u g := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  exact ⟨σ, 1, z, ho, memPowersMod_one_of_parameter hpar, actsOnRootsOfUnityByPow_one_of_mem_gal hpar hσ, hz, ht⟩

include F in
theorem residualRep_one₃ (hpar : IsDworkParameterAnyRank N n u) : F.rhob 1 = 1 := by
  have := F.mul 1 1 (Gm_G0 hpar (Gm_one N)) (Gm_G0 hpar (Gm_one N))
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem reduced_root_of_unity_action_eq_diagonal (hN : 0 < N) {e : ZMod N} (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    {z : Qb} (hz : z ^ N = 1) :
    (rd (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => io j z ^ (e * (u : ZMod N) ^ i.val).val := by
  ext a b
  have h := congr_fun (congr_fun (hv z hz) a) b
  have h1 : (rd (F.V0 1 z)).val a b = IsLocalRing.residue (Ol p) ((F.V0 1 z).val a b) := rfl
  have h2 : (gn (F.V0 1 z)).val a b = (((F.V0 1 z).val a b : Ol p) : Ql p) := rfl
  rw [h2] at h
  rw [h1]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq] at h ⊢
    rw [← residueMap_coe_eq_residue, h, residueMap_pow_of_mem (j_mem j hN hz)]
  · rw [Matrix.diagonal_apply_ne _ hab] at h ⊢
    have : (F.V0 1 z).val a b = 0 := Subtype.ext h
    rw [this, map_zero]

theorem rootReduction_pow_injective (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective fun i : Fin n => io j ζ ^ (e * (u : ZMod N) ^ i.val).val := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  intro a b hab
  have h1 := (isPrimitiveRoot_rootReduction₂ j hN hp hζ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
  have h2 : e * (u : ZMod N) ^ a.val = e * (u : ZMod N) ^ b.val := ZMod.val_injective N h1
  have h3 := he.mul_left_cancel h2
  have h4 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [hpar.ord] at h4
  exact Fin.ext (h4 (by simp) (by simp) h3)

theorem V_split {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) :
    F.V0 σ z = F.V0 σ 1 * F.V0 1 z := by
  have := F.v0mul σ 1 1 z (Gal_le N n u hσ) (one_mem _) (one_pow _) hz
  rw [mul_one, one_mul, fix_root hσ hz] at this
  exact this

theorem V_split' {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) :
    F.V0 σ z = F.V0 1 z * F.V0 σ 1 := by
  have := F.v0mul 1 σ z 1 (one_mem _) (Gal_le N n u hσ) hz (one_pow _)
  rw [one_mul, map_one, mul_one] at this
  exact this

theorem Dgl_V (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    {σ : G} (hσ : σ ∈ Gal (cyc N)) : IsDiagonalGL (rd (F.V0 σ 1)) := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  refine isDiagonal_of_commute_diagonal_injective (rootReduction_pow_injective hpar hp he hζ) (reduced_root_of_unity_action_eq_diagonal F hN hv hζ.pow_eq_one) ?_
  rw [← map_mul, ← map_mul, ← V_split F hσ hζ.pow_eq_one, ← V_split' F hσ hζ.pow_eq_one]

theorem Dgl_V1 (hN : 0 < N) {e : ZMod N} (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    {z : Qb} (hz : z ^ N = 1) : IsDiagonalGL (rd (F.V0 1 z)) := fun a b hab => by
  rw [reduced_root_of_unity_action_eq_diagonal F hN hv hz, Matrix.diagonal_apply_ne _ hab]

def DiagonalMonodromyCharAnyRank (X0 : GL (Fin n) (kl p)) (i : Fin n) (g : GK) : (kl p)ˣ := diagonalEntryUnit₂ (X0⁻¹ * F.rhob g * X0) i
def Th (i : Fin n) (σ : G) : (kl p)ˣ := diagonalEntryUnit₂ (rd (F.V0 σ 1)) i

structure Ctx (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) : Prop where
  par : IsDworkParameterAnyRank N n u
  hp : ¬ p ∣ 2 * N
  at0 : IsAdaptedBasisAtZero F p0 X0
  geo : ∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)

variable {F} {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)} (c : Ctx F p0 X0)
include c

omit c in
theorem conj_mul_generalLinear (X A B : GL (Fin n) (kl p)) : X⁻¹ * (A * B) * X = (X⁻¹ * A * X) * (X⁻¹ * B * X) := by
  group

theorem Ctx.pN : ¬ p ∣ N := fun h => c.hp (h.mul_left 2)
theorem Ctx.N0 : 0 < N := by have := c.par.three; omega

theorem exists_decomposition_element_at_zero {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) :
    ∃ g : GK, Over g σ ∧ g tt = kc z * tt ∧ IsOverCyclotomicGaloisAnyRank N g ∧ (∀ x ∈ p0.O, p0.π (g x) = σ (p0.π x)) ∧
      X0⁻¹ * F.rhob g * X0 = rd (F.V0 σ z) := by
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow c.N0.ne'] at hz; exact zero_ne_one hz
  obtain ⟨g, ho, ht, hd, hπ⟩ := exists_decomposition_element_over p0 σ z hz0 (by simp)
  have hg : IsOverCyclotomicGaloisAnyRank N g := ⟨σ, hσ, ho, z, hz, ht⟩
  refine ⟨g, ho, ht, hg, hπ, ?_⟩
  rw [c.at0 g σ z (Gm_G0 c.par hg) hd ht]
  group

omit c in
theorem geo_of {g' g : GK} {σ : G} {z : Qb} (h1 : Over g' σ) (h2 : Over g σ) (h3 : g' tt = kc z * tt)
    (h4 : g tt = kc z * tt) : Geo (g'⁻¹ * g) := by
  refine ⟨fun x => ?_, ?_⟩
  · show g'.symm (g (kc x)) = kc x
    rw [h2, RingEquiv.symm_apply_eq, h1]
  · show g'.symm (g tt) = tt
    rw [h4, RingEquiv.symm_apply_eq, h3]

theorem Dgl_gm {g : GK} (hg : IsOverCyclotomicGaloisAnyRank N g) : IsDiagonalGL (X0⁻¹ * F.rhob g * X0) := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := id hg
  obtain ⟨g', ho', ht', hg', -, hX⟩ := exists_decomposition_element_at_zero c hσ hz
  have hgeo := geo_of ho' ho ht' ht
  have h1 : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  obtain ⟨e, he, hv⟩ := F.v0z
  rw [h1, F.mul _ _ (Gm_G0 c.par hg') (Gm_G0 c.par (Geo_gm hgeo)), conj_mul_generalLinear, hX, V_split F hσ hz, reductionGL_mul₂]
  exact Dgl_mul (Dgl_mul (Dgl_V F c.par c.pN he hv hσ) (Dgl_V1 F c.N0 hv hz)) (c.geo _ hgeo)

theorem isOpenMultiplicative_diagonalMonodromyChar (i : Fin n) : IsOpenMultiplicativeFunctionAnyRank N (DiagonalMonodromyCharAnyRank F X0 i) := by
  refine ⟨fun g h hg hh => ?_, ?_⟩
  · unfold DiagonalMonodromyCharAnyRank
    rw [F.mul _ _ (Gm_G0 c.par hg) (Gm_G0 c.par hh), conj_mul_generalLinear, diagonalEntryUnit_mul₂ (Dgl_gm c hg) (Dgl_gm c hh)]
  · obtain ⟨S, hS⟩ := F.cont
    refine ⟨S, fun g hg hf => ?_⟩
    unfold DiagonalMonodromyCharAnyRank
    rw [hS g 1 (Gm_G0 c.par hg) (Gm_G0 c.par (Gm_one N)) hf, residualRep_one₃ F c.par, mul_one, inv_mul_cancel,
      diagUnit_one]

theorem diagonalMonodromyChar_unramified₂ (i : Fin n) (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (h : GK) (hh : Geo h)
    (hs : StabilisesValuationRingAnyRank p.O h) : DiagonalMonodromyCharAnyRank F X0 i h = 1 := by
  have hG0 := Gm_G0 c.par (Geo_gm (N := N) hh)
  have hd : MoretBaillyTheory.DecOn p h Set.univ (1 : G) := ⟨hs, fun x _ => hh.1 x⟩
  have h1 : F.rhob h = 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · obtain ⟨X, hX⟩ := F.spec0 p
      have hv : F.V0 1 1 = 1 := by
        have := F.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
        rw [mul_one (1 : G), map_one, mul_one] at this
        exact mul_eq_left.1 this.symm
      rw [hX h 1 1 hG0 hd (by rw [hh.2, constEmbedding_one₂, one_mul]), hv, reductionGL_one₂, mul_one, mul_inv_cancel]
    · obtain ⟨X, hX⟩ := F.spec a p ha0 ha
      have hfd := fd_K0 c.N0 n u
      have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have hrep := F.rep (K0 N n u ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
        ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
        (inv_ne_zero (pow_ne_zero _ ha0))
        (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
      have h1 : F.R (a ^ N)⁻¹ 1 1 = 1 := by
        have := hrep.1 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact mul_eq_left.1 this.symm
      have h2 : red (F.R (a ^ N)⁻¹ 1) 1 = 1 := by
        show Matrix.GeneralLinearGroup.map _ (F.R (a ^ N)⁻¹ 1 1) = 1
        rw [h1, map_one]
      rw [hX h 1 hG0 hd, h2, mul_one, mul_inv_cancel]
  unfold DiagonalMonodromyCharAnyRank
  rw [h1, mul_one, inv_mul_cancel, diagUnit_one]

omit c in
theorem one_sub_alg (N : ℕ) : (1 : Kb) - tt ^ N = algebraMap Qb[X] Kb (1 - X ^ N) := by
  rw [map_sub, map_one, map_pow]; rfl

omit c in
theorem exists_y (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (hN : 0 < N) :
    ∃ y : Kb, y ^ (2 * N) = 1 - tt ^ N ∧ y ≠ 0 ∧ y ∈ p0.O ∧ p0.π y = 1 := by
  have h2N : 0 < 2 * N := by omega
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : Kb) - tt ^ N) h2N
  have hev : ((1 : Qb[X]) - X ^ N).eval 0 = 1 := by simp [hN.ne']
  have hv : p0.O.valuation y₀ = 1 := by
    refine val_root _ h2N hy₀ ?_
    rw [one_sub_alg]
    exact val_pol p0 _ (by rw [hev]; exact one_ne_zero)
  have hO : y₀ ∈ p0.O := (p0.O.valuation_le_one_iff _).1 hv.le
  have hd : p0.π y₀ ^ (2 * N) = 1 := by
    rw [← pi_pow p0 hO, hy₀, one_sub_alg, (p0.pol _).2, hev]
  have hd0 : p0.π y₀ ≠ 0 := fun h => by
    rw [h, zero_pow h2N.ne'] at hd; exact zero_ne_one hd
  refine ⟨kc (p0.π y₀)⁻¹ * y₀, ?_, ?_, mul_mem (constEmbedding_mem_valuationRing p0 _) hO, ?_⟩
  · rw [mul_pow, ← constEmbedding_pow₂, inv_pow, hd, inv_one, constEmbedding_one₂, one_mul, hy₀]
  · refine mul_ne_zero ?_ ?_
    · exact fun h => inv_ne_zero hd0 ((map_eq_zero_iff _ (algebraMap Qb Kb).injective).1 h)
    · exact fun h => by simp [h] at hv
  · rw [pi_mul p0 (constEmbedding_mem_valuationRing p0 _) hO, place_residue_constEmbedding, inv_mul_cancel₀ hd0]

theorem Lc_all (kum : KummerCoversOfLine) {y : Kb} (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) (hyO : y ∈ p0.O)
    (hπ : p0.π y = 1) {e : ZMod N} (hv : ∀ z : Qb, z ^ N = 1 →
      (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    (he : IsUnit e) :
    ∃ b : Fin n → ℕ, ∀ (i : Fin n) (g : GK) (σ : G) (z c' : Qb), σ ∈ Gal (cyc N) → Over g σ → z ^ N = 1 →
      g tt = kc z * tt → g y = kc c' * y →
      DiagonalMonodromyCharAnyRank F X0 i g = Th F i σ * iu j z ^ (e * (u : ZMod N) ^ i.val).val * iu j c' ^ b i := by
  have hN0 := c.N0
  have hodd := c.par.odd
  have h2N : 0 < 2 * N := by omega
  have hex : ∀ i : Fin n, ∃ b : ℕ, ∀ h c', Geo h → h y = kc c' * y → DiagonalMonodromyCharAnyRank F X0 i h = iu j c' ^ b := fun i =>
    geo_char kum hodd (isOpenMultiplicative_diagonalMonodromyChar c i) (iu j) (fun x y hx hy => rootReductionUnit_mul₂ j h2N h2N hx hy)
      (fun ξ hξ c' hc => exists_eq_rootReductionUnit_pow₂ j h2N c.hp hξ hc) (fun a p ha h hh hs => diagonalMonodromyChar_unramified₂ c i a p ha h hh hs) hy hy0
  choose b hb using hex
  refine ⟨b, fun i g σ z c' hσ ho hz ht hgy => ?_⟩
  obtain ⟨g', ho', ht', hg', hπ', hX⟩ := exists_decomposition_element_at_zero c hσ hz
  have hgeo := geo_of ho' ho ht' ht
  have hg'y : g' y = y := by
    obtain ⟨h1, h2⟩ := kummerCocycle_spec₃ hN0 hy hy0 hg'
    have h3 := hπ' y hyO
    rw [h2, pi_mul p0 (constEmbedding_mem_valuationRing p0 _) hyO, place_residue_constEmbedding, hπ, mul_one, map_one] at h3
    rw [h2, h3, constEmbedding_one₂, one_mul]
  obtain ⟨h1, h2⟩ := kummerCocycle_spec₃ hN0 hy hy0 (Geo_gm hgeo)
  have hgg : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  have hc' : ky y (g'⁻¹ * g) = c' := by
    have h3 : g y = kc (ky y (g'⁻¹ * g)) * y := by
      conv_lhs => rw [hgg]
      show g' ((g'⁻¹ * g) y) = _
      rw [h2, map_mul, ho', hg'y, gal_cyclotomic_fixes_root_two_mul_of_odd hodd hσ h1]
    exact constEmbedding_inj₂ (mul_right_cancel₀ hy0 (h3.symm.trans hgy))
  rw [hc'] at h2
  rw [hgg, (isOpenMultiplicative_diagonalMonodromyChar c i).mul _ _ hg' (Geo_gm hgeo), hb i _ c' hgeo h2]
  congr 1
  show diagonalEntryUnit₂ (X0⁻¹ * F.rhob g' * X0) i = _
  obtain ⟨e', he', hv'⟩ := F.v0z
  rw [hX, V_split F hσ hz, reductionGL_mul₂, diagonalEntryUnit_mul₂ (Dgl_V F c.par c.pN he hv hσ) (Dgl_V1 F hN0 hv hz)]
  congr 1
  apply Units.ext
  rw [coe_diagonalEntryUnit₂ (Dgl_V1 F hN0 hv hz), reduced_root_of_unity_action_eq_diagonal F hN0 hv hz, Matrix.diagonal_apply_eq, Units.val_pow_eq_pow_val,
    coe_rootReductionUnit₂ j hN0 hz]

end
end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem exists_algebraicInteger_of_isIntegral₂ {z : Qb} (h : IsIntegral ℤ z) : ∃ x : Zb, (x : Qb) = z :=
  ⟨⟨z, h⟩, rfl⟩

theorem algebraicInteger_coe_pow₂ (x : Zb) (m : ℕ) : ((x ^ m : Zb) : Qb) = (x : Qb) ^ m := map_pow (algebraMap Zb Qb) x m
theorem algebraicInteger_coe_mul₂ (x y : Zb) : ((x * y : Zb) : Qb) = (x : Qb) * (y : Qb) := map_mul (algebraMap Zb Qb) x y
theorem algebraicInteger_coe_one₂ : ((1 : Zb) : Qb) = 1 := map_one (algebraMap Zb Qb)

theorem exists_algebraicInteger_of_pow_eq_one₂ {z : Qb} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) : ∃ x : Zb, (x : Qb) = z := by
  refine exists_algebraicInteger_of_isIntegral₂ (IsIntegral.of_pow hm ?_)
  rw [hz]; exact isIntegral_one

theorem algebraicInteger_exists_pow_eq₂ (a : Zb) {m : ℕ} (hm : 0 < m) : ∃ w : Zb, w ^ m = a := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) hm
  have : IsIntegral ℤ w := IsIntegral.of_pow hm (by rw [hw]; exact a.2)
  obtain ⟨x, hx⟩ := exists_algebraicInteger_of_isIntegral₂ this
  refine ⟨x, ?_⟩
  apply Subtype.ext
  show ((x ^ m : Zb) : Qb) = a
  rw [algebraicInteger_coe_pow₂, hx, hw]

theorem coe_smul (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

section
variable {P : Ideal Zb}

theorem root_eq_one_of_mk_eq_one (hP : P.IsMaximal) {m : ℕ} (hm : (m : Zb) ∉ P) {x : Zb} (hx : x ^ m = 1)
    (h1 : Ideal.Quotient.mk P x = 1) : x = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range m, x ^ i = 0 := by
    have := mul_neg_geom_sum x m
    rw [hx, sub_self] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h
  have h2 := congrArg (Ideal.Quotient.mk P) hs
  rw [map_sum, map_zero] at h2
  simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  exact hm (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2))

theorem root_eq_of_mk_eq (hP : P.IsMaximal) {m : ℕ} (hm0 : 0 < m) (hm : (m : Zb) ∉ P) {x y : Zb} (hx : x ^ m = 1)
    (hy : y ^ m = 1) (h : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y) : x = y := by
  have hyy : y * y ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hm0, hy]
  have h1 : x * y ^ (m - 1) = 1 := by
    refine root_eq_one_of_mk_eq_one hP hm ?_ ?_
    · rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
    · rw [map_mul, h, ← map_mul, hyy, map_one]
  calc x = x * (y * y ^ (m - 1)) := by rw [hyy, mul_one]
    _ = y * (x * y ^ (m - 1)) := by ring
    _ = y := by rw [h1, mul_one]

theorem teichmullerLift_mk_of_isMaximal (hP : P.IsMaximal) {m : ℕ} (hm0 : 0 < m) (hm : (m : Zb) ∉ P) {d : Zb} (hd : d ^ m = 1) :
    tch m P (Ideal.Quotient.mk P d) = (d : Qb) := by
  have he : ∃ z : Zb, z ^ m = 1 ∧ Ideal.Quotient.mk P z = Ideal.Quotient.mk P d := ⟨d, hd, rfl⟩
  rw [tch, dif_pos he]
  rw [root_eq_of_mk_eq hP hm0 hm he.choose_spec.1 hd he.choose_spec.2]

theorem exists_kummer_frobenius_residue (hP : P.IsMaximal) {φ : G} {Q : ℕ} (hF : ∀ x : Zb, φ • x - x ^ Q ∈ P) {x a : Zb} {m : ℕ}
    (hm : 0 < m) (hmQ : m ∣ Q - 1) (hQ : 1 ≤ Q) (hxa : x ^ m = a) (hfa : φ⁻¹ • a = a) (haP : a ∉ P) :
    ∃ d : Zb, d ^ m = 1 ∧ x = d * (φ⁻¹ • x) ∧ Ideal.Quotient.mk P d = Ideal.Quotient.mk P a ^ ((Q - 1) / m) := by
  obtain ⟨w, hw⟩ : ∃ w, w = φ⁻¹ • x := ⟨_, rfl⟩
  have hwm : w ^ m = a := by rw [hw, ← smul_pow', hxa, hfa]
  have hφw : φ • w = x := by rw [hw, smul_inv_smul]
  have hP' := hP.isPrime
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_pow hm.ne'] at hwm
    exact haP (hwm ▸ P.zero_mem)
  have hq0 : (w : Qb) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hr : ((x : Qb) / w) ^ m = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, hxa, hwm]
    refine div_self fun h => ?_
    exact hw0 (pow_eq_zero_iff hm.ne' |>.1 (by rw [hwm]; exact Subtype.ext h))
  obtain ⟨d, hd⟩ := exists_algebraicInteger_of_pow_eq_one₂ hm hr
  have hxd : x = d * w := Subtype.ext (by
    show (x : Qb) = (d : Qb) * (w : Qb)
    rw [hd]; field_simp)
  have hdm : d ^ m = 1 := Subtype.ext (by
    show ((d ^ m : Zb) : Qb) = 1
    rw [algebraicInteger_coe_pow₂, hd, hr])
  refine ⟨d, hdm, by rw [← hw]; exact hxd, ?_⟩
  have h1 : Ideal.Quotient.mk P x = Ideal.Quotient.mk P w ^ Q := by
    have := hF w
    rw [hφw] at this
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 this
  have hmw : Ideal.Quotient.mk P w ≠ 0 := fun h => by
    have : Ideal.Quotient.mk P a = 0 := by rw [← hwm, map_pow, h, zero_pow hm.ne']
    exact haP (Ideal.Quotient.eq_zero_iff_mem.1 this)
  have h2 : Ideal.Quotient.mk P d * Ideal.Quotient.mk P w =
      Ideal.Quotient.mk P w ^ (Q - 1) * Ideal.Quotient.mk P w := by
    rw [← pow_succ, Nat.sub_add_cancel hQ, ← h1, hxd, map_mul]
  have h3 := mul_right_cancel₀ hmw h2
  rw [h3, ← hwm, map_pow, ← pow_mul, Nat.mul_div_cancel' hmQ]

theorem off_nat (hP : P.IsMaximal) {n : ℕ} (hn : 0 < n) (h : ∀ q : ℕ, q.Prime → q ∣ n → (q : Zb) ∉ P) :
    (n : Zb) ∉ P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one]
      exact fun hh => hP.ne_top ((Ideal.eq_top_iff_one _).2 hh)
    · have hq := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hlt : m < n := by
        have := hq.two_le
        nlinarith
      intro hin
      rw [hm, Nat.cast_mul] at hin
      rcases hP.isPrime.mem_or_mem hin with h2 | h2
      · exact h _ hq (Nat.minFac_dvd n) h2
      · exact ih m hlt hm0 (fun q hq' hd => h q hq' (hd.trans (Dvd.intro_left _ hm.symm))) h2

theorem q_mem (k : Fld) : ((GaloisComparison.qq k P : ℕ) : Zb) ∈ P := by
  have h1 : ((GaloisComparison.qq k P : ℕ) : NumberField.RingOfIntegers k ⧸ Ideal.under (NumberField.RingOfIntegers k) P) = 0 := by
    have := card_nsmul_eq_zero' (G := NumberField.RingOfIntegers k ⧸ Ideal.under (NumberField.RingOfIntegers k) P) (x := 1)
    rwa [nsmul_one] at this
  have h2 : ((GaloisComparison.qq k P : ℕ) : NumberField.RingOfIntegers k) ∈ Ideal.under (NumberField.RingOfIntegers k) P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h1
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h2
  exact h2

theorem Q_mod {N : ℕ} (hN : Odd N) (hP : P.IsMaximal) {φ : G} (hF : IsFrob (cyc N) P φ)
    (hQ : (GaloisComparison.qq (cyc N) P).Prime) (h2 : ((2 : ℕ) : Zb) ∉ P) (hNP : (N : Zb) ∉ P) :
    2 * N ∣ GaloisComparison.qq (cyc N) P - 1 := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = GaloisComparison.qq (cyc N) P := ⟨_, rfl⟩
  rw [← hQd] at hQ ⊢
  have hP' := hP.isPrime
  have hN0 := hN.pos
  haveI : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  obtain ⟨x, hx⟩ := exists_algebraicInteger_of_pow_eq_one₂ hN0 hζ.pow_eq_one
  have hxN : x ^ N = 1 := Subtype.ext (by
    show ((x ^ N : Zb) : Qb) = 1
    rw [algebraicInteger_coe_pow₂, hx, hζ.pow_eq_one])
  have hfx : φ • x = x := Subtype.ext (by
    show ((φ • x : Zb) : Qb) = x
    rw [coe_smul, hx]
    exact fix_root hF.1 hζ.pow_eq_one)
  have h1 : Ideal.Quotient.mk P x = Ideal.Quotient.mk P x ^ Q := by
    have := hF.2 x
    rw [hfx] at this
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 (hQd ▸ this)
  have hmx : Ideal.Quotient.mk P x ≠ 0 := fun h => by
    have : Ideal.Quotient.mk P (x ^ N) = 0 := by rw [map_pow, h, zero_pow hN0.ne']
    rw [hxN, map_one] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)))
  have h3 : Ideal.Quotient.mk P x ^ (Q - 1) = 1 := by
    refine mul_right_cancel₀ hmx ?_
    rw [← pow_succ, Nat.sub_add_cancel hQ.one_le, one_mul, ← h1]
  have h4 : x ^ (Q - 1) = 1 := root_eq_one_of_mk_eq_one hP hNP
    (by rw [← pow_mul, mul_comm, pow_mul, hxN, one_pow]) (by rw [map_pow, h3])
  have h5 : ζ ^ (Q - 1) = 1 := by
    rw [← hx, ← algebraicInteger_coe_pow₂, h4, algebraicInteger_coe_one₂]
  have hNd := hζ.dvd_of_pow_eq_one _ h5
  have hQ2 : Q ≠ 2 := fun h => h2 (by
    have := q_mem (P := P) (cyc N)
    rwa [← hQd, h] at this)
  have h2d : 2 ∣ Q - 1 := by
    have := hQ.odd_of_ne_two hQ2
    obtain ⟨r, hr⟩ := this
    exact ⟨r, by omega⟩
  have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.2 hN
  exact hcop.mul_dvd_of_dvd_of_dvd h2d hNd

theorem lift_F (hP : P.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hq : (Q : Zb) ∈ P) {s : Zb ⧸ P} (hs : s ^ Q = s) :
    ∃ c : ℕ, Ideal.Quotient.mk P (c : Zb) = s := by
  letI : Field (Zb ⧸ P) := Ideal.Quotient.field P
  haveI : Fact Q.Prime := ⟨hQ⟩
  have h0 : (Q : Zb ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hq
    rwa [map_natCast] at this
  haveI : CharP (Zb ⧸ P) Q := (CharP.charP_iff_prime_eq_zero hQ).2 h0
  let f : ZMod Q →+* Zb ⧸ P := ZMod.castHom (dvd_refl Q) _
  have hne : (X ^ Q - X : (Zb ⧸ P)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hQ.one_lt
  have hdeg : (X ^ Q - X : (Zb ⧸ P)[X]).natDegree = Q := FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ.one_lt
  have hsub : (Finset.univ : Finset (ZMod Q)).image f ⊆ (X ^ Q - X : (Zb ⧸ P)[X]).roots.toFinset := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X]
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hcard : ((X ^ Q - X : (Zb ⧸ P)[X]).roots.toFinset).card ≤ ((Finset.univ : Finset (ZMod Q)).image f).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [hdeg]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hsr : s ∈ (X ^ Q - X : (Zb ⧸ P)[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X]
    rw [hs, sub_self]
  rw [← heq] at hsr
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hsr
  refine ⟨a.val, ?_⟩
  rw [map_natCast]
  exact ZMod.natCast_val a

theorem teichmullerLift_inv (hP : P.IsMaximal) {m : ℕ} (hm0 : 0 < m) (hm : (m : Zb) ∉ P) {d : Zb} (hd : d ^ m = 1)
    {y : Zb ⧸ P} (hy : Ideal.Quotient.mk P d * y = 1) : tch m P y = (d : Qb)⁻¹ := by
  have hdd : d ^ (m - 1) * d = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm0, hd]
  have h1 : Ideal.Quotient.mk P (d ^ (m - 1)) = y := by
    calc Ideal.Quotient.mk P (d ^ (m - 1)) = Ideal.Quotient.mk P (d ^ (m - 1)) * (Ideal.Quotient.mk P d * y) := by
          rw [hy, mul_one]
      _ = Ideal.Quotient.mk P (d ^ (m - 1) * d) * y := by rw [map_mul, mul_assoc]
      _ = y := by rw [hdd, map_one, one_mul]
  rw [← h1, teichmullerLift_mk_of_isMaximal hP hm0 hm (d := d ^ (m - 1)) (by rw [← pow_mul, mul_comm, pow_mul, hd, one_pow])]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← algebraicInteger_coe_mul₂, hdd, algebraicInteger_coe_one₂]

theorem algebraicInteger_coe_natCast₂ (a : ℕ) : ((a : Zb) : Qb) = (a : Qb) := map_natCast (algebraMap Zb Qb) a

theorem spec_data {N : ℕ} (hN : Odd N) (hP : P.IsMaximal) {φ : G} (hF : IsFrob (cyc N) P φ)
    (hQ : (GaloisComparison.qq (cyc N) P).Prime) (h2 : ((2 : ℕ) : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {s : Zb ⧸ P}
    (hs : s ∈ FQx P (GaloisComparison.qq (cyc N) P)) (hs1 : s ≠ 1) :
    ∃ (c₀ : ℕ) (t₀ : Qb), t₀ ≠ 0 ∧ (t₀ ^ N)⁻¹ = (c₀ : Qb) ∧ t₀ ^ N ≠ 1 ∧
      Ideal.Quotient.mk P (c₀ : Zb) = s ^ (GaloisComparison.qq (cyc N) P - 2) ∧ (c₀ : Zb) ∉ P ∧
      (1 : Zb) ^ N - (c₀ : Zb) ∉ P ∧ (φ⁻¹ t₀ / t₀) ^ N = 1 ∧
      (φ⁻¹ t₀ / t₀)⁻¹ = chr N P (GaloisComparison.qq (cyc N) P) s ∧
      ∀ y₀ c' : Qb, y₀ ^ (2 * N) = 1 - t₀ ^ N → φ⁻¹ y₀ = c' * y₀ →
        c'⁻¹ = chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) := by
  have hmod := Q_mod hN hP hF hQ h2 hNP
  have hq := q_mem (P := P) (cyc N)
  have hFr : ∀ x : Zb, φ • x - x ^ (GaloisComparison.qq (cyc N) P) ∈ P := hF.2
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = GaloisComparison.qq (cyc N) P := ⟨_, rfl⟩
  rw [← hQd] at hQ hmod hq hFr hs ⊢
  have hP' := hP.isPrime
  have hN0 := hN.pos
  have h2N : 0 < 2 * N := by omega
  have hQ1 := hQ.one_le
  have hQ2 : 2 ≤ Q := hQ.two_le
  have hNQ : N ∣ Q - 1 := (Dvd.intro_left _ rfl : N ∣ 2 * N).trans hmod
  obtain ⟨hsQ, hs0⟩ := hs
  have hsq : s ^ (Q - 2) * s = 1 := by
    have h3 : s ^ (Q - 1) * s = 1 * s := by
      rw [← pow_succ, Nat.sub_add_cancel hQ1, one_mul, hsQ]
    have h4 := mul_right_cancel₀ hs0 h3
    rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega, h4]
  obtain ⟨c₀, hc₀⟩ := lift_F hP hQ hq (s := s ^ (Q - 2)) (by rw [← pow_mul, mul_comm, pow_mul, hsQ])
  have hone : (1 : Zb ⧸ P) ≠ 0 := one_ne_zero
  have hcP : (c₀ : Zb) ∉ P := fun h => by
    have := Ideal.Quotient.eq_zero_iff_mem.2 h
    rw [hc₀] at this
    rw [this, zero_mul] at hsq
    exact hone hsq.symm
  have hcs : Ideal.Quotient.mk P (c₀ : Zb) * s = 1 := by rw [hc₀, hsq]
  have ha1 : (c₀ : Zb) - 1 ∉ P := fun h => by
    have := Ideal.Quotient.eq_zero_iff_mem.2 h
    rw [map_sub, map_one, sub_eq_zero] at this
    rw [this, one_mul] at hcs
    exact hs1 hcs
  have hnat : ∀ a : ℕ, φ⁻¹ • (a : Zb) = (a : Zb) := fun a => Subtype.ext (by
    show ((φ⁻¹ • (a : Zb) : Zb) : Qb) = ((a : Zb) : Qb)
    rw [coe_smul, algebraicInteger_coe_natCast₂, map_natCast])
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨γ, hγ⟩ := algebraicInteger_exists_pow_eq₂ (c₀ : Zb) hN0
  obtain ⟨d, hdN, hγd, hdm⟩ := exists_kummer_frobenius_residue hP hFr hN0 hNQ hQ1 hγ (hnat c₀) hcP
  have hγq : (γ : Qb) ^ N = (c₀ : Qb) := by rw [← algebraicInteger_coe_pow₂, hγ, algebraicInteger_coe_natCast₂]
  have hc0N : c₀ ≠ 0 := fun h => hcP (by rw [h, Nat.cast_zero]; exact P.zero_mem)
  have hc1N : c₀ ≠ 1 := fun h => ha1 (by rw [h, Nat.cast_one, sub_self]; exact P.zero_mem)
  have hc0q : (c₀ : Qb) ≠ 0 := Nat.cast_ne_zero.2 hc0N
  have hc1q : (c₀ : Qb) ≠ 1 := Nat.cast_ne_one.2 hc1N
  have hγ0 : (γ : Qb) ≠ 0 := fun h => hc0q (by rw [← hγq, h, zero_pow hN0.ne'])
  have hγd' : (γ : Qb) = d * φ⁻¹ (γ : Qb) := by
    have := congrArg (fun x : Zb => (x : Qb)) hγd
    simpa only [algebraicInteger_coe_mul₂, coe_smul] using this
  have hd0 : (d : Qb) ≠ 0 := fun h => hγ0 (by rw [hγd', h, zero_mul])
  have hσγ0 : φ⁻¹ (γ : Qb) ≠ 0 := fun h => hγ0 (by rw [hγd', h, mul_zero])
  have hz : φ⁻¹ (γ : Qb)⁻¹ / (γ : Qb)⁻¹ = d := by
    rw [map_inv₀, div_inv_eq_mul, inv_mul_eq_div, div_eq_iff hσγ0]
    exact hγd'
  refine ⟨c₀, (γ : Qb)⁻¹, inv_ne_zero hγ0, by rw [inv_pow, inv_inv, hγq], ?_, hc₀, hcP, ?_, ?_, ?_, ?_⟩
  · rw [inv_pow, hγq]
    exact fun h => hc1q (inv_eq_one.1 h)
  · rw [one_pow]
    exact fun h => ha1 (by rw [← neg_sub]; exact neg_mem h)
  · rw [hz, ← algebraicInteger_coe_pow₂, hdN, algebraicInteger_coe_one₂]
  · rw [hz, chr]
    refine (teichmullerLift_inv hP hN0 hNP hdN ?_).symm
    rw [hdm, ← mul_pow, hcs, one_pow]
  · intro y₀ c' hy₀ hc'
    have h2NP : ((2 * N : ℕ) : Zb) ∉ P := by
      rw [Nat.cast_mul]
      exact fun h => (hP'.mem_or_mem h).elim h2 hNP
    obtain ⟨η, hη⟩ := algebraicInteger_exists_pow_eq₂ ((c₀ : Zb) - 1) h2N
    obtain ⟨ε, hε⟩ := algebraicInteger_exists_pow_eq₂ (c₀ : Zb) h2N
    have hfa1 : φ⁻¹ • ((c₀ : Zb) - 1) = (c₀ : Zb) - 1 := by rw [smul_sub, hnat, smul_one]
    obtain ⟨d₁, hd₁N, hηd, hd₁m⟩ := exists_kummer_frobenius_residue hP hFr h2N hmod hQ1 hη hfa1 ha1
    obtain ⟨d₂, hd₂N, hεd, hd₂m⟩ := exists_kummer_frobenius_residue hP hFr h2N hmod hQ1 hε (hnat c₀) hcP
    have hηq : (η : Qb) ^ (2 * N) = (c₀ : Qb) - 1 := by
      rw [← algebraicInteger_coe_pow₂, hη]
      show ((((c₀ : Zb) - 1 : Zb)) : Qb) = _
      rw [show (((c₀ : Zb) - 1 : Zb) : Qb) = ((c₀ : Zb) : Qb) - ((1 : Zb) : Qb) from
        map_sub (algebraMap Zb Qb) _ _, algebraicInteger_coe_natCast₂, algebraicInteger_coe_one₂]
    have hεq : (ε : Qb) ^ (2 * N) = (c₀ : Qb) := by rw [← algebraicInteger_coe_pow₂, hε, algebraicInteger_coe_natCast₂]
    have hε0 : (ε : Qb) ≠ 0 := fun h => hc0q (by rw [← hεq, h, zero_pow h2N.ne'])
    have hη0 : (η : Qb) ≠ 0 := fun h => by
      rw [h, zero_pow h2N.ne'] at hηq
      exact hc1q (sub_eq_zero.1 hηq.symm)
    have hηd' : (η : Qb) = d₁ * φ⁻¹ (η : Qb) := by
      have := congrArg (fun x : Zb => (x : Qb)) hηd
      simpa only [algebraicInteger_coe_mul₂, coe_smul] using this
    have hεd' : (ε : Qb) = d₂ * φ⁻¹ (ε : Qb) := by
      have := congrArg (fun x : Zb => (x : Qb)) hεd
      simpa only [algebraicInteger_coe_mul₂, coe_smul] using this
    have hd₁0 : (d₁ : Qb) ≠ 0 := fun h => hη0 (by rw [hηd', h, zero_mul])
    have hd₂0 : (d₂ : Qb) ≠ 0 := fun h => hε0 (by rw [hεd', h, zero_mul])
    have hσε0 : φ⁻¹ (ε : Qb) ≠ 0 := fun h => hε0 (by rw [hεd', h, mul_zero])
    have hσ0 : φ⁻¹ (η : Qb) ≠ 0 := fun h => hη0 (by rw [hηd', h, mul_zero])
    have hy₀2 : y₀ ^ (2 * N) = ((η : Qb) / ε) ^ (2 * N) := by
      rw [hy₀, div_pow, hηq, hεq, inv_pow, hγq]
      field_simp
    have hy0 : y₀ ≠ 0 := fun h => by
      rw [h, zero_pow h2N.ne'] at hy₀2
      exact div_ne_zero hη0 hε0 (pow_eq_zero_iff h2N.ne' |>.1 hy₀2.symm)
    have hν : (y₀ * ε / η) ^ (2 * N) = 1 := by
      have : y₀ * ε / η = y₀ / ((η : Qb) / ε) := by field_simp
      rw [this, div_pow, hy₀2]
      exact div_self (pow_ne_zero _ (div_ne_zero hη0 hε0))
    have hσν := gal_cyclotomic_fixes_root_two_mul_of_odd hN hσ hν
    have hc'd : c' = (d₂ : Qb) * (d₁ : Qb)⁻¹ := by
      rw [map_div₀, map_mul, hc'] at hσν
      have h5 : c' * φ⁻¹ (ε : Qb) * η = φ⁻¹ (η : Qb) * ε := by
        field_simp at hσν
        linear_combination hσν
      have h6 : (c' * (d₁ : Qb) - d₂) * (φ⁻¹ (ε : Qb) * φ⁻¹ (η : Qb)) = 0 := by
        linear_combination h5 - c' * φ⁻¹ (ε : Qb) * hηd' + φ⁻¹ (η : Qb) * hεd'
      have h8 := (mul_eq_zero.1 h6).resolve_right (mul_ne_zero hσε0 hσ0)
      field_simp
      linear_combination h8
    have hD : ((d₂ * d₁ ^ (2 * N - 1) : Zb) : Qb) = c' := by
      have h9 : (d₁ : Qb) ^ (2 * N - 1) * d₁ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel h2N, ← algebraicInteger_coe_pow₂, hd₁N, algebraicInteger_coe_one₂]
      rw [algebraicInteger_coe_mul₂, algebraicInteger_coe_pow₂, hc'd, eq_inv_of_mul_eq_one_left h9]
    have hDN : (d₂ * d₁ ^ (2 * N - 1)) ^ (2 * N) = 1 := by
      rw [mul_pow, hd₂N, one_mul, ← pow_mul, mul_comm, pow_mul, hd₁N, one_pow]
    rw [chr, teichmullerLift_inv hP h2N h2NP hDN, hD]
    have h10 : (1 - s) = Ideal.Quotient.mk P ((c₀ : Zb) - 1) * s := by
      rw [map_sub, map_one, sub_mul, hcs, one_mul]
    have h11 : Ideal.Quotient.mk P d₁ ^ (2 * N) = 1 := by rw [← map_pow, hd₁N, map_one]
    rw [h10, mul_pow, ← hd₁m, map_mul, map_pow]
    have h12 : Ideal.Quotient.mk P d₂ * s ^ ((Q - 1) / (2 * N)) = 1 := by
      rw [hd₂m, ← mul_pow, hcs, one_pow]
    have h13 : Ideal.Quotient.mk P d₁ ^ (2 * N - 1) * Ideal.Quotient.mk P d₁ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h2N, h11]
    calc _ = (Ideal.Quotient.mk P d₂ * s ^ ((Q - 1) / (2 * N))) *
          (Ideal.Quotient.mk P d₁ ^ (2 * N - 1) * Ideal.Quotient.mk P d₁) := by ring
      _ = 1 := by rw [h12, h13, one_mul]

end
end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem mem_Gal_cyc {N : ℕ} {σ : G} (h : ∀ z : Qb, z ^ N = 1 → σ z = z) : σ ∈ Gal (cyc N) := by
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ (S := {z : Qb | z ^ N = 1}) σ).2 (fun z hz => h z hz)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem pow_val {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) (m : ℕ) : z ^ ((m : ZMod N)).val = z ^ m := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_natCast, ← pow_eq_pow_mod m hz]

theorem exists_pow_act {N : ℕ} (hN : 0 < N) (a : G) : ∃ r : ℕ, ∀ z : Qb, z ^ N = 1 → a z = z ^ r := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 : (a ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨r, -, hr⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hr, ← pow_mul, ← pow_mul, mul_comm]

theorem comm_root {N : ℕ} (hN : 0 < N) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨r, hr⟩ := exists_pow_act hN a
  obtain ⟨s, hs⟩ := exists_pow_act hN b
  rw [hs z hz, map_pow, hr z hz, hs _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])]

theorem exists_tau {N u : ℕ} (hN : 0 < N) (hu : Nat.Coprime u N) :
    ∃ τ : G, ∀ z : Qb, z ^ N = 1 → τ z = z ^ u := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := hζ.pow_of_coprime u hu
  have h2 : minpoly ℚ ζ = minpoly ℚ (ζ ^ u) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hN, ← Polynomial.cyclotomic_eq_minpoly_rat h1 hN]
  have h3 : IsConjRoot ℚ ζ (ζ ^ u) := h2
  obtain ⟨τ, hτ⟩ := (isConjRoot_iff_exists_algEquiv).1 h3.symm
  refine ⟨τ, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hτ, ← pow_mul, ← pow_mul, mul_comm]

section
variable {N n u : ℕ}

theorem u_pow_n (hpar : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := by
  rw [← hpar.ord]; exact pow_orderOf_eq_one _

theorem u_unit (hpar : IsDworkParameterAnyRank N n u) : IsUnit (u : ZMod N) :=
  IsUnit.of_pow_eq_one (u_pow_n hpar) hpar.np.pos.ne'

theorem u_coprime (hpar : IsDworkParameterAnyRank N n u) : Nat.Coprime u N := (ZMod.isUnit_iff_coprime u N).1 (u_unit hpar)

theorem sum_u (hpar : IsDworkParameterAnyRank N n u) : ∑ j ∈ Finset.range n, (u : ZMod N) ^ j = 0 := by
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow_n hpar, sub_self] at h1
  have h2 := hpar.unit1
  exact (h2.mul_right_eq_zero).1 h1

theorem sum_zmod [NeZero N] (hpar : IsDworkParameterAnyRank N n u) : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = ∑ k : ZMod N, -k := (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by linear_combination h1
  obtain ⟨m, hm⟩ := hpar.odd
  have h3 : (2 : ZMod N) * ((m + 1 : ℕ) : ZMod N) = 1 := by
    have : ((2 * m + 1 : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
    push_cast at this ⊢
    linear_combination this
  calc ∑ k : ZMod N, k = ((m + 1 : ℕ) : ZMod N) * ((2 : ZMod N) * ∑ k : ZMod N, k) := by
        rw [← mul_assoc, mul_comm ((m + 1 : ℕ) : ZMod N), h3, one_mul]
    _ = 0 := by rw [h2, mul_zero]

theorem sum_label_eq_zero₄ [NeZero N] (hpar : IsDworkParameterAnyRank N n u) : ∑ k : ZMod N, lab N n u k = 0 := by
  have h : ∀ k : ZMod N, lab N n u k = k - (if MemPowersMod N n u k then k else 0) := fun k => by
    unfold lab
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : MemPowersMod N n u k <;> simp [h0, h1]
  have himg : (Finset.univ.filter (MemPowersMod N n u)) = (Finset.range n).image (fun j => (u : ZMod N) ^ j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, MemPowersMod]
    exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩, fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩⟩
  have hinj : Set.InjOn (fun j => (u : ZMod N) ^ j) (Finset.range n : Set ℕ) := by
    have h4 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [hpar.ord] at h4
    intro a ha b hb hab
    exact h4 (by simpa using ha) (by simpa using hb) hab
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, sum_zmod hpar, ← Finset.sum_filter, himg,
    Finset.sum_image hinj, sum_u hpar, sub_zero]

abbrev ab (N n u : ℕ) (b : ZMod N) (i : Fin N) : ZMod N := lab N n u (i.val : ZMod N) + b

theorem ab_sum (hpar : IsDworkParameterAnyRank N n u) (b : ZMod N) : ∑ i, ab N n u b i = 0 := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  have hbij : Function.Bijective fun i : Fin N => ((i.val : ℕ) : ZMod N) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a c hac => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val hac
    simp only [ZMod.val_natCast] at this
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt c.2] at this)
  have h1 := hbij.sum_comp (fun k => lab N n u k)
  simp only [ab, Finset.sum_add_distrib, h1, sum_label_eq_zero₄ hpar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem ab_ne (hpar : IsDworkParameterAnyRank N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (i : Fin N) : ab N n u b i ≠ 0 := by
  intro h
  obtain ⟨r, hr, hbr⟩ := hb
  have hun : IsUnit ((u : ZMod N) ^ r) := (u_unit hpar).pow r
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have h1 : lab N n u (i.val : ZMod N) = (u : ZMod N) ^ r := by
    rw [← hbr]; exact eq_neg_of_add_eq_zero_left h
  unfold lab at h1
  split_ifs at h1 with hc
  · exact hun.ne_zero h1.symm
  · exact hc (Or.inr ⟨r, hr, h1⟩)

end
end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem Dgl_mul_apply' {n : ℕ} {k : Type} [Field k] {g h : GL (Fin n) k} (hh : IsDiagonalGL h) (i l : Fin n) :
    (g * h).val i l = g.val i l * h.val l l := by
  show (g.val * h.val) i l = _
  rw [Matrix.mul_apply, Finset.sum_eq_single l (fun b _ hb => by rw [hh b l hb, mul_zero]) (by simp)]

theorem hom_conj {M : Type} [CommGroup M] {H : Subgroup G} {f : G → M}
    (h : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {δ a : G} (hδ : δ ∈ H) (ha : a ∈ H) :
    f (δ * a * δ⁻¹) = f a := by
  have h1 : f 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have h2 : f δ * f δ⁻¹ = 1 := by rw [← h _ hδ _ (inv_mem hδ), mul_inv_cancel, h1]
  rw [h _ (mul_mem hδ ha) _ (inv_mem hδ), h _ hδ _ ha, mul_right_comm, h2, one_mul]

theorem c1_mul {A : Type} [CommRing A] {θ : G → Aˣ} {H : Subgroup G} (h : IsHom H (PolarisedDeformation.c1 θ)) :
    ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
  have h1 := congrArg (fun m : GL (Fin 1) A => m.val 0 0) (h a ha b hb)
  apply Units.ext
  have h2 : ∀ g, (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : A) := fun g => by simp [PolarisedDeformation.c1, TensorProductLifting.dg]
  have h3 : (PolarisedDeformation.c1 θ a * PolarisedDeformation.c1 θ b).val 0 0 = (θ a : A) * (θ b : A) := by
    show ((PolarisedDeformation.c1 θ a).val * (PolarisedDeformation.c1 θ b).val) 0 0 = _
    rw [Matrix.mul_apply]
    simp [h2]
  simp only [h2, h3] at h1
  simpa using h1

theorem eps_conj {p : ℕ} [Fact p.Prime] (τ g : G) : eps p (τ⁻¹ * g * τ) = eps p g := by
  unfold eps
  have h : (τ⁻¹ * g * τ).toRingEquiv = (τ.toRingEquiv)⁻¹ * g.toRingEquiv * τ.toRingEquiv := rfl
  rw [h, map_mul, map_mul, map_inv, mul_comm _ (cyclotomicCharacter Qb p g.toRingEquiv),
    inv_mul_cancel_right]

section
variable {N n u : ℕ}

theorem tau_K0 (hpar : IsDworkParameterAnyRank N n u) {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) : τ ∈ Gal (K0 N n u) := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {y | ∃ z : Qb, z ^ N = 1 ∧ y = ∑ j ∈ Finset.range n, z ^ (u ^ j)}) τ).2 (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      show τ _ = _
      rw [map_sum]
      have h1 : ∀ j ∈ Finset.range n, τ (z ^ (u ^ j)) = z ^ (u ^ (j + 1)) := fun j _ => by
        rw [map_pow, hτ z hz, ← pow_mul, ← pow_succ']
      rw [Finset.sum_congr rfl h1]
      have h2 := Finset.sum_range_succ (fun j => z ^ (u ^ j)) n
      have h3 := Finset.sum_range_succ' (fun j => z ^ (u ^ j)) n
      have h4 : z ^ (u ^ n) = z := by
        rw [← pow_val hN hz, Nat.cast_pow, u_pow_n hpar, ZMod.val_one, pow_one]
      rw [h4] at h2
      rw [h2] at h3
      simp only [pow_zero, pow_one] at h3
      exact (add_right_cancel h3).symm)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem tau_pow {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) (i : ℕ) :
    ∀ z : Qb, z ^ N = 1 → (τ ^ i) z = z ^ (u ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro z hz
    rw [pow_succ]
    show (τ ^ i) (τ z) = _
    rw [hτ z hz, map_pow, ih z hz, ← pow_mul, ← pow_succ]

theorem sig_exists (hpar : IsDworkParameterAnyRank N n u) : ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal (K0 N n u) ∧
    ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) ∧ ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := by
  have hN : 0 < N := by have := hpar.three; omega
  obtain ⟨τ, hτ⟩ := exists_tau hN (u_coprime hpar)
  refine ⟨fun i => τ ^ i.val, fun i => ⟨pow_mem (tau_K0 hpar hτ) _, fun z hz => ?_, tau_pow hτ _⟩⟩
  rw [← Nat.cast_pow, pow_val hN hz]
  exact tau_pow hτ _ z hz

theorem mem_conj (hN : 0 < N) (a : G) {g : G} (hg : g ∈ Gal (cyc N)) : a * g * a⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    show a (g (a⁻¹ z)) = z
    rw [fix_root hg (by rw [← map_pow, hz, map_one])]
    exact a.apply_symm_apply z

theorem comm_mem (hN : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    have h1 : (b⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show a (b (a⁻¹ (b⁻¹ z))) = z
    rw [comm_root hN b a⁻¹ (z := b⁻¹ z) h1]
    have h2 : b (b⁻¹ z) = z := b.apply_symm_apply z
    rw [h2]
    exact a.apply_symm_apply z

theorem off_diag (hpar : IsDworkParameterAnyRank N n u) {σ : Fin n → G} (hσ : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val))
    {g : G} (hg : g ∈ Gal (cyc N)) {i k : Fin n} (hik : i ≠ k) : (σ i)⁻¹ * g * σ k ∉ Gal (cyc N) := by
  intro hx
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := fix_root hx hζ.pow_eq_one
  have h2 : (σ i)⁻¹ (g (σ k ζ)) = ζ := h1
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hσ i ζ hζ.pow_eq_one, hσ k ζ hζ.pow_eq_one,
    fix_root hg (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), ← pow_val hN hζ.pow_eq_one,
    ← pow_val hN hζ.pow_eq_one (u ^ i.val)] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 := ZMod.val_injective N h3
  rw [Nat.cast_pow, Nat.cast_pow] at h4
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [hpar.ord] at h5
  exact hik (Fin.ext (h5 (by simp) (by simp) h4)).symm
end

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

theorem Th_hom (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    IsHom (Gal (cyc N)) (Th F i) := fun a ha b hb => by
  have h := F.v0mul a b 1 1 (Gal_le N n u ha) (Gal_le N n u hb) (one_pow _) (one_pow _)
  rw [map_one, mul_one] at h
  unfold Th
  rw [h, reductionGL_mul₂, diagonalEntryUnit_mul₂ (Dgl_V F hpar hp he hv ha) (Dgl_V F hpar hp he hv hb)]

theorem smooth_diagonalCharAtZero₂ (hpar : IsDworkParameterAnyRank N n u) (i : Fin n) : Sm (Gal (cyc N)) (Th F i) := by
  have hN : 0 < N := by have := hpar.three; omega
  have hrep := F.rep (K0 N n u) 1 0 (fd_K0 hN n u) le_rfl (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN.ne']; exact zero_ne_one)
  obtain ⟨M, fM, hM⟩ := PolarisedDeformation.th2.sm_red_of_isRep hrep
  refine ⟨M, fM, fun g hg hgM => ?_⟩
  have h1 := hM g (Gal_le N n u hg) hgM
  unfold Th
  have h2 : rd (F.V0 g 1) = 1 := by
    rw [F.v0R g (Gal_le N n u hg)]
    exact h1
  rw [h2, diagUnit_one]

theorem Th_key (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    ∃ (T : G → (Ol p)ˣ) (τ : G), (∀ a ∈ Gal (cyc N), ∀ b ∈ Gal (cyc N), T (a * b) = T a * T b) ∧
      (∀ g ∈ Gal (cyc N), (Th F i g : kl p) = IsLocalRing.residue (Ol p) (T (τ⁻¹ * g * τ) : Ol p)) ∧
      ∀ x ∈ Gal (cyc N), ∀ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c →
        ((T x : Ol p) : Ql p) * ((T (c * x * c⁻¹) : Ol p) : Ql p) * eps p x ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN2 : 2 ≤ N := by have := hpar.three; omega
  obtain ⟨θ, b, e', hb, -, hrep, hθ, hind⟩ := F.fer (K0 N n u) 1 (fd_K0 hN n u) le_rfl (one_mem _) one_ne_zero
  obtain ⟨σ, hσ⟩ := sig_exists hpar
  obtain ⟨W, hW, X, hX⟩ := hind σ (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
  have hsup : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (K0_le N n u)
  rw [hsup] at hrep hθ hW
  have hσr : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := fun i => (hσ i).2.2
  have hWd : ∀ g ∈ Gal (cyc N), ∀ a c : Fin n, a ≠ c → (W g).val a c = 0 := fun g hg a c hac => by
    rw [hW g (Gal_le N n u hg) a c, if_neg (off_diag hpar hσr hg hac)]
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hWa : ∀ g ∈ Gal (cyc N), ∀ a : Fin n, (W g).val a a = (θ ((σ a)⁻¹ * g * σ a) : Ol p) := fun g hg a => by
    rw [hW g (Gal_le N n u hg) a a, if_pos (hmc g hg _)]
  have hWD : ∀ g ∈ Gal (cyc N), IsDiagonalGL (rd (W g)) := fun g hg a c hac => by
    show IsLocalRing.residue (Ol p) ((W g).val a c) = 0
    rw [hWd g hg a c hac, map_zero]
  obtain ⟨k, hk⟩ : ∃ k, (rd X).val i k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (rd X * (rd X)⁻¹).val i i = 1 := by rw [mul_inv_cancel]; simp
    have h2 : ((rd X).val * ((rd X)⁻¹).val) i i = 1 := h1
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun c _ => by rw [hcon c, zero_mul])] at h2
    exact zero_ne_one h2
  obtain ⟨e₀, he₀, hv₀⟩ := F.v0z
  have ha : ∀ q, ab N n u b q ≠ 0 := ab_ne hpar hb
  have hsum := ab_sum hpar b
  have hjrep := J.rep N N (ab N n u b) hN hp hN2 ha hsum
  have hT := c1_mul hjrep.1
  refine ⟨J.th N N (ab N n u b), σ k, hT, fun g hg => ?_, fun x hx c hc => ?_⟩
  · have hx := hmc g hg (σ k)
    have h1 : ((θ ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) = ((J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) := by
      have := hθ 1 (one_pow _) _ hx
      rw [map_one, div_one, map_one, one_pow, mul_one] at this
      exact this
    have h2 : (θ ((σ k)⁻¹ * g * σ k) : Ol p) = (J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) := Subtype.ext h1
    rw [← h2, ← hWa g hg k]
    have h3 : rd (F.V0 g 1) * rd X = rd X * rd (W g) := by
      rw [F.v0R g (Gal_le N n u hg)]
      have := hX g (Gal_le N n u hg)
      show rd (F.R 1 0 g) * _ = _
      rw [this, reductionGL_mul₂, reductionGL_mul₂, show rd X⁻¹ = (rd X)⁻¹ from map_inv _ _]
      group
    have h4 : (rd (F.V0 g 1) * rd X).val i k = (rd X * rd (W g)).val i k := by rw [h3]
    rw [Dgl_mul_apply (Dgl_V F hpar (hp) he hv hg), Dgl_mul_apply' (hWD g hg)] at h4
    have h5 : (Th F i g : kl p) = (rd (F.V0 g 1)).val i i := coe_diagonalEntryUnit₂ (Dgl_V F hpar hp he hv hg) i
    rw [h5]
    have h4' : (rd X).val i k * (rd (F.V0 g 1)).val i i = (rd X).val i k * (rd (W g)).val k k := by
      rw [mul_comm]; exact h4
    exact mul_left_cancel₀ hk h4'
  · have h1 := J.dual N N (ab N n u b) hN hp hN2 ha hsum x hx
    have h2 := J.conj N N (ab N n u b) hN hp hN2 ha hsum c hc x hx
    rw [h2] at h1
    exact h1

theorem Th_weight (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n)
    (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (g : G) (hg : g ∈ Gal (cyc N)) :
    ((Th F i g * Th F i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN3 : 0 < N - 2 := by have := hpar.three; omega
  obtain ⟨T, τ, hT, hres, hw⟩ := Th_key F hpar hp he hv i
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hcg := mem_conj (N := N) hN c hg
  have hx := hmc g hg τ
  have hA := hmc _ hcg τ
  obtain ⟨x, hxd⟩ : ∃ x, x = τ⁻¹ * g * τ := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = τ⁻¹ * (c * g * c⁻¹) * τ := ⟨_, rfl⟩
  rw [← hxd] at hx
  rw [← hAd] at hA
  have hδ : c * τ⁻¹ * c⁻¹ * τ ∈ Gal (cyc N) := by
    have := comm_mem (N := N) hN c τ⁻¹
    rwa [inv_inv] at this
  have hB : T (c * x * c⁻¹) = T A := by
    have h1 : c * x * c⁻¹ = (c * τ⁻¹ * c⁻¹ * τ) * A * (c * τ⁻¹ * c⁻¹ * τ)⁻¹ := by
      rw [hxd, hAd]; group
    rw [h1]
    exact hom_conj hT hδ hA
  have h1 := hw x hx c hc
  rw [hB, hxd, eps_conj, ← hxd] at h1
  have hE : (Ol p).valuation (eps p g) = 1 := by
    refine val_root (Ol p) hN3 rfl ?_
    have h2 := congrArg (Ol p).valuation h1
    rw [map_mul, map_mul, ValuationSubring.valuation_unit, ValuationSubring.valuation_unit, one_mul, one_mul,
      map_one] at h2
    exact h2
  have hEO : eps p g ∈ Ol p := ((Ol p).valuation_le_one_iff _).1 hE.le
  have hr := congrArg (rs p) h1
  rw [residueMap_mul_of_mem (mul_mem (T x : Ol p).2 (T A : Ol p).2) (pow_mem hEO _), residueMap_mul_of_mem (T x : Ol p).2 (T A : Ol p).2,
    residueMap_pow_of_mem hEO, residueMap_one₃, residueMap_coe_eq_residue, residueMap_coe_eq_residue] at hr
  rw [Units.val_mul, hres g hg, hres _ hcg, ← hxd, ← hAd]
  exact hr
end

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M

namespace TraceIdentityAnyRank

theorem pow_val' {M : Type} [Monoid M] {m : ℕ} [NeZero m] {x : M} (hx : x ^ m = 1) (a : ℕ) :
    x ^ ((a : ZMod m)).val = x ^ a := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod a hx]

theorem coe_rootReductionUnit_inv_pow₂ {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) {m : ℕ} (hm : 0 < m) {w : Qb} (hw : w ^ m = 1) (k : ℕ) :
    ((iu j w⁻¹ ^ k : (kl p)ˣ) : kl p) = io j w ^ ((-(k : ZMod m)).val) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hx : io j w ^ m = 1 := by rw [← rootReduction_pow₂ j hm hw, hw, rootReduction_one₂]
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_pow hm.ne'] at hw; exact zero_ne_one hw
  have hinv : w⁻¹ = w ^ (m - 1) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hm, hw]
  have hiw : (w⁻¹) ^ m = 1 := by rw [inv_pow, hw, inv_one]
  have hcast : -(k : ZMod m) = (((m - 1) * k : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, Nat.cast_sub hm, ZMod.natCast_self]
    simp
  rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit₂ j hm hiw, hinv, rootReduction_pow₂ j hm hw, ← pow_mul, hcast, pow_val' hx]

theorem trace_red {n p : ℕ} [Fact p.Prime] (ρ : GL (Fin n) (Ol p)) :
    rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace =
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace := by
  have h1 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace = ((ρ.val.trace : Ol p) : Ql p) := by
    simp only [Matrix.trace]
    exact (map_sum (algebraMap (Ol p) (Ql p)) _ _).symm
  have h2 : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace =
      IsLocalRing.residue (Ol p) ρ.val.trace := by
    simp only [Matrix.trace]
    exact (map_sum (IsLocalRing.residue (Ol p)) _ _).symm
  rw [h1, h2, residueMap_coe_eq_residue]

end TraceIdentityAnyRank

open TraceIdentityAnyRank in
theorem dwork_trace_identity_of_kummer (kum : KummerCoversOfLine) : TraceIdentityAnyRank₂ := by
  intro N n u p _ j J F p0 X0 hpar hp _ hat hgeo
  have c : Ctx F p0 X0 := ⟨hpar, hp, hat, hgeo⟩
  have hN0 := c.N0
  have hodd := hpar.odd
  have h2N : 0 < 2 * N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  obtain ⟨b, hb⟩ := Lc_all c kum hy hy0 hyO hπ hv he
  refine ⟨Th F, fun i => -(e * (u : ZMod N) ^ i.val), fun i => -((b i : ℕ) : ZMod (2 * N)),
    {2, p} ∪ N.primeFactors, fun i => ⟨Th_hom F hpar c.pN he hv i, smooth_diagonalCharAtZero₂ F hpar i, ?_, ?_⟩, ?_⟩
  · exact neg_ne_zero.2 (he.mul ((u_unit hpar).pow _)).ne_zero
  · exact fun c' hc' g hg => Th_weight F hpar c.pN he hv i c' hc' g hg
  intro P φ hP hOff hQ hF s hs hs1
  have h2 : ((2 : ℕ) : Zb) ∉ P := hOff 2 (by simp) Nat.prime_two
  have hpP : (p : Zb) ∉ P := hOff p (by simp) Fact.out
  have hNP : (N : Zb) ∉ P := off_nat hP hN0 fun q hq hd =>
    hOff q (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hN0.ne'⟩)) hq
  obtain ⟨c₀, t₀, ht0, hinv, hne, hmk, hcP, h1P, hzN, hzchr, hyc⟩ := spec_data hodd hP hF hQ h2 hNP hs hs1
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨z, hzd⟩ : ∃ z, z = φ⁻¹ t₀ / t₀ := ⟨_, rfl⟩
  rw [← hzd] at hzN hzchr
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0.ne'] at hzN; exact zero_ne_one hzN
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 t₀
  obtain ⟨g, ho, ht, hd, hπ1⟩ := exists_decomposition_element_over p1 φ⁻¹ z hz0 (by rw [hzd]; field_simp)
  have hg : IsOverCyclotomicGaloisAnyRank N g := ⟨φ⁻¹, hσ, ho, z, hzN, ht⟩
  obtain ⟨X, hX⟩ := F.spec t₀ p1 ht0 hne
  have hX1 := hX g φ⁻¹ (Gm_G0 hpar hg) hd
  rw [hinv] at hX1
  have hyv : p1.O.valuation y = 1 := by
    refine val_root _ h2N hy ?_
    rw [one_sub_alg]
    refine val_pol p1 _ ?_
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    exact sub_ne_zero.2 (Ne.symm hne)
  have hyO1 : y ∈ p1.O := (p1.O.valuation_le_one_iff _).1 hyv.le
  have hy1 : p1.π y ^ (2 * N) = 1 - t₀ ^ N := by
    rw [← pi_pow p1 hyO1, hy, one_sub_alg, (p1.pol _).2]
    simp
  obtain ⟨hc'1, hgy⟩ := kummerCocycle_spec₃ hN0 hy hy0 hg
  have hσy : φ⁻¹ (p1.π y) = ky y g * p1.π y := by
    rw [← hπ1 y hyO1, hgy, pi_mul p1 (constEmbedding_mem_valuationRing p1 _) hyO1, place_residue_constEmbedding]
  have hcchr := hyc _ _ hy1 hσy
  have hL := fun i => hb i g φ⁻¹ z (ky y g) hσ ho hzN ht hgy
  have hNdvd : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] :=
    ((Nat.modEq_iff_dvd' hQ.one_le).2 ((Dvd.intro_left 2 rfl).trans (Q_mod hodd hP hF hQ h2 hNP))).symm
  have hfr := F.frob (cyc N) (c₀ : Qb) 1 P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 φ 1 (TraceIdentityAnyRank.fd_cyc hN0) (K0_le N n u)
    (_root_.natCast_mem _ _) (one_mem _) hP hpP hNP ⟨(c₀ : Zb), 1, algebraicInteger_coe_natCast₂ c₀, algebraicInteger_coe_one₂, hcP, h1P, hmk, map_one _⟩ hF
    one_pos (by rwa [pow_one])
  rw [pow_one, pow_one] at hfr
  have hlhs : rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
      (F.rhob g).val.trace := by
    rw [map_mul, map_pow, map_neg, map_one, ← hfr]
    show rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) _).val.trace = _
    rw [trace_red, hX1]
    show _ = (X.val * (red (F.R (c₀ : Qb) 1) φ⁻¹).val * (X⁻¹).val).trace
    exact (Matrix.trace_units_conj X _).symm
  rw [hlhs]
  have hsum : (F.rhob g).val.trace = ∑ i, (DiagonalMonodromyCharAnyRank F X0 i g : kl p) := by
    have h1 : (F.rhob g).val.trace = (X0⁻¹ * F.rhob g * X0).val.trace :=
      (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (coe_diagonalEntryUnit₂ (Dgl_gm c hg) i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : chr N P (GaloisComparison.qq (cyc N) P) s ^ N = 1 := by rw [← hzchr, inv_pow, hzN, inv_one]
  have hc2 : chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) ^ (2 * N) = 1 := by
    rw [← hcchr, inv_pow, hc'1, inv_one]
  have h1 : ((iu j z ^ (e * (u : ZMod N) ^ i.val).val : (kl p)ˣ) : kl p) =
      io j (chr N P (GaloisComparison.qq (cyc N) P) s) ^ (-(e * (u : ZMod N) ^ i.val)).val := by
    have := coe_rootReductionUnit_inv_pow₂ j hN0 hc1 (e * (u : ZMod N) ^ i.val).val
    have hz' : (chr N P (GaloisComparison.qq (cyc N) P) s)⁻¹ = z := by rw [← hzchr, inv_inv]
    rwa [ZMod.natCast_zmod_val, hz'] at this
  have h2 : ((iu j (ky y g) ^ b i : (kl p)ˣ) : kl p) =
      io j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s)) ^ (-((b i : ℕ) : ZMod (2 * N))).val := by
    have := coe_rootReductionUnit_inv_pow₂ j h2N hc2 (b i)
    have hz' : (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))⁻¹ = ky y g := by rw [← hcchr, inv_inv]
    rwa [hz'] at this
  rw [hL i, Units.val_mul, Units.val_mul, h1, h2]

end DworkFamily.DworkMonodromyAllRanks
end
end
