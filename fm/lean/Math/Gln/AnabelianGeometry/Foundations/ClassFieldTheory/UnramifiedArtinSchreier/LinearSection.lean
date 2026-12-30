import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.PolesAndResidues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

def artinSchreierPairs (p : ℕ) [Fact p.Prime] [CharP N p] (x0 : HPlace k N) : AddSubgroup (N × N) where
  carrier := {q | q.2 ∈ regularOffPlace x0 ∧ x0.1.valuation (q.1 ^ p - q.1 - q.2) < 1}
  zero_mem' := ⟨fun P _ => P.1.zero_mem, by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
  add_mem' := by
    rintro ⟨z, a⟩ ⟨z', a'⟩ ⟨ha, hz⟩ ⟨ha', hz'⟩
    refine ⟨fun P hP => P.1.add_mem _ _ (ha P hP) (ha' P hP), ?_⟩
    have e : (z + z') ^ p - (z + z') - (a + a') = (z ^ p - z - a) + (z' ^ p - z' - a') := by
      rw [add_pow_char]; ring
    simp only [Prod.fst_add, Prod.snd_add]
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hz hz')
  neg_mem' := by
    rintro ⟨z, a⟩ ⟨ha, hz⟩
    refine ⟨fun P hP => P.1.neg_mem _ (ha P hP), ?_⟩
    have e : (-z) ^ p - (-z) - (-a) = -(z ^ p - z - a) := by
      rw [neg_pow, neg_one_pow_char]; ring
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [e, Valuation.map_neg]
    exact hz


theorem exists_additive_section_of_zmod_module {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B] (f : A →+ B) (hf : Function.Surjective f) :
    ∃ g : B →+ A, ∀ y, f (g y) = y := by
  let b := Module.Basis.ofVectorSpace (ZMod p) B
  choose s hs using hf
  let g : B →ₗ[ZMod p] A := b.constr (ZMod p) (fun i => s (b i))
  have hgc : (f.toZModLinearMap p).comp g = LinearMap.id :=
    b.ext fun i => by simp [g, hs]
  exact ⟨g.toAddMonoidHom, fun y => LinearMap.congr_fun hgc y⟩

theorem p1V_of (hTr : CohomologyClassZeroIff) : P1V := by
  intro p k N _ _ _ hp hk hch hF x0 hdeg T hT hfin
  have : Fact p.Prime := ⟨hp⟩
  have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
  have hp2 : 2 ≤ p := hp.two_le
  have htr := hTr k N hF x0
  have hcA : ∀ c : k, algebraMap k N c ∈ regularOffPlace x0 := fun c P _ => P.2.1 c
  have hreg : ∀ z : N, z ∈ x0.1 →
      (Submodule.Quotient.mk z : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) = 0 := by
    intro z hz
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one x0 hdeg z hz
    exact (htr z).2 ⟨algebraMap k N c, z - algebraMap k N c, hcA c, hc, by ring⟩
  set Zs := artinSchreierPairs p x0 with hZsdef
  let mkq : N →+ DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1) :=
    (Submodule.mkQ (riemannRochAddLocalSubmodule k ({x0} : Set (HPlace k N)) (-(placeMultipleDivisor x0 1)))).toAddMonoidHom
  let π : Zs →+ DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1) :=
    mkq.comp ((AddMonoidHom.fst N N).comp Zs.subtype)
  set Fx := (T - AddMonoidHom.id _).ker with hFx
  have hmemF : ∀ ξ, ξ ∈ Fx ↔ T ξ = ξ := fun ξ => by
    rw [hFx, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]
  have hπF : ∀ q : Zs, π q ∈ Fx := by
    intro q
    rw [hmemF]
    show T (Submodule.Quotient.mk q.1.1) = Submodule.Quotient.mk q.1.1
    rw [hT, one_mul]
    have h0 := (htr (q.1.1 ^ p - q.1.1)).2 ⟨q.1.2, q.1.1 ^ p - q.1.1 - q.1.2, q.2.1, q.2.2, by ring⟩
    rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
    exact h0
  let π' : Zs →+ Fx := π.codRestrict Fx hπF
  have hπ' : ∀ q, (π' q : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) =
      Submodule.Quotient.mk q.1.1 := fun q => rfl
  have hsurj : Function.Surjective π' := by
    rintro ⟨ξ, hξ⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    rw [hmemF, hT, one_mul] at hξ
    have h0 : (Submodule.Quotient.mk (z ^ p - z) : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) = 0 := by
      rw [Submodule.Quotient.mk_sub, hξ, sub_self]
    obtain ⟨a, b, ha, hb, hab⟩ := (htr _).1 h0
    refine ⟨⟨(z, a), ha, ?_⟩, Subtype.ext rfl⟩
    show x0.1.valuation (z ^ p - z - a) < 1
    rw [hab]; simpa using hb
  have hZ : ∀ x : Zs, p • x = 0 := by
    intro x
    apply Subtype.ext
    ext <;> simp [nsmul_eq_mul, CharP.cast_eq_zero]
  have hX : ∀ x : Fx, p • x = 0 := by
    intro x
    apply Subtype.ext
    show p • (x : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) = 0
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg'⟩ := @exists_additive_section_of_zmod_module p _ Zs Fx _ _ (AddCommMonoid.zmodModule hZ)
    (AddCommMonoid.zmodModule hX) π' hsurj
  let h : Fx →+ N := (AddMonoidHom.snd N N).comp (Zs.subtype.comp g)
  have hh : ∀ ξ, h ξ = (g ξ).1.2 := fun ξ => rfl
  have hz : ∀ ξ : Fx, (Submodule.Quotient.mk (g ξ).1.1 : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) = ξ := by
    intro ξ
    rw [← hπ', hg']
  have hinj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hq := (g ξ).2.2
    rw [← hh, hξ, sub_zero] at hq
    have hm := hreg _ (mem_valuationSubring_of_artinSchreier_lt_one x0.1 p hp2 _ hq)
    rw [hz] at hm
    exact Subtype.ext hm
  have : Finite Fx := by
    have e : {ξ // T ξ = ξ} ≃ Fx := Equiv.subtypeEquivRight (fun ξ => (hmemF ξ).symm)
    exact Finite.of_equiv _ e
  refine ⟨h.range, ?_, ?_, ?_, ?_⟩
  · rw [AddMonoidHom.coe_range]; exact Set.finite_range h
  · rw [Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv.symm]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ξ => hmemF ξ))
  · rintro a ⟨ξ, rfl⟩ y hy
    have hyA : y ∈ regularOffPlace x0 := fun P hP => mem_valuationSubring_of_artinSchreier_mem P.1 p hp2 y (by rw [hy, hh]; exact (g ξ).2.1 P hP)
    have hu : x0.1.valuation (((g ξ).1.1 - y) ^ p - ((g ξ).1.1 - y)) < 1 := by
      have e : ((g ξ).1.1 - y) ^ p - ((g ξ).1.1 - y) = (g ξ).1.1 ^ p - (g ξ).1.1 - (g ξ).1.2 := by
        rw [sub_pow_char, ← hh, ← hy]; ring
      rw [e]; exact (g ξ).2.2
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one x0 hdeg _ (mem_valuationSubring_of_artinSchreier_lt_one x0.1 p hp2 _ hu)
    have hm := (htr (g ξ).1.1).2 ⟨y + algebraMap k N c, (g ξ).1.1 - y - algebraMap k N c,
      fun P hP => P.1.add_mem _ _ (hyA P hP) (hcA c P hP), hc, by ring⟩
    rw [hz] at hm
    have hξ0 : ξ = 0 := Subtype.ext hm
    rw [hξ0, map_zero]
  · rintro a ⟨ξ, rfl⟩ Q
    by_cases hQ : Q = x0
    · subst hQ
      refine ⟨(g ξ).1.1, (Q.1.valuation_le_one_iff _).1 ?_⟩
      have e : h ξ - ((g ξ).1.1 ^ p - (g ξ).1.1) = -((g ξ).1.1 ^ p - (g ξ).1.1 - (g ξ).1.2) := by
        rw [hh]; ring
      rw [e, Valuation.map_neg]
      exact (g ξ).2.2.le
    · refine ⟨0, ?_⟩
      rw [zero_pow (by omega), sub_zero, sub_zero, hh]
      exact (g ξ).2.1 Q hQ

end FunctionFieldLFunctionRoots
end G
end PadicSections
