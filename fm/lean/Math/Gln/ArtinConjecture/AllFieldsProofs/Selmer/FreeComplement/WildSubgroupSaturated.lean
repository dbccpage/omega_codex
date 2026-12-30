import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.WildClassSaturation
open ArtinAllFields ArtinAllFields.EF ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

def wildCl (S : F.Lev) : Subgroup S.LevelClassGroup :=
  Subgroup.closure (⋃ (v : F.Prime) (_ : Wild v), (S.toCl : F.G → S.LevelClassGroup) '' (Dec v : Set F.G))

theorem torsion_wild (hF : F.F1) {S : F.Lev} (hS : S.L1) (hd : S.IsDeep) {c : S.LevelClassGroup} (o : IsOfFinOrder c) :
    c ∈ wildCl S :=
  MC.FlagPathCongruence.torsion_le hF hS hd (U := wildCl S)
    (fun v w g hg => Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨v, w, g, hg.1, rfl⟩)) o

def shallow (S : F.Lev) : Subgroup S.H where
  carrier := {w | ∀ u : S.primes, u.1.place.IsDeep F.G → S.proj u w = 1}
  mul_mem' := fun {a b} ha hb u d => by rw [map_mul, ha u d, hb u d, one_mul]
  one_mem' := fun u _ => map_one _
  inv_mem' := fun {a} ha u d => by rw [map_inv, ha u d, inv_one]

theorem wildCl_le (S : F.Lev) : wildCl S ≤ (shallow S).map S.art.toMonoidHom := by
  refine (Subgroup.closure_le _).2 fun x hx => ?_
  obtain ⟨v, hv, g, hg, rfl⟩ := Set.mem_iUnion₂.1 hx
  have hm : v.place ∈ S := S.isLevel.pPlaces_subset hv
  refine ⟨S.loc v.place g, fun u d => ?_, S.artin_loc hm g hg⟩
  rw [S.loc_place]
  exact S.proj_incl_of_ne (fun e => d.1.not_mem_pPlaces (by subst e; exact hv)) _

open ArtinSoluble.CA in
theorem map_le {S : F.Lev} (hd : S.IsDeep) : (shallow S).map S.art.toMonoidHom ≤ wildCl S := by
  rintro _ ⟨w, hw, rfl⟩
  show S.art w ∈ wildCl S
  rw [← S.prod_incl_proj w, map_prod]
  refine prod_mem fun v _ => ?_
  obtain wv | d := hd _ (S.mem_primes.1 v.2)
  · obtain ⟨g, hg, e⟩ : ∃ g ∈ Dec v.1, cl v.1.D .univ g = S.proj v w :=
      let ⟨x, e⟩ := toCl_surjective _ _ (S.proj v w); ⟨⟨x, x.2.2⟩, x.2.1, (cl_coe x).trans e⟩
    rw [← e, ← S.loc_place, S.artin_loc (S.mem_primes.1 v.2) g hg]
    exact Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨v.1, wv, g, hg, rfl⟩)
  · rw [hw v d, map_one, map_one]; exact one_mem _

theorem wildCl_sat {S : F.Lev} (hfull : S.Full) (hd : S.IsDeep) {c : S.LevelClassGroup} (hc : c ^ p ∈ wildCl S) :
    c ∈ wildCl S := by
  rw [le_antisymm (wildCl_le S) (map_le hd)] at hc ⊢
  obtain ⟨w, hw, ew⟩ := hc
  obtain ⟨h, rfl⟩ := BaseChange₃.UnitsAndCharacters.surj_of_full hfull c
  have ew' : S.art w = S.art h ^ p := ew
  have ha : h ^ p * w⁻¹ ∈ S.U := by
    show S.art (h ^ p * w⁻¹) = 1
    rw [map_mul, map_inv, map_pow, ew', mul_inv_cancel]
  have hdp : ∀ v : S.primes, v.1.place.IsDeep F.G → ∃ y, y ^ p ^ 1 = S.proj v (h ^ p * w⁻¹) :=
    fun v d => ⟨S.proj v h, by rw [map_mul, map_inv, map_pow, hw v d, inv_one, mul_one, pow_one]⟩
  obtain ⟨t, ht, b, hb, e⟩ := BaseChange₃.UnitsAndCharacters.exists_pow_deep hfull 1 ha hdp
  have hb' : S.art b = 1 := hb
  refine ⟨h * b⁻¹, fun v d => ?_, ?_⟩
  · apply BaseChange₃.UnitsAndCharacters.free_deep d
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, ?_⟩
    have e' := congrArg (S.proj v) e
    rw [map_mul, map_inv, map_pow, hw v d, inv_one, mul_one, map_mul, BaseChange₃.UnitsAndCharacters.proj_deep ht d, one_mul,
      pow_one, map_pow] at e'
    rw [map_mul, map_inv, mul_pow, inv_pow, e', mul_inv_cancel]
  · show S.art (h * b⁻¹) = S.art h
    rw [map_mul, map_inv, hb', inv_one, mul_one]

end ThetaMeasures.WildClassSaturation
