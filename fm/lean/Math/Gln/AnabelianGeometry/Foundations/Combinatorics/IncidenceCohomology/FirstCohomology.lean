import Gln.AnabelianGeometry.Foundations.Combinatorics.IncidenceCohomology.CoboundaryRange

namespace PadicSections
namespace G

theorem finsum_card_sub_one_eq_card_sub_card {V Cl E : Type} (pi : E → V × Cl) (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite)
    (hne : ∀ c : Cl, ∃ e, (pi e).2 = c) [Fintype (nontrivialClasses pi)] :
    (∑ᶠ c : Cl, ((Nat.card {e // (pi e).2 = c} : ℤ) - 1)) =
      (Nat.card (NontrivialClassElement pi) : ℤ) - Nat.card (nontrivialClasses pi) := by
  rw [finsum_eq_sum_of_support_subset (s := (Finset.univ : Finset (nontrivialClasses pi)).map
    (Function.Embedding.subtype _)) _ ?sup, Finset.sum_map]
  case sup =>
    intro c hc
    by_cases hb : c ∈ nontrivialClasses pi
    · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨c, hb⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      apply hc
      have : Finite {e // (pi e).2 = c} := (hfin c).to_subtype
      obtain ⟨e, he⟩ := hne c
      have : Nonempty {e // (pi e).2 = c} := ⟨⟨e, he⟩⟩
      have h0 := Nat.card_pos (α := {e // (pi e).2 = c})
      have h1 : Nat.card {e // (pi e).2 = c} ≤ 1 := not_lt.mp hb
      have h2 : Nat.card {e // (pi e).2 = c} = 1 := by omega
      simp [h2]
  have hf : ∀ a : nontrivialClasses pi, Finite {e // (pi e).2 = a.1} := fun a => (hfin a.1).to_subtype
  let eqv : NontrivialClassElement pi ≃ Σ a : nontrivialClasses pi, {e // (pi e).2 = a.1} :=
    { toFun := fun e => ⟨⟨(pi e.1).2, e.2⟩, ⟨e.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
      left_inv := fun e => rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨e, he⟩⟩
        obtain rfl : (pi e).2 = c := he
        rfl }
  rw [Nat.card_congr eqv, Nat.card_sigma, Finset.sum_sub_distrib, Nat.card_eq_fintype_card (α := nontrivialClasses pi)]
  simp

theorem incidenceKerCoker_holds : IncidenceKerCoker := by
  intro l _ V Cl E _ _ pi hcl hB hc
  have hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite := fun c => (hcl c).1
  have hne : ∀ c : Cl, ∃ e, (pi e).2 = c := fun c => by
    obtain ⟨e, he⟩ := (hcl c).2
    exact ⟨e, he⟩
  have hB' : (nontrivialClasses pi).Finite := hB
  haveI := finite_nontrivialClassElement hfin hB'
  haveI : Finite (nontrivialClasses pi) := hB'.to_subtype
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (nontrivialClasses pi)
  letI := Fintype.ofFinite (NontrivialClassElement pi)
  let eqv := cokerEquivNontrivialClasses l hfin hne
  refine ⟨incidenceDifferenceMap_eq_zero_iff l pi hne hc, Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq]
  have h1 := (LinearMap.range (incidenceDifferenceMap l (nontrivialClassIncidence pi))).finrank_quotient_add_finrank
  have h2 := LinearMap.finrank_range_add_finrank_ker (incidenceDifferenceMap l (nontrivialClassIncidence pi))
  let g : ZMod l →ₗ[ZMod l] (V → ZMod l) × (nontrivialClasses pi → ZMod l) :=
    LinearMap.prod (LinearMap.pi fun _ => LinearMap.id) (LinearMap.pi fun _ => LinearMap.id)
  have hker : LinearMap.ker (incidenceDifferenceMap l (nontrivialClassIncidence pi)) = LinearMap.range g := by
    ext x
    rw [LinearMap.mem_ker, incidenceDifferenceMap_eq_zero_iff l _ exists_nontrivialClassIncidence_snd_eq (incidenceConnected_nontrivialClassIncidence hfin hc)]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  have ginj : Function.Injective g := by
    intro a b h
    obtain ⟨v⟩ := ‹Nonempty V›
    exact congrFun (congrArg Prod.fst h) v
  have h3 : Module.finrank (ZMod l) (LinearMap.ker (incidenceDifferenceMap l (nontrivialClassIncidence pi))) = 1 := by
    rw [hker, LinearMap.finrank_range_of_inj ginj, Module.finrank_self]
  have h4 : Module.finrank (ZMod l) ((V → ZMod l) × (nontrivialClasses pi → ZMod l)) =
      Nat.card V + Nat.card (nontrivialClasses pi) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h5 : Module.finrank (ZMod l) (NontrivialClassElement pi → ZMod l) = Nat.card (NontrivialClassElement pi) := by
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  rw [finsum_card_sub_one_eq_card_sub_card pi hfin hne]
  omega

end G
end PadicSections
