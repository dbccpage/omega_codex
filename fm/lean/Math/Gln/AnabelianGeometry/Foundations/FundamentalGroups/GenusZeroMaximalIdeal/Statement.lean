import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable (K : Type) [Field K]

structure In where
  U : Type
  pl : U → ValuationSubring (Cl K)
  placeInjective₂ : Function.Injective pl
  act : GK K → U → U
  place_act : ∀ g u, pl (act g u) = HE.act g (pl u)
  act_one : ∀ u, act 1 u = u
  act_mul : ∀ g h u, act (g * h) u = act g (act h u)
  DF : ℕ → Subring (U → Cl K)

variable {K}

namespace In

variable (I : In K)

def AAu (P : I.U → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u, below (I.pl u) ∉ S → P u

def HoldsOverFinitelyManyPlaces (P : I.U → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u, P u → below (I.pl u) ∈ S

def PlacesUnbounded : Prop := ¬ I.AAu (fun _ => False)

def O2 : Prop :=
  ∀ m, ∀ ta ∈ I.DF m, I.AAu (fun u => ta u = 0) ∨ I.HoldsOverFinitelyManyPlaces (fun u => ta u = 0)

def tr (g : GK K) (ta : I.U → Cl K) : I.U → Cl K := fun u => g (ta (I.act g⁻¹ u))

def O3 : Prop :=
  Monotone I.DF ∧ (∀ m, ∀ ta ∈ I.DF m, (fun u => (ta u)⁻¹) ∈ I.DF m) ∧
    ∀ m (g : GK K), ∀ ta ∈ I.DF m, I.tr g ta ∈ I.DF m

def UnionSubring : Subring (I.U → Cl K) := ⨆ m, I.DF m

def mm : Ideal I.UnionSubring where
  carrier := {ta | I.AAu (fun u => (ta : I.U → Cl K) u = 0)}
  add_mem' := by
    rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
    refine ⟨S ∪ T, hS.union hT, fun u hu => ?_⟩
    simp only [Set.mem_union, not_or] at hu
    simp [ha u hu.1, hb u hu.2]
  zero_mem' := ⟨∅, Set.finite_empty, fun u _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨S, hS, ha⟩
    exact ⟨S, hS, fun u hu => by simp [ha u hu]⟩

theorem mem_unionSubring (h3 : I.O3) {ta : I.U → Cl K} : ta ∈ I.UnionSubring ↔ ∃ m, ta ∈ I.DF m :=
  Subring.mem_iSup_of_directed h3.1.directed_le

theorem isMaximal_unionIdeal_of_placesUnbounded (hU : I.PlacesUnbounded) (h2 : I.O2) (h3 : I.O3) : I.mm.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, h⟩
    exact hU ⟨S, hS, fun u hu => one_ne_zero (h u hu)⟩
  · intro J x hle hx hxJ
    obtain ⟨m, hm⟩ := (I.mem_unionSubring h3).1 x.2
    rcases h2 m _ hm with h0 | ⟨S, hS, hfin⟩
    · exact absurd h0 hx
    have hinv : (fun u => ((x : I.U → Cl K) u)⁻¹) ∈ I.UnionSubring :=
      (I.mem_unionSubring h3).2 ⟨m, h3.2.1 m _ hm⟩
    set y : I.UnionSubring := ⟨_, hinv⟩
    have hd : x * y - 1 ∈ I.mm := by
      refine ⟨S, hS, fun u hu => ?_⟩
      have hne : (x : I.U → Cl K) u ≠ 0 := fun h0 => hu (hfin u h0)
      change (x : I.U → Cl K) u * ((x : I.U → Cl K) u)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hne, sub_self]
    have h1 : (1 : I.UnionSubring) = x * y - (x * y - 1) := by ring
    rw [h1]
    exact J.sub_mem (J.mul_mem_right y hxJ) (hle hd)

abbrev UnionResidueField : Type := I.UnionSubring ⧸ I.mm

def residueFieldStructure (h : I.mm.IsMaximal) : Field I.UnionResidueField :=
  @Ideal.Quotient.field _ _ I.mm h

def O4 (l : ℕ) : Prop :=
  ∀ b : ℕ, ∃ m, ∃ ze ∈ I.DF m, ∀ u, IsPrimitiveRoot (ze u) (l ^ b)

theorem prim_roots (l : ℕ) (hU : I.PlacesUnbounded) (h3 : I.O3) (h4 : I.O4 l) (b : ℕ) :
    ∃ z : I.UnionResidueField, IsPrimitiveRoot z (l ^ b) := by
  obtain ⟨m, ze, hze, hp⟩ := h4 b
  have hmem : ze ∈ I.UnionSubring := (I.mem_unionSubring h3).2 ⟨m, hze⟩
  refine ⟨Ideal.Quotient.mk I.mm ⟨ze, hmem⟩, ?_, ?_⟩
  · rw [← map_pow, ← map_one (Ideal.Quotient.mk I.mm)]
    congr 1
    apply Subtype.ext
    funext u
    simpa using (hp u).pow_eq_one
  · intro j hj
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I.mm), Ideal.Quotient.eq] at hj
    obtain ⟨S, hS, hz⟩ := hj
    by_contra hnd
    exact hU ⟨S, hS, fun u hu => hnd ((hp u).dvd_of_pow_eq_one j (by
      have := hz u hu
      simpa [sub_eq_zero] using this))⟩

def Consts (p : ℕ) : Prop := ∀ m, ∀ ta ∈ I.DF m, ∀ u, ta u ∈ kSet (K := K) p

def IsFixingGaloisTower (l : ℕ) (Km : ℕ → IntermediateField K (Cl K)) : Prop :=
  Monotone Km ∧ (∀ m, FiniteDimensional K (Km m) ∧ IsGalois K (Km m)) ∧
    (∃ z ∈ Km 0, IsPrimitiveRoot z (if l = 2 then 4 else l)) ∧
    ∀ m, ∀ g ∈ (Km m).fixingSubgroup, ∀ ta ∈ I.DF m,
      I.tr (g : GK K) ta = ta

def OCount (h : I.mm.IsMaximal) : Prop :=
  letI := I.residueFieldStructure h
  Countable I.UnionResidueField ∧ ∃ s : Finset I.UnionResidueField, ∀ x : I.UnionResidueField, ∃ P : Polynomial I.UnionResidueField, P ≠ 0 ∧
    (∀ i, P.coeff i ∈ Subfield.closure (s : Set I.UnionResidueField)) ∧ P.eval x = 0

def FramedPlacesDatum (p l : ℕ) (Km : ℕ → IntermediateField K (Cl K)) (h : I.mm.IsMaximal) : Prop :=
  letI := I.residueFieldStructure h
  ∃ (D : HE.Datum K) (e : D.Om ≃+* I.UnionResidueField), D.PL = Set.range I.pl ∧ OmAx l D ∧ EvAx p D ∧
    (∃ f : ℕ → ℕ, Monotone f ∧ (∀ m, D.Km m = Km (f m)) ∧
      ∀ m, ∀ x ∈ D.Omm m, ∃ ta ∈ I.DF (f m), ∃ hta : ta ∈ I.UnionSubring,
        Ideal.Quotient.mk I.mm ⟨ta, hta⟩ = e x) ∧
    (∀ i (x : D.Om), x ∈ D.R i → ∀ ta : I.UnionSubring, Ideal.Quotient.mk I.mm ta = e x →
      I.AAu (fun u => D.ev i (I.pl u) x = (ta : I.U → Cl K) u)) ∧
    ∀ (g : GK K) (x : D.Om) (ta : I.UnionSubring), Ideal.Quotient.mk I.mm ta = e x →
      ∃ ta' : I.UnionSubring, (ta' : I.U → Cl K) = I.tr g ta ∧ Ideal.Quotient.mk I.mm ta' = e (g • x)

def O6 (p l : ℕ) : Prop :=
  I.PlacesUnbounded → I.O2 → I.O3 → I.O4 l → I.Consts p →
    ∀ Km, I.IsFixingGaloisTower l Km → ∀ h : I.mm.IsMaximal, I.OCount h → I.FramedPlacesDatum p l Km h

theorem block (p l : ℕ) (Km : ℕ → IntermediateField K (Cl K)) (hU : I.PlacesUnbounded) (h2 : I.O2)
    (h3 : I.O3) (h4 : I.O4 l) (hc : I.Consts p) (hk : I.IsFixingGaloisTower l Km)
    (hcount : ∀ h : I.mm.IsMaximal, I.OCount h) (h6 : I.O6 p l) :
    ∃ h : I.mm.IsMaximal, I.FramedPlacesDatum p l Km h :=
  ⟨I.isMaximal_unionIdeal_of_placesUnbounded hU h2 h3, h6 hU h2 h3 h4 hc Km hk _ (hcount _)⟩

end In

end

end GenusZeroMaximalIdealLemmas
end G
end PadicSections
