import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.InertiaSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

namespace PadicSections.G.ValuationActionOrbits

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace Polynomial

variable {K : Type} [Field K]

theorem mem_act (g : GK K) (u : ClosureValuationSubring K) (x : Cl K) : x ∈ act g u ↔ g⁻¹ x ∈ u := by
  unfold act; rw [ValuationSubring.mem_comap]; rfl

theorem act_mul (a b : GK K) (u : ClosureValuationSubring K) : act (a * b) u = act a (act b u) := by
  ext x; simp only [mem_act, mul_inv_rev, AlgEquiv.mul_apply]

theorem act_one (u : ClosureValuationSubring K) : act (1 : GK K) u = u := by
  ext x; simp [mem_act]

theorem below_act (g : GK K) (u : ClosureValuationSubring K) : below (act g u) = below u := by
  ext x; unfold below
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_act, AlgEquiv.commutes]

theorem act_of_stab {g : GK K} {u : ClosureValuationSubring K} (h : ∀ a, g a ∈ u ↔ a ∈ u) : act g u = u := by
  ext x; rw [mem_act, ← h (g⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

theorem act_top (g : GK K) : act g (⊤ : ClosureValuationSubring K) = ⊤ := by
  ext x; simp [mem_act]

theorem act_ne_top (g : GK K) {s : ClosureValuationSubring K} (hs : s ≠ ⊤) : act g s ≠ ⊤ := by
  intro h; apply hs
  rw [← act_one s, ← inv_mul_cancel g, act_mul, h, act_top]

theorem below_ne_top {s : ClosureValuationSubring K} (hs : s ≠ ⊤) : below s ≠ ⊤ := by
  intro h
  have hb : below s = below (⊤ : ClosureValuationSubring K) := by
    rw [h]; ext x; simp [below]
  obtain ⟨g, hg⟩ := PadicSections.G.InfinitelyManyPlacesLemmas.conj s ⊤ hb
  exact act_ne_top g hs hg

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem res_le {g : GK K} {s : ClosureValuationSubring K} {n : ℕ} (hg : Fr p g s n)
    [Finite (IsLocalRing.ResidueField (below s))] :
    Nat.card (IsLocalRing.ResidueField (below s)) ≤ p ^ n := by
  classical
  have hp : p.Prime := Fact.out
  let R := IsLocalRing.ResidueField (below s)
  haveI : Fintype R := Fintype.ofFinite R
  have hq : 1 < p ^ n := Nat.one_lt_pow (by have := hg.1; omega) hp.one_lt
  have hfix : ∀ r : R, r ^ (p ^ n) = r := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    refine ((below s).valuation_lt_one_iff _).2 ?_
    have hA : algebraMap K (Cl K) (a : K) ∈ s := a.2
    have h1 := hg.2.2 _ hA
    rw [AlgEquiv.commutes] at h1
    have e : ((a ^ (p ^ n) - a : below s) : K) = -((a : K) - (a : K) ^ (p ^ n)) := by
      push_cast; ring
    rw [e, Valuation.map_neg]
    have := (PadicSections.G.comap_valuation_lt_one_iff_map (algebraMap K (Cl K)) s ((a : K) - (a : K) ^ (p ^ n))).2
    exact this (by simpa [map_sub, map_pow] using h1)
  have hne := FiniteField.X_pow_card_sub_X_ne_zero R hq
  have hroot : ∀ r : R, r ∈ ((X ^ (p ^ n) - X : R[X]).roots) := fun r => by
    rw [mem_roots hne]; simp [IsRoot, hfix r]
  calc Nat.card R = Fintype.card R := Nat.card_eq_fintype_card
    _ = (Finset.univ : Finset R).card := rfl
    _ ≤ ((X ^ (p ^ n) - X : R[X]).roots).toFinset.card :=
        Finset.card_le_card fun r _ => Multiset.mem_toFinset.2 (hroot r)
    _ ≤ Multiset.card ((X ^ (p ^ n) - X : R[X]).roots) := Multiset.toFinset_card_le _
    _ ≤ (X ^ (p ^ n) - X : R[X]).natDegree := Polynomial.card_roots' _
    _ = p ^ n := FiniteField.X_pow_card_sub_X_natDegree_eq R hq

theorem fin_orbits {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (H : Subgroup (GK K)) (hO : IsOpenGaloisSubgroup₂ H) (n : ℕ) :
    {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite := by
  classical
  set T := {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n} with hT
  obtain ⟨C, hC⟩ := PadicSections.G.exists_ncard_places_deg_eq_le hK
  have hSn : {v : B.HPlace ka K | v.deg ≤ p ^ n}.Finite := by
    have : {v : B.HPlace ka K | v.deg ≤ p ^ n} = ⋃ i ∈ Finset.range (p ^ n + 1), {v | v.deg = i} := by
      ext v; simp
    rw [this]
    exact Set.Finite.biUnion (Finset.finite_toSet _) (fun i _ => (hC i).1)
  let f : PlaceOrbitQuotient H → ValuationSubring K := fun o => below o.out
  have hka : 1 < Nat.card ka := Finite.one_lt_card
  have hfT : (f '' T).Finite := by
    refine (hSn.image (fun v : B.HPlace ka K => v.1)).subset ?_
    rintro x ⟨o, ⟨hs, hd⟩, rfl⟩
    haveI := PadicSections.G.finite_residueField_below hK o.out hs
    have hex := ex_fr (p := p) H hO o.out
    obtain ⟨-, -, hF⟩ := frobeniusDegree_spec H o.out hex
    rw [hd] at hF
    let V : B.HPlace ka K := ⟨below o.out, fun c => PadicSections.G.algebraMap_finite_mem_below o.out c, below_ne_top hs⟩
    refine ⟨V, ?_, rfl⟩
    have h1 := res_le hF
    have h2 : Nat.card (IsLocalRing.ResidueField V.1) = Nat.card ka ^ V.deg :=
      ((PadicSections.G.FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 V).2
    have h3 : Nat.card ka ^ V.deg ≤ p ^ n := h2 ▸ h1
    have h4 : V.deg < 2 ^ V.deg := Nat.lt_two_pow_self
    have h5 : 2 ^ V.deg ≤ Nat.card ka ^ V.deg := Nat.pow_le_pow_left hka _
    show V.deg ≤ p ^ n
    omega
  haveI := fin_index H hO
  set N := H.normalCore
  haveI : Finite (GK K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let rep : ValuationSubring K → ClosureValuationSubring K := fun x =>
    if h : ∃ o ∈ T, f o = x then (Classical.choose h).out else ⊤
  refine (hfT.biUnion fun x _ => Set.finite_range
    (fun c : GK K ⧸ N => (Quot.mk _ (act c.out (rep x)) : PlaceOrbitQuotient H))).subset ?_
  intro o ho
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨f o, ⟨o, ho, rfl⟩, ?_⟩
  have hx : ∃ o' ∈ T, f o' = f o := ⟨o, ho, rfl⟩
  have hrep : rep (f o) = (Classical.choose hx).out := dif_pos hx
  have hb : below (rep (f o)) = below o.out := by
    rw [hrep]; exact (Classical.choose_spec hx).2
  obtain ⟨g, hg⟩ := PadicSections.G.InfinitelyManyPlacesLemmas.conj _ _ hb
  refine ⟨(g : GK K ⧸ N), ?_⟩
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hm]
  have hmem : g * m⁻¹ * g⁻¹ ∈ H :=
    H.normalCore_le ((Subgroup.normalCore_normal H).conj_mem _ (N.inv_mem m.2) g)
  calc (Quot.mk _ (act (g * m) (rep (f o))) : PlaceOrbitQuotient H) = Quot.mk _ (act g (rep (f o))) := by
        apply Quot.sound
        refine ⟨g * m⁻¹ * g⁻¹, hmem, ?_⟩
        rw [← act_mul]; congr 1; simp [mul_assoc]
    _ = o := by rw [hg]; exact Quot.out_eq o

end PadicSections.G.ValuationActionOrbits
