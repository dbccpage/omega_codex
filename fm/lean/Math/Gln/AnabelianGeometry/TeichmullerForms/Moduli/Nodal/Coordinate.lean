import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero MulAction Series Polynomial Point

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}

theorem IsNonconstant.isUnit {x : E} (hx : IsNonconstant k x) : IsUnit x := by
  simpa using hx.isUnit_aeval X_ne_zero

theorem Point.IsExpansion.unique {P : Point k E} {x : E} (hu : IsUnit x) (hP : P.valuation x = exp 1)
    {ψ φ : E →+* LaurentSeries k} (H : P.IsExpansion ψ) (hψ : ψ x = HahnSeries.single (-1) 1)
    (hk : ∀ a, φ (algebraMap k E a) = HahnSeries.C a) (hx : φ x = HahnSeries.single (-1) 1)
    (hφ : ∀ f ∈ P.stalk 0, ∀ l < 0, (φ f).coeff l = 0) (f : E) : ψ f = φ f := by
  have key (N : ℕ) : ∀ f ∈ P.stalk 0, ∀ l < (N : ℤ), (ψ f).coeff l = (φ f).coeff l := by
    induction N with
    | zero => exact fun f hf l hl => ((H.mem_stalk f 0).1 hf l hl).trans (hφ f hf l hl).symm
    | succ N ih =>
      intro f hf l hl
      simpa [hψ, hx, hk, H.const, HahnSeries.coeff_mul_single] using
        ih _ (Point.mul_mem (sub_eval_mem hf) hP.le) (l - 1) (by omega)
  obtain ⟨m, hm⟩ := P.exists_mem_stalk f
  obtain ⟨f, rfl⟩ := exists_eq_mul_left_of_dvd ((hu.pow m).dvd (a := f))
  rw [mul_mem_iff (valuation_pow hP m), mul_one, sub_self] at hm
  rw [map_mul, map_mul, map_pow, map_pow, hψ, hx]
  exact congrArg (· * _) (HahnSeries.ext (funext fun l => key (l.toNat + 1) f hm l (by omega)))

namespace Coordinate

theorem exists_pole_eq {x : E} (hx : IsNonconstant k x) (hG : ∀ γ : G, γ • x = x)
    (p : G × Fin n ↪ Point k E) (hp : ∀ (γ : G) i, γ • p i = p (γ * i.1, i.2))
    (h₁ : ∀ i, (p i).valuation x = exp 1) (h₂ : ∀ P : Point k E, x ∉ P.stalk 0 → ∃ i, p i = P) :
    ∃ j : Coordinate k G n E, j.x = x ∧ j.pole = p := by
  have (i : G × Fin n) : ∃ φ, (p i).IsExpansion φ ∧ φ x = HahnSeries.single (-1) 1 := by
    obtain ⟨φ, a, b, c⟩ := (p i).place.exists_expansion (t := ((p i).component.restrict x)⁻¹)
      (by rw [Place.ord_inv, Place.ord, ← valuation_apply, h₁]; rfl)
    rw [map_inv₀, inv_eq_iff_eq_inv] at b
    exact ⟨_, isExpansion_comp a c, by simpa using b⟩
  choose φ hφ hφx using this
  let e : E →ₐ[k] Series G n k := ⟨Series.mk.toRingHom.comp (RingHom.pi φ), fun a => ext_sheet fun i => (hφ i).const a⟩
  refine ⟨⟨x, e, p, (injective_iff_map_eq_zero e).2 fun f hf => ?_, ext_sheet hφx, fun γ f => ext_sheet fun i => ?_,
    fun i => (hφ i).mem_stalk, h₂⟩, rfl, rfl⟩
  · refine IsFunctionRing.eq_zero (k := k) f fun c => ?_
    obtain ⟨v, hv⟩ := hx.exists_pole c
    obtain ⟨i, hi⟩ := h₂ _ hv
    exact restrict_eq_zero (P := ⟨c, v⟩) fun m => hi ▸ ((hφ i).mem_stalk f m).2 fun l _ => congrArg (Series.coeff i l) hf
  · refine ((hφ (γ⁻¹ * i.1, i.2)).unique (φ := (φ i).comp (MulSemiringAction.toRingHom G E γ)) hx.isUnit (h₁ _)
      (hφx _) (by simpa using (hφ i).const) (by simp [hG, hφx]) (fun f hf => ((hφ i).mem_stalk _ 0).1 ?_) f).symm
    simpa [← hp] using hf

theorem exists_x_eq {x : E} (hx : IsNonconstant k x) (hG : ∀ γ : G, γ • x = x)
    (h₁ : ∀ P : Point k E, x ∈ P.stalk 1) (h₂ : ∀ P : Point k E, x ∉ P.stalk 0 → ∀ γ : G, γ • P = P → γ = 1) :
    ∃ (n : ℕ) (j : Coordinate k G n E), j.x = x := by
  let S : SubMulAction G (Point k E) := ⟨{P | x ∉ P.stalk 0}, fun γ P => by simp [hG]⟩
  have : Finite S := Filter.eventually_cofinite.1 (eventually_mem_stalk k x)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (orbitRel.Quotient G S)
  let p (i : G × Fin n) : S := i.1 • (e.symm i.2).out
  have hp : Function.Injective p := by
    rintro ⟨γ, i⟩ ⟨δ, i'⟩ h
    obtain rfl : i = i' := by simpa [p] using congrArg (Quotient.mk (orbitRel G S)) h
    rw [inv_mul_eq_one.1 (h₂ _ (e.symm i).out.2 (δ⁻¹ * γ) (by rw [mul_smul, inv_smul_eq_iff]; exact congrArg Subtype.val h))]
  refine ⟨n, (exists_pole_eq hx hG ⟨_, Subtype.val_injective.comp hp⟩ (fun γ i => (mul_smul ..).symm)
    (fun i => valuation_eq_of_notMem (h₁ _) (p i).2) fun P hP => ?_).imp fun _ => And.left⟩
  obtain ⟨γ, hγ⟩ := (orbitRel G S).symm' (Quotient.mk_out (s := orbitRel G S) ⟨P, hP⟩)
  exact ⟨(γ, e ⟦⟨P, hP⟩⟧), by simpa [p] using congrArg Subtype.val hγ⟩

variable (j : Coordinate k G n E) {f : E} {P : Point k E}

theorem isExpansion (i : G × Fin n) : (j.pole i).IsExpansion ((sheet i).comp (j.expand : E →+* _)) :=
  ⟨fun a => by simp, j.mem_stalk_pole i⟩

theorem expand_aeval (p : k[X]) : j.expand (aeval j.x p) = poly p := by rw [← aeval_algHom_apply, j.expand_x]

theorem expand_mem_degreeLE {m : ℤ} : j.expand f ∈ degreeLE G n k m ↔ ∀ i, f ∈ (j.pole i).stalk m := by
  simp only [j.mem_stalk_pole, Series.mem_degreeLE]

theorem expand_mem_invariants : j.expand f ∈ invariants G n k ↔ ∀ γ : G, γ • f = f := by
  simp only [mem_invariants, ← j.expand_smul, j.injective.eq_iff]

theorem notMem_pole (i : G × Fin n) : j.x ∉ (j.pole i).stalk 0 := fun h => by
  simpa [j.expand_x, Series.coeff_apply] using (j.mem_stalk_pole ..).1 h (-1)

theorem valuation_pole (i : G × Fin n) : (j.pole i).valuation j.x = exp 1 :=
  valuation_eq_of_notMem ((j.mem_stalk_pole ..).2 fun l hl => by simp [j.expand_x, Series.coeff_apply, hl.ne])
    (j.notMem_pole i)

theorem finite_or_pole (P : Point k E) : j.x ∈ P.stalk 0 ∨ ∃ i, j.pole i = P := or_iff_not_imp_left.2 (j.exists_pole P)

theorem exists_pole_component (c : Component k E) : ∃ i, (j.pole i).component = c := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := exists_restrict_eq (Pi.single c 1)
  have : j.expand f = 0 := Series.ext fun i l =>
    (j.mem_stalk_pole i f (-l - 1)).1 (mem_of_restrict_eq_zero (by simp [hf, h])) l (by omega)
  simpa [(map_eq_zero_iff _ j.injective).1 this] using hf c

theorem isNonconstant : IsNonconstant k j.x := fun c => by
  obtain ⟨i, rfl⟩ := j.exists_pole_component c
  exact (j.pole i).place.transcendental_of_ord_ne_zero (by rw [Place.ord, ← valuation_apply, valuation_pole]; simp)

@[simp] theorem smul_x (γ : G) : γ • j.x = j.x := j.injective (by rw [j.expand_smul, j.expand_x, smul_coord])

@[simp] theorem smul_aeval (γ : G) (p : k[X]) : γ • aeval j.x p = aeval j.x p :=
  j.injective (by rw [j.expand_smul, j.expand_aeval, smul_poly])

theorem smul_pole (γ : G) (i : G × Fin n) : γ • j.pole i = j.pole (γ * i.1, i.2) :=
  ext_stalk fun f => by simp [j.mem_stalk_pole, j.expand_smul]

theorem free_pole {γ : G} {i : G × Fin n} (h : γ • j.pole i = j.pole i) : γ = 1 := by
  simpa [smul_pole, Prod.ext_iff] using h

include j in
theorem exists_free (c : Component k E) : ∃ v, ∀ γ : G, γ • (⟨c, v⟩ : Point k E) = ⟨c, v⟩ → γ = 1 := by
  obtain ⟨i, rfl⟩ := j.exists_pole_component c
  exact ⟨(j.pole i).place, fun _ => j.free_pole⟩

theorem ordDiff_pole (i : G × Fin n) : (j.pole i).ordDiff j.x = -2 :=
  ordDiff_eq j.isNonconstant (j.valuation_pole i) one_ne_zero

@[simp] theorem smul_ordDiff (γ : G) (P : Point k E) : (γ • P).ordDiff j.x = P.ordDiff j.x := by
  rw [P.smul_ordDiff γ j.isNonconstant, smul_x]

theorem smul_eval (γ : G) (hP : j.x ∈ P.stalk 0) : (γ • P).eval j.x = P.eval j.x := by
  simpa using Point.smul_eval γ hP

theorem sheet_expand (i : G × Fin n) (φ : E →+* LaurentSeries k) (hk : ∀ a, φ (algebraMap k E a) = HahnSeries.C a)
    (hx : φ j.x = HahnSeries.single (-1) 1) (hφ : ∀ f ∈ (j.pole i).stalk 0, ∀ l < 0, (φ f).coeff l = 0) (f : E) :
    sheet i (j.expand f) = φ f :=
  (j.isExpansion i).unique j.isNonconstant.isUnit (j.valuation_pole i) (by simp [j.expand_x]) hk hx hφ f

theorem expand_derivation (f : E) : j.expand (derivation k j.x f) = Series.deriv (j.expand f) := by
  ext i l
  have := congrArg (·.coeff (l - 2)) ((j.isExpansion i).derivative (j.isNonconstant _) f)
  simp only [laurent_coeff_derivative] at this
  simp [j.expand_x, HahnSeries.coeff_mul_single, show l - 2 + 1 = l - 1 by ring] at this
  rw [coeff_deriv, Series.coeff_apply, Series.coeff_apply]
  linear_combination this

theorem smul_derivation (γ : G) (f : E) : γ • derivation k j.x f = derivation k j.x (γ • f) :=
  j.injective (by simp only [j.expand_smul, expand_derivation, deriv_group_smul])

theorem residue_pole (i : G × Fin n) (f : E) : (j.pole i).residue j.x f = -Series.coeff i 1 (j.expand f) := by
  rw [(j.isExpansion i).residue]
  simp [j.expand_x, HahnSeries.coeff_mul_single, Series.coeff_apply]

theorem residue_expand (f : E) (s : Finset (Point k E)) (hs : ∀ P ∈ s, j.x ∈ P.stalk 0)
    (hf : ∀ P ∉ s, j.x ∈ P.stalk 0 → P.residue j.x f = 0) :
    Series.residue (j.expand f) = ∑ P ∈ s, P.residue j.x f := by
  classical
  have := sum_residue_eq_zero (s := Finset.univ.map j.pole ∪ s) (x := j.x) (f := f) fun P hP => by
    rcases j.finite_or_pole P with h | ⟨i, rfl⟩
    · exact hf P (fun h => hP (Finset.mem_union_right _ h)) h
    · simp at hP
  rw [Finset.sum_union (Finset.disjoint_left.2 (Finset.forall_mem_map.2 fun i _ h => j.notMem_pole i (hs _ h)))] at this
  simpa only [Finset.sum_map, residue_pole, Finset.sum_neg_distrib, neg_add_eq_zero, residue_apply] using this

theorem residue_eq_zero (hf : ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk (P.ordDiff j.x)) :
    Series.residue (j.expand f) = 0 :=
  j.residue_expand f ∅ (by simp) fun P _ h => Point.residue_eq_zero j.isNonconstant (hf P h)

theorem exists_sub_mem_degreeLE (s : Finset (Point k E)) : ∃ m : ℕ, ∀ a : Series G n k, ∃ f : E,
    a - j.expand f ∈ degreeLE G n k m ∧ ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0 ∧ (P ∈ s → P.eval f = 0) := by
  classical
  have dense (a : Series G n k) (i) : ∃ f : E, ∀ l < 0, Series.coeff i l (j.expand f) = Series.coeff i l a := by
    refine ⟨aeval j.x (tracePoly (a * monomialAt i 0)), fun l hl => ?_⟩
    obtain ⟨l, rfl⟩ := Int.exists_eq_neg_ofNat hl.le
    simp [expand_aeval, coeff_poly_neg, coeff_tracePoly, coeff_mul_monomialAt]
  choose v hv using j.isNonconstant.exists_pole
  let D (c : Component k E) : Divisor k c.F := .indicator (c.part s) fun _ _ => -1
  obtain ⟨m, hm⟩ := Finite.exists_le fun c : Component k E => (2 * genus k c.F - (D c).degree).toNat
  refine ⟨m, fun a => ?_⟩
  choose b hb using dense a
  obtain ⟨f, h₁, h₂⟩ := exists_of_degree_lt (fun c => D c + .single (v c) m)
    (fun c => by have := hm c; rw [map_add, Finsupp.degree_single]; omega) (Finset.univ.map j.pole)
    (Function.extend j.pole b 0)
  refine ⟨f, fun i l hl => ?_, fun P h => ?_⟩
  · have := (j.mem_stalk_pole i _ m).1 (mem_of_le (h₁ (j.pole i) (by simp)) (by
      simp only [D, Finsupp.add_apply, Finsupp.single_apply, Finsupp.indicator_apply]; split_ifs <;> omega)) l hl
    rw [j.pole.injective.extend_apply, map_sub, map_sub, hb i l (by omega), sub_eq_zero] at this
    rw [map_sub, this, sub_self]
  · have e : v P.1 ≠ P.2 := fun e => hv P.1 (e ▸ h)
    have : f ∈ P.stalk (if P ∈ s then -1 else 0) := by
      simpa [D, e] using h₂ P fun hP => by obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hP; exact j.notMem_pole i h
    exact ⟨mem_of_le this (by split_ifs <;> omega), fun hP => coeff_eq_zero this (by simp [hP])⟩

end Coordinate
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
