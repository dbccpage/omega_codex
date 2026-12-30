module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.SiegelCone
import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Nonvanishing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃ TopologicalSpace

abbrev TotalIndex (g : ℕ) := BaseIndex g ⊕ Option (Fin g)

def totalOpen (g : ℕ) : Opens (TotalIndex g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ baseOpen g},
    (baseOpen g).isOpen.preimage (f := fun (x : TotalIndex g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev TotalRing (g : ℕ) := smoothRing (totalOpen g)

instance : IsDomain (TotalRing g) := by
  refine smoothRing.isDomain (fun x hx y hy a b ha hb hab => convex_setOf_siegel hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def baseToTotal (g : ℕ) : BaseRing g →ₐ[ℂ] TotalRing g :=
  smoothRing.pullback (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem contDiffOn_levelMoment_total (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : TotalIndex g → ℂ =>
      levelMoment s M (baseMatrix fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (totalOpen g) := by
  have hf : ContDiff ℂ ∞ (fun x : TotalIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : TotalIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (totalOpen g) {x | Siegel (siegelMatrix x.1)} := fun x hx => hx
  exact ((contDiffOn_thetaMoment s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def fibreScale (g : ℕ) : TotalRing g := smoothRing.ofFunction (fun x => x (.inr none)) (by fun_prop)

def totalMoment (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : Characteristic g M) : TotalRing g :=
  smoothRing.ofFunction _ (contDiffOn_levelMoment_total s M c r)

def thetaCoordinate (M : ℕ) (c : Characteristic g M) : TotalRing g := fibreScale g * totalMoment 0 M 1 c

def fibreDerivation (j : Fin g) : Derivation ℂ (TotalRing g) (TotalRing g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • smoothRing.derivation (totalOpen g) (Pi.single (.inr (some j)) 1)

def horizontalDerivation (t : BaseIndex g) : Derivation ℂ (TotalRing g) (TotalRing g) :=
  smoothRing.derivation (totalOpen g) (Pi.single (.inl t) 1)

private theorem inl_add_smul_single_inl (x : TotalIndex g → ℂ) (u : ℂ) (t : BaseIndex g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : TotalIndex g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem inl_add_smul_single_inr (x : TotalIndex g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : TotalIndex g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem baseMatrix_add_smul_single' (y : BaseIndex g → ℂ) (t : ℂ) (p : SiegelIndex g) :
    baseMatrix (y + t • Pi.single (some p) 1) = baseMatrix y + t • siegelDirection p := by
  simp only [baseMatrix, siegelMatrix, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem derivation_eq_zero_of_const (v : TotalIndex g → ℂ) (f : TotalRing g)
    {F : (TotalIndex g → ℂ) → ℂ}
    (h : ∀ x : totalOpen g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    smoothRing.derivation (totalOpen g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smoothRing.derivation_apply_of_hasDerivAt _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem baseToTotal_apply (F : BaseRing g) (x : totalOpen g) :
    (baseToTotal g F).1 x = smoothRing.extend F fun s => x.1 (.inl s) :=
  (smoothRing.extend_coe F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem baseToTotal_injective : Function.Injective (baseToTotal g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : TotalRing g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem fibreDerivation_baseToTotal (j : Fin g) (F : BaseRing g) : fibreDerivation j (baseToTotal g F) = 0 := by
  rw [fibreDerivation, Derivation.smul_apply, derivation_eq_zero_of_const _ _
    (F := fun y => smoothRing.extend F fun s => y (.inl s)) (baseToTotal_apply F)
    fun x t => by rw [inl_add_smul_single_inr], smul_zero]

theorem horizontalDerivation_baseToTotal (t : BaseIndex g) (F : BaseRing g) :
    horizontalDerivation t (baseToTotal g F) =
      baseToTotal g (smoothRing.derivation (baseOpen g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ baseOpen g := x.2
  refine smoothRing.derivation_apply_of_hasDerivAt _ _
    (F := fun y => smoothRing.extend F fun s => y (.inl s)) (baseToTotal_apply F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : BaseIndex g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : BaseIndex g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (smoothRing.extend F) (fderiv ℂ (smoothRing.extend F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : BaseIndex g → ℂ)) := by
    simpa using (smoothRing.differentiableAt_extend F hx).hasFDerivAt
  simp only [inl_add_smul_single_inl]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem fibreDerivation_fibreScale (j : Fin g) : fibreDerivation j (fibreScale g) = 0 := by
  rw [fibreDerivation, Derivation.smul_apply, derivation_eq_zero_of_const _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem horizontalDerivation_fibreScale (t : BaseIndex g) : horizontalDerivation t (fibreScale g) = 0 := by
  exact derivation_eq_zero_of_const _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem fibreDerivation_totalMoment (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    fibreDerivation j (totalMoment s M 1 c) = totalMoment (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (baseMatrix fun t => x.1 (.inl t)) := x.2
  have hD : (smoothRing.derivation (totalOpen g) (Pi.single (.inr (some j)) 1) (totalMoment s M 1 c)).1 x =
      2 * Real.pi * I * (totalMoment (j ::ₘ s) M 1 c).1 x := by
    refine smoothRing.derivation_apply_of_hasDerivAt _ _ (F := fun y =>
      levelMoment s M (baseMatrix fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := hasDerivAt_thetaMoment_line s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [levelMoment, inl_add_smul_single_inr]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, levelMoment, totalMoment, smoothRing.ofFunction]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (smoothRing.derivation (totalOpen g) (Pi.single (.inr (some j)) 1) (totalMoment s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem horizontalDerivation_none_totalMoment (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    horizontalDerivation none (totalMoment s M 1 c) = 0 := by
  refine derivation_eq_zero_of_const _ _ (F := fun y =>
    levelMoment s M (baseMatrix fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [inl_add_smul_single_inl]
  simp [baseMatrix]

theorem horizontalDerivation_some_totalMoment (p : SiegelIndex g) (s : Multiset (Fin g)) (M : ℕ)
    (c : Characteristic g M) : horizontalDerivation (some p) (totalMoment s M 1 c) =
      (2 * Real.pi * I : ℂ) • totalMoment (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (baseMatrix fun t => x.1 (.inl t)) := x.2
  refine smoothRing.derivation_apply_of_hasDerivAt _ _ (F := fun y =>
    levelMoment s M (baseMatrix fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := hasDerivAt_thetaMoment_siegelDirection s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [levelMoment, inl_add_smul_single_inl, baseMatrix_add_smul_single']
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem totalMoment_zero (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    totalMoment s M 0 c = baseToTotal g (nullMoment s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show levelMoment s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = levelMoment s M _ 0 c
  rw [zero_smul]

theorem thetaCoordinate_ne_zero (M : ℕ) (c : Characteristic g M) : thetaCoordinate M c ≠ 0 := by
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  have hτ : Siegel (siegelMatrix t) := ht
  obtain ⟨z₀, hz₀⟩ := exists_thetaMoment_ne_zero hτ
  have key := thetaMoment_zero_add_mulVec hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - siegelMatrix t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (siegelMatrix t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : TotalIndex g → ℂ) ∈ totalOpen g := hτ
  intro h
  have h1 := congrArg (fun f : TotalRing g => f.1 ⟨_, hx⟩) h
  have hval : (thetaCoordinate M c).1 ⟨_, hx⟩ = thetaMoment 0 (siegelMatrix t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - siegelMatrix t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * levelMoment 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, levelMoment]
    congr 1
    funext j
    simp [hw]
  have hne : (thetaCoordinate M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [hval, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact hne h1

end AbcNumberFields.ThetaHeights
