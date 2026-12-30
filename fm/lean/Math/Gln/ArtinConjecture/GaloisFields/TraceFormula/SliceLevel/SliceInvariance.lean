import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.IntegralInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

section val
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem maximalCompact_entry_le_one {w : RamanujanSelberg.Pl k} {A : GL (Fin r) (w.adicCompletion k)} (hA : A ∈ RamanujanSelberg.KO w r) (i j : Fin r) :
    Valued.v (A.val i j) ≤ 1 := by
  obtain ⟨M, rfl⟩ := hA
  exact (M.val i j).2

theorem nat_le_one (w : RamanujanSelberg.Pl k) (n : ℕ) : Valued.v ((n : ℕ) : w.adicCompletion k) ≤ 1 :=
  (natCast_mem (w.adicCompletionIntegers k) n : _)

theorem norm_det_of_mem_maximalCompact₄ {w : RamanujanSelberg.Pl k} {A : GL (Fin r) (w.adicCompletion k)} (hA : A ∈ RamanujanSelberg.KO w r) : ‖A.val.det‖ = 1 := by
  obtain ⟨M, rfl⟩ := hA
  set u := Matrix.GeneralLinearGroup.det M
  have hd : ((GeneralLinearGroup.map (w.adicCompletionIntegers k).subtype M).val).det = ((u.val : _) : w.adicCompletion k) := by
    exact (RingHom.map_det (w.adicCompletionIntegers k).subtype M.val).symm
  rw [hd]
  have h1 : ‖((u.val : _) : w.adicCompletion k)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 u.val.2
  have h2 : ‖(((u⁻¹).val : _) : w.adicCompletion k)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 (u⁻¹).val.2
  have h3 : ‖((u.val : _) : w.adicCompletion k)‖ * ‖(((u⁻¹).val : _) : w.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp
  nlinarith [norm_nonneg ((u.val : _) : w.adicCompletion k), norm_nonneg (((u⁻¹).val : _) : w.adicCompletion k)]

def adeleEvalAtPlace (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem cpt_entry {N : ℕ} (w : RamanujanSelberg.Pl k) (A : RamanujanSelberg.G k N) (i j : Fin N) : (cpt w A).val i j = adeleEvalAtPlace w (A.val i j) := rfl

theorem inv_lev (L : ℕ) (p : RamanujanSelberg.G k r)
    (hp : ∀ v, cpt v p ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v p).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)) :
    ∀ v, cpt v p⁻¹ ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v p⁻¹).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k) := by
  intro v
  have hK : cpt v p⁻¹ ∈ RamanujanSelberg.KO v r := by rw [map_inv]; exact (RamanujanSelberg.KO v r).inv_mem (hp v).1
  refine ⟨hK, fun i j => ?_⟩
  have e : (cpt v p⁻¹).val - 1 = -((cpt v p⁻¹).val * ((cpt v p).val - 1)) := by
    rw [mul_sub, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one]; abel
  rw [e, Matrix.neg_apply, Valuation.map_neg, mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [Valuation.map_mul]
  calc Valued.v ((cpt v p⁻¹).val i l) * Valued.v (((cpt v p).val - 1) l j) ≤ 1 * Valued.v (L : v.adicCompletion k) :=
        mul_le_mul' (maximalCompact_entry_le_one hK i l) ((hp v).2 l j)
    _ = _ := one_mul _

theorem inv_fst (p : RamanujanSelberg.G k r) (hp : ∀ a b, (p.val a b).1 = if a = b then 1 else 0) :
    ∀ a b, ((p⁻¹).val a b).1 = if a = b then 1 else 0 := by
  let fstH : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k :=
    { toFun := fun a => a.1, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : GeneralLinearGroup.map fstH p = 1 := by
    apply Units.ext; ext a b
    change (p.val a b).1 = _
    rw [hp, Units.val_one, one_apply]
  have h2 : GeneralLinearGroup.map fstH p⁻¹ = 1 := by
    rw [map_inv, h1, inv_one]
  intro a b
  have := congrArg (fun x => x.val a b) h2
  simp only [Units.val_one, one_apply] at this
  exact this

end val

section slice
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem localAbsDet_mul_maximalCompact (x p : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) (hp : cpt w p ∈ RamanujanSelberg.KO w r) : localAbsDet (x * p) w = localAbsDet x w := by
  unfold localAbsDet; rw [map_mul, Units.val_mul, det_mul, norm_mul, norm_det_of_mem_maximalCompact₄ hp, mul_one]

theorem avF_mul_maximalCompact (x p : RamanujanSelberg.G k r) (hp : ∀ w, cpt w p ∈ RamanujanSelberg.KO w r) (v : (ArtinGalois.PW.places k).V) :
    avF (x * p) v = avF x v := by
  unfold avF; simp only [localAbsDet_mul_maximalCompact x p _ (hp _)]

theorem ab_mul (x p : RamanujanSelberg.G k r) (hp : ∀ w, cpt w p ∈ RamanujanSelberg.KO w r) (hp1 : ∀ a b, (p.val a b).1 = if a = b then 1 else 0) :
    ab (x * p) = ab x := by
  unfold ab
  simp only [localAbsDet_mul_maximalCompact x p _ (hp _), archComponent_mul, archComponent_eq_one_of_finite _ p hp1, mul_one]

theorem slice_mul (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (x p : RamanujanSelberg.G k r)
    (hp : ∀ w, cpt w p ∈ RamanujanSelberg.KO w r) (hp1 : ∀ a b, (p.val a b).1 = if a = b then 1 else 0)
    (hH : (∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v)) → g.H N r Φ ab (x * p) = g.H N r Φ ab x) :
    slice g N r Φ M t (x * p) = slice g N r Φ M t x := by
  unfold slice
  simp only [avF_mul_maximalCompact x p hp, ab_mul x p hp hp1]
  by_cases hc : ∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v)
  · rw [if_pos hc, if_pos hc, hH hc]
  · rw [if_neg hc, if_neg hc]

end slice

end ArtinGaloisProofs.SliceLevelBound
