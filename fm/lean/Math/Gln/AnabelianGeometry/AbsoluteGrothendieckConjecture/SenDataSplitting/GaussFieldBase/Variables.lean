import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.MonomialValuations
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d : ℕ} (ι : Fin (d + 1) ↪ Fin g)

theorem norm_sum_mul_gaussRatio_eq_iSup (a : Fin (d + 1) → G.CC) (ha : ∀ j, a j ∈ G.C') :
    ‖∑ j, a j * (G.θ (ι j) / G.θ (ι 0))‖ = ⨆ j, ‖a j‖ := by
  let L : MvPolynomial (Fin g) G.C' := ∑ j, monomial (Finsupp.single (ι j) 1) (⟨a j, ha j⟩ : G.C')
  have hev : MvPolynomial.eval₂ G.C'.subtype G.θ L = ∑ j, a j * G.θ (ι j) := by
    rw [show MvPolynomial.eval₂ G.C'.subtype G.θ L = MvPolynomial.eval₂Hom G.C'.subtype G.θ L
      from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp),
      pow_one]
    rfl
  have hinj : Function.Injective fun j => Finsupp.single (ι j) 1 := fun j j' h =>
    ι.injective (Finsupp.single_left_injective one_ne_zero h)
  have hc : ∀ j, L.coeff (Finsupp.single (ι j) 1) = ⟨a j, ha j⟩ := fun j => by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
    · intro j' _ hne
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (fun e => hne (hinj e))]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hc0 : ∀ m, (∀ j, Finsupp.single (ι j) 1 ≠ m) → L.coeff m = 0 := fun m hm => by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (hm j)]
  have h1 := G.gauss L
  rw [hev, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.mvPolynomialGaussNorm_eq_iSup] at h1
  have h0 := gaussVariable_ne_zero₃ G (ι 0)
  have e1 : ∑ j, a j * (G.θ (ι j) / G.θ (ι 0)) = (∑ j, a j * G.θ (ι j)) * (G.θ (ι 0))⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_assoc]
  rw [e1, norm_mul, norm_inv, norm_gaussVariable₂, inv_one, mul_one, h1]
  have hbd : BddAbove (Set.range fun j => ‖a j‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun m => ?_
    by_cases hm : ∃ j, Finsupp.single (ι j) 1 = m
    · obtain ⟨j, rfl⟩ := hm
      rw [hc j]
      exact le_ciSup hbd j
    · push Not at hm
      rw [hc0 m hm, norm_zero]
      exact Real.iSup_nonneg fun _ => norm_nonneg _
  · refine ciSup_le fun j => ?_
    calc ‖a j‖ = ‖L.coeff (Finsupp.single (ι j) 1)‖ := by rw [hc j]; rfl
      _ ≤ _ := le_ciSup (AbsoluteGrothendieck.GaussPointSenTheory.G.bddAbove_range_norm_coeff L) _

variable (hg : d + 1 ≤ g)

def gaussVariablePosition (j : Fin (d + 1)) : Fin g :=
  if j = 0 then ⟨d, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem gaussVariablePosition_injective : Function.Injective (gaussVariablePosition hg) := by
  intro j j' h
  unfold gaussVariablePosition at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · have := congrArg Fin.val h
    simp only at this
    have := Fin.val_ne_of_ne h2
    omega
  · have := congrArg Fin.val h
    simp only at this
    have := Fin.val_ne_of_ne h1
    omega
  · have e := congrArg Fin.val h
    simp only at e
    have a1 := Fin.val_ne_of_ne h1
    have a2 := Fin.val_ne_of_ne h2
    simp only [Fin.val_zero] at a1 a2
    exact Fin.ext (by omega)

open Classical in
def gaussVariablePerm : Equiv.Perm (Fin g) :=
  Equiv.extendSubtype ((Equiv.ofInjective _ (gaussVariablePosition_injective hg)).symm.trans
    (Equiv.ofInjective ι ι.injective))

theorem gaussVariablePerm_position (j : Fin (d + 1)) : gaussVariablePerm ι hg (gaussVariablePosition hg j) = ι j := by
  classical
  unfold gaussVariablePerm
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨j, rfl⟩]
  simp [Equiv.ofInjective_symm_apply]

def gaussVariableOrder : Fin (d + (g - d)) ≃ Fin g := (finCongr (by omega)).trans (gaussVariablePerm ι hg)

def denominatorIndex : Fin (d + (g - d)) := ⟨d, by omega⟩

def ratioIndexSet : Finset (Fin (d + (g - d))) := Finset.univ.filter fun k => (k : ℕ) < d

theorem tau_d0 : gaussVariableOrder ι hg (denominatorIndex hg) = ι 0 := by
  rw [← gaussVariablePerm_position ι hg 0]
  simp only [gaussVariableOrder, Equiv.trans_apply]
  congr 1

theorem gaussVariableOrder_castAdd (i : Fin d) : gaussVariableOrder ι hg (Fin.castAdd (g - d) i) = ι i.succ := by
  rw [← gaussVariablePerm_position ι hg i.succ]
  simp only [gaussVariableOrder, Equiv.trans_apply]
  congr 1

theorem d0_notin : denominatorIndex hg ∉ ratioIndexSet (d := d) (g := g) := by
  simp [ratioIndexSet, denominatorIndex]

theorem castAdd_mem_ratioIndexSet (i : Fin d) : Fin.castAdd (g - d) i ∈ ratioIndexSet (d := d) (g := g) := by
  simp [ratioIndexSet]

end

end AbsoluteGrothendieck.W71.GaussFieldBase
