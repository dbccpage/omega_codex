import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.LeafTaylorMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TauI

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def constToAinf : Cp →+* (rankOneBase P).Ainf := (seriesToAinfHom P).comp C

theorem algebraMap_eq_constToAinf : algebraMap Cp (rankOneBase P).Ainf = constToAinf P := by
  ext c
  rfl

def ainfPSeries : Fin 1 → MvPowerSeries (Fin 1) (rankOneBase P).Ainf :=
  fun _ => map (constToAinf P) ((1 + X (0 : Fin 1)) ^ p - 1 : MvPowerSeries (Fin 1) Cp)

theorem hasSubst_q : HasSubst (ainfPSeries P) :=
  (hasSubst_one_add_X_pow_sub_one₂ (Cp := Cp) p).map (constToAinf P)

theorem ainfPSeries_E (c : Cp) :
    subst (ainfPSeries P) (map (constToAinf P) (expMulLog c)) = map (constToAinf P) (expMulLog ((p : Cp) * c)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← subst_one_add_X_pow_sub_one_expMulLog p hp c]
  exact (map_subst (hasSubst_one_add_X_pow_sub_one₂ p) _).symm

theorem ainfPSeries_Z (m : ℕ) : (fun i => subst (ainfPSeries P) (ainfScaledLog P m i)) = ainfScaledLog P (m + 1) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  funext i
  have h1 : subst (ainfPSeries P) (ainfScaledLog P m i) =
      map (constToAinf P) (subst
        (fun _ : Fin 1 => ((1 + X (0 : Fin 1)) ^ p - 1 : MvPowerSeries (Fin 1) Cp))
        (C ((p : Cp) ^ m) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp))) :=
    (map_subst (hasSubst_one_add_X_pow_sub_one₂ p) _).symm
  rw [h1, subst_mul (hasSubst_one_add_X_pow_sub_one₂ p), subst_C, subst_one_add_X_pow_sub_one_logOneAddSeries p hp,
    ← mul_assoc, ← map_mul, ← pow_succ]
  rfl

theorem tau_succ (m : ℕ) (x : (rankOneBase P).Ainf) :
    levelTaylorMap P (m + 1) x = subst (ainfPSeries P) (levelTaylorMap P m x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, ← coe_substAlgHom (hasSubst_q P), map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, subst_add (hasSubst_q P)]
  | single a f =>
    have h := levelTaylorMap_mono P (m + 1) a f
    have h' := levelTaylorMap_mono P m a f
    rw [W4Base.mono] at h h'
    rw [h, h', subst_mul (hasSubst_q P), subst_mul (hasSubst_q P), subst_C,
      subst_comp_subst_apply (hasSubst_Z P m) (hasSubst_q P), ainfPSeries_Z]
    congr 2
    rw [show ((seriesToAinfHom P).comp C : Cp →+* (rankOneBase P).Ainf) = constToAinf P from rfl, ainfPSeries_E]
    congr 2
    ring

theorem constantCoeff_iterate_multiplicativePSeries (k : ℕ) (i : Fin (rankOneBase P).g) :
    constantCoeff ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) k i) = 0 := by
  induction k generalizing i with
  | zero =>
    show constantCoeff (X i : MvPowerSeries (Fin (rankOneBase P).g) Cp) = 0
    simp
  | succ k ih =>
    show constantCoeff (subst ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) k)
      (multiplicativePSeries (rankOneBase P) i)) = 0
    rw [constantCoeff_subst_eq_constantCoeff₃ ih]
    exact multiplicativePSeries_const _ i

theorem hasSubst_iter (k : ℕ) :
    HasSubst ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) k) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_iterate_multiplicativePSeries P k)

theorem ainfPSeries_eq :
    ainfPSeries P = fun i => map (algebraMap Cp (rankOneBase P).Ainf) (multiplicativePSeries (rankOneBase P) i) := by
  funext i
  rw [algebraMap_eq_constToAinf, Subsingleton.elim i 0]
  rfl

theorem tau_iter (k m : ℕ) (x : (rankOneBase P).Ainf) :
    levelTaylorMap P (m + k) x =
      subst (fun i => map (algebraMap Cp (rankOneBase P).Ainf)
        ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) k i)) (levelTaylorMap P m x) := by
  induction k generalizing m with
  | zero =>
    show levelTaylorMap P m x = subst (fun i => map (algebraMap Cp (rankOneBase P).Ainf) (X i)) _
    simp only [map_X, subst_self, id]
  | succ k ih =>
    rw [show m + (k + 1) = (m + 1) + k by omega, ih (m + 1), tau_succ]
    refine (subst_comp_subst_apply (hasSubst_q P) ((hasSubst_iter P k).map _) _).trans ?_
    congr 1
    funext i
    rw [ainfPSeries_eq]
    exact (map_subst (hasSubst_iter P k) _).symm

theorem levelTaylorMap_change_of_level (m n : ℕ) (hmn : m ≤ n) (x : (rankOneBase P).A m ⊤) :
    levelTaylorRestrict P n ⟨x, (rankOneBase P).A_mono hmn ⊤ x.2⟩ =
      subst (fun i => map (algebraMap Cp (rankOneBase P).Ainf)
        ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) (n - m) i)) (levelTaylorRestrict P m x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [levelTaylorRestrict_apply, levelTaylorRestrict_apply, Nat.add_sub_cancel_left]
  exact tau_iter P k m x

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TauI
