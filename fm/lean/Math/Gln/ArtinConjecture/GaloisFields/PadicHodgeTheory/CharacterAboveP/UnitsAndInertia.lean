import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Statement
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.EtaSmallPlaces
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceUnits
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open IsDedekindDomain

theorem norm_factors_through_tower {F L K : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Field K] [NumberField K]
    (c : F →+* L) {v : RamanujanSelberg.Pl F} {w' : RamanujanSelberg.Pl L} {w : RamanujanSelberg.Pl K} (f : WeilDeligneTheory.F.FinitePlaceCompletion v →+* WeilDeligneTheory.F.FinitePlaceCompletion w') (hf : WeilDeligneTheory.F.Ex c f)
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf w') (LocalCorrespondence.lf w)) (e1 : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (hc : ∀ a : F, e.f (f (algebraMap F (WeilDeligneTheory.F.FinitePlaceCompletion v) a)) = e1.f (algebraMap F (LocalCorrespondence.lf v).K a)) (u : (LocalCorrespondence.lf w).K) :
    (letI := f.toAlgebra; Algebra.norm (WeilDeligneTheory.F.FinitePlaceCompletion v) (e.nm u)) = e1.nm u := by
  have hE : ∀ y, e.f (f y) = e1.f y := WeilDeligneTheory.F.dense_ext (e.cont.comp hf.1) e1.cont hc
  letI : Algebra (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w') := f.toAlgebra
  letI : Algebra (LocalCorrespondence.lf w').K (LocalCorrespondence.lf w).K := e.f.toAlgebra
  letI : Algebra (LocalCorrespondence.lf v).K (LocalCorrespondence.lf w).K := e1.f.toAlgebra
  haveI : IsScalarTower (WeilDeligneTheory.F.FinitePlaceCompletion v) (LocalCorrespondence.lf w').K (LocalCorrespondence.lf w).K :=
    IsScalarTower.of_algebraMap_eq fun y => (hE y).symm
  exact Algebra.norm_norm

theorem fin_one_matrix_pow_apply {R : Type} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) (k : ℕ) : (M ^ k) 0 0 = M 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem u11 (u : GL (Fin 1) ℂ) (h : IsNilpotent (u.val - 1)) : u = 1 := by
  obtain ⟨k, hk⟩ := h
  have e := congrArg (· 0 0) hk
  simp only [fin_one_matrix_pow_apply, Matrix.zero_apply, Matrix.sub_apply, Matrix.one_apply_eq] at e
  have e2 : u.val 0 0 = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero e)
  apply Units.ext; ext i j; fin_cases i; fin_cases j; simpa using e2

theorem gl_fin_one_entry_ne_zero {R : Type} [CommRing R] [Nontrivial R] (X : GL (Fin 1) R) : X.val 0 0 ≠ 0 := by
  intro h
  have e := congrArg (· 0 0) X.mul_inv
  simp only [Matrix.mul_apply, Fin.sum_univ_one, h, zero_mul, Matrix.one_apply_eq] at e
  exact zero_ne_one e

theorem unit_v {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} (x : (v.adicCompletionIntegers F)ˣ) :
    Valued.v ((x : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
  have h1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (x : v.adicCompletionIntegers F).2
  have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).2
  have h3 : ((x : v.adicCompletionIntegers F) : v.adicCompletion F) *
      ((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) = 1 := by
    have := congrArg (fun y : v.adicCompletionIntegers F => (y : v.adicCompletion F)) (Units.mul_inv x)
    exact this
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  refine le_antisymm h1 ?_
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have : Valued.v ((x : v.adicCompletionIntegers F) : v.adicCompletion F) *
      Valued.v (((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h4] at this
  exact lt_irrefl _ this

theorem mem_inertia_of_reciprocity_unit (x : WeilDeligneTheory.Pt) (g : x.W) (u : (x.v.adicCompletionIntegers x.k)ˣ)
    (hu : ((u : x.v.adicCompletionIntegers x.k) : x.K) = (WeilDeligneTheory.weilReciprocityMap x g : x.K)) : (g : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := by
  refine ((WeilDeligneTheory.weil.ker x g g.2).1).1 ?_
  have h1 := WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ (WeilDeligneTheory.weilReciprocityMap x g)
  rw [← hu, unit_v] at h1
  have h2 : WeilDeligneTheory.F.od (WeilDeligneTheory.weilReciprocityMap x g) = 0 := by
    have := congrArg WithZero.log h1
    simpa using this.symm
  have h3 := LocalCoefficients.Loc.od_recL_eq_neg_deg g
  rw [h2] at h3
  omega

end ArtinGaloisProofs.SmallPlaceUnits
