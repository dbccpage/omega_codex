import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IdentityRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialFamilyDeterminant
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

def triv (x : LocalCorrespondence.LF) (m : ℕ) : WD x m where
  ρ := 1
  N := 0
  smooth := by simp
  nil := ⟨1, by simp⟩
  rel := by simp
  ss w := by
    rw [MonoidHom.one_apply, Matrix.mulVecLin_one]
    exact Module.End.isSemisimple_id

def trivialFamily (F : Type) [Field F] [NumberField F] (m : ℕ) : Fam F where
  n := m
  fin := fun u => triv (lf u) m
  re := fun _ _ => Multiset.replicate m ((Sum.inl (false, (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
  co := fun _ _ => Multiset.replicate m ((0 : ℤ), (0 : ℂ))
  dimR := by intros; simp [SymmetricPowerDeduction.RI.dim]
  dimC := by intros; simp
  unr := Filter.Eventually.of_forall fun _ => ⟨rfl, by simp [WD.inv, triv]⟩

theorem orient_rep {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) (w : InfinitePlace K) (m : ℕ) :
    orient v w (Multiset.replicate m ((0 : ℤ), (0 : ℂ))) = Multiset.replicate m ((0 : ℤ), (0 : ℂ)) := by
  unfold orient
  split_ifs <;> simp [Multiset.map_replicate]

theorem complexDet_map_neg (R : ComplexParameter₅) : detComplex (R.map fun a => (-a.1, a.2)) = (-(detComplex R).1, (detComplex R).2) := by
  induction R using Multiset.induction_on with
  | empty => simp [detComplex]; rfl
  | cons a R ih =>
    simp only [detComplex, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih]
    exact Prod.ext (by simp; ring) (by simp)

theorem complexDet_orient_congr {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) (w : InfinitePlace K) {P Q : ComplexParameter₅} (h : detComplex P = detComplex Q) :
    detComplex (orient v w P) = detComplex (orient v w Q) := by
  unfold orient
  split_ifs
  · exact h
  · rw [complexDet_map_neg, complexDet_map_neg, h]

section gen
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_det_fin {φ : Fam F} {φ' : Fam K} (hr : Res φ φ') (w : RamanujanSelberg.Pl K)
    (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) (b : (lf w).W) (a : (lf (w.under (𝓞 F))).W)
    (hab : e.Im b a) : ((φ'.fin w).ρ b).det = ((φ.fin (w.under (𝓞 F))).ρ a).det := by
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := φ'
  obtain ⟨hn, h1, -⟩ := hr
  dsimp only at hn
  subst hn
  obtain ⟨X, -, hX⟩ := h1 w e he
  have := congrArg Matrix.det (hX b a hab)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at this
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero this

end gen

theorem det_eq_of_family_iso {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) :
    (∀ v w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) ∧ (∀ w hw, detReal (φ.re w hw) = detReal (ψ.re w hw)) ∧
    ∀ w hw, detComplex (φ.co w hw) = detComplex (ψ.co w hw) := by
  obtain ⟨⟨hre, hco⟩, hn, hf⟩ := h
  refine ⟨fun v w => ?_, fun w hw => by rw [hre], fun w hw => by rw [hco]⟩
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := ψ
  dsimp only at hn
  subst hn
  obtain ⟨X, -, hX⟩ := hf v
  have := congrArg Matrix.det (hX w)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at this
  exact (mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero this).symm

section flip
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] [Algebra B A]
  (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a) (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b)
include h h'

theorem res_trivialFamily (m : ℕ) : Res (trivialFamily A m) (trivialFamily B m) := by
  refine ⟨rfl, fun w e he => ⟨1, (Matrix.zero_mul _).trans (Matrix.mul_zero _).symm,
    fun _ _ _ => by simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul]; rfl⟩, fun _ _ _ => rfl,
    fun w hw hv => ?_, fun w _ _ => (orient_rep _ _ m).symm⟩
  exact absurd ((ArtinGaloisProofs.DegreeOneInductionRestriction.isReal_comap h h' w).1 hv) (InfinitePlace.not_isReal_iff_isComplex.2 hw)

theorem res_dets (hsan : LocalCorrespondence.LocalDataNonempty) {X Y : Fam A} {X' Y' : Fam B} (hX : Res X X') (hY : Res Y Y')
    (h1 : ∀ v w, ((X.fin v).ρ w).det = ((Y.fin v).ρ w).det) (h2 : ∀ w hw, detReal (X.re w hw) = detReal (Y.re w hw))
    (h3 : ∀ w hw, detComplex (X.co w hw) = detComplex (Y.co w hw)) :
    (∀ v w, ((X'.fin v).ρ w).det = ((Y'.fin v).ρ w).det) ∧ (∀ w hw, detReal (X'.re w hw) = detReal (Y'.re w hw)) ∧
    ∀ w hw, detComplex (X'.co w hw) = detComplex (Y'.co w hw) := by
  obtain ⟨hXn, hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hYn, hY1, hY2, hY3, hY4⟩ := hY
  refine ⟨fun v b => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hsan.2.2 A B v
    obtain ⟨a, hab⟩ := (hsan.2.1 _ _ e b).exists
    rw [res_det_fin ⟨hXn, hX1, hX2, hX3, hX4⟩ v e he b a hab, res_det_fin ⟨hYn, hY1, hY2, hY3, hY4⟩ v e he b a hab, h1]
  · have hv := InfinitePlace.IsReal.comap (algebraMap A B) hw
    rw [hX2 w hw hv, hY2 w hw hv, h2]
  · have hv : (w.comap (algebraMap A B)).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1
      fun hh => InfinitePlace.not_isReal_iff_isComplex.2 hw ((ArtinGaloisProofs.DegreeOneInductionRestriction.isReal_comap h h' w).1 hh)
    rw [hX4 w hw hv, hY4 w hw hv]
    exact complexDet_orient_congr _ _ (h3 _ hv)

end flip

end ArtinGaloisProofs.TrivialFamilyDeterminant
