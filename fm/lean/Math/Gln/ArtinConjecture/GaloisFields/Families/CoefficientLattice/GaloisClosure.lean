import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FiniteFactors
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base}

instance galQ : IsGalois ℚ_[B.p] (Ql B.p) := IsAlgClosure.isGalois _ _

instance galE (c : Coef B) : IsGalois c.Ep (Ql B.p) := IsGalois.tower_top_of_isGalois ℚ_[B.p] c.Ep (Ql B.p)

instance intE (c : Coef B) : Algebra.IsIntegral c.Ep (Ql B.p) := inferInstance

variable {D : Datum B}

def gens (D : Datum B) : Set (Ql B.p) :=
  ⋃ i : Fac D, Set.range fun k : Fin (Module.finrank ℚ D.K) => i.res (Module.finBasis ℚ D.K k)

lemma gens_finite : (gens D).Finite := by
  haveI := finite_Fac (D := D)
  exact Set.finite_iUnion fun _ => Set.finite_range _

def M0 (D : Datum B) (c : Coef B) : IntermediateField c.Ep (Ql B.p) := IntermediateField.adjoin c.Ep (gens D)

instance fdM0 (c : Coef B) : FiniteDimensional c.Ep (M0 D c) := by
  haveI : Finite (gens D) := gens_finite.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

def CoefficientGaloisClosure (D : Datum B) (c : Coef B) : IntermediateField c.Ep (Ql B.p) := IntermediateField.normalClosure c.Ep (M0 D c) (Ql B.p)

instance fdMf (c : Coef B) : FiniteDimensional c.Ep (CoefficientGaloisClosure D c) := by
  unfold CoefficientGaloisClosure; infer_instance

instance nMf (c : Coef B) : Normal c.Ep (CoefficientGaloisClosure D c) := by
  unfold CoefficientGaloisClosure; infer_instance

instance gMf (c : Coef B) : IsGalois c.Ep (CoefficientGaloisClosure D c) := IsGalois.mk

lemma res_mem (c : Coef B) (i : Fac D) (k : D.K) : i.res k ∈ CoefficientGaloisClosure D c := by
  have h0 : ∀ j, i.res (Module.finBasis ℚ D.K j) ∈ M0 D c := fun j =>
    IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩)
  have h1 : i.res k ∈ M0 D c := by
    rw [← (Module.finBasis ℚ D.K).sum_repr k, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_rat_smul, Rat.smul_def]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (h0 j)
  exact IntermediateField.le_normalClosure (M0 D c) h1

def act (c : Coef B) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (i : Fac D) : Fac D :=
  ⟨i.1, ⟨(s.symm : Ql B.p →+* Ql B.p).comp i.2.1, (cont_gal s.symm).comp i.2.2⟩⟩

lemma act_mul (c : Coef B) (s t : Ql B.p ≃ₐ[c.Ep] Ql B.p) (i : Fac D) : act c (s * t) i = act c t (act c s i) :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun _ => rfl)))

lemma act_one (c : Coef B) (i : Fac D) : act c 1 i = i :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun _ => rfl)))

lemma symm_agree (c : Coef B) {s t : Ql B.p ≃ₐ[c.Ep] Ql B.p} (h : ∀ x ∈ CoefficientGaloisClosure D c, s x = t x) {y : Ql B.p}
    (hy : y ∈ CoefficientGaloisClosure D c) : s.symm y = t.symm y := by
  have hz : t.symm y ∈ CoefficientGaloisClosure D c :=
    (IntermediateField.normal_iff_forall_map_le'.1 (nMf c)) t.symm ⟨y, hy, rfl⟩
  apply s.injective
  rw [s.apply_symm_apply, h _ hz, t.apply_symm_apply]

lemma act_congr (c : Coef B) {s t : Ql B.p ≃ₐ[c.Ep] Ql B.p} (h : ∀ x ∈ CoefficientGaloisClosure D c, s x = t x) :
    act (D := D) c s = act c t := by
  funext i
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun x => congrFun
    ((HeightOneSpectrum.denseRange_algebraMap D.K i.1.1).equalizer ((cont_gal s.symm).comp i.2.2)
      ((cont_gal t.symm).comp i.2.2) (funext fun k => symm_agree c h (res_mem c i k))) x)))

lemma act_fix (c : Coef B) {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} (h : ∀ x ∈ CoefficientGaloisClosure D c, s x = x) (i : Fac D) :
    act c s i = i := by
  rw [act_congr c (t := 1) (fun x hx => h x hx), act_one]

def lift (c : Coef B) (g : CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c) : Ql B.p ≃ₐ[c.Ep] Ql B.p := g.liftNormal (Ql B.p)

lemma lift_apply (c : Coef B) (g : CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c) (x : CoefficientGaloisClosure D c) : lift c g x = g x :=
  g.liftNormal_commutes (Ql B.p) x

def rsM (c : Coef B) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) : CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c := s.restrictNormal (CoefficientGaloisClosure D c)

lemma restrict_coefficientGaloisClosure_apply (c : Coef B) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (x : CoefficientGaloisClosure D c) : (rsM c s x : Ql B.p) = s x :=
  s.restrictNormal_commutes (CoefficientGaloisClosure D c) x

end ArtinGaloisProofs.CoefficientLatticeFiniteness
