import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.AdelicIsomorphism
section
open NumberField IsDedekindDomain Matrix Complex
open scoped MatrixGroups UpperHalfPlane
noncomputable section
namespace GT
def MaassFormAdelization : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ), N ≠ 0 → MaassForm.IsMaassCuspFormGamma0 N χ lam f →
  ∃ φ : G ℚ → ℂ, IsCusp φ ∧ (∀ (w : InfinitePlace ℚ) (hw : w.IsReal),
    let j := jInf w (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    SmoothAt j φ ∧ (∀ (θ : ℝ) g, φ (g * j (ex !![0, 1; -1, 0] θ)) = φ g) ∧ (∀ g, casimir (lie j) φ g = lam * φ g) ∧
      ∀ h : SL(2, ℝ), φ (j (SpecialLinearGroup.mapGL ℝ h)) = f (h • UpperHalfPlane.I)) ∧
    ∀ (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (ϖ : (v.adicCompletion ℚ)ˣ) (a : ℂ), ¬ p ∣ N →
      Ideal.absNorm v.asIdeal = p → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (∀ z, MaassForm.hecke χ p hp.pos f z = a * f z) →
      (∀ (k : GL (Fin 2) (v.adicCompletionIntegers ℚ)) g,
        φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers ℚ).subtype k)) = φ g) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ g, heckeT v ϖ φ g = u * √p * a * φ g
end GT
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
noncomputable section
namespace GT
namespace Iso
open AutomorphicRepresentationsGL hiding IsCusp
variable {K : Type} [Field K] [NumberField K]
abbrev B (K : Type) [Field K] [NumberField K] := ((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K
def psi : Ad K ≃+* B K :=
  RingEquiv.prodCongr (InfiniteAdeleRing.ringEquiv_mixedSpace K) (RingEquiv.refl (FiniteAdeles₄ K))
def re (w : RP K) : Ad K →+* ℝ := (ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)
def co (w : CP K) : Ad K →+* ℂ := (ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)
def sn : Ad K →+* FiniteAdeles₄ K := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)
theorem evI_cont (w : InfinitePlace K) : Continuous (evI w : Ad K → w.Completion) :=
  (continuous_apply (A := fun w : InfinitePlace K => w.Completion) w).comp
    (continuous_fst (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K))
theorem re_cont (w : RP K) : Continuous (re w) :=
  (isometry_extensionEmbeddingOfIsReal w.2).continuous.comp (evI_cont w.1)
theorem co_cont (w : CP K) : Continuous (co w) :=
  (isometry_extensionEmbedding w.1).continuous.comp (evI_cont w.1)
theorem continuous_finitePart₆ : Continuous (sn : Ad K → FiniteAdeles₄ K) := continuous_snd (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K)
open scoped Classical in
def bk (y : (RP K → ℝ) × (CP K → ℂ)) : InfiniteAdeleRing K := fun w =>
  if h : w.IsReal then (ringEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩)
  else (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 h)).symm (y.2 ⟨w, not_isReal_iff_isComplex.1 h⟩)
theorem continuous_toInfiniteAdele₂ : Continuous (bk : _ → InfiniteAdeleRing K) := by
  refine continuous_pi fun w => ?_
  by_cases h : w.IsReal
  · have : (fun y => bk (K := K) y w) = fun y => (isometryEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩) :=
      funext fun y => dif_pos h
    exact this ▸ (isometryEquivRealOfIsReal h).symm.continuous.comp
      ((continuous_apply (⟨w, h⟩ : RP K)).comp continuous_fst)
  · have c := not_isReal_iff_isComplex.1 h
    have : (fun y => bk (K := K) y w) = fun y => (isometryEquivComplexOfIsComplex c).symm (y.2 ⟨w, c⟩) :=
      funext fun y => dif_neg h
    exact this ▸ (isometryEquivComplexOfIsComplex c).symm.continuous.comp
      ((continuous_apply (⟨w, c⟩ : CP K)).comp continuous_snd)
theorem psi_symm (y : B K) : psi.symm y = ((bk y.1, y.2) : InfiniteAdeleRing K × FiniteAdeles₄ K) := by
  refine psi.symm_apply_eq.2 (Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl)
  · show _ = ringEquivRealOfIsReal w.2 (bk y.1 w.1)
    rw [show bk y.1 w.1 = (ringEquivRealOfIsReal w.2).symm (y.1.1 w) from dif_pos w.2, RingEquiv.apply_symm_apply]
  · have h : ¬ w.1.IsReal := not_isReal_iff_isComplex.2 w.2
    show _ = ringEquivComplexOfIsComplex w.2 (bk y.1 w.1)
    rw [show bk y.1 w.1 = (ringEquivComplexOfIsComplex w.2).symm (y.1.2 w) from dif_neg h, RingEquiv.apply_symm_apply]
theorem psi_symm_cont : Continuous (psi.symm : B K → Ad K) := by
  have : (psi.symm : B K → Ad K) = fun y => ((bk y.1, y.2) : InfiniteAdeleRing K × FiniteAdeles₄ K) := funext psi_symm
  rw [this]
  exact (continuous_toInfiniteAdele₂.comp continuous_fst).prodMk continuous_snd
def fwd : G K →* AdelicGLTwo₄ K :=
  ((MonoidHom.pi fun w => GeneralLinearGroup.map (re w)).prod
    (MonoidHom.pi fun w => GeneralLinearGroup.map (co w))).prod (GeneralLinearGroup.map sn)
theorem fwd_cont : Continuous (fwd : G K → AdelicGLTwo₄ K) :=
  ((continuous_pi fun w => glmap_cont (re_cont w)).prodMk
    (continuous_pi fun w => glmap_cont (co_cont w))).prodMk (glmap_cont continuous_finitePart₆)
def ent (h : AdelicGLTwo₄ K) : M2 (B K) := Matrix.of fun i j =>
  ((fun w => (h.1.1 w).val i j, fun w => (h.1.2 w).val i j), h.2.val i j)
theorem ent_one : ent (1 : AdelicGLTwo₄ K) = 1 := by
  refine Matrix.ext fun i j => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    by_cases h : i = j <;> simp [ent, Matrix.one_apply, h]
theorem ent_mul (a b : AdelicGLTwo₄ K) : ent (a * b) = ent a * ent b := by
  refine Matrix.ext fun i j => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp [ent, Matrix.mul_apply, Fin.sum_univ_two]
def T (h : AdelicGLTwo₄ K) : M2 (Ad K) := psi.symm.mapMatrix (ent h)
theorem T_one : T (1 : AdelicGLTwo₄ K) = 1 := by rw [T, ent_one, map_one]
theorem T_mul (a b : AdelicGLTwo₄ K) : T (a * b) = T a * T b := by simp only [T, ent_mul, map_mul]
theorem T_cont : Continuous (T : AdelicGLTwo₄ K → M2 (Ad K)) := by
  refine continuous_matrix fun i j => psi_symm_cont.comp ?_
  have a (w : RP K) : Continuous fun h : AdelicGLTwo₄ K => (h.1.1 w).val i j := by
    have : Continuous fun h : AdelicGLTwo₄ K => h.1.1 w := (continuous_apply w).comp continuous_fst.fst
    exact (Units.continuous_val.comp this).matrix_elem i j
  have b (w : CP K) : Continuous fun h : AdelicGLTwo₄ K => (h.1.2 w).val i j := by
    have : Continuous fun h : AdelicGLTwo₄ K => h.1.2 w := (continuous_apply w).comp continuous_fst.snd
    exact (Units.continuous_val.comp this).matrix_elem i j
  have c : Continuous fun h : AdelicGLTwo₄ K => h.2.val i j :=
    (Units.continuous_val.comp continuous_snd).matrix_elem i j
  exact ((continuous_pi a).prodMk (continuous_pi b)).prodMk c
def bw (h : AdelicGLTwo₄ K) : G K := ⟨T h, T h⁻¹, by rw [← T_mul, mul_inv_cancel, T_one],
  by rw [← T_mul, inv_mul_cancel, T_one]⟩
theorem continuous_backwardMap : Continuous (bw : AdelicGLTwo₄ K → G K) :=
  Units.continuous_iff.2 ⟨T_cont, T_cont.comp continuous_inv⟩
theorem backwardMap_forwardMap (g : G K) : bw (fwd g) = g :=
  Units.ext (Matrix.ext fun i j => psi.symm_apply_apply (g.val i j))
theorem forwardMap_backwardMap (h : AdelicGLTwo₄ K) : fwd (bw h) = h := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun i j => ?_))
    (funext fun w => Units.ext (Matrix.ext fun i j => ?_))) (Units.ext (Matrix.ext fun i j => ?_))
  · exact congrFun (congrArg (fun y : B K => y.1.1) (psi.apply_symm_apply (ent h i j))) w
  · exact congrFun (congrArg (fun y : B K => y.1.2) (psi.apply_symm_apply (ent h i j))) w
  · exact congrArg (fun y : B K => y.2) (psi.apply_symm_apply (ent h i j))
def e : G K ≃ₜ* AdelicGLTwo₄ K where
  toFun := fwd
  invFun := bw
  left_inv := backwardMap_forwardMap
  right_inv := forwardMap_backwardMap
  map_mul' := map_mul fwd
  continuous_toFun := fwd_cont
  continuous_invFun := continuous_backwardMap
theorem e_isE : IsE (e : G K ≃ₜ* AdelicGLTwo₄ K) := fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩
end Iso
end GT
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace GT
namespace Iso
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
section gen
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
theorem map_emb_one (ι : A →ₙ+* B) (f : B →+* C) (h : ∀ x, f (ι x) = 0) (g : GL (Fin 2) A) :
    GeneralLinearGroup.map f (emb ι g) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = (1 : Matrix _ _ C) i j
  by_cases e : i = j <;> simp [Matrix.one_apply, e, h]
theorem map_emb_self (ι : A →ₙ+* B) (f : B →+* A) (h : ∀ x, f (ι x) = x) (g : GL (Fin 2) A) :
    GeneralLinearGroup.map f (emb ι g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = g.val i j
  by_cases e : i = j <;> simp [e, h]
theorem map_diag (f : A →+* C) (a : Aˣ) (c : Cˣ) (h : f a = c) :
    GeneralLinearGroup.map f (diag a a) = GeneralLinearGroup.scalar (Fin 2) c := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((diag a a).val i j) = (Matrix.scalar (Fin 2) (c : C)) i j
  fin_cases i <;> fin_cases j <;> simp [diag, h]
end gen
variable {K : Type} [Field K] [NumberField K] {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem e_ext (he : IsE e) (g : G K) (y : AdelicGLTwo₄ K)
    (h1 : ∀ w, GeneralLinearGroup.map (re w) g = y.1.1 w)
    (h2 : ∀ w, GeneralLinearGroup.map (co w) g = y.1.2 w)
    (h3 : GeneralLinearGroup.map sn g = y.2) : e g = y :=
  Prod.ext (Prod.ext (funext fun w => ((he g).1 w).trans (h1 w))
    (funext fun w => ((he g).2.1 w).trans (h2 w))) ((he g).2.2.trans h3)
theorem re_alg (w : RP K) (x : K) : re w (algebraMap K (Ad K) x) = reE w x :=
  (congrArg (fun y => y.1 w) (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K (x := x))).symm.trans
    (mixedEmbedding.mixedEmbedding_apply_isReal K x w)
theorem co_alg (w : CP K) (x : K) : co w (algebraMap K (Ad K) x) = coE w x :=
  (congrArg (fun y => y.2 w) (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K (x := x))).symm.trans
    (mixedEmbedding.mixedEmbedding_apply_isComplex K x w)
theorem e_rat (he : IsE e) (γ : GL (Fin 2) K) :
    e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ :=
  e_ext he _ _ (fun w => Units.ext (Matrix.ext fun _ _ => re_alg w _))
    (fun w => Units.ext (Matrix.ext fun _ _ => co_alg w _)) (Units.ext (Matrix.ext fun _ _ => rfl))
theorem e_fin (he : IsE e) (v : Pl K) (k : GL (Fin 2) (Fv K v)) : e (jFin v k) = finitePlaceEmbeddingGL v k := by
  refine e_ext he _ _ (fun w => ?_) (fun w => ?_) (gl_ext fun u => ?_)
  · refine (map_emb_one _ _ (fun x => ?_) k).trans rfl
    exact map_zero (ringEquivRealOfIsReal w.2)
  · refine (map_emb_one _ _ (fun x => ?_) k).trans rfl
    exact map_zero (ringEquivComplexOfIsComplex w.2)
  · have c : ∀ x : G K, cp u (GeneralLinearGroup.map sn x) =
        GeneralLinearGroup.map ((ev u).comp sn) x := fun x => Units.ext rfl
    rw [c]
    by_cases h : u = v
    · subst h
      rw [cp_jF_snd]
      exact map_emb_self _ _ (fun x => RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) _ x) k
    · rw [localComponent_finiteEmbedding_of_ne₂ h]
      exact map_emb_one _ _ (fun x => RestrictedProduct.single_eq_of_ne (fun w : Pl K => w.adicCompletionIntegers K) x h) k
theorem e_re (he : IsE e) (w : RP K) (h : GL (Fin 2) ℝ) :
    e (jInf w.1 (ringEquivRealOfIsReal w.2) h) = jR w h := by
  refine e_ext he _ _ (fun w' => ?_) (fun w' => ?_) (map_emb_one _ _ (fun x => rfl) h)
  · by_cases c : w' = w
    · subst c
      refine (map_emb_self _ _ (fun x => ?_) h).trans (show (jR w' h).1.1 w' = h from Pi.mulSingle_eq_same _ _).symm
      show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w'.1 _ w'.1) = x
      rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
    · refine (map_emb_one _ _ (fun x => ?_) h).trans (show (jR w h).1.1 w' = 1 from Pi.mulSingle_eq_of_ne c _).symm
      show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
      rw [Pi.single_eq_of_ne (fun e => c (Subtype.ext e)), map_zero]
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    have c : w'.1 ≠ w.1 := fun e => not_isReal_iff_isComplex.2 w'.2 (e ▸ w.2)
    show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
    rw [Pi.single_eq_of_ne c, map_zero]
theorem e_co (he : IsE e) (w : CP K) (h : GL (Fin 2) ℂ) :
    e (jInf w.1 (ringEquivComplexOfIsComplex w.2) h) = jC w h := by
  refine e_ext he _ _ (fun w' => ?_) (fun w' => ?_) (map_emb_one _ _ (fun x => rfl) h)
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    have c : w'.1 ≠ w.1 := fun e => not_isReal_iff_isComplex.2 w.2 (e ▸ w'.2)
    show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
    rw [Pi.single_eq_of_ne c, map_zero]
  · by_cases c : w' = w
    · subst c
      refine (map_emb_self _ _ (fun x => ?_) h).trans (show (jC w' h).1.2 w' = h from Pi.mulSingle_eq_same _ _).symm
      show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w'.1 _ w'.1) = x
      rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
    · refine (map_emb_one _ _ (fun x => ?_) h).trans (show (jC w h).1.2 w' = 1 from Pi.mulSingle_eq_of_ne c _).symm
      show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
      rw [Pi.single_eq_of_ne (fun e => c (Subtype.ext e)), map_zero]
def uB (z : IdeleGroup₃ K) : (B K)ˣ where
  val := ((fun w => (z.1.1 w : ℝ), fun w => (z.1.2 w : ℂ)), z.2.val)
  inv := ((fun w => ((z.1.1 w)⁻¹ : ℝˣ).val, fun w => ((z.1.2 w)⁻¹ : ℂˣ).val), z.2⁻¹.val)
  val_inv := Prod.ext (Prod.ext (funext fun w => (z.1.1 w).mul_inv) (funext fun w => (z.1.2 w).mul_inv)) z.2.mul_inv
  inv_val := Prod.ext (Prod.ext (funext fun w => (z.1.1 w).inv_mul) (funext fun w => (z.1.2 w).inv_mul)) z.2.inv_mul
theorem e_cen (he : IsE e) (z : IdeleGroup₃ K) : ∃ z', e (diag z' z') = scA z := by
  refine ⟨Units.mapEquiv (psi.symm : B K ≃+* Ad K).toMulEquiv (uB z), e_ext he _ _ (fun w => ?_) (fun w => ?_) ?_⟩
  · exact map_diag _ _ _ (congrFun (congrArg (fun y : B K => y.1.1) (psi.apply_symm_apply (uB z).val)) w)
  · exact map_diag _ _ _ (congrFun (congrArg (fun y : B K => y.1.2) (psi.apply_symm_apply (uB z).val)) w)
  · exact map_diag _ _ _ (congrArg (fun y : B K => y.2) (psi.apply_symm_apply (uB z).val))
end Iso
theorem isoA : IsoA := fun _ _ _ => ⟨Iso.e, Iso.e_isE⟩
theorem isoB : IsoB := fun _ _ _ _ he => ⟨Iso.e_rat he, Iso.e_fin he, Iso.e_re he, Iso.e_co he, Iso.e_cen he⟩
end GT
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace.Completion
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
abbrev RationalAdelicGLTwo := MaassForm.AdelicGLTwo ℚ ∅
def ps : Ad ℚ ≃+* SymplecticTransfer.RR ℚ ∅ × SymplecticTransfer.Af ℚ ∅ := Iso.psi.trans (AutomorphicRepresentationsGL.CM.adSplit ∅)
def E : G ℚ ≃ₜ* RationalAdelicGLTwo := (Iso.e (K := ℚ)).trans (AutomorphicRepresentationsGL.CM.AdelicGLEquiv ∅ (Equiv.refl _))
def p1 : Ad ℚ →+* SymplecticTransfer.RR ℚ ∅ := (RingHom.fst _ _).comp ps.toRingHom
def p2 : Ad ℚ →+* SymplecticTransfer.Af ℚ ∅ := (RingHom.snd _ _).comp ps.toRingHom
theorem E_eq (g : G ℚ) : E g = (GeneralLinearGroup.map p1 g, GeneralLinearGroup.map p2 g) := rfl
theorem adelic_transport_eq (g : G ℚ) : E g = AutomorphicRepresentationsGL.CM.AdelicGLEquiv ∅ (Equiv.refl _) (Iso.e g) := rfl
theorem p1_alg (x : ℚ) : p1 (algebraMap ℚ (Ad ℚ) x) = SymplecticTransfer.toSemilocalRing ℚ ∅ x :=
  Prod.ext (funext fun w => Iso.re_alg (AutomorphicRepresentationsGL.CM.rp w) x) (funext fun v => (Finset.notMem_empty _ v.2).elim)
theorem p2_alg (x : ℚ) : p2 (algebraMap ℚ (Ad ℚ) x) = SymplecticTransfer.toFiniteAdelesAway ℚ ∅ x := SymplecticTransfer.finiteAdelesAway_ext fun v => rfl
theorem E_rat (γ : GL (Fin 2) ℚ) : E (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ) = SymplecticTransfer.rationalToAdelicGL₃ γ :=
  Prod.ext (Units.ext (Matrix.ext fun _ _ => p1_alg _)) (Units.ext (Matrix.ext fun _ _ => p2_alg _))
open scoped Classical in
theorem E_inf (w : InfinitePlace ℚ) (hw : w.IsReal) (h : GL (Fin 2) ℝ) :
    E (jInf w (ringEquivRealOfIsReal hw) h) = MaassForm.jR ∅ h := by
  rw [adelic_transport_eq, Iso.e_re (e := Iso.e) Iso.e_isE ⟨w, hw⟩ h]
  refine Prod.ext (Units.ext (Matrix.ext fun a b => Prod.ext (funext fun x => ?_) (funext fun v => (Finset.notMem_empty _ v.2).elim)))
    (Units.ext (Matrix.ext fun a b => SymplecticTransfer.finiteAdelesAway_ext fun v => ?_))
  swap
  · show AutomorphicRepresentationsGL.ev v.1 ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ ℚ)) a b) = SymplecticTransfer.finiteAdeleEval v ((1 : Matrix (Fin 2) (Fin 2) (SymplecticTransfer.Af ℚ ∅)) a b)
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  have e : AutomorphicRepresentationsGL.CM.rp x = ⟨w, hw⟩ := Subtype.ext (Subsingleton.elim _ _)
  show ((AutomorphicRepresentationsGL.jR ⟨w, hw⟩ h).1.1 (AutomorphicRepresentationsGL.CM.rp x)).val a b = h.val a b
  rw [e]
  exact congrArg (fun y : GL (Fin 2) ℝ => y.val a b) (Pi.mulSingle_eq_same _ _)
theorem E_fin (v : Pl ℚ) (k : GL (Fin 2) (Fv ℚ v)) : E (jFin v k) = MaassForm.eV ⟨v, by simp⟩ k := by
  rw [adelic_transport_eq, Iso.e_fin (e := Iso.e) Iso.e_isE v k]
  refine Prod.ext (Units.ext (Matrix.ext fun a b => Prod.ext (funext fun x => ?_) (funext fun u => (Finset.notMem_empty _ u.2).elim))) ?_
  · show (1 : Matrix (Fin 2) (Fin 2) ℝ) a b = ((1 : Matrix (Fin 2) (Fin 2) (SymplecticTransfer.RR ℚ ∅)) a b).1 x
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  show (AutomorphicRepresentationsGL.CM.AdelicGLEquiv ∅ (Equiv.refl _) (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k)).2 = SymplecticTransfer.localToFiniteAdelicGL₂ ⟨v, Finset.notMem_empty v⟩ k
  have sp := SymplecticTransfer.finitePlaceEmbeddingGL_spec (F := ℚ) (S0 := ∅) (ι := Fin 2) ⟨v, Finset.notMem_empty v⟩ k
  refine SymplecticTransfer.EmbAt.unique (v := ⟨v, Finset.notMem_empty v⟩) (g := k) ⟨?_, fun u hu => ?_⟩ sp
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact congrArg (fun y : GL (Fin 2) (Fv ℚ v) => y.val a b) (AutomorphicRepresentationsGL.Loc.cp_jF_snd v k)
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact congrArg (fun y : GL (Fin 2) (Fv ℚ u.1) => y.val a b)
      (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (fun e => hu (Subtype.ext e)) k)
theorem map_n {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    GeneralLinearGroup.map f (n x) = MaassForm.nn (f x) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [n, MaassForm.nn])
theorem E_n (x : Ad ℚ) : E (n x) = (MaassForm.nn (p1 x), MaassForm.nn (p2 x)) :=
  Prod.ext (map_n p1 x) (map_n p2 x)
theorem nn_rad {A : Type} [CommRing A] (x : A) : SymplecticTransfer.Rad MaassForm.wt0 (MaassForm.nn x).val := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [MaassForm.wt0, MaassForm.nn] at h ⊢
theorem E_n_rad (x : Ad ℚ) : E (n x) ∈ SymplecticTransfer.adelicUnipotentRadicalGL ℚ ∅ (Fin 2) MaassForm.wt0 := by
  rw [E_n]
  exact SymplecticTransfer.mem_adelicRadicalGL_iff.2 ⟨nn_rad _, nn_rad _⟩
open scoped Classical in
def io (w : InfinitePlace ℚ) (hw : w.IsReal) (t : ℝ) : Ad ℚ :=
  (Pi.single (M := fun w : InfinitePlace ℚ => w.Completion) w ((ringEquivRealOfIsReal hw).symm t), 0)
open scoped Classical in
theorem jInf_n (w : InfinitePlace ℚ) (hw : w.IsReal) (t : ℝ) :
    jInf w (ringEquivRealOfIsReal hw) (n t) = n (io w hw t) :=
  Units.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jInf, emb, n, Units.map, io, Matrix.sub_apply] <;> rfl)
open scoped Classical in
theorem continuous_realPlaceInclusion₃ (w : InfinitePlace ℚ) (hw : w.IsReal) : Continuous (io w hw) := by
  refine Continuous.prodMk ?_ continuous_const
  have c : Continuous (ringEquivRealOfIsReal hw).symm := (isometryEquivRealOfIsReal hw).symm.continuous
  exact (continuous_single (A := fun w : InfinitePlace ℚ => w.Completion) w).comp c
end ClassicalMaassDictionary
end GT
end
end
