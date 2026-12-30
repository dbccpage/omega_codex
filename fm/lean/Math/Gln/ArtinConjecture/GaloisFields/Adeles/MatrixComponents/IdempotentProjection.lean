import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.DecompositionAssembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PureTensorDecomposition
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section gen
variable {R : Type} [CommRing R] {N : ℕ}
def pM (e : R) (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := e • M + (1 - e) • 1

theorem idempotentProjMatrix_one (e : R) : pM e (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  simp only [pM, ← add_smul, add_sub_cancel, one_smul]

theorem idempotentProjMatrix_mul {e : R} (he : e * e = e) (M M' : Matrix (Fin N) (Fin N) R) :
    pM e (M * M') = pM e M * pM e M' := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * (1 - e) = 1 - e := by linear_combination he
  simp only [pM, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul,
    he, h2, mul_comm (1 - e) e, h1, zero_smul, add_zero, zero_add]

theorem pM_mul_pM_of_mul_eq_zero {e f : R} (hef : e * f = 0) (M : Matrix (Fin N) (Fin N) R) :
    pM e M * pM f M = pM (e + f) M := by
  have h0 : f * e = 0 := by rw [mul_comm]; exact hef
  have h1 : (1 - f) * e = e := by linear_combination -hef
  have h2 : f * (1 - e) = f := by linear_combination -hef
  have h3 : (1 - f) * (1 - e) = 1 - (e + f) := by linear_combination hef
  simp only [pM, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul]
  rw [h0, h1, h2, h3, zero_smul, zero_add, add_smul]
  abel

theorem pM_one_eq_self (M : Matrix (Fin N) (Fin N) R) : pM 1 M = M := by simp [pM]

theorem map_pM_eq_pM_map {S : Type} [CommRing S] (f : R →+* S) (e : R) (M : Matrix (Fin N) (Fin N) R) :
    (pM e M).map f = pM (f e) (M.map f) := by
  ext a b
  simp only [pM, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [map_add, map_mul, map_sub]

theorem pM_zero_eq_one (M : Matrix (Fin N) (Fin N) R) : pM 0 M = 1 := by simp [pM]

def pG (e : R) (he : e * e = e) : GL (Fin N) R →* GL (Fin N) R :=
  Units.map (show Matrix (Fin N) (Fin N) R →* Matrix (Fin N) (Fin N) R from
    { toFun := pM e, map_one' := idempotentProjMatrix_one e, map_mul' := idempotentProjMatrix_mul he })

theorem idempotentProjGL_val (e : R) (he : e * e = e) (g : GL (Fin N) R) : (pG e he g).val = pM e g.val := rfl
end gen

section selfDualEulerProduct_of_whittakerL1Bound
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
def hF (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
def hA (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp (RingHom.fst _ _))

theorem cpt_val (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) : (cpt w x).val = x.val.map (hF w) := rfl
theorem infiniteComponent_eq_map (w : InfinitePlace k) (x : RamanujanSelberg.G k N) : cI w x = x.val.map (hA w) := rfl

theorem ad_ext (a b : RamanujanSelberg.Ad k) (h1 : a.1 = b.1) (h2 : ∀ w, hF w a = hF w b) : a = b :=
  Prod.ext h1 (Subtype.ext (funext fun w => h2 w))

def eInf : RamanujanSelberg.Ad k := (1, 0)
def finiteAdeleIndicator (T : Finset (RamanujanSelberg.Pl k)) : FiniteAdeleRing (𝓞 k) k :=
  ⟨fun w => if w ∈ T then 1 else 0, Filter.Eventually.of_forall fun w => by
    show (if w ∈ T then (1 : w.adicCompletion k) else 0) ∈ w.adicCompletionIntegers k
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩
def eT (T : Finset (RamanujanSelberg.Pl k)) : RamanujanSelberg.Ad k := (0, finiteAdeleIndicator T)
def eR (T : Finset (RamanujanSelberg.Pl k)) : RamanujanSelberg.Ad k := 1 - eInf - eT T

theorem hF_eInf (w : RamanujanSelberg.Pl k) : hF w (eInf : RamanujanSelberg.Ad k) = 0 := rfl
theorem hF_eT (T : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.Pl k) : hF w (eT T) = if w ∈ T then 1 else 0 := rfl
theorem hA_eInf_eq_one (w : InfinitePlace k) : hA w (eInf : RamanujanSelberg.Ad k) = 1 := by
  show (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)) 1 = 1
  exact map_one _
theorem hA_eT_eq_zero (T : Finset (RamanujanSelberg.Pl k)) (w : InfinitePlace k) : hA w (eT T) = 0 := by
  show (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)) 0 = 0
  exact map_zero _
theorem finiteComponent_complIdempotent (T : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.Pl k) : hF w (eR T) = if w ∈ T then 0 else 1 := by
  simp only [eR, map_sub, map_one, hF_eInf, hF_eT]; split_ifs <;> simp
theorem hA_eR_eq_zero (T : Finset (RamanujanSelberg.Pl k)) (w : InfinitePlace k) : hA w (eR T) = 0 := by
  simp only [eR, map_sub, map_one, hA_eInf_eq_one, hA_eT_eq_zero]; simp

theorem eInf_idem : (eInf : RamanujanSelberg.Ad k) * eInf = eInf :=
  ad_ext _ _ (by show (1 : InfiniteAdeleRing k) * 1 = 1; exact mul_one _) fun w => by
    rw [map_mul, hF_eInf, mul_zero]
theorem eT_idem (T : Finset (RamanujanSelberg.Pl k)) : eT T * eT T = eT T :=
  ad_ext _ _ (by show (0 : InfiniteAdeleRing k) * 0 = 0; exact mul_zero _) fun w => by
    rw [map_mul, hF_eT]; split_ifs <;> simp
theorem eInf_eT (T : Finset (RamanujanSelberg.Pl k)) : (eInf : RamanujanSelberg.Ad k) * eT T = 0 :=
  ad_ext _ _ (by show (1 : InfiniteAdeleRing k) * 0 = 0; exact mul_zero _) fun w => by
    rw [map_mul, hF_eInf, zero_mul, map_zero]
theorem eR_mul_self (T : Finset (RamanujanSelberg.Pl k)) : eR T * eR T = eR T := by
  have ha := (eInf_idem (k := k)); have hb := eT_idem (k := k) T; have hab := eInf_eT (k := k) T
  unfold eR; linear_combination ha + hb + 2 * hab
theorem idempotent_add_mul_complIdempotent (T : Finset (RamanujanSelberg.Pl k)) : (eInf + eT T) * eR T = 0 := by
  have ha := (eInf_idem (k := k)); have hb := eT_idem (k := k) T; have hab := eInf_eT (k := k) T
  unfold eR; linear_combination -ha - hb - 2 * hab

theorem split3 (T : Finset (RamanujanSelberg.Pl k)) (g : RamanujanSelberg.G k N) :
    g = pG eInf eInf_idem g * pG (eT T) (eT_idem T) g * pG (eR T) (eR_mul_self T) g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, idempotentProjGL_val, idempotentProjGL_val, idempotentProjGL_val, pM_mul_pM_of_mul_eq_zero (eInf_eT T), pM_mul_pM_of_mul_eq_zero (idempotent_add_mul_complIdempotent T)]
  have : eInf + eT T + eR T = (1 : RamanujanSelberg.Ad k) := by unfold eR; ring
  rw [this, pM_one_eq_self]

theorem finiteComponent_idempotentProjGL (w : RamanujanSelberg.Pl k) (e : RamanujanSelberg.Ad k) (he : e * e = e) (g : RamanujanSelberg.G k N) :
    (cpt w (pG e he g)).val = pM (hF w e) (cpt w g).val := by
  show (pM e g.val).map (hF w) = pM (hF w e) (g.val.map (hF w))
  exact map_pM_eq_pM_map _ _ _
theorem infiniteComponent_idempotentProjGL (w : InfinitePlace k) (e : RamanujanSelberg.Ad k) (he : e * e = e) (g : RamanujanSelberg.G k N) :
    cI w (pG e he g) = pM (hA w e) (cI w g) := by
  show (pM e g.val).map (hA w) = pM (hA w e) (g.val.map (hA w))
  exact map_pM_eq_pM_map _ _ _

theorem eq_of_arch (a a' : RamanujanSelberg.G k N) (ha : ∀ w, cpt w a = 1) (ha' : ∀ w, cpt w a' = 1) (h : ∀ w, cI w a = cI w a') :
    a = a' := by
  apply Units.ext; ext i j
  apply ad_ext
  · funext w
    have := congrFun (congrFun (h w) i) j
    rw [infiniteComponent_eq_map, infiniteComponent_eq_map, Matrix.map_apply, Matrix.map_apply] at this
    exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).injective this
  · intro w
    have e1 := congrArg (fun x : GL (Fin N) (w.adicCompletion k) => x.val i j) (ha w)
    have e2 := congrArg (fun x : GL (Fin N) (w.adicCompletion k) => x.val i j) (ha' w)
    change hF w (a.val i j) = _ at e1
    change hF w (a'.val i j) = _ at e2
    exact e1.trans e2.symm
end selfDualEulerProduct_of_whittakerL1Bound
end ArtinGaloisProofs.PureTensorDecomposition
