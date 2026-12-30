import Gln.ArtinConjecture.GaloisFields.Statements.Periods.PeriodInvariance
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ConjugatePlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_lift
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def adeleInfinitePart : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _

def PI {N : ℕ} (x : RamanujanSelberg.G k N) : Prop := x.val.map (adeleInfinitePart (k := k)) = 1

theorem trivialInfinitePart_one {N : ℕ} : PI (1 : RamanujanSelberg.G k N) := by
  unfold PI; rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem trivialInfinitePart_mul {N : ℕ} {x y : RamanujanSelberg.G k N} (hx : PI x) (hy : PI y) : PI (x * y) := by
  unfold PI at *; rw [Units.val_mul, Matrix.map_mul, hx, hy, one_mul]

theorem cst_cst {a b : RamanujanSelberg.Pl k} (h : a = b) (h' : b = a) (q : b.adicCompletion k) : cst h (cst h' q) = q := by
  subst h; rfl

theorem single_cast {a b : RamanujanSelberg.Pl k} (h : a = b) (q : a.adicCompletion k) :
    (RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) a q) b = cst h q := by
  subst h; exact RestrictedProduct.single_eq_same _ _ _

theorem finiteAdele_apply_eq_cast {a b : RamanujanSelberg.Pl k} (h : a = b) (x : FiniteAdeleRing (𝓞 k) k) : x b = cst h (x a) := by
  subst h; rfl

theorem E_cc (u : RamanujanSelberg.Pl k) (q : (conjOf (conjOf u)).adicCompletion k) :
    E (conjOf u) q = (E u).symm (cst (ArtinGaloisProofs.g1true.conjOf_conjOf u) q) := by
  have hs : ∀ a : k, (E u).symm (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := fun a => by
    rw [RingEquiv.symm_apply_eq, E_alg, IsCMField.complexConj_apply_apply]
  have := ext_cont (E (conjOf u)).toRingHom ((E u).symm.toRingHom.comp (cst (ArtinGaloisProofs.g1true.conjOf_conjOf u)).toRingHom)
    (E_cont _) ((E_symm_cont u).comp (cst_cont _)) (fun a => by
      simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.coe_comp, Function.comp_apply]
      rw [E_alg, cst_alg, hs])
  exact congrArg (fun f : _ →+* _ => f q) this

theorem conjOf_inj {a b : RamanujanSelberg.Pl k} (h : conjOf a = conjOf b) : a = b := by
  rw [← ArtinGaloisProofs.g1true.conjOf_conjOf a, h, ArtinGaloisProofs.g1true.conjOf_conjOf]

def sgF (u : RamanujanSelberg.Pl k) (q : u.adicCompletion k) : FiniteAdeleRing (𝓞 k) k :=
  RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) u q

theorem finiteAdeleSingle_same (u : RamanujanSelberg.Pl k) (q : u.adicCompletion k) : sgF u q u = q :=
  RestrictedProduct.single_eq_same _ _ _

theorem finiteAdeleSingle_of_ne {t u : RamanujanSelberg.Pl k} (h : t ≠ u) (q : u.adicCompletion k) : sgF u q t = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h

theorem finiteAdeleSingle_eq_cast {a b : RamanujanSelberg.Pl k} (h : a = b) (q : a.adicCompletion k) : sgF a q b = cst h q := by
  subst h; exact finiteAdeleSingle_same _ _

theorem sig_single (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (u : RamanujanSelberg.Pl k) (q : u.adicCompletion k) :
    ArtinGaloisProofs.a12_conj.sig c (sgF u q) = sgF (conjOf u) ((E u).symm q) := by
  have key : ∀ t : RamanujanSelberg.Pl k, (ArtinGaloisProofs.a12_conj.sig c (sgF u q)) t = (sgF (conjOf u) ((E u).symm q)) t := by
    intro t
    rw [ArtinGaloisProofs.AdditiveCharacterNormalisation.sig_apply c hc]
    by_cases ht : t = conjOf u
    · subst ht
      rw [finiteAdeleSingle_same, finiteAdeleSingle_eq_cast (ArtinGaloisProofs.g1true.conjOf_conjOf u).symm, E_cc, cst_cst]
    · have h1 : conjOf t ≠ u := fun e => ht (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
      rw [finiteAdeleSingle_of_ne h1, map_zero, finiteAdeleSingle_of_ne ht]
  apply RestrictedProduct.ext; intro t; exact key t

theorem jFin_val {N : ℕ} (u : RamanujanSelberg.Pl k) (z : GL (Fin N) (u.adicCompletion k)) (i j : Fin N) :
    (RamanujanSelberg.finitePlaceEmbedding u z).val i j = (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j +
      ArtinGaloisProofs.a12_conj.inF (sgF u (z.val i j - (1 : Matrix (Fin N) (Fin N) (u.adicCompletion k)) i j)) := rfl

theorem cpt_val {N : ℕ} (t : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) (i j : Fin N) :
    (ArtinGalois.AutomorphicAnalyticInputs.cpt t x).val i j = (x.val i j).2 t := rfl

theorem one_snd {N : ℕ} (t : RamanujanSelberg.Pl k) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 t = (1 : Matrix (Fin N) (Fin N) (t.adicCompletion k)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

theorem one_fst {N : ℕ} (i j : Fin N) :
    adeleInfinitePart ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) = (1 : Matrix (Fin N) (Fin N) (InfiniteAdeleRing k)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem trivialInfinitePart_jFin {N : ℕ} (u : RamanujanSelberg.Pl k) (z : GL (Fin N) (u.adicCompletion k)) : PI (RamanujanSelberg.finitePlaceEmbedding u z) := by
  unfold PI; ext i j
  rw [Matrix.map_apply, jFin_val, map_add, one_fst]
  change _ + (0 : InfiniteAdeleRing k) = _
  rw [add_zero]

theorem cpt_jFin_self {N : ℕ} (u : RamanujanSelberg.Pl k) (z : GL (Fin N) (u.adicCompletion k)) : ArtinGalois.AutomorphicAnalyticInputs.cpt u (RamanujanSelberg.finitePlaceEmbedding u z) = z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_val, jFin_val]
  change ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u + sgF u _ u = _
  rw [one_snd, finiteAdeleSingle_same]; abel

theorem cpt_jFin_ne {N : ℕ} {t u : RamanujanSelberg.Pl k} (h : t ≠ u) (z : GL (Fin N) (u.adicCompletion k)) :
    ArtinGalois.AutomorphicAnalyticInputs.cpt t (RamanujanSelberg.finitePlaceEmbedding u z) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_val, jFin_val]
  change ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 t + sgF u _ t = _
  rw [one_snd, finiteAdeleSingle_of_ne h, add_zero]; rfl

theorem G_ext {N : ℕ} {x y : RamanujanSelberg.G k N} (h1 : x.val.map (adeleInfinitePart (k := k)) = y.val.map adeleInfinitePart)
    (h2 : ∀ t, ArtinGalois.AutomorphicAnalyticInputs.cpt t x = ArtinGalois.AutomorphicAnalyticInputs.cpt t y) : x = y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  apply Prod.ext
  · exact congrFun (congrFun h1 i) j
  · apply RestrictedProduct.ext; intro t
    exact congrArg (fun g : GL (Fin N) (t.adicCompletion k) => g.val i j) (h2 t)

theorem jFin_comm {N : ℕ} {u u' : RamanujanSelberg.Pl k} (h : u ≠ u') (a : GL (Fin N) (u.adicCompletion k))
    (b : GL (Fin N) (u'.adicCompletion k)) : RamanujanSelberg.finitePlaceEmbedding u a * RamanujanSelberg.finitePlaceEmbedding u' b = RamanujanSelberg.finitePlaceEmbedding u' b * RamanujanSelberg.finitePlaceEmbedding u a := by
  apply G_ext
  · rw [trivialInfinitePart_mul (trivialInfinitePart_jFin u a) (trivialInfinitePart_jFin u' b), trivialInfinitePart_mul (trivialInfinitePart_jFin u' b) (trivialInfinitePart_jFin u a)]
  · intro t
    rw [map_mul, map_mul]
    by_cases ht : t = u
    · subst ht; rw [cpt_jFin_ne h, mul_one, one_mul]
    · rw [cpt_jFin_ne ht]
      by_cases ht' : t = u'
      · subst ht'; rw [mul_one, one_mul]
      · rw [cpt_jFin_ne ht', one_mul]

theorem c_one (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N : ℕ} (i j : Fin N) :
    c ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) = (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem e_one {a b : RamanujanSelberg.Pl k} (e : a.adicCompletion k ≃+* b.adicCompletion k) {N : ℕ} (i j : Fin N) :
    e ((1 : Matrix (Fin N) (Fin N) (a.adicCompletion k)) i j) = (1 : Matrix (Fin N) (Fin N) (b.adicCompletion k)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem bar_jFin (g : GlobalChoices k) {N : ℕ} (u : RamanujanSelberg.Pl k) (z : GL (Fin N) (u.adicCompletion k)) :
    g.bar (RamanujanSelberg.finitePlaceEmbedding u z) = RamanujanSelberg.finitePlaceEmbedding (conjOf u) (Matrix.GeneralLinearGroup.map (E u).symm.toRingHom z) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change g.c ((RamanujanSelberg.finitePlaceEmbedding u z).val i j) = _
  rw [jFin_val, jFin_val, map_add, c_one]
  erw [ArtinGaloisProofs.a12_conj.map_inF g.c g.hc, sig_single g.c g.hc, map_sub, e_one]
  rfl

theorem cpt_bar (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N) :
    ArtinGalois.AutomorphicAnalyticInputs.cpt w (g.bar y) = Matrix.GeneralLinearGroup.map (E w).toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) y) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_val]
  change (g.c (y.val i j)).2 w = _
  rw [ArtinGaloisProofs.AdditiveCharacterNormalisation.c_snd g.c g.hc]; rfl

theorem bar_bar (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change g.c (g.c (x.val i j)) = _
  exact ArtinGaloisProofs.a12_conj.c_invol g.c g.hc _

theorem bar_mul (g : GlobalChoices k) {N : ℕ} (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := map_mul _ _ _

theorem mem_fixedGroup_of_bar_eq (g : GlobalChoices k) {N : ℕ} {x : RamanujanSelberg.G k N} (h : g.bar x = x) : x ∈ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g N := h

end ArtinGaloisProofs.a12_lift
