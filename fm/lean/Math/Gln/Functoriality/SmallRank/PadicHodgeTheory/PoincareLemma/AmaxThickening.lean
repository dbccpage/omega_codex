import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.CoproductBases
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
section

open CategoryTheory Ideal PadicHodge Function WittVector
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι)
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
theorem wittToAmaxModP_xi (B : Pf p) (m : ℕ) : wittToAmaxModP B m (WittVector.map B.s (xi p)) = 0 := by
  refine wittToAmaxModP_eq_zero _ _ _ (pow_mem_of_mem _ ?_ _ (pow_pos (Fact.out : p.Prime).pos _))
  change B.c0 (WittVector.map B.s (xi p)) ∈ B.tI
  rw [xi, map_sub, map_natCast, map_sub, map_natCast, B.p_zero, zero_sub, B.htI]
  exact neg_mem (mem_span_singleton_self _)
theorem Mp_zero (B : Pf p) : (p : B.M ⧸ span {(p : B.M)}) = 0 := QuotientModP.p_zero
def tmM (B : Pf p) (m : ℕ) (x : B.T) : B.M := algebraMap _ B.M (teichmuller p (x ^ p ^ m))
theorem wittToAmaxModP_teichmuller (B : Pf p) (m : ℕ) (x : B.T) :
    wittToAmaxModP B m (teichmuller p x) = Ideal.Quotient.mk _ (tmM B m x) :=
  congrArg (fun w => Ideal.Quotient.mk (span {(p : B.M)}) (algebraMap (WittVector p B.T) B.M w))
    ((WittVector.map_teichmuller p _ _).trans (congrArg (teichmuller p) (frob_pow B m x)))
theorem amaxMap_teichmullerAmax {B C : Pf p} (f : B ⟶ C) (m x) : Pf.AmaxAlgHom f (tmM B m x) = tmM C m (f.f x) :=
  (mM_algebraMap_eq_algebraMap_map f.f f.tI _).trans (by rw [WittVector.map_teichmuller, map_pow]; rfl)
theorem teichmullerAmax_mul (B : Pf p) (m x y) : tmM B m (x * y) = tmM B m x * tmM B m y := by
  simp only [tmM, mul_pow, map_mul]
theorem teichmullerAmax_structureMap (B : Pf p) (m x) : tmM B m (B.s x) = algebraMap (AmaxRing p) B.M (tmM (Pf.O p) m x) :=
  (amaxMap_teichmullerAmax B.perfectStructureMap m x).symm
def smoothModuleOfRing {Λ A : Type} [CommRing Λ] [CommRing A] (s : Λ →+* A)
    (ρ : Multiplicative (Gam p d) →* Module.End Λ (Via s)) (h : ∀ x, ∃ k, ∀ γ : Gam p d,
      (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → ρ (.ofAdd γ) x = x) : Sm.{0} Λ (Gam p d) :=
  ⟨Via s, ρ, fun x => (h x).elim fun k e => PerfectRingCohomology.L.sm _ x k e⟩
variable (hC : PerfectRingCohomology.L.C ι T)
include hC in
theorem exists_chartHom_amaxModP : ∃ y : R →+* (TiltedToricTower ι T).M ⧸ span {(p : (TiltedToricTower ι T).M)}, ∀ r w,
    TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r) → y r = wittToAmaxModP (TiltedToricTower ι T) D.m w := by
  have hk : RingHom.ker (TiltedToricTower.θ ι T 1) ≤ RingHom.ker (wittToAmaxModP (TiltedToricTower ι T) D.m) := by
    rw [hC.ker, span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨by simp [RingHom.mem_ker, Mp_zero], wittToAmaxModP_xi _ _⟩
  exact ⟨((TiltedToricTower.θ ι T 1).liftOfSurjective (hC.surj 1) ⟨_, hk⟩).comp
    ((Ideal.Quotient.mk _).comp (ToricTowerRing.r ι T)), fun r w h =>
    (congrArg ((TiltedToricTower.θ ι T 1).liftOfSurjective (hC.surj 1) ⟨_, hk⟩) h.symm).trans
      ((TiltedToricTower.θ ι T 1).liftOfRightInverse_comp_apply _ _ _ w)⟩
def yB : R →+* (TiltedToricTower ι T).M ⧸ span {(p : (TiltedToricTower ι T).M)} := (exists_chartHom_amaxModP D hC).choose
theorem chartHom_eq_wittToAmaxModP (r w) (h : TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r)) :
    yB D hC r = wittToAmaxModP (TiltedToricTower ι T) D.m w := (exists_chartHom_amaxModP D hC).choose_spec r w h
theorem yB_algebraMap_eq_omega1_nu (a : R₀) : yB D hC (algebraMap R₀ R a) = (D.th.obj (TiltedToricTower ι T)).ω₁ (D.ν a) := by
  obtain ⟨x, hx⟩ := (fl1 (p := p)).surj (ι a)
  have e : θ p (tm x) = ι a := (WittVector.fontaineTheta_teichmuller x).trans hx
  refine Eq.trans (chartHom_eq_wittToAmaxModP D hC _ _ ?_) (D.wittToAmaxModP_structureMap (TiltedToricTower ι T) a (tm x)
    (by rw [WittVector.teichmuller_coeff_zero, hx, sub_self]; exact dvd_zero _))
  rw [hC.θ_s, e]
  exact congrArg (fun y => Ideal.Quotient.mk (span {(p : ToricTowerRing ι T) ^ 1}) (algebraMap (IntegralBaseChange ι R) _ y))
    (RingHom.congr_fun (IntegralBaseChange.ro ι) a).symm
def cB : ThR D.ν R := Functor.Elements.mk (obj := D.th.obj (TiltedToricTower ι T)) ⟨yB D hC, RingHom.ext (yB_algebraMap_eq_omega1_nu D hC)⟩
theorem cB_apply_eq_lamW_of_theta_eq (r w) (h : TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r)) :
    (cB D hC).2.1 r = wittToAmaxModP (TiltedToricTower ι T) D.m w := chartHom_eq_wittToAmaxModP D hC r w h
def σB (γ : Gam p d) : cB D hC ⟶ cB D hC := ⟨D.th.map (TiltedToricTower.σ ι T γ), Subtype.ext (RingHom.ext fun r => by
  obtain ⟨w, h⟩ := hC.surj 1 (Ideal.Quotient.mk _ (ToricTowerRing.r ι T r))
  refine (congrArg (D.th.map (TiltedToricTower.σ ι T γ)).q (cB_apply_eq_lamW_of_theta_eq D hC r w h)).trans
    ((wittToAmaxModP_map _ _ w).symm.trans (cB_apply_eq_lamW_of_theta_eq D hC r _ ?_).symm)
  rw [hC.θ_σ, h]
  exact congrArg (Ideal.Quotient.mk _) ((ToricTowerRing.act ι T γ).commutes _))⟩
def eB (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : cB D hC ⟶ (D.TestObjectToThickening R).obj c :=
  ⟨D.th.map (TiltedToricTower.e c τ), Subtype.ext (RingHom.ext fun r => by
    obtain ⟨w, h⟩ := hC.surj 1 (Ideal.Quotient.mk _ (ToricTowerRing.r ι T r))
    refine (congrArg (D.th.map (TiltedToricTower.e c τ)).q (cB_apply_eq_lamW_of_theta_eq D hC r w h)).trans
      ((wittToAmaxModP_map _ _ w).symm.trans ((lam_θ _ _ _).symm.trans ?_))
    have := hC.θ_e 1 c τ w
    rw [h] at this
    obtain ⟨z, hz⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
    have e : ToricTowerRing.ev c τ (ToricTowerRing.r ι T r) = c.2.1 r := (ToricTowerRing.ev_alg c τ _).trans (c.ro_apply_r r)
    rw [sub_eq_iff_eq_add.1 hz, e, map_add, map_mul, pow_one, map_natCast, Mp_zero, zero_mul, zero_add]
    rfl)⟩
theorem σB_zero : σB D hC 0 = 𝟙 _ :=
  Functor.Elements.Hom.ext ((congrArg D.th.map TiltedToricTower.σ_zero).trans (D.th.map_id _))
theorem σB_add (γ γ') : σB D hC (γ + γ') = σB D hC γ' ≫ σB D hC γ :=
  Functor.Elements.Hom.ext ((congrArg D.th.map (TiltedToricTower.σ_add γ γ')).trans (D.th.map_comp _ _))
theorem eB_rts_map_eq_comp {c c' : TestObjectOver ι R} (a : c ⟶ c') (τ) :
    eB D hC c' ((compatibleRootsFunctor ι T).map a τ) = eB D hC c τ ≫ (D.TestObjectToThickening R).map a :=
  Functor.Elements.Hom.ext ((congrArg D.th.map (TiltedToricTower.e_nat a τ)).trans (D.th.map_comp _ _))
theorem eB_act_eq_sigmaB_comp (c : TestObjectOver ι R) (τ γ) : eB D hC c (compatibleRootsFunctor.act γ τ) = σB D hC γ ≫ eB D hC c τ :=
  Functor.Elements.Hom.ext ((congrArg D.th.map (TiltedToricTower.e_act c τ γ)).trans (D.th.map_comp _ _))
theorem isCoordinateLift_toricTilt : IsCoordinateLift T (cB D hC) fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j) := fun j => by
  refine (wittToAmaxModP_teichmuller _ _ _).symm.trans (cB_apply_eq_lamW_of_theta_eq D hC _ _ ?_).symm
  have := hC.θ_X 1 (ej j 0)
  rwa [Pf.mono_single, ToricTowerRing.toricTowerRing_X_basis_zero] at this
theorem isCoordinateLift_testObject (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) :
    IsCoordinateLift T ((D.TestObjectToThickening R).obj c) fun j => tmM c.1.toPf D.m (τ.1 j) := fun j =>
  (wittToAmaxModP_teichmuller _ _ _).symm.trans ((lam_θ _ _ _).symm.trans (congrArg (lam c.1 D.m) (τ.2 j)))

variable {D} {L : Lift D.ν T} (K : Cop L) (n : ℕ)
def sB : AmaxRing p →+* (K.B (cB D hC)).Q n :=
  ((K.B _).pr n).comp ((K.l (cB D hC)).f.comp (algebraMap (AmaxRing p) (TiltedToricTower ι T).M))
abbrev AmaxCoproductModPow₂ : Type := Via (sB hC K n)
def gB (γ : Gam p d) : AmaxCoproductModPow₂ hC K n →ₐ[AmaxRing p] AmaxCoproductModPow₂ hC K n := ⟨(K.k.L.map (σB D hC γ)).1.Q n, fun a =>
  congrArg ((K.B _).pr n) ((K.l_f (σB D hC γ) _).trans
    (congrArg (K.l (cB D hC)).f ((Pf.AmaxAlgHom (TiltedToricTower.σ ι T γ)).commutes a)))⟩
def evB (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : AmaxCoproductModPow₂ hC K n →ₐ[AmaxRing p] Via (K.s n c) :=
  ⟨(K.k.L.map (eB D hC c τ)).1.Q n, fun a => congrArg ((K.B _).pr n) ((K.l_f (eB D hC c τ) _).trans
    (congrArg (K.l ((D.TestObjectToThickening R).obj c)).f ((Pf.AmaxAlgHom (TiltedToricTower.e c τ)).commutes a)))⟩
theorem coproduct_map_mod_comp {c c' c'' : ThR D.ν R} (u : c ⟶ c') (v : c' ⟶ c'') {w : c ⟶ c''} (h : w = u ≫ v) (x) :
    (K.k.L.map w).1.Q n x = (K.k.L.map v).1.Q n ((K.k.L.map u).1.Q n x) := by
  rw [h, K.k.L.map_comp]; exact Th.Q_comp _ _ n x
def ρB : Multiplicative (Gam p d) →* Module.End (AmaxRing p) (AmaxCoproductModPow₂ hC K n) where
  toFun γ := (gB hC K n γ.toAdd).toLinearMap
  map_one' := LinearMap.ext fun x => by
    change (K.k.L.map (σB D hC 0)).1.Q n x = x
    rw [σB_zero, K.k.L.map_id]
    obtain ⟨x, rfl⟩ := Th.pdThickening_proj_surjective _ n x; rfl
  map_mul' γ γ' := LinearMap.ext (coproduct_map_mod_comp K n _ _ (σB_add D hC _ _))
variable (hd : CrystallinePoincareLemma.T.DpAll p) (hA : PerfectRingCohomology.L.A ι T) (hF : PerfectRingCohomology.L.FinitaryCoefficientFunctors p)
include hd hA hF
theorem action_and_eval_continuous (x : AmaxCoproductModPow₂ hC K n) : ∃ k,
    (∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → gB hC K n γ x = x) ∧
    ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → evB hC K n c τ x = evB hC K n c τ' x := by
  obtain ⟨y, rfl⟩ := (K.bE (isCoordinateLift_toricTilt D hC) n).surjective x
  obtain ⟨k, h1, h2⟩ := hA.ct _ _ (hF.sum _ _ (Fin d → ℕ) (hF.mn n)) y
  obtain ⟨k', h1', h2'⟩ := hA.ct _ _ (hF.sum _ _ (Fin d) (hF.mn (n + 1))) (Finsupp.equivFunOnFinite.symm
    fun j => (TiltedToricTower ι T).mq (n + 1) (tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)))
  refine ⟨max k k', fun γ h => ?_, fun c τ τ' h => ?_⟩
  · refine (K.coproductBasisEquiv_naturality hd (σB D hC γ) (isCoordinateLift_toricTilt D hC) (isCoordinateLift_toricTilt D hC) n (fun j => ?_) y).trans
      (congrArg _ (h1 γ fun j => (pow_dvd_pow _ (le_max_left _ _)).trans (h j)))
    exact (Th.proj_eq_iff_pow_dvd_sub _ _ _ _).1 (DFunLike.congr_fun (F := Fin d →₀ (TiltedToricTower ι T).AmaxModPow (n + 1))
      (h1' γ fun j => (pow_dvd_pow _ (le_max_right _ _)).trans (h j)) j)
  · have H := (isCoordinateLift_toricTilt D hC).map (eB D hC c τ')
    refine (K.coproductBasisEquiv_naturality hd (eB D hC c τ) (isCoordinateLift_toricTilt D hC) H n (fun j => ?_) y).trans
      ((congrArg _ (h2 c τ τ' (h.mono (le_max_left _ _)))).trans
        (K.coproductBasisEquiv_naturality hd (eB D hC c τ') (isCoordinateLift_toricTilt D hC) H n (fun j => by simp) y).symm)
    exact (Th.proj_eq_iff_pow_dvd_sub _ _ _ _).1 (DFunLike.congr_fun (F := Fin d →₀ c.1.AmaxModPow (n + 1))
      (h2' c τ τ' (h.mono (le_max_right _ _))) j)
def dat : Dat T (K.AmaxCoproductModPow n) where
  N := smoothModuleOfRing (sB hC K n) (ρB hC K n) fun x => (action_and_eval_continuous hC K n hd hA hF x).imp fun _ e => e.1
  ev c τ := (evB hC K n c τ).toLinearMap
  nat a τ := coproduct_map_mod_comp K n _ _ (eB_rts_map_eq_comp D hC a τ)
  act c τ γ := coproduct_map_mod_comp K n _ _ (eB_act_eq_sigmaB_comp D hC c τ γ)
  cont x := (action_and_eval_continuous hC K n hd hA hF x).imp fun _ e => e.2
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
variable (hC : PerfectRingCohomology.L.C ι T) {L : Lift D.ν T} (K : Cop L) (n : ℕ)
def αc (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) :
    (AmaxModPowFunctor p n ⋙ sf _ (Fin d → ℕ)).obj c.1.toPf ≃+ (K.AmaxCoproductModPow n).obj c := K.bE (isCoordinateLift_testObject D c τ) n
def βB : (AmaxModPowFunctor p n ⋙ sf _ (Fin d → ℕ)).obj (TiltedToricTower ι T) ≃+ AmaxCoproductModPow₂ hC K n := K.bE (isCoordinateLift_toricTilt D hC) n
theorem αc_lin (c τ) (a : AmaxRing p) (x) : αc K n c τ (a • x) = a • αc K n c τ x :=
  K.bE_smul_eq_mul (isCoordinateLift_testObject D c τ) n (c.1.mq n (algebraMap (AmaxRing p) _ a)) x
theorem βB_lin (a : AmaxRing p) (x) : βB hC K n (a • x) = a • βB hC K n x :=
  K.bE_smul_eq_mul (isCoordinateLift_toricTilt D hC) n ((TiltedToricTower ι T).mq n (algebraMap (AmaxRing p) _ a)) x
variable (hd : CrystallinePoincareLemma.T.DpAll p) (hA : PerfectRingCohomology.L.A ι T) (hF : PerfectRingCohomology.L.FinitaryCoefficientFunctors p)
include hd
theorem αc_nat {c c'} (a : c ⟶ c') (τ x) : αc K n c' ((compatibleRootsFunctor ι T).map a τ)
    ((AmaxModPowFunctor p n ⋙ sf _ (Fin d → ℕ)).map a.1.f x) = (K.AmaxCoproductModPow n).map a (αc K n c τ x) :=
  (K.coproductBasisEquiv_naturality hd ((D.TestObjectToThickening R).map a) (isCoordinateLift_testObject D c τ) (isCoordinateLift_testObject D c' ((compatibleRootsFunctor ι T).map a τ)) n
    (fun j => (dvd_zero _).trans (dvd_of_eq (sub_eq_zero.2 (amaxMap_teichmullerAmax a.1.f D.m (τ.1 j))).symm)) x).symm
include hA
theorem ev_β (c τ y) : evB hC K n c τ (βB hC K n y) =
    αc K n c τ ((AmaxModPowFunctor p n ⋙ sf _ (Fin d → ℕ)).map (TiltedToricTower.e c τ) y) :=
  K.coproductBasisEquiv_naturality hd (eB D hC c τ) (isCoordinateLift_toricTilt D hC) (isCoordinateLift_testObject D c τ) n (fun j => (dvd_zero _).trans
    (dvd_of_eq (sub_eq_zero.2 ((amaxMap_teichmullerAmax (TiltedToricTower.e c τ) D.m (TiltedToricTower.TiltedCoordinate ι T j)).trans
      (congrArg (tmM c.1.toPf D.m) (hA.evalTiltedCoordinate c τ j)))).symm)) y
theorem comparisonHypothesis_of_good_on_direct_sums (hG : GoodOnDirectSums (AmaxModPowFunctor p n)) : (dat hC K n hd hA hF).Ok := ⟨
  { S' := AmaxRing p
    F' := AmaxModPowFunctor p n ⋙ sf _ (Fin d → ℕ)
    good := hG _
    finitary₂ := hF.sum _ _ _ (hF.mn n)
    α := αc K n
    α_nat := αc_nat K n hd
    α_lin c τ _ := αc_lin K n c τ _
    β := (βB hC K n).symm
    β_lin a x := (βB hC K n).symm_apply_eq.2 ((βB_lin hC K n _ _).trans
      (congrArg (_ • ·) ((βB hC K n).apply_symm_apply x))).symm
    ev_eq c τ x := (congrArg (evB hC K n c τ) ((βB hC K n).apply_symm_apply x).symm).trans
      (ev_β hC K n hd hA c τ _) }⟩
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
def tA : Fl p →* AmaxRing p := (algebraMap (Ainf p) (AmaxRing p)).toMonoidHom.comp (teichmuller p)
theorem teichmullerAmaxRing_eq (x : Fl p) : tA x = algebraMap (Ainf p) (AmaxRing p) (tm x) := rfl
theorem teichmullerAmax_integerTilt (m : ℕ) (x : Fl p) : tmM (Pf.O p) m x = tA (x ^ p ^ m) := rfl
theorem nF_one : nF (1 : Fl p) = 1 := by simp [nF]
theorem nF_pow (x : Fl p) (k : ℕ) : nF (x ^ k) = nF x ^ k := by
  induction k with
  | zero => simp [nF_one]
  | succ k ih => rw [pow_succ, (fl1 (p := p)).mul, ih, pow_succ]
theorem tiltNorm_pFlat₃ : nF (pb p) = ‖(p : ℂ_[p])‖ := by rw [nF, (fl1 (p := p)).pb]; simp
theorem p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem pb_dvd_ep_sub_one_pow : pb p ∣ (ep p - 1) ^ (p - 1) := ((fl1 (p := p)).dvd _ _).2 (by
  rw [nF_pow, (fl1 (p := p)).epsilonValuation _ (fl1 (p := p)).ep.1 (fl1 (p := p)).ep.2, tiltNorm_pFlat₃])
theorem unit_iff (x : Fl p) : IsUnit x ↔ 1 ≤ nF x := by
  rw [isUnit_iff_dvd_one, (fl1 (p := p)).dvd, nF_one]
theorem not_isUnit_pb : ¬ IsUnit (pb p) := by rw [unit_iff, tiltNorm_pFlat₃, not_le]; exact p_lt
theorem nu_add {x y : Fl p} (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) : ¬ IsUnit (x + y) := by
  rw [unit_iff, not_le] at *
  exact ((fl1 (p := p)).add x y).trans_lt (max_lt hx hy)
theorem geom_coeff (e : Fl p) (u : ℕ) :
    (∑ i ∈ Finset.range u, tm e ^ i).coeff 0 = ∑ i ∈ Finset.range u, e ^ i := by
  rw [← constantCoeff_apply, map_sum]; simp only [map_pow, constantCoeff_apply, teichmuller_coeff_zero]
theorem tA_pow_sub_one_eq_geom_sum_mul (e : Fl p) (u : ℕ) : tA (e ^ u) - 1 =
    algebraMap (Ainf p) (AmaxRing p) (∑ i ∈ Finset.range u, tm e ^ i) * (tA e - 1) := by
  rw [teichmullerAmaxRing_eq, teichmullerAmaxRing_eq, ← map_one (algebraMap (Ainf p) (AmaxRing p)), ← map_sub, ← map_sub, ← map_mul,
    geom_sum_mul]
  exact congrArg (fun y => algebraMap (Ainf p) (AmaxRing p) (y - 1)) (map_pow (teichmuller p) e u)
theorem step {e : Fl p} (h : ep p - 1 ∣ e - 1) : p * (tA e - 1) ∣ tA (e ^ p) - 1 := by
  rw [tA_pow_sub_one_eq_geom_sum_mul]
  refine mul_dvd_mul_right (alg_mem (Pf.O p) _ (mem_span_singleton.2 ?_)) _
  refine Dvd.dvd.trans ?_ (dvd_of_eq (geom_coeff e p).symm)
  refine (pb_dvd_ep_sub_one_pow.trans (pow_dvd_pow_of_dvd h _)).trans ?_
  by_cases h1 : e - 1 = 0
  · rw [sub_eq_zero.1 h1]; simp
  · refine dvd_of_eq (mul_right_cancel₀ h1 ?_)
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le, sub_pow_char, one_pow]
theorem ep_sub_one_dvd_ep_pow_sub_one (k : ℕ) : ep p - 1 ∣ ep p ^ k - 1 := by simpa using sub_dvd_pow_sub_pow (ep p) 1 k
theorem tA_pow_sub_one_dvd_tA_sub_one {f : Fl p} (hf : ¬ IsUnit (f - 1)) {u : ℕ} (hu : ¬ p ∣ u) :
    tA (f ^ u) - 1 ∣ tA f - 1 := by
  rw [tA_pow_sub_one_eq_geom_sum_mul]
  refine (IsUnit.mul_left_dvd (IsUnit.map _ (((ai (p := p)).unit _).2 ?_))).2 dvd_rfl
  rw [geom_coeff]
  by_contra h
  obtain ⟨y, hy⟩ : f - 1 ∣ ∑ i ∈ Finset.range u, f ^ i - u := by
    rw [show (u : Fl p) = ∑ _i ∈ Finset.range u, 1 by simp, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow f 1 i
  refine nu_add h (y := (f - 1) * -y) (fun k => hf (isUnit_of_mul_isUnit_left k)) ?_
  rw [show ∑ i ∈ Finset.range u, f ^ i + (f - 1) * -y = u by linear_combination hy]
  exact (CharP.isUnit_natCast_iff hp.out).2 hu
def bM (p : ℕ) [Fact p.Prime] (m : ℕ) : AmaxRing p := tA (ε₀ p ^ p ^ m) - 1
theorem epsilonSubOne_eq (m : ℕ) : bM p m = tA ((ep p ^ p ^ m) ^ p) - 1 := by
  rw [bM, ← pow_mul, ← pow_mul, mul_comm]
theorem exists_bM_eq_p_mul_p_mul {m : ℕ} (h : 2 ≤ m) : ∃ b₁ : AmaxRing p, bM p m = p * (p * b₁) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨y, hy⟩ := step (ep_sub_one_dvd_ep_pow_sub_one (p := p) (p ^ (m + 2)))
  obtain ⟨z, hz⟩ := step (ep_sub_one_dvd_ep_pow_sub_one (p := p) (p ^ (m + 1)))
  rw [← pow_mul, ← pow_succ] at hz
  exact ⟨(tA (ep p ^ p ^ (m + 1)) - 1) * z * y, by rw [epsilonSubOne_eq, hy, hz]; ring⟩
def εM (m : ℕ) (a : FractionalExponent p) : AmaxRing p := tA ((show Fl p from (Pf.O p).qp (ε₀ p) a.1) ^ p ^ m)
theorem εM_zero (m : ℕ) (a : FractionalExponent p) (h : a.1 = 0) : εM m a = 1 := by
  have : (show Fl p from (Pf.O p).qp (ε₀ p) a.1) = 1 := by rw [h]; exact (Pf.O p).fractionalPow_zero _
  rw [εM, this, one_pow, map_one]
theorem den (a : FractionalExponent p) (h : a.1 ≠ 0) : ∃ s u : ℕ, ¬ p ∣ u ∧ (a.1 : ℚ) * p ^ (s + 1) = u := by
  obtain ⟨n, u, e⟩ := a.1.2
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction n generalizing u with
  | zero =>
    have := a.2
    rw [pow_zero, mul_one] at e
    rw [e] at this
    have : u = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
    exact (h (Subtype.ext (by rw [e, this]; rfl))).elim
  | succ n ih =>
    by_cases k : p ∣ u
    · obtain ⟨v, rfl⟩ := k
      exact ih v (mul_left_cancel₀ p0 (by rw [← Nat.cast_mul, ← e]; ring))
    · exact ⟨n, u, k, e⟩
theorem εM_dvd (m : ℕ) (a : FractionalExponent p) (h : a.1 ≠ 0) : p * (εM m a - 1) ∣ bM p m := by
  obtain ⟨s, u, hu, e⟩ := den a h
  have e1 : (show Fl p from (Pf.O p).qp (ε₀ p) a.1) = rtF (s + 1) (ε₀ p) ^ u :=
    ((Pf.O p).qp_eq _ _ e).trans (map_pow (rtF (s + 1)) _ _)
  have e2 : rtF (s + 1) (ε₀ p) ^ p ^ s = ep p := by
    rw [add_comm, tiltRoot_add_pow]
    exact (congrArg (rtF 1) (by rw [pow_one]; rfl)).trans ((Pf.O p).iterateRoot_of_pow 1 (ep p))
  have e3 : (rtF (s + 1) (ε₀ p) ^ p ^ m) ^ p ^ s = ep p ^ p ^ m := by rw [pow_right_comm, e2]
  rw [εM, e1, pow_right_comm, epsilonSubOne_eq]
  refine (mul_dvd_mul_left _ ((tA_pow_sub_one_dvd_tA_sub_one (fun k => ?_) hu).trans ?_)).trans (step (ep_sub_one_dvd_ep_pow_sub_one _))
  · have := k.pow (p ^ s)
    rw [sub_pow_char_pow, e3, one_pow] at this
    exact not_isUnit_pb (isUnit_of_dvd_unit pb_dvd_ep_sub_one_pow ((isUnit_of_dvd_unit (ep_sub_one_dvd_ep_pow_sub_one _) this).pow _))
  · rw [← e3, tA_pow_sub_one_eq_geom_sum_mul _ (p ^ s)]; exact dvd_mul_left _ _
theorem amaxRing_isDomain : IsDomain (AmaxRing p) := by
  obtain ⟨e, -⟩ := maxPeriodRingEquiv_holds (p := p)
  have := (PhiModuleAlgebra.mDom (p := p)).1
  exact e.toMulEquiv.isDomain _
theorem algebraMap_ainf_amaxRing_injective : Injective (algebraMap (Ainf p) (AmaxRing p)) := fun a b h => by
  obtain ⟨e, he, -⟩ := maxPeriodRingEquiv_holds (p := p)
  exact (PhiModuleAlgebra.mDom (p := p)).2.2.2.1 ((he a).symm.trans ((congrArg e h).trans (he b)))
theorem epsilonSubOne_ne_zero (m : ℕ) : bM p m ≠ 0 := fun h => by
  have := congrArg (·.coeff 0) (algebraMap_ainf_amaxRing_injective ((sub_eq_zero.1 h).trans (map_one _).symm))
  simp only [teichmuller_coeff_zero, one_coeff_zero] at this
  rw [← pow_mul, ← pow_succ', ← sub_eq_zero, ← one_pow (M := Fl p) (p ^ (m + 1)), ← sub_pow_char_pow] at this
  exact (fl1 (p := p)).ep.2 (by rw [sub_eq_zero.1 (pow_eq_zero_iff (pow_pos hp.out.pos _).ne' |>.1 this), map_one])
theorem tA_pb_ne_zero : tA (pb p) ≠ 0 := fun h => (PhiModuleAlgebra.mDom (p := p)).2.2.2.2.2 (algebraMap_ainf_amaxRing_injective (h.trans (map_zero _).symm))
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
section
variable {W Λ E N : Type} [CommRing W] [CommRing Λ] [CommRing E] [CommRing N] [Algebra W Λ] [Algebra W E]
def tl (s : Λ →+* N) (r : E →+* N) (h : ∀ w, r (algebraMap W E w) = s (algebraMap W Λ w)) :
    Λ ⊗[W] E →+* N :=
  letI := (s.comp (algebraMap W Λ)).toAlgebra
  (Algebra.TensorProduct.lift (⟨s, fun _ => rfl⟩ : Λ →ₐ[W] N) (⟨r, h⟩ : E →ₐ[W] N)
    fun _ _ => Commute.all _ _).toRingHom
theorem tensorRingLift_tmul (s : Λ →+* N) (r : E →+* N) (h : ∀ w, r (algebraMap W E w) = s (algebraMap W Λ w))
    (m x) : tl s r h (m ⊗ₜ x) = s m * r x := rfl
theorem tensor_ringHom_ext_tmul {f g : Λ ⊗[W] E →+* N} (h : ∀ m x, f (m ⊗ₜ x) = g (m ⊗ₜ x)) (y) : f y = g y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => rw [map_add, map_add, a, b]
  | tmul m x => exact h m x
variable {I : Type}
def psi (Φ : E →+* N) (e : I → N) : (I →₀ E) →+ N :=
  Finsupp.liftAddHom fun i => (AddMonoidHom.mulRight (e i)).comp Φ.toAddMonoidHom
theorem psi_single (Φ : E →+* N) (e : I → N) (i x) : psi Φ e (Finsupp.single i x) = Φ x * e i :=
  Finsupp.liftAddHom_apply_single _ _ _
theorem psi_smul (Φ : E →+* N) (e : I → N) (b : E) (x) : psi Φ e (b • x) = Φ b * psi Φ e x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a a' => rw [smul_add, map_add, map_add, a, a', mul_add]
  | single v a => rw [Finsupp.smul_single, psi_single, psi_single, smul_eq_mul, map_mul, mul_assoc]
def psiL [Algebra Λ E] (s : Λ →+* N) (Φ : E →+* N) (h : ∀ m, Φ (algebraMap Λ E m) = s m) (e : I → N) :
    (I →₀ E) →ₗ[Λ] Via s where
  toFun := psi Φ e
  map_add' := map_add _
  map_smul' m x := (congrArg _ (algebraMap_smul E m x).symm).trans ((psi_smul Φ e _ x).trans
    (congrArg (· * _) (h m)))
theorem swap_psi {A V : Type} (Θ : (V →₀ E) ≃ₗ[W] (V →₀ E)) (s : Λ →+* N) (Φl Φr : Λ ⊗[W] E →+* N)
    (hl : ∀ m, Φl (m ⊗ₜ 1) = s m) (hr : ∀ m, Φr (m ⊗ₜ 1) = s m) (e : A × V → N)
    (h : ∀ a y, psi Φr e (inA W Λ a y) = psi Φl e (inA W Λ a (Θ y))) (H : Bijective (psi Φl e)) :
    Bijective (psi Φr e) := swap_bij Θ (psiL s Φl hl e) (psiL s Φr hr e) h H
theorem psi_prod {A V Q : Type} [CommRing Q] (φ : E →+* Q) (l : Q →+* N) (u : A → Q) (w : V → N)
    (h : Bijective (psi φ u)) (h' : Bijective (psi l w)) :
    Bijective (psi (l.comp φ) fun z : A × V => l (u z.1) * w z.2) := by
  let e : (A × V →₀ E) ≃+ (V →₀ Q) := ((Finsupp.domCongr (Equiv.prodComm A V)).trans
    Finsupp.curryAddEquiv).trans (Finsupp.mapRange.addEquiv (AddEquiv.ofBijective _ h))
  have : ⇑(psi (l.comp φ) fun z : A × V => l (u z.1) * w z.2) = psi l w ∘ e := funext fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => simp only [comp_apply, map_add] at *; rw [a, b]
    | single z a =>
      have : e (Finsupp.single z a) = Finsupp.single z.2 (φ a * u z.1) := by simp [e, psi_single]
      simp only [comp_apply]; rw [this, psi_single, psi_single, map_mul, mul_assoc]; rfl
  rw [this]; exact h'.comp e.bijective
theorem taylor {A V Q E₀ : Type} [CommRing Q] [CommRing E₀] (l₀ r₀ : E →+* E₀) (w₀ : V → E₀)
    (h₀ : ∀ w, r₀ (algebraMap W E w) = l₀ (algebraMap W E w)) (bl : Bijective (psi l₀ w₀))
    (br : Bijective (psi r₀ w₀)) (G : E₀ →+* N) (g : E →+* Q) (l : Q →+* N) (r : E →+* N)
    (Gl : ∀ x, G (l₀ x) = l (g x)) (Gr : ∀ x, G (r₀ x) = r x) (w : V → N) (Gw : ∀ v, G (w₀ v) = w v)
    (s : Λ →+* Q) (hs : ∀ w, g (algebraMap W E w) = s (algebraMap W Λ w)) (u : A → Q)
    (bu : Bijective (psi (tl s g hs) u)) (bw : Bijective (psi l w))
    (hr : ∀ w, r (algebraMap W E w) = (l.comp s) (algebraMap W Λ w)) :
    Bijective (psi (tl (l.comp s) r hr) fun z : A × V => l (u z.1) * w z.2) := by
  let e := (AddEquiv.ofBijective _ br).trans (AddEquiv.ofBijective _ bl).symm
  have he : ∀ y, psi l₀ w₀ (e y) = psi r₀ w₀ y := fun y => (AddEquiv.ofBijective _ bl).apply_symm_apply _
  let Θ : (V →₀ E) ≃ₗ[W] (V →₀ E) := e.toLinearEquiv fun c y => bl.1 (by
    rw [he, ← algebraMap_smul E c y, ← algebraMap_smul E c (e y), psi_smul, psi_smul, he, h₀])
  have k : ∀ (Φ : Λ ⊗[W] E →+* N) (f : E →+* E₀), (∀ x, Φ (1 ⊗ₜ x) = G (f x)) → ∀ a y,
      psi Φ (fun z : A × V => l (u z.1) * w z.2) (inA W Λ a y) = l (u a) * G (psi f w₀ y) := by
    intro Φ f hf a y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => simp only [map_add, a, b, mul_add]
    | single v b => rw [finsuppTensorIncl_single, psi_single, psi_single, hf, map_mul, Gw]; ring
  refine swap_psi Θ (l.comp s) (l.comp (tl s g hs)) _ (fun m => by simp [tensorRingLift_tmul])
    (fun m => by simp [tensorRingLift_tmul]) _ (fun a y => ?_) (psi_prod _ _ _ _ bu bw)
  rw [k _ r₀ fun x => by simp [tensorRingLift_tmul, Gr], k _ l₀ fun x => by simp [tensorRingLift_tmul, Gl]]
  exact congrArg (fun y => l (u a) * G y) (he y).symm
theorem psi_lift {E' N' : Type} [CommRing E'] [CommRing N'] (ψ : E' →+* E) (φ : E' →+* N') (π : N' →+* N)
    (Φ : E →+* N) (h : ∀ y, Φ (ψ y) = π (φ y)) (u : I → N') (x : I →₀ E') :
    psi Φ (fun i => π (u i)) (x.mapRange ψ (map_zero _)) = π (x.sum fun a s => φ s * u a) := by
  change _ = π (psi φ u x)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, a, b]
  | single z a => rw [Finsupp.mapRange_single, psi_single, psi_single, h, map_mul]
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
variable (hC : PerfectRingCohomology.L.C ι T) {L : Lift D.ν T} (K : Cop L) (n : ℕ)
abbrev AmaxTensorModPow : Type := AmaxRing p ⊗[D.W] K.ThickeningModPowAlgebra n
theorem p_pow_eq_zero_SS : (p : AmaxTensorModPow K n) ^ n = 0 := by
  rw [← map_natCast (Algebra.TensorProduct.includeRight : K.ThickeningModPowAlgebra n →ₐ[D.W] AmaxTensorModPow K n), ← map_pow]
  exact (congrArg _ (K.D.1.Q_p n)).trans (map_zero _)
def Φr : AmaxTensorModPow K n →+* (K.B (cB D hC)).Q n := tl (sB hC K n) (K.inrModPow (cB D hC) n) (K.rQ_pr_omega_eq (cB D hC) n)
def uB (a : Fin d → FractionalExponent p) : (TiltedToricTower ι T).M := tmM (TiltedToricTower ι T) D.m ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) (FractionalExponent.m a))
def eN (z : (Fin d → FractionalExponent p) × (Fin d → ℕ)) : (K.B (cB D hC)).Q n :=
  (K.l (cB D hC)).Q n ((cB D hC).1.pr n (uB (D := D) z.1)) * (K.B (cB D hC)).pr n
    (K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) z.2)
section
variable (g : K.D ⟶ cB D hC)
def φn : AmaxTensorModPow K n →+* (cB D hC).1.Q n :=
  tl (((cB D hC).1.pr n).comp (algebraMap (AmaxRing p) (TiltedToricTower ι T).M)) (g.1.Q n) fun w =>
    congrArg ((cB D hC).1.pr n) (RingHom.congr_fun g.1.hω w)
def φA : AmaxRing p ⊗[D.W] L.A →ₐ[AmaxRing p] (TiltedToricTower ι T).M :=
  ⟨tl (algebraMap (AmaxRing p) (TiltedToricTower ι T).M) (g.1.f.comp K.i) fun w =>
    (congrArg g.1.f (RingHom.congr_fun K.hi.ω w)).trans (RingHom.congr_fun g.1.hω w), fun m =>
    (congrArg (_ * ·) (map_one (g.1.f.comp K.i))).trans (mul_one _)⟩
omit g in
def iA : L.A →ₐ[D.W] K.ThickeningModPowAlgebra n :=
  ⟨(K.D.1.pr n).comp K.i, fun w => congrArg (K.D.1.pr n) (RingHom.congr_fun K.hi.ω w)⟩
theorem chi_bij (hB : CrystallinePoincareLemma.T.Bas p) (hT : Chart R₀ T) :
    Bijective (psi (φn hC K n g) fun a => (cB D hC).1.pr n (uB (D := D) a)) := by
  obtain ⟨h1, h2⟩ := hB ι D T hT L (φA hC K g) (fun r a w e e' =>
    (congrArg (Ideal.Quotient.mk _) ((congrArg (· * _) (map_one (algebraMap (AmaxRing p) (TiltedToricTower ι T).M))).trans (one_mul _))).trans ((congrArg g.1.q (K.hi.y r a e)).symm.trans
      ((hom_y g r).trans (cB_apply_eq_lamW_of_theta_eq D hC r w e')))) n
  let ψ := (Algebra.TensorProduct.map (AlgHom.id D.W (AmaxRing p)) (iA K n)).toRingHom
  have hψ : Surjective ψ := Algebra.TensorProduct.map_surjective _ _ surjective_id (K.surj n)
  have k := psi_lift ψ (φA hC K g).toRingHom ((cB D hC).1.pr n) (φn hC K n g)
    (tensor_ringHom_ext_tmul (f := (φn hC K n g).comp ψ) (g := ((cB D hC).1.pr n).comp (φA hC K g).toRingHom)
      fun m x => (map_mul ((cB D hC).1.pr n) _ _).symm) (uB (D := D))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective ψ (map_zero _) hψ x
    ext a
    obtain ⟨z, hz⟩ := h2 x ((Th.pdThickening_proj_eq_zero_iff _ _ _).1 ((k x).symm.trans hx)) a
    rw [Finsupp.mapRange_apply, hz, map_mul, map_pow, map_natCast, p_pow_eq_zero_SS, zero_mul]; rfl
  · obtain ⟨y, rfl⟩ := Th.pdThickening_proj_surjective _ n y
    obtain ⟨x, hx⟩ := h1 y
    exact ⟨_, (k x).trans ((Th.proj_eq_iff_pow_dvd_sub _ _ _ _).2 hx).symm⟩
end
theorem psi_bij (hB : CrystallinePoincareLemma.T.Bas p) (hT : Chart R₀ T) (hd : CrystallinePoincareLemma.T.DpAll p) :
    Bijective (psi (Φr hC K n) (eN hC K n)) := by
  obtain ⟨g, hg⟩ := K.out _ _ (isCoordinateLift_toricTilt D hC)
  have hw : ∀ v, (K.k.L.map g).1.Q n ((K.B K.D).pr n (K.w K.D K.t₀ v)) = (K.B (cB D hC)).pr n
      (K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) v) := fun v =>
    congrArg ((K.B (cB D hC)).pr n) ((K.w_map hd g K.isCoordinateLift_chartThickening v).trans
      (congrArg (K.w (cB D hC) · v) (funext hg)))
  exact taylor (E := K.ThickeningModPowAlgebra n) ((K.l K.D).Q n) (K.inrModPow K.D n) _ (K.rQ_pr_omega_eq K.D n) (K.bE K.isCoordinateLift_chartThickening n).bijective
    (K.rightExpansion_bijective hd n) ((K.k.L.map g).1.Q n) (g.1.Q n) ((K.l (cB D hC)).Q n) (K.inrModPow (cB D hC) n)
    (K.l_Q g n) (K.map_Q_rQ_eq_rQ g n) _ hw _ _ _ (chi_bij hC K n g hB hT) (K.bE (isCoordinateLift_toricTilt D hC) n).bijective _
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
theorem gamN {p : ℕ} [Fact p.Prime] (hG : CrystallinePoincareLemma.T.Gam p) {Λ S N A : Type} [CommRing Λ] [CommRing S]
    [CommRing N] [Algebra Λ S] {d n : ℕ} (a₀ : A) (ε : A → Λ) (b : Λ) (c : ℕ → Λ) (t : Fin d → S)
    (Φ : S →+* N) (e : (Fin d → A) × (Fin d → ℕ) → N) (he : Bijective (psi Φ e))
    (γ : Fin d → (N →+* N)) (hΦ : ∀ j s, γ j (Φ s) = Φ s) (h1 : (p : S) ^ n = 0) (h2 : ∀ j, IsUnit (t j))
    (h3 : (p : Λ) ∣ b) (h4 : c 0 = 1) (h5 : c 1 = -b) (h6 : ∀ k, p * b ∣ c (k + 2)) (h7 : ε a₀ = 1)
    (h8 : ∀ a, a ≠ a₀ → p * (ε a - 1) ∣ b)
    (h9 : ∀ j a v, γ j (e (a, v)) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (v j),
      Φ (algebraMap Λ S (ε (a j) * (1 + b) ^ i.1 * c i.2) * t j ^ i.2) * e (a, update v j i.1)) :
    (∀ k x, (∀ i < k, γ i x = x) → ∃ y, (∀ i < k, γ i y = y) ∧ γ k y - y = Φ (algebraMap Λ S b) ^ 2 * x) ∧
    ∀ x, (∀ j, γ j x = x) → ∃ s, Φ (algebraMap Λ S b) * x = Φ s * e (fun _ => a₀, 0) := by
  let E := LinearEquiv.ofBijective (psiL Φ Φ (fun _ => rfl) e) he
  let γ' : Fin d → Module.End S (Via Φ) := fun j =>
    ⟨⟨γ j, map_add _⟩, fun s x => (map_mul (γ j) (Φ s) x).trans (congrArg (· * _) (hΦ j s))⟩
  let g : Fin d → Module.End S _ := fun j => E.symm.toLinearMap ∘ₗ γ' j ∘ₗ E.toLinearMap
  have hg : ∀ j x, psi Φ e (g j x) = γ j (psi Φ e x) := fun j x => E.apply_symm_apply _
  have hi : ∀ j x, g j x = x ↔ γ j (psi Φ e x) = psi Φ e x := fun j x => by rw [← hg, he.1.eq_iff]
  obtain ⟨H1, H2⟩ := hG Λ S d n A (fun _ a => a = a₀) (fun _ => ε) b c t g h1 h2 h3 h4 h5 h6
    (fun _ a h => h ▸ h7) (fun _ => h8) fun j a v => he.1 (by
      rw [hg, psi_single, map_one, one_mul, h9, map_sum]; simp only [psi_single])
  refine ⟨fun k x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := he.2 x
    obtain ⟨y, h, h'⟩ := H1 k x fun i hk => (hi i x).2 (hx i hk)
    exact ⟨_, fun i hk => (hi i y).1 (h i hk), by rw [← hg, ← map_sub, h', psi_smul, map_pow]⟩
  · obtain ⟨x, rfl⟩ := he.2 x
    refine ⟨algebraMap Λ S b * x (fun _ => a₀, 0), ?_⟩
    rw [← psi_smul, ← psi_single]
    congr 1
    ext ⟨a, v⟩
    by_cases h : (a, v) = (fun _ => a₀, 0)
    · rw [h, Finsupp.single_eq_same]; rfl
    · rw [Finsupp.single_eq_of_ne h]
      exact H2 x (fun j => (hi j x).2 (hx j)) a v fun k => h (Prod.ext (funext k.2) k.1)
theorem wB_eq_sum_antidiagonal_dp_neg {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {B : Th p W} (h : CrystallinePoincareLemma.T.HasDividedPowers p B) {d : ℕ}
    (r l l' : Fin d → B.B) (j : Fin d) (b : B.B) (hb : -b ∈ B.J) (hw : r j - l j ∈ B.J)
    (e : ∀ i, i ≠ j → l' i = l i) (e' : l' j = (1 + b) * l j) (v : Fin d → ℕ) :
    wB r l' v = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (v j),
      (1 + b) ^ i.1 * dp (-b) i.2 * r j ^ i.2 * wB r l (update v j i.1) := by
  have k : ∀ u, wB r l (update v j u) = dp (r j - l j) u * ∏ i ∈ Finset.univ.erase j,
      dp (r i - l i) (v i) := fun u => by
    rw [wB, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [wB, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), e',
    show r j - (1 + b) * l j = (1 + b) * (r j - l j) + r j * -b by ring,
    h.add _ (mul_mem_left _ _ hw) _ (mul_mem_left _ _ hb), Finset.sum_mul,
    Finset.prod_congr rfl fun i hi => by rw [e i (Finset.ne_of_mem_erase hi)]]
  exact Finset.sum_congr rfl fun i _ => by rw [k, h.mul _ hw, h.mul _ hb]; ring
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
variable (hC : PerfectRingCohomology.L.C ι T) {L : Lift D.ν T} (K : Cop L) (n : ℕ)
abbrev gj (j : Fin d) : Gam p d := Pi.single j 1
def tS (j : Fin d) : AmaxTensorModPow K n := 1 ⊗ₜ iA K n (L.t j)
theorem tiltMonomial_generator (j : Fin d) (a : Fin d → FractionalExponent p) :
    tiltMonomial (fun i => eps (gj (p := p) j i)) (FractionalExponent.m a) = (Pf.O p).qp (ε₀ p) (a j).1 := by
  refine (Finset.prod_eq_single (M := (Pf.O p).T) j (fun i _ h => ?_) fun h => (h (Finset.mem_univ j)).elim).trans ?_
  · change (Pf.O p).qp (eps (gj (p := p) j i)) _ = 1
    rw [gj, Pi.single_eq_of_ne h, eps_zero]; exact (Pf.O p).one_fractionalPow _
  · change (Pf.O p).qp (eps (gj (p := p) j j)) _ = _
    rw [gj, Pi.single_eq_same, eps_one]; rfl
variable (hA : PerfectRingCohomology.L.A ι T)
include hA
theorem σ_u (j : Fin d) (a) : Pf.AmaxAlgHom (TiltedToricTower.σ ι T (gj j)) (uB (D := D) a) =
    algebraMap (AmaxRing p) _ (εM D.m (a j)) * uB (D := D) a := by
  rw [uB, amaxMap_teichmullerAmax, Pf.map_mono, funext (hA.actionTiltedCoordinate _), Pf.mono_mul, teichmullerAmax_mul, ← Pf.structureMap_tiltMonomial, teichmullerAmax_structureMap, tiltMonomial_generator]
  rfl
theorem σ_t (j i : Fin d) : Pf.AmaxAlgHom (TiltedToricTower.σ ι T (gj j)) (tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T i)) =
    algebraMap (AmaxRing p) _ (tA (eps (gj (p := p) j i) ^ p ^ D.m)) * tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T i) := by
  rw [amaxMap_teichmullerAmax, hA.actionTiltedCoordinate, teichmullerAmax_mul, teichmullerAmax_structureMap]; rfl
omit hA in
def sK : AmaxRing p →+* (K.B (cB D hC)).B := (K.l (cB D hC)).f.comp (algebraMap (AmaxRing p) (TiltedToricTower ι T).M)
omit hA in
theorem neg_epsilonSubOne_mem : -bM p D.m ∈ (D.th.obj (Pf.O p)).J := by
  obtain ⟨b, hb⟩ := exists_bM_eq_p_mul_p_mul (p := p) D.hm
  exact mem_span_singleton.2 (dvd_neg.2 ⟨_, hb⟩)
theorem σ_w (hd : CrystallinePoincareLemma.T.DpAll p) (j : Fin d) (v) : (K.k.L.map (σB D hC (gj j))).1.f
    (K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) v) =
    ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (v j),
      sK hC K ((1 + bM p D.m) ^ i.1 * dp (-bM p D.m) i.2) * K.r (cB D hC) (L.t j) ^ i.2 *
      K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) (update v j i.1) := by
  refine (K.w_map hd _ (isCoordinateLift_toricTilt D hC) v).trans ((wB_eq_sum_antidiagonal_dp_neg (hd _ (K.B (cB D hC))) _
    (fun j => (K.l (cB D hC)).f (tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j))) _ j (sK hC K (bM p D.m)) ?_
    (K.w_mem (isCoordinateLift_toricTilt D hC) j) (fun i h => ?_) ?_ v).trans (Finset.sum_congr rfl fun i _ => ?_))
  · obtain ⟨b, hb⟩ := exists_bM_eq_p_mul_p_mul (p := p) D.hm
    rw [hb, map_mul, map_natCast]
    exact neg_mem (mul_mem_right _ _ (K.B (cB D hC)).pJ)
  · refine congrArg (K.l (cB D hC)).f ((σ_t hA j i).trans ?_)
    rw [gj, Pi.single_eq_of_ne h, eps_zero, one_pow, map_one, map_one, one_mul]
  · refine (congrArg (K.l (cB D hC)).f (σ_t hA j j)).trans ((map_mul (K.l (cB D hC)).f _ _).trans
      (congrArg (· * _) ?_))
    rw [gj, Pi.single_eq_same, eps_one, ← map_one (sK hC K), ← map_add, bM, add_sub_cancel]; rfl
  · have : sK hC K (dp (-bM p D.m) i.2) = dp (sK hC K (-bM p D.m)) i.2 :=
      (hd _ (D.th.obj (Pf.O p))).map (K.B (cB D hC)) (sK hC K) _ neg_epsilonSubOne_mem _
    rw [map_mul, map_pow, map_add, map_one, this, map_neg]
    rfl
theorem σ_e (hd : CrystallinePoincareLemma.T.DpAll p) (j : Fin d) (a v) : (K.k.L.map (σB D hC (gj j))).1.Q n
    (eN hC K n (a, v)) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (v j),
      Φr hC K n (algebraMap (AmaxRing p) (AmaxTensorModPow K n) (εM D.m (a j) * (1 + bM p D.m) ^ i.1 * dp (-bM p D.m) i.2) *
        tS K n j ^ i.2) * eN hC K n (a, update v j i.1) := by
  have e1 : ∀ m, Φr hC K n (algebraMap (AmaxRing p) (AmaxTensorModPow K n) m) = (K.B (cB D hC)).pr n (sK hC K m) := fun m =>
    (congrArg (sB hC K n m * ·) (map_one (K.inrModPow (cB D hC) n))).trans (mul_one _)
  have e2 : Φr hC K n (tS K n j) = (K.B (cB D hC)).pr n (K.r (cB D hC) (L.t j)) :=
    (congrArg (· * (K.B (cB D hC)).pr n (K.r (cB D hC) (L.t j))) (map_one (sB hC K n))).trans (one_mul _)
  have e3 : (K.k.L.map (σB D hC (gj j))).1.f ((K.l (cB D hC)).f (uB (D := D) a)) =
      sK hC K (εM D.m (a j)) * (K.l (cB D hC)).f (uB (D := D) a) :=
    (K.l_f _ _).trans ((congrArg (K.l (cB D hC)).f (σ_u hA j a)).trans (map_mul (K.l (cB D hC)).f _ _))
  have e4 : ∀ v, eN hC K n (a, v) = (K.B (cB D hC)).pr n ((K.l (cB D hC)).f (uB (D := D) a) *
      K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) v) := fun v =>
    (map_mul ((K.B (cB D hC)).pr n) _ _).symm
  rw [e4, Th.pdThickening_map_proj, map_mul (K.k.L.map (σB D hC (gj j))).1.f, e3, σ_w hC K hA hd, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e4, map_mul (Φr hC K n), map_pow (Φr hC K n), e1, e2]
  simp only [map_mul, map_pow]; ring
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} {Λ : Type} [CommRing Λ]
  {F : TestObjectOver ι R ⥤ ModuleCat.{0} Λ} (E : Dat T F)
abbrev ev0 (F : TestObjectOver ι R ⥤ ModuleCat.{0} Λ) (c : TestObjectOver ι R) : FunctorExtGroup (ZZ (TestObjectOver ι R)) F 0 →ₗ[Λ] F.obj c :=
  FunctorExtGroup.ev (h := ptF _ ⋙ uliftFunctor.{1}) (F := F) c ⟨⟨⟩⟩
theorem ev_cmp (hJ : E.IsEvaluationCochainMap E.j) (z : E.N.cont.Z 0) (c τ) :
    ev0 F c (E.cmp 0 (E.N.cont.cl 0 z)) = E.ev c τ (z.1.1 0) := by
  obtain ⟨k, hk⟩ := hJ 0 z.1
  obtain ⟨e, he⟩ := (((compatibleRootsFunctor.nv ι T).resolutionCouple F).cyc 0).surjective (E.j.z 0 z)
  have h1 : E.cmp 0 (E.N.cont.cl 0 z) = e :=
    (congrArg (fun y => ((compatibleRootsFunctor.nv ι T).resolutionCouple F).edge 0 ((((compatibleRootsFunctor.nv ι T).resolutionCouple F).row 0).cl 0 y)) he.symm).trans
      (((compatibleRootsFunctor.nv ι T).resolutionCouple F).edge_cl 0 e)
  rw [h1, ← hk c ⟨fun _ => τ, fun _ _ => rfl⟩ τ 0 fun _ j => by
    change _ = c.1.sh (c.1.rt k (c.1.s (eps 0) * τ.1 j)); rw [eps_zero, map_one, one_mul]]
  refine Eq.trans ?_ (congrArg (fun y => FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) 0 ⋙ uliftFunctor.{1}) (F := F) c
    ⟨⟨fun _ => τ, fun _ _ => rfl⟩⟩ y.1) he)
  exact (FunctorExtGroup.functorExtGroup_eval_pullback (h := ptF _ ⋙ uliftFunctor.{1}) (h' := cechNerveTuples (compatibleRootsFunctor.u ι T) 0 ⋙ uliftFunctor.{1})
    (Functor.whiskerRight (nv (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T)).ε uliftFunctor.{1}) c
    ⟨⟨fun _ => τ, fun _ _ => rfl⟩⟩ e).symm
theorem cyc_iff (N : Sm.{0} Λ (Gam p d)) (x : N.HomogeneousLocallyConstantCochains 0) :
    N.cont.d 0 x = 0 ↔ ∀ y y' : Gam p d, x.1 (fun _ => y) = x.1 fun _ => y' := by
  have e : ∀ y, (N.cont.d 0 x).1 y = x.1 (fun _ => y 1) - x.1 fun _ => y 0 := fun y => by
    have := Cx.alt_d (X := fun a => N.HomogeneousLocallyConstantCochains a) N.F N.ff 0 x
    rw [Fin.sum_univ_two] at this
    refine (congrArg (fun φ : N.HomogeneousLocallyConstantCochains 1 => φ.1 y) this).trans ?_
    have a : y ∘ (0 : Fin 2).succAbove = fun _ => y 1 := funext fun i => by fin_cases i; rfl
    have b : y ∘ (1 : Fin 2).succAbove = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    rw [← a, ← b]
    simp [Sm.F, sub_eq_add_neg]; rfl
  refine ⟨fun h y y' => sub_eq_zero.1 ((e ![y', y]).symm.trans (by rw [h]; rfl)), fun h => ?_⟩
  exact Subtype.ext (LocallyConstant.ext fun y => (e y).trans (sub_eq_zero.2 (h _ _)))
theorem iso0 (hJ : E.IsEvaluationCochainMap E.j) {t b : Λ} (ht : IsoUp t (E.cmp 0)) {S : Type} [AddCommGroup S] [Module Λ S]
    (Φ : S →ₗ[Λ] E.N.N) (inj : Injective Φ) (inv : ∀ γ s, E.N.ρ γ (Φ s) = Φ s)
    (sur : ∀ x, (∀ γ, E.N.ρ γ x = x) → ∃ s, Φ s = b • x) (j : S →ₗ[Λ] FunctorExtGroup (ZZ (TestObjectOver ι R)) F 0)
    (hj : ∀ c τ s, ev0 F c (j s) = E.ev c τ (Φ s)) : IsoUp (b * t) j := by
  have ext : ∀ x y, (∀ c (_ : (compatibleRootsFunctor ι T).obj c), ev0 F c x = ev0 F c y) → x = y := fun x y h =>
    FunctorExtGroup.ev_ext (h := ptF _ ⋙ uliftFunctor.{1}) fun c _ => (compatibleRootsFunctor.hu ι T c ⟨⟩).elim fun τ _ => h c τ
  refine ⟨fun s hs => ?_, fun y => ?_⟩
  · let z : E.N.cont.Z 0 := ⟨⟨LocallyConstant.const _ (Φ s), fun g _ => (inv _ s).symm⟩,
      (cyc_iff E.N _).2 fun _ _ => rfl⟩
    have := ht.1 (E.N.cont.cl 0 z) ((ext _ _ fun c τ => (ev_cmp E hJ z c τ).trans (hj c τ s).symm).trans hs)
    rw [← map_smul, Cx.cl_eq_zero] at this
    have : Φ (t • s) = 0 := (map_smul Φ t s).trans
      (congrArg (fun φ : E.N.HomogeneousLocallyConstantCochains 0 => φ.1 0) (show (t • z).1 = 0 from this))
    rw [mul_smul, inj (this.trans (map_zero Φ).symm), smul_zero]
  · obtain ⟨x, hx⟩ := ht.2 y
    obtain ⟨z, rfl⟩ := E.N.cont.cl_surj 0 x
    obtain ⟨s, hs⟩ := sur (z.1.1 0) fun γ => (z.1.2 γ.toAdd 0).symm.trans
      ((cyc_iff E.N z.1).1 z.2 (γ.toAdd + 0) 0)
    exact ⟨s, ext _ _ fun c τ => by rw [hj c τ, hs, mul_smul, ← hx, map_smul, map_smul, ev_cmp E hJ z c τ]⟩
end
theorem dp_dvd {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {B : Th p W} (h : CrystallinePoincareLemma.T.HasDividedPowers p B)
    (hJ : B.J = span {(p : B.B)}) {b b₁ : B.B} (e : b = p * (p * b₁)) (k : ℕ) :
    p * b ∣ dp (-b) (k + 2) := by
  obtain ⟨z, hz⟩ := mem_span_singleton.1 (hJ ▸ h.mem _ B.pJ (k + 2) (by omega))
  rw [show -b = -(p * b₁) * p by rw [e]; ring, h.mul _ B.pJ, hz, e]
  exact ⟨(-(p * b₁)) ^ k * b₁ * z, by ring⟩
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
variable (hC : PerfectRingCohomology.L.C ι T) {L : Lift D.ν T} (K : Cop L) (n : ℕ)
theorem isUnit_tS_of_chart (hT : Chart R₀ T) (j : Fin d) : IsUnit (tS K n j) := by
  refine IsUnit.map (Algebra.TensorProduct.includeRight : K.ThickeningModPowAlgebra n →ₐ[D.W] AmaxTensorModPow K n) ?_
  obtain ⟨u, hu⟩ := ((hT.1 j).map L.π).exists_right_inv
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [L.π_t, ← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_span_singleton] at hu
  obtain ⟨z, hz⟩ := hu
  refine isUnit_of_mul_isUnit_left (y := iA K n a) ?_
  rw [← map_mul, sub_eq_iff_eq_add.1 hz, map_add, map_one, map_mul, map_natCast]
  exact (IsNilpotent.isUnit_add_one ⟨n, by
    rw [mul_pow, show (p : K.ThickeningModPowAlgebra n) ^ n = 0 from K.D.1.Q_p n, zero_mul]⟩)
def i0 (p : ℕ) [Fact p.Prime] : FractionalExponent p := ⟨0, by simp⟩
theorem eN_i0_zero_eq_one (hd : CrystallinePoincareLemma.T.DpAll p) : eN hC K n (fun _ => i0 p, 0) = 1 := by
  have e1 : uB (D := D) (T := T) (fun _ => i0 p) = 1 := by
    rw [uB, show FractionalExponent.m (fun _ : Fin d => i0 p) = 1 from rfl, map_one, tmM, one_pow, map_one, map_one]
  have e2 : K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) 0 = 1 :=
    Finset.prod_eq_one (s := Finset.univ) fun j _ => (hd _ (K.B (cB D hC))).zero (K.w_mem (isCoordinateLift_toricTilt D hC) j)
  change (K.l (cB D hC)).Q n ((cB D hC).1.pr n (uB (D := D) (T := T) fun _ => i0 p)) * (K.B (cB D hC)).pr n
    (K.w (cB D hC) (fun j => tmM (TiltedToricTower ι T) D.m (TiltedToricTower.TiltedCoordinate ι T j)) 0) = 1
  rw [e2, map_one, mul_one]
  exact (congrArg (fun y => (K.l (cB D hC)).Q n ((cB D hC).1.pr n y)) e1).trans
    ((congrArg _ (map_one _)).trans (map_one _))
theorem Φr_alg (m : AmaxRing p) : Φr hC K n (algebraMap (AmaxRing p) (AmaxTensorModPow K n) m) = sB hC K n m :=
  (congrArg (sB hC K n m * ·) (map_one (K.inrModPow (cB D hC) n))).trans (mul_one _)
theorem Φr_map {c : ThR D.ν R} (u : cB D hC ⟶ c) (s : AmaxRing p →+* (K.B c).Q n)
    (h : ∀ m, (K.k.L.map u).1.Q n (sB hC K n m) = s m) (m x) :
    (K.k.L.map u).1.Q n (Φr hC K n (m ⊗ₜ x)) = s m * K.inrModPow c n x :=
  (map_mul ((K.k.L.map u).1.Q n) _ _).trans (congrArg₂ (· * ·) (h m) (K.map_Q_rQ_eq_rQ u n x))
theorem Φr_inv (γ : Gam p d) (s) : (K.k.L.map (σB D hC γ)).1.Q n (Φr hC K n s) = Φr hC K n s :=
  tensor_ringHom_ext_tmul (f := ((K.k.L.map (σB D hC γ)).1.Q n).comp (Φr hC K n))
    (Φr_map hC K n _ (sB hC K n) (gB hC K n γ).commutes) s
theorem gam_N (hG : CrystallinePoincareLemma.T.Gam p) (hB : CrystallinePoincareLemma.T.Bas p) (hT : Chart R₀ T) (hd : CrystallinePoincareLemma.T.DpAll p)
    (hA : PerfectRingCohomology.L.A ι T) : (∀ k x, (∀ i < k, gB hC K n (gj i) x = x) → ∃ y, (∀ i < k, gB hC K n (gj i) y = y) ∧
      gB hC K n (gj k) y - y = bM p D.m ^ 2 • x) ∧
    ∀ x, (∀ j, gB hC K n (gj j) x = x) → ∃ s, Φr hC K n s = bM p D.m • x := by
  obtain ⟨b₁, hb⟩ := exists_bM_eq_p_mul_p_mul (p := p) D.hm
  have H := hd _ (D.th.obj (Pf.O p))
  obtain ⟨h1, h2⟩ := gamN hG (i0 p) (εM D.m) (bM p D.m) (dp (-bM p D.m)) (tS K n) (Φr hC K n) (eN hC K n)
    (psi_bij hC K n hB hT hd) (fun j => (K.k.L.map (σB D hC (gj j))).1.Q n) (fun j => Φr_inv hC K n _)
    (p_pow_eq_zero_SS K n) (isUnit_tS_of_chart K n hT) ⟨_, hb⟩ (H.zero neg_epsilonSubOne_mem) (H.one neg_epsilonSubOne_mem) (dp_dvd H rfl hb)
    (εM_zero _ _ rfl) (fun a h => εM_dvd _ _ fun e => h (Subtype.ext e)) (σ_e hC K n hA hd)
  rw [Φr_alg] at h1 h2
  refine ⟨fun k x hx => (h1 k x hx).imp fun y e => ⟨e.1, e.2.trans
    (congrArg (HMul.hMul · (show (K.B (cB D hC)).Q n from x)) (map_pow (sB hC K n) _ 2).symm)⟩, fun x hx => (h2 x hx).imp fun s e => ?_⟩
  rw [eN_i0_zero_eq_one hC K n hd, mul_one] at e
  exact e.symm
theorem Φr_inj (hB : CrystallinePoincareLemma.T.Bas p) (hT : Chart R₀ T) (hd : CrystallinePoincareLemma.T.DpAll p) : Injective (Φr hC K n) :=
  fun x y h => Finsupp.single_injective (fun _ => i0 p, 0) ((psi_bij hC K n hB hT hd).1 (by
    rw [psi_single, psi_single, h]))
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function WittVector
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ} {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι}
variable {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R}
variable (hC : PerfectRingCohomology.L.C ι T) {L : Lift D.ν T} (K : Cop L) (n : ℕ)
def ΦL : AmaxTensorModPow K n →ₗ[AmaxRing p] AmaxCoproductModPow₂ hC K n :=
  (⟨Φr hC K n, Φr_alg hC K n⟩ : AmaxTensorModPow K n →ₐ[AmaxRing p] AmaxCoproductModPow₂ hC K n).toLinearMap
theorem ev_Φ (j : AmaxTensorModPow K n →ₗ[AmaxRing p] FunctorExtGroup (ZZ (TestObjectOver ι R)) (K.AmaxCoproductModPow n) 0)
    (hj : ∀ b x, ev0 (K.AmaxCoproductModPow n) x (j (1 ⊗ₜ b)) = K.inrModPow ((D.TestObjectToThickening R).obj x) n b) (c τ s) :
    ev0 (K.AmaxCoproductModPow n) c (j s) = evB hC K n c τ (ΦL hC K n s) := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]; rfl
  | add x y a b => rw [map_add, map_add, map_add, map_add, a, b]; rfl
  | tmul m x =>
    have : (m ⊗ₜ x : AmaxTensorModPow K n) = m • (1 : AmaxRing p) ⊗ₜ x := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine Eq.trans ?_ (Φr_map hC K n (eB D hC c τ) (K.s n c) (evB hC K n c τ).commutes m x).symm
    rw [this, map_smul, map_smul, hj]; rfl
theorem kill_cont {Λ : Type} [CommRing Λ] (hK : PerfectRingCohomology.T.KosCont.{0}) (hR : PerfectRingCohomology.T.KosReg.{0})
    (N : Sm.{0} Λ (Gam p d)) (n : ℕ) (hn : ∀ x : N.N, p ^ n • x = 0) (c : Λ)
    (h : ∀ k x, (∀ i < k, N.ρ (.ofAdd (gj i)) x = x) → ∃ y, (∀ i < k, N.ρ (.ofAdd (gj i)) y = y) ∧
      N.ρ (.ofAdd (gj k)) y - y = c • x) (q : ℕ) : Kill (c ^ d) (N.cont.H (q + 1)) := by
  obtain ⟨κ, -, hκ⟩ := hK Λ p d N
  intro x
  apply (hκ ⟨n, hn⟩ (q + 1)).1
  rw [map_smul, map_zero]
  exact hR Λ d N.N N.D N.D_comm c (fun k x hx => (h k x fun i e => sub_eq_zero.1 (hx i e)).imp
    fun y e => ⟨fun i e' => sub_eq_zero.2 (e.1 i e'), e.2⟩) q _
end
theorem ob {p : ℕ} [Fact p.Prime] (hG : T.Gam p) (hB : T.Bas p) (hd : T.DpAll p) (hAC : L.ChartCohomologyComparison p)
    (hC : L.Cmp p) (hF : L.FinitaryCoefficientFunctors p) (hM : ∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) (hK : PerfectRingCohomology.T.KosCont.{0})
    (hR : PerfectRingCohomology.T.KosReg.{0}) : T.AmaxCoproductCohomology p := by
  intro R₀ _ ι D d
  have := amaxRing_isDomain (p := p)
  refine ⟨(bM p D.m * (bM p D.m ^ 2) ^ d) * tA (pb p), mul_ne_zero (mul_ne_zero (epsilonSubOne_ne_zero _)
    (pow_ne_zero _ (pow_ne_zero _ (epsilonSubOne_ne_zero _)))) tA_pb_ne_zero, fun R _ _ T hT L K n => ?_⟩
  obtain ⟨a, c, -⟩ := hAC ι T hT
  obtain ⟨hJ, -, -, hI⟩ := hC ι T hT (dat c K n hd a hF) (comparisonHypothesis_of_good_on_direct_sums c K n hd a hF (hM n))
  have ht := fun q => hI q (pb p) (tiltNorm_pFlat₃.trans_lt p_lt)
  obtain ⟨h1, h2⟩ := gam_N c K n hG hB hT hd a
  refine ⟨fun q => ((ht (q + 1)).kill_right (kill_cont hK hR (dat c K n hd a hF).N n (fun x => ?_) _
    h1 q)).mono ⟨bM p D.m, ?_⟩, fun j hj => (iso0 (dat c K n hd a hF) hJ (ht 0) (ΦL c K n)
      (Φr_inj c K n hB hT hd) (fun γ => Φr_inv c K n _) (fun x hx => h2 x fun _ => hx (.ofAdd _)) j
      (ev_Φ c K n j hj)).mono ⟨(bM p D.m ^ 2) ^ d, ?_⟩⟩
  · refine (nsmul_eq_mul (α := (K.B (cB D c)).Q n) _ x).trans ?_
    rw [Nat.cast_pow, Th.Q_p]; exact zero_mul (show (K.B (cB D c)).Q n from x)
  · rw [teichmullerAmaxRing_eq]; ring
  · rw [teichmullerAmaxRing_eq]; ring
end PerfectRingCohomology.CrystallinePoincareLemma
end
