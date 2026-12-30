import Mathlib
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Compression
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus

noncomputable section
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open CategoryTheory IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules

section Tw
variable {A : Type} [CommRing A] (s : A →+* A) (invol : ∀ a, s (s a) = a)

abbrev tw : ArtinAllFields.OperatorCalculus.Coeff s where
  F := ModuleCat.restrictScalars s
  smul {M N} a f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun b => b • f.hom x) (invol a).symm
  unit := ⟨(LinearEquiv.ofBijective
      ({ toFun := fun x => s x
         map_add' := fun x y => map_add s x y
         map_smul' := fun a x => (map_mul s (s a) x).trans (congrArg (· * s x) (invol a)) } :
        (ModuleCat.restrictScalars s).obj (ModuleCat.of A A) →ₗ[A] A)
      (Function.Involutive.bijective invol)).toModuleIso⟩

def dn (N : ModuleCat A) : (ModuleCat.restrictScalars s).obj N →ₛₗ[s] N where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def upt (N : ModuleCat A) : N →+ (ModuleCat.restrictScalars s).obj N where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem dn_upt_eq_self (N : ModuleCat A) (x : N) : dn s N (upt s N x) = x := rfl
theorem upt_dn_eq_self (N : ModuleCat A) (x : (ModuleCat.restrictScalars s).obj N) : upt s N (dn s N x) = x := rfl

theorem tw_small {N : ModuleCat A} {J : Ideal A} (le : J.map s ≤ J) {x : (ModuleCat.restrictScalars s).obj N}
    (h : x ∈ J • (⊤ : Submodule A ((ModuleCat.restrictScalars s).obj N))) :
    dn s N x ∈ J • (⊤ : Submodule A N) := by
  refine Submodule.smul_induction_on h (fun a ha z _ => ?_) fun z z' a b => ?_
  · rw [map_smulₛₗ]; exact Submodule.smul_mem_smul (le (Ideal.mem_map_of_mem s ha)) trivial
  · rw [map_add]; exact add_mem a b

def twBasis {ι : Type} {N : ModuleCat A} (b : Module.Basis ι A N) : Module.Basis ι A ((ModuleCat.restrictScalars s).obj N) :=
  .ofRepr
    { toFun := fun x => (b.repr (dn s N x)).mapRange s (map_zero s)
      map_add' := fun x x' => Finsupp.ext fun k => by simp
      map_smul' := fun c x => Finsupp.ext fun k => by
        show s (b.repr (dn s N (c • x)) k) = c * s (b.repr (dn s N x) k)
        rw [map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, invol]
      invFun := fun c => upt s N (b.repr.symm (c.mapRange s (map_zero s)))
      left_inv := fun x => by
        dsimp only
        rw [show Finsupp.mapRange (⇑s) (map_zero s) (Finsupp.mapRange (⇑s) (map_zero s) (b.repr (dn s N x))) = b.repr (dn s N x) from
          Finsupp.ext fun k => by simp [invol], LinearEquiv.symm_apply_apply, upt_dn_eq_self]
      right_inv := fun c => Finsupp.ext fun k => by simp [dn_upt_eq_self, invol] }

end Tw

section Model
variable {R : Type} [CommRing R] [IsLocalRing R] {s : R →+* R} (invol : ∀ a, s (s a) = a)

include invol in
theorem map_maximal : (maximalIdeal R).map s ≤ maximalIdeal R :=
  Ideal.map_le_iff_le_comap.2 fun a ha u => ha (by simpa [invol] using (u : IsUnit (s a)).map s)

include invol in
theorem map_pow_maximal (k : ℕ) : (maximalIdeal R ^ k).map s ≤ maximalIdeal R ^ k := by
  rw [Ideal.map_pow]; exact Ideal.pow_right_mono (map_maximal invol) k

def twModel {Z : Cx R} {z : Z ⟶ Z} (m : ArtinAllFields.OperatorCalculus.Model (maximalIdeal R) z) :
    ArtinAllFields.OperatorCalculus.Model (maximalIdeal R) ((twist s).map z) where
  P := (twist s).obj m.P
  free i := Module.Free.of_basis (twBasis s invol (Module.Free.chooseBasis R (m.P.X i)))
  finite i := Module.Finite.of_basis (twBasis s invol (Module.Free.chooseBasis R (m.P.X i)))
  ι := (twist s).map m.ι
  π := (twist s).map m.π
  ι_π := by rw [← Functor.map_comp, m.ι_π, CategoryTheory.Functor.map_id]
  comm := by
    obtain ⟨h⟩ := m.comm
    exact ⟨by simpa only [Functor.map_comp] using Functor.mapHomotopy (ModuleCat.restrictScalars s) h⟩
  inv := by
    obtain ⟨H, e⟩ := m.inv
    exact ⟨(ModuleCat.restrictScalars s).mapHomotopyEquiv H, by simp [e]⟩
  nil i := by
    obtain ⟨n, h⟩ := m.nil i
    refine ⟨n, ?_⟩
    have k := (tw s invol).rankAt (x := Ideal.Quotient.mk (maximalIdeal R)) (h.of_ker (fun a ha => ?_) fun a hu => ?_)
    · convert k using 1
      let F : End Z →+* End ((twist s).obj Z) :=
        { toFun := fun f => (twist s).map f, map_one' := (twist s).map_id _, map_mul' := fun f g => (twist s).map_comp _ _,
          map_zero' := (twist s).map_zero _ _, map_add' := fun f g => (twist s).map_add }
      show _ = F (End.of (z - z ≫ m.π ≫ m.ι) ^ n)
      rw [map_pow]
      congr 1
    · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at *
      exact map_maximal invol (Ideal.mem_map_of_mem s ha)
    · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((hu.unit⁻¹ : _) : R ⧸ maximalIdeal R)
      have e : a * b - 1 ∈ maximalIdeal R := Ideal.Quotient.eq.1 (by rw [map_mul, map_one, hb]; exact hu.mul_val_inv)
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (s b)) ?_
      rw [RingHom.comp_apply, ← map_mul, ← map_mul]
      exact Ideal.Quotient.eq.2 (by simpa using map_maximal invol (Ideal.mem_map_of_mem s e))

end Model

section Pi
variable {A : Type} [CommRing A] (φ : A →+* A) {X X' : Cx A}

def pe {i j : ℤ} (M : ℕ → (X.X i →ₗ[A] ((twist φ).obj X').X j)) :
    (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X).X i →ₗ[ℕ → A] ((twist (φ.compLeft ℕ)).obj (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X')).X j where
  toFun x := fun m => M m (x m)
  map_add' x x' := funext fun m => map_add (M m) (x m) (x' m)
  map_smul' a x := funext fun m => (M m).map_smul (a m) (x m)

def pm (M : Mat X ((twist φ).obj X')) :
    Mat (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X) ((twist (φ.compLeft ℕ)).obj (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X')) :=
  fun i j => pe φ fun _ => M i j

theorem twistPowerMat_smul (c : A) (M : Mat X ((twist φ).obj X')) : pm φ (c • M) = (fun _ : ℕ => c) • pm φ M := rfl

theorem twistPowerMat_sum {α : Type} (t : Finset α) (M : α → Mat X ((twist φ).obj X')) : pm φ (∑ a ∈ t, M a) = ∑ a ∈ t, pm φ (M a) :=
  map_sum (AddMonoidHom.mk' (pm φ) fun _ _ => rfl) M t

theorem comm_twistPowerMat (n : ℤ) (M : Mat X ((twist φ).obj X')) : comm n (pm φ M) = pm φ (comm n M) := by
  funext i j
  refine LinearMap.ext fun x => funext fun m => ?_
  rfl

theorem inter_pm_piMap {n : ℤ} {M : Mat X ((twist φ).obj X')} {a : ℕ → (X ⟶ X)} {b : ℕ → (X' ⟶ X')}
    (h : ∀ m, Inter ⊥ n M (a m) ((twist φ).map (b m))) :
    Inter ⊥ n (pm φ M) (ArtinAllFields.OperatorCalculus.piMap a) ((twist (φ.compLeft ℕ)).map (ArtinAllFields.OperatorCalculus.piMap b)) := by
  refine inter_iff.2 fun i j e => ?_
  have k m := (h m).entry i j
  choose u w k using k
  refine ⟨pe φ u, pe φ w, ?_⟩
  simp only [Submodule.bot_smul, Submodule.mem_bot] at k ⊢
  exact LinearMap.ext fun x => funext fun m => LinearMap.congr_fun (k m) (x m)

end Pi

section Nu
variable {B R : Type} [CommRing B] [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {y : B →+* R} {φ : B →+* B} {s : R →+* R} (hs : ∀ b, s (y b) = y (φ b)) (invol : ∀ r, s (s r) = r)

def νt (M : ModuleCat B) : (ArtinAllFields.OperatorCalculus.tens y).F.obj ((ModuleCat.restrictScalars φ).obj M) →ₗ[R]
    (ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) :=
  letI := y.toAlgebra
  letI : Module B ((ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.tens y).F.obj M)) :=
    Module.compHom _ y
  haveI : IsScalarTower B R ((ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.tens y).F.obj M)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange R
    { toFun := fun x => (show (ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) from ((1 : R) ⊗ₜ[B] (show M from x) : TensorProduct B R M))
      map_add' := fun x x' => TensorProduct.tmul_add (1 : R) (show M from x) (show M from x')
      map_smul' := fun b x => by
        show ((1 : R) ⊗ₜ[B] (φ b • (show M from x)) : TensorProduct B R M) = s (y b) • ((1 : R) ⊗ₜ[B] (show M from x))
        rw [TensorProduct.tmul_smul, ← algebraMap_smul R (φ b), hs]
        rfl }

theorem νt_tmul {M : ModuleCat B} (r : R) (x : M) :
    letI := y.toAlgebra
    νt hs M (r ⊗ₜ[B] (show (ModuleCat.restrictScalars φ).obj M from x)) = ((s r • ((1 : R) ⊗ₜ[B] x)) : TensorProduct B R M) := rfl

include hs in
theorem νt_natural {M M' : ModuleCat B} (g : M →ₗ[B] M') (x) :
    letI := y.toAlgebra
    νt hs M' ((((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom g)).hom).baseChange R x)
      = g.baseChange R (νt hs M x) := by
  letI := y.toAlgebra
  induction x with
  | zero => exact (map_zero (νt hs M')).trans (map_zero (g.baseChange R)).symm |>.trans (congrArg (g.baseChange R) (map_zero (νt hs M)).symm)
  | add a b ha hb =>
    refine ((congrArg (νt hs M') (map_add (((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom g)).hom.baseChange R) a b)).trans
      (map_add (νt hs M') _ _)).trans ?_
    exact (congrArg₂ (· + ·) ha hb).trans ((map_add (g.baseChange R) _ _).symm.trans (congrArg (g.baseChange R) (map_add (νt hs M) a b).symm))
  | tmul r x => exact ((g.baseChange R).map_smul (s r) ((1 : R) ⊗ₜ[B] (show M from x))).symm

def σQ (N : ModuleCat R) (n : ℕ) :
    ((ModuleCat.restrictScalars s).obj N ⧸ (maximalIdeal R ^ n • ⊤ : Submodule R ((ModuleCat.restrictScalars s).obj N))) →ₛₗ[s]
      (N ⧸ (maximalIdeal R ^ n • ⊤ : Submodule R N)) :=
  Submodule.mapQ (maximalIdeal R ^ n • ⊤ : Submodule R ((ModuleCat.restrictScalars s).obj N)) (maximalIdeal R ^ n • ⊤ : Submodule R N)
    (dn s N) fun x h => Submodule.mem_comap.2 (tw_small (N := N) (J := maximalIdeal R ^ n) s (map_pow_maximal invol n) (x := x) h)

theorem sigmaQ_transitionMap (N : ModuleCat R) {m n : ℕ} (le : m ≤ n)
    (z : (ModuleCat.restrictScalars s).obj N ⧸ (maximalIdeal R ^ n • ⊤ : Submodule R ((ModuleCat.restrictScalars s).obj N))) :
    AdicCompletion.transitionMap (maximalIdeal R) N le (σQ invol N n z) =
      σQ invol N m (AdicCompletion.transitionMap (maximalIdeal R) ((ModuleCat.restrictScalars s).obj N) le z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

def σval (N : ModuleCat R) (v : AdicCompletion (maximalIdeal R) ((ModuleCat.restrictScalars s).obj N)) : AdicCompletion (maximalIdeal R) N :=
  ⟨fun n => σQ invol N n (v.val n), fun {_ _} le => (sigmaQ_transitionMap invol N le _).trans (congrArg (σQ invol N _) (v.property le))⟩

def σ (N : ModuleCat R) : AdicCompletion (maximalIdeal R) ((ModuleCat.restrictScalars s).obj N) →ₗ[R]
    (ModuleCat.restrictScalars s).obj (ModuleCat.of R (AdicCompletion (maximalIdeal R) N)) where
  toFun v := upt s _ (σval invol N v)
  map_add' v w :=
    have e : σval invol N (v + w) = σval invol N v + σval invol N w := AdicCompletion.ext fun n => map_add (σQ invol N n) (v.val n) (w.val n)
    congrArg (upt s _) e
  map_smul' r v :=
    have e : σval invol N (r • v) = s r • σval invol N v := AdicCompletion.ext fun n => (σQ invol N n).map_smulₛₗ r (v.val n)
    congrArg (upt s _) e

theorem σ_of {N : ModuleCat R} (x : N) :
    σ invol N (AdicCompletion.of (maximalIdeal R) _ (show (ModuleCat.restrictScalars s).obj N from x)) = AdicCompletion.of (maximalIdeal R) N x :=
  AdicCompletion.ext fun _ => rfl

theorem σ_natural {N N' : ModuleCat R} (g : N →ₗ[R] N') (v) :
    σ invol N' (AdicCompletion.map (maximalIdeal R) ((ModuleCat.restrictScalars s).map (ModuleCat.ofHom g)).hom v)
      = AdicCompletion.map (maximalIdeal R) g (σ invol N v) := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) _ v
  rfl

def σhom (N : ModuleCat R) : (ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.obj ((ModuleCat.restrictScalars s).obj N) ⟶
    (ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.obj N) :=
  ConcreteCategory.ofHom (C := ModuleCat R) (σ invol N)

def νthom (M : ModuleCat B) : (ArtinAllFields.OperatorCalculus.tens y).F.obj ((ModuleCat.restrictScalars φ).obj M) ⟶
    (ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) :=
  ConcreteCategory.ofHom (C := ModuleCat R) (νt hs M)

def ν (M : ModuleCat B) : (ArtinAllFields.OperatorCalculus.hat y).F.obj ((ModuleCat.restrictScalars φ).obj M) ⟶
    (ModuleCat.restrictScalars s).obj ((ArtinAllFields.OperatorCalculus.hat y).F.obj M) :=
  (ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.map (νthom hs M) ≫ σhom invol ((ArtinAllFields.OperatorCalculus.tens y).F.obj M)

theorem ν_natural {M M' : ModuleCat B} (g : M ⟶ M') :
    (ArtinAllFields.OperatorCalculus.hat y).F.map ((ModuleCat.restrictScalars φ).map g) ≫ ν hs invol M'
      = ν hs invol M ≫ (ModuleCat.restrictScalars s).map ((ArtinAllFields.OperatorCalculus.hat y).F.map g) := by
  have t : (ArtinAllFields.OperatorCalculus.tens y).F.map ((ModuleCat.restrictScalars φ).map g) ≫ νthom hs M'
      = νthom hs M ≫ (ModuleCat.restrictScalars s).map ((ArtinAllFields.OperatorCalculus.tens y).F.map g) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => νt_natural hs g.hom x)
  have u : (ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.map ((ModuleCat.restrictScalars s).map ((ArtinAllFields.OperatorCalculus.tens y).F.map g))
        ≫ σhom invol ((ArtinAllFields.OperatorCalculus.tens y).F.obj M')
      = σhom invol ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) ≫
        (ModuleCat.restrictScalars s).map ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.map ((ArtinAllFields.OperatorCalculus.tens y).F.map g)) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => σ_natural invol ((ArtinAllFields.OperatorCalculus.tens y).F.map g).hom x)
  have c := congrArg (ArtinAllFields.OperatorCalculus.compl (maximalIdeal R)).F.map t
  rw [Functor.map_comp, Functor.map_comp] at c
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σhom invol _) c)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) u).trans (Category.assoc _ _ _).symm))

def νc (Y : Cx B) : (ArtinAllFields.OperatorCalculus.hat y).cx.obj ((twist φ).obj Y) ⟶ (twist s).obj ((ArtinAllFields.OperatorCalculus.hat y).cx.obj Y) where
  f i := ν hs invol (Y.X i)
  comm' i j _ := (ν_natural hs invol (Y.d i j)).symm

theorem νc_natural {Y Y' : Cx B} (g : Y ⟶ Y') :
    (ArtinAllFields.OperatorCalculus.hat y).cx.map ((twist φ).map g) ≫ νc hs invol Y' = νc hs invol Y ≫ (twist s).map ((ArtinAllFields.OperatorCalculus.hat y).cx.map g) :=
  HomologicalComplex.hom_ext _ _ fun i => ν_natural hs invol (g.f i)

theorem ν_of (M : ModuleCat B) (t : (ArtinAllFields.OperatorCalculus.tens y).F.obj ((ModuleCat.restrictScalars φ).obj M)) :
    dn s ((ArtinAllFields.OperatorCalculus.hat y).F.obj M) ((ν hs invol M).hom (AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj ((ModuleCat.restrictScalars φ).obj M)) t))
      = AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) (dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj M) (νt hs M t)) :=
  AdicCompletion.ext fun _ => rfl

end Nu

end ArtinAllFieldsProofs.ConjugatedBruhatMaps
