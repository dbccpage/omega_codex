import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.FractionalPowers
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
section

open CategoryTheory Ideal PadicHodge WittVector
open scoped TensorProduct

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
def Oι (_ : R₀ →+* PadicComplexIntegers₃ p) : Type := PadicComplexIntegers₃ p
instance : CommRing (Oι ι) := inferInstanceAs (CommRing (PadicComplexIntegers₃ p))
instance : Algebra R₀ (Oι ι) := RingHom.toAlgebra (S := Oι ι) ι
instance : Algebra (Ainf p) (Oι ι) := RingHom.toAlgebra (S := Oι ι) (θ p)
instance : SMulCommClass R₀ (Ainf p) (Oι ι) := ⟨fun a b x => by
  simp only [Algebra.smul_def]; ring⟩
variable (R) in
abbrev IntegralBaseChange : Type := Oι ι ⊗[R₀] R
variable (R) in
def IntegralBaseChange.o : PadicComplexIntegers₃ p →+* IntegralBaseChange ι R := Algebra.TensorProduct.includeLeftRingHom (A := Oι ι)
def IntegralBaseChange.r : R →+* IntegralBaseChange ι R := (Algebra.TensorProduct.includeRight : R →ₐ[R₀] IntegralBaseChange ι R).toRingHom
theorem IntegralBaseChange.alg (a : Ainf p) : algebraMap (Ainf p) (IntegralBaseChange ι R) a = IntegralBaseChange.o ι R (θ p a) := rfl
theorem IntegralBaseChange.ro : (IntegralBaseChange.r ι).comp (algebraMap R₀ R) = (IntegralBaseChange.o ι R).comp ι := RingHom.ext fun a =>
  (Algebra.TensorProduct.includeRight : R →ₐ[R₀] IntegralBaseChange ι R).commutes a
section
variable {ι} {A : Type} [CommRing A]
def IntegralBaseChange.lift (o : PadicComplexIntegers₃ p →+* A) (y : R →+* A) (h : y.comp (algebraMap R₀ R) = o.comp ι) : IntegralBaseChange ι R →+* A :=
  letI := (o.comp ι).toAlgebra
  (Algebra.TensorProduct.lift (⟨o, fun _ => rfl⟩ : Oι ι →ₐ[R₀] A)
    (⟨y, RingHom.congr_fun h⟩ : R →ₐ[R₀] A) fun _ _ => Commute.all _ _).toRingHom
theorem IntegralBaseChange.lift_o (o : PadicComplexIntegers₃ p →+* A) (y : R →+* A) (h) (a) :
    IntegralBaseChange.lift (ι := ι) o y h (IntegralBaseChange.o ι R a) = o a := by
  change o a * y 1 = _; rw [map_one, mul_one]
theorem IntegralBaseChange.lift_r (o : PadicComplexIntegers₃ p →+* A) (y : R →+* A) (h) (a) :
    IntegralBaseChange.lift (ι := ι) o y h (IntegralBaseChange.r ι a) = y a := by
  change o 1 * y a = _; rw [map_one, one_mul]
theorem IntegralBaseChange.ext {f g : IntegralBaseChange ι R →+* A} (h : ∀ a, f (IntegralBaseChange.o ι R a) = g (IntegralBaseChange.o ι R a))
    (h' : ∀ a, f (IntegralBaseChange.r ι a) = g (IntegralBaseChange.r ι a)) : f = g := RingHom.ext fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b =>
    have : a ⊗ₜ[R₀] b = IntegralBaseChange.o ι R a * IntegralBaseChange.r ι b := by
      change _ = (a ⊗ₜ[R₀] (1 : R)) * ((1 : Oι ι) ⊗ₜ[R₀] b); simp
    rw [this, map_mul, map_mul, h']; exact congrArg (· * _) (h a)
end
def IntegralBaseChange.map (φ : R →ₐ[R₀] R') : IntegralBaseChange ι R →+* IntegralBaseChange ι R' := IntegralBaseChange.lift (IntegralBaseChange.o ι R') ((IntegralBaseChange.r ι).comp φ) (by
  rw [RingHom.comp_assoc, AlgHom.comp_algebraMap, IntegralBaseChange.ro])
theorem IntegralBaseChange.map_o (φ : R →ₐ[R₀] R') (a) : IntegralBaseChange.map ι φ (IntegralBaseChange.o ι R a) = IntegralBaseChange.o ι R' a := by
  unfold IntegralBaseChange.map; exact IntegralBaseChange.lift_o _ _ _ _
theorem IntegralBaseChange.map_r (φ : R →ₐ[R₀] R') (a) : IntegralBaseChange.map ι φ (IntegralBaseChange.r ι a) = IntegralBaseChange.r ι (φ a) := by
  unfold IntegralBaseChange.map; exact IntegralBaseChange.lift_r _ _ _ _
abbrev ej (j : Fin d) (n : ℕ) : Multiplicative (Fin d → NatAwayP p) := .ofAdd (Pi.single j (iv p n))
variable (T : Fin d → R) (T' : Fin d → R')
def ToricTowerRing.I : Ideal (AddMonoidAlgebra (IntegralBaseChange ι R) (Fin d → NatAwayP p)) := span (Set.range fun j =>
  AddMonoidAlgebra.of _ _ (ej j 0) - algebraMap (IntegralBaseChange ι R) _ (IntegralBaseChange.r ι (T j)))
def ToricTowerRing : Type := AddMonoidAlgebra (IntegralBaseChange ι R) (Fin d → NatAwayP p) ⧸ ToricTowerRing.I ι T
instance : CommRing (ToricTowerRing ι T) := inferInstanceAs (CommRing (_ ⧸ ToricTowerRing.I ι T))
instance : Algebra (IntegralBaseChange ι R) (ToricTowerRing ι T) := inferInstanceAs (Algebra _ (_ ⧸ ToricTowerRing.I ι T))
def ToricTowerRing.mk : AddMonoidAlgebra (IntegralBaseChange ι R) (Fin d → NatAwayP p) →ₐ[IntegralBaseChange ι R] ToricTowerRing ι T := Ideal.Quotient.mkₐ _ _
def ToricTowerRing.X : Multiplicative (Fin d → NatAwayP p) →* ToricTowerRing ι T :=
  (ToricTowerRing.mk ι T).toMonoidHom.comp (AddMonoidAlgebra.of _ _)
def ToricTowerRing.o : PadicComplexIntegers₃ p →+* ToricTowerRing ι T := (algebraMap (IntegralBaseChange ι R) _).comp (IntegralBaseChange.o ι R)
def ToricTowerRing.r : R →+* ToricTowerRing ι T := (algebraMap (IntegralBaseChange ι R) _).comp (IntegralBaseChange.r ι)
theorem ToricTowerRing.toricTowerRing_X_basis_zero (j) : ToricTowerRing.X ι T (ej j 0) = ToricTowerRing.r ι T (T j) :=
  Ideal.Quotient.eq.2 (subset_span ⟨j, rfl⟩)
section
variable {ι T} {A : Type} [CommRing A]
def ToricTowerRing.lift (φ : IntegralBaseChange ι R →+* A) (u : Multiplicative (Fin d → NatAwayP p) →* A)
    (h : ∀ j, u (ej j 0) = φ (IntegralBaseChange.r ι (T j))) : ToricTowerRing ι T →+* A :=
  Ideal.Quotient.lift (ToricTowerRing.I ι T) (AddMonoidAlgebra.liftNCRingHom φ u fun _ _ => Commute.all _ _) (by
    change ToricTowerRing.I ι T ≤ RingHom.ker _
    refine span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, AddMonoidAlgebra.liftNCRingHom, h, -toAdd_ofAdd, AddMonoidAlgebra.of])
theorem ToricTowerRing.lift_X (φ : IntegralBaseChange ι R →+* A) (u h a) : ToricTowerRing.lift (T := T) φ u h (ToricTowerRing.X ι T a) = u a :=
  (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (by simp)
theorem ToricTowerRing.lift_alg (φ : IntegralBaseChange ι R →+* A) (u h a) :
    ToricTowerRing.lift (T := T) φ u h (algebraMap (IntegralBaseChange ι R) _ a) = φ a :=
  (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (by simp)
theorem ToricTowerRing.ind {P : ToricTowerRing ι T → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (h : ∀ r a, P (algebraMap (IntegralBaseChange ι R) _ r * ToricTowerRing.X ι T a)) (x) : P x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := ToricTowerRing.I ι T) x
  change P (ToricTowerRing.mk ι T x)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rwa [map_zero]
  | add x y a b => rw [map_add]; exact ha _ _ a b
  | single a r =>
    have := h r (.ofAdd a)
    rw [← (ToricTowerRing.mk ι T).commutes] at this
    change P (_ * ToricTowerRing.mk ι T (.single a 1)) at this
    rwa [← map_mul, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at this
theorem ToricTowerRing.ext {f g : ToricTowerRing ι T →+* A} (h : ∀ a, f (algebraMap (IntegralBaseChange ι R) _ a) = g (algebraMap _ _ a))
    (h' : ∀ a, f (ToricTowerRing.X ι T a) = g (ToricTowerRing.X ι T a)) : f = g := RingHom.ext <| ToricTowerRing.ind (by simp)
  (fun x y a b => by simp only [map_add, a, b]) fun r a => by simp only [map_mul, h, h']
end
def ToricTowerRing.toricTowerCharacterAction (γ : Gam p d) : ToricTowerRing ι T →+* ToricTowerRing ι T :=
  ToricTowerRing.lift (algebraMap _ _) (((ToricTowerRing.o ι T).toMonoidHom.comp (chi γ)) * ToricTowerRing.X ι T) fun j => by
    change ToricTowerRing.o ι T (chi γ _) * _ = _
    rw [chi_single, show zeta p 0 = 1 by simpa using zeta_pow (p := p) 0, one_pow, map_one, one_mul]
    exact ToricTowerRing.toricTowerRing_X_basis_zero ι T j
def ToricTowerRing.act (γ : Gam p d) : ToricTowerRing ι T →ₐ[IntegralBaseChange ι R] ToricTowerRing ι T :=
  ⟨ToricTowerRing.toricTowerCharacterAction ι T γ, by unfold ToricTowerRing.toricTowerCharacterAction; exact ToricTowerRing.lift_alg _ _ _⟩
theorem ToricTowerRing.act_X (γ : Gam p d) (a) : ToricTowerRing.act ι T γ (ToricTowerRing.X ι T a) = ToricTowerRing.o ι T (chi γ a) * ToricTowerRing.X ι T a := by
  change ToricTowerRing.toricTowerCharacterAction ι T γ _ = _; unfold ToricTowerRing.toricTowerCharacterAction; exact ToricTowerRing.lift_X _ _ _ _
theorem ToricTowerRing.act_o (γ : Gam p d) (a) : ToricTowerRing.act ι T γ (ToricTowerRing.o ι T a) = ToricTowerRing.o ι T a := AlgHom.commutes _ _
theorem ToricTowerRing.act_zero (x) : ToricTowerRing.act ι T 0 x = x := RingHom.congr_fun (ToricTowerRing.ext (f := (ToricTowerRing.act ι T 0).toRingHom)
  (g := RingHom.id _) (ToricTowerRing.act ι T 0).commutes fun a => by simp [ToricTowerRing.act_X, chi_zero]) x
theorem ToricTowerRing.act_add (γ γ' x) : ToricTowerRing.act ι T (γ + γ') x = ToricTowerRing.act ι T γ (ToricTowerRing.act ι T γ' x) :=
  RingHom.congr_fun (ToricTowerRing.ext (f := (ToricTowerRing.act ι T (γ + γ')).toRingHom)
    (g := ((ToricTowerRing.act ι T γ).comp (ToricTowerRing.act ι T γ')).toRingHom)
    (fun _ => by simp) fun a => by
      simp [ToricTowerRing.act_X, ToricTowerRing.act_o, chi_add, mul_assoc, mul_left_comm]) x
variable {T T'} in
def ToricTowerRing.map (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) : ToricTowerRing ι T →+* ToricTowerRing ι T' :=
  ToricTowerRing.lift ((algebraMap _ _).comp (IntegralBaseChange.map ι φ)) (ToricTowerRing.X ι T') fun j => by
    rw [ToricTowerRing.toricTowerRing_X_basis_zero, ← h]; exact congrArg (algebraMap (IntegralBaseChange ι R') _) (IntegralBaseChange.map_r ι φ _).symm
variable {T T'} in
theorem ToricTowerRing.map_X (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) (a) :
    ToricTowerRing.map ι φ h (ToricTowerRing.X ι T a) = ToricTowerRing.X ι T' a := by unfold ToricTowerRing.map; exact ToricTowerRing.lift_X _ _ _ _
variable {T T'} in
theorem ToricTowerRing.map_alg (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) (a) :
    ToricTowerRing.map ι φ h (algebraMap (IntegralBaseChange ι R) _ a) = algebraMap (IntegralBaseChange ι R') _ (IntegralBaseChange.map ι φ a) := by
  unfold ToricTowerRing.map; exact ToricTowerRing.lift_alg _ _ _ _
variable {T T'} in
theorem ToricTowerRing.map_o (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) :
    (ToricTowerRing.map ι φ h).comp (ToricTowerRing.o ι T) = ToricTowerRing.o ι T' := RingHom.ext fun _ =>
  (ToricTowerRing.map_alg ι φ h _).trans (congrArg (algebraMap (IntegralBaseChange ι R') _) (IntegralBaseChange.map_o ι φ _))
def TiltedToricTower : Pf p := tilt (ToricTowerRing.o ι T)
def TiltedToricTower.σ (γ : Gam p d) : TiltedToricTower ι T ⟶ TiltedToricTower ι T :=
  tilt.map (ToricTowerRing.act ι T γ).toRingHom (RingHom.ext (ToricTowerRing.act_o ι T γ))
variable {T T'} in
def TiltedToricTower.map (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) : TiltedToricTower ι T ⟶ TiltedToricTower ι T' :=
  tilt.map (ToricTowerRing.map ι φ h) (ToricTowerRing.map_o ι φ h)
theorem smul_iv_succ (n : ℕ) : p • iv p (n + 1) = iv p n := Subtype.ext (by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp [iv]; field_simp; ring)
theorem ej_succ_eq (j : Fin d) (n : ℕ) : ej (p := p) j (n + 1) ^ p = ej j n := by
  rw [← ofAdd_nsmul, ← Pi.single_smul, smul_iv_succ]
def TiltedToricTower.TiltedCoordinate (j : Fin d) : (TiltedToricTower ι T).T := (⟨fun n => Ideal.Quotient.mk _ (ToricTowerRing.X ι T (ej j n)), fun n => by
  rw [← map_pow, ← map_pow, ej_succ_eq]⟩ : FrobeniusLimitModP p (ToricTowerRing ι T))
def TiltedToricTower.θ (n : ℕ) : WittVector p (TiltedToricTower ι T).T →+* ToricTowerRing ι T ⧸ span {(p : ToricTowerRing ι T) ^ n} := tilt.θ _ n

def compatibleRootsFunctor : TestObjectOver ι R ⥤ Type where
  obj c := {τ : Fin d → c.1.T // ∀ j, c.1.sh (τ j) = c.2.1 (T j)}
  map {c c'} a := TypeCat.ofHom fun τ => ⟨fun j => a.1.f.f (τ.1 j), fun j => by
    rw [← (basic c.1).hom_sh, τ.2]
    exact congrArg (fun y : (ptR ι R).obj c'.1 => y.1 (T j)) a.2⟩
def compatibleRootsFunctor.u : compatibleRootsFunctor ι T ⟶ ptF (TestObjectOver ι R) where
  app _ := TypeCat.ofHom fun _ => ⟨⟩
theorem compatibleRootsFunctor.hu (c) : Function.Surjective ((compatibleRootsFunctor.u ι T).app c) := fun _ => by
  choose τ h using fun j => (basic c.1).sh_surj (c.2.1 (T j))
  exact ⟨⟨τ, h⟩, rfl⟩
abbrev compatibleRootsFunctor.nv : Res (TestObjectOver ι R) := nerve (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T)
variable {ι T}
def compatibleRootsFunctor.act {c} (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) : (compatibleRootsFunctor ι T).obj c :=
  ⟨fun j => c.1.s (eps (γ j)) * τ.1 j, fun j => by
    rw [map_mul, (basic c.1).sh_s, untilt_eps, map_one, one_mul, τ.2]⟩
def compatibleRootsFunctor.Cl {c} (k : ℕ) (τ τ' : (compatibleRootsFunctor ι T).obj c) : Prop :=
  ∀ j, c.1.sh (c.1.rt k (τ.1 j)) = c.1.sh (c.1.rt k (τ'.1 j))
def TestObjectOver.ro (c : TestObjectOver ι R) : IntegralBaseChange ι R →+* c.1.A := IntegralBaseChange.lift c.1.o c.2.1 c.2.2
def ToricTowerRing.ev (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : ToricTowerRing ι T →+* c.1.A :=
  ToricTowerRing.lift c.ro (c.1.sh.comp (c.1.mono τ.1)) fun j => by
    rw [MonoidHom.comp_apply, Pf.mono_single, TestObjectOver.ro, IntegralBaseChange.lift_r]; exact τ.2 j
theorem TestObjectOver.ro_apply_o (c : TestObjectOver ι R) (a) : c.ro (IntegralBaseChange.o ι R a) = c.1.o a := IntegralBaseChange.lift_o _ _ c.2.2 _
theorem TestObjectOver.ro_apply_r (c : TestObjectOver ι R) (a) : c.ro (IntegralBaseChange.r ι a) = c.2.1 a := IntegralBaseChange.lift_r _ _ c.2.2 _
theorem ToricTowerRing.ev_X (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) (a) :
    ToricTowerRing.ev c τ (ToricTowerRing.X ι T a) = c.1.sh (c.1.mono τ.1 a) := by unfold ToricTowerRing.ev; exact ToricTowerRing.lift_X _ _ _ _
theorem ToricTowerRing.ev_alg (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) (a) :
    ToricTowerRing.ev c τ (algebraMap (IntegralBaseChange ι R) _ a) = c.ro a := by unfold ToricTowerRing.ev; exact ToricTowerRing.lift_alg _ _ _ _
theorem ToricTowerRing.ev_o (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : (ToricTowerRing.ev c τ).comp (ToricTowerRing.o ι T) = c.1.o :=
  RingHom.ext fun _ => (ToricTowerRing.ev_alg c τ _).trans (c.ro_apply_o _)
def TiltedToricTower.e (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : TiltedToricTower ι T ⟶ c.1.toPf := tilt.to c.1 _ (ToricTowerRing.ev_o c τ)
variable (ι) in
@[reducible] def TestObjectOver.G (φ : R →ₐ[R₀] R') : TestObjectOver ι R' ⥤ TestObjectOver ι R where
  obj c := CategoryTheory.Functor.Elements.mk (F := ptR ι R) (obj := c.1) ⟨c.2.1.comp φ, by rw [RingHom.comp_assoc, AlgHom.comp_algebraMap, c.2.2]⟩
  map {c c'} a := ⟨a.1, Subtype.ext (congrArg (fun y : (ptR ι R').obj c'.1 => y.1.comp (φ : R →+* R')) a.2)⟩
variable {T'} in
def compatibleRootsFunctor.G (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) {c : TestObjectOver ι R'} (τ : (compatibleRootsFunctor ι T').obj c) :
    (compatibleRootsFunctor ι T).obj ((TestObjectOver.G ι φ).obj c) := ⟨τ.1, fun j => (τ.2 j).trans (congrArg c.2.1 (h j).symm)⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
variable {S : Type} [CommRing S]
structure IsFinitaryFunctor (F : Pf p ⥤ ModuleCat.{0} S) : Prop where
  fin : ∀ B : Pf p, B.IsTiltParameterTorsionFree → ∀ b : F.obj B, ∃ (s : Finset B.T) (N : ℕ), ∀ C : Pf p, C.IsTiltParameterTorsionFree →
    ∀ f g : B ⟶ C, (∀ x ∈ s, C.t ^ N ∣ f.f x - g.f x) → F.map f b = F.map g b
  prod : ∀ (J : Type) [Finite J] (B : Pf p) (C : J → Pf p) (f : ∀ j, B ⟶ C j), (∀ j, (C j).IsTiltParameterTorsionFree) →
    Function.Bijective (fun x j => (f j).f x) → Function.Bijective fun x j => F.map (f j) x
variable (R₀) in
def Chart (T : Fin d → R) : Prop :=
  (∀ j, IsUnit (T j)) ∧ (MvPolynomial.aeval (R := R₀) T).toRingHom.Etale
variable (T : Fin d → R)
structure Dat (F : TestObjectOver ι R ⥤ ModuleCat.{0} S) where
  N : Sm.{0} S (Gam p d)
  ev : ∀ c, (compatibleRootsFunctor ι T).obj c → (N.N →ₗ[S] F.obj c)
  nat : ∀ {c c'} (a : c ⟶ c') τ x, ev c' ((compatibleRootsFunctor ι T).map a τ) x = F.map a (ev c τ x)
  act : ∀ c τ γ x, ev c (compatibleRootsFunctor.act γ τ) x = ev c τ (N.ρ (.ofAdd γ) x)
  cont : ∀ x, ∃ k, ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → ev c τ x = ev c τ' x
variable {T}
namespace Dat
variable {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} (D : Dat T F)
def IsEvaluationCochainMap (j : Cx.Hom (RingHom.id S) D.N.cont (((compatibleRootsFunctor.nv ι T).resolutionCouple F).row 0)) : Prop :=
  ∀ a (x : D.N.HomogeneousLocallyConstantCochains a), ∃ k, ∀ c (z : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj c) τ (γ : Fin (a + 1) → Gam p d),
    (∀ i, compatibleRootsFunctor.Cl k (z.1 i) (compatibleRootsFunctor.act (γ i) τ)) →
    FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) a ⋙ uliftFunctor.{1}) (F := F) c ⟨z⟩ (j.f a x) = D.ev c τ (x.1 γ)
open Classical in
def j : Cx.Hom (RingHom.id S) D.N.cont (((compatibleRootsFunctor.nv ι T).resolutionCouple F).row 0) :=
  if h : ∃ j, D.IsEvaluationCochainMap j then h.choose else ⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩
def cmp (q : ℕ) : D.N.cont.H q →ₗ[S] FunctorExtGroup (ZZ (TestObjectOver ι R)) F q :=
  ((compatibleRootsFunctor.nv ι T).resolutionCouple F).edge q ∘ₗ D.j.H q
variable [Algebra (Ainf p) S]
structure Mod where
  S' : Type
  [cr : CommRing S']
  [al : Algebra (Ainf p) S']
  F' : Pf p ⥤ ModuleCat.{0} S'
  good : Good F'
  finitary₂ : IsFinitaryFunctor F'
  α : ∀ c : TestObjectOver ι R, (compatibleRootsFunctor ι T).obj c → (F'.obj c.1.toPf ≃+ F.obj c)
  α_nat : ∀ {c c'} (a : c ⟶ c') τ x,
    α c' ((compatibleRootsFunctor ι T).map a τ) (F'.map a.1.f x) = F.map a (α c τ x)
  α_lin : ∀ c τ (a : Ainf p) x, α c τ (algebraMap _ S' a • x) = algebraMap _ S a • α c τ x
  β : D.N.N ≃+ F'.obj (TiltedToricTower ι T)
  β_lin : ∀ (a : Ainf p) x, β (algebraMap _ S a • x) = algebraMap _ S' a • β x
  ev_eq : ∀ c τ x, D.ev c τ x = α c τ (F'.map (TiltedToricTower.e c τ) (β x))
def Ok : Prop := Nonempty D.Mod
end Dat

theorem tilt.map_id {A : Type} [CommRing A] {o : PadicComplexIntegers₃ p →+* A} (g : A →+* A) (h) (e : ∀ x, g x = x) :
    tilt.map (o := o) g h = 𝟙 _ := Pf.Hom.ext (RingHom.ext fun x => Subtype.ext (funext fun n => by
  change QuotientModP.map g (x.1 n) = x.1 n
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  rw [← hy]; exact congrArg (Ideal.Quotient.mk _) (e y)))
theorem tilt.map_comp {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] {o : PadicComplexIntegers₃ p →+* A}
    {o' : PadicComplexIntegers₃ p →+* A'} {o'' : PadicComplexIntegers₃ p →+* A''} (g : A →+* A') (g' : A' →+* A'') (k : A →+* A'')
    (h h' h'') (e : ∀ x, k x = g' (g x)) :
    tilt.map (o := o) (o' := o'') k h'' = tilt.map g h ≫ tilt.map (o := o') g' h' :=
  Pf.Hom.ext (RingHom.ext fun x => Subtype.ext (funext fun n => by
    change QuotientModP.map k (x.1 n) = QuotientModP.map g' (QuotientModP.map g (x.1 n))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 n)
    rw [← hy]; exact congrArg (Ideal.Quotient.mk _) (e y)))
theorem TiltedToricTower.σ_zero : TiltedToricTower.σ ι T 0 = 𝟙 _ := tilt.map_id _ _ (ToricTowerRing.act_zero ι T)
theorem TiltedToricTower.σ_add (γ γ') : TiltedToricTower.σ ι T (γ + γ') = TiltedToricTower.σ ι T γ' ≫ TiltedToricTower.σ ι T γ :=
  tilt.map_comp _ _ _ _ _ _ (ToricTowerRing.act_add ι T γ γ')
theorem PerfectTestObject.toTilt_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') :
    a.f ≫ c'.toTilt₂ = c.toTilt₂ ≫ tilt.map a.g (PerfectTestObject.Hom.ho a) :=
  Pf.Hom.ext (RingHom.ext fun x => Subtype.ext (funext fun n => by
    change Ideal.Quotient.mk _ (c'.sh (c'.rt n (a.f.f x))) = Ideal.Quotient.mk _ (a.g (c.sh (c.rt n x)))
    rw [(basic c).hom_sh, c.map_iterateRoot]))
theorem PerfectTestObject.ofTilt_comp_toTilt (c : PerfectTestObject p) : c.ofTilt ≫ c.toTilt₂ = 𝟙 _ :=
  Pf.Hom.ext (RingHom.ext (RingEquiv.ofBijective _ c.toTilt_bijective).apply_symm_apply)
theorem PerfectTestObject.toTilt_cancel {B : Pf p} {c : PerfectTestObject p} {f g : B ⟶ c.toPf} (h : f ≫ c.toTilt₂ = g ≫ c.toTilt₂) : f = g :=
  Pf.Hom.ext (RingHom.ext fun x => c.toTilt_bijective.1 (congrArg (fun u : B ⟶ _ => u.f x) h))
theorem tilt.tilt_to_comp_toTilt {A : Type} [CommRing A] {o : PadicComplexIntegers₃ p →+* A} (c : PerfectTestObject p) (g h) :
    tilt.to (o := o) c g h ≫ c.toTilt₂ = tilt.map g h := by
  rw [tilt.to, Category.assoc, PerfectTestObject.ofTilt_comp_toTilt, Category.comp_id]
theorem tilt.map_to {A A' : Type} [CommRing A] [CommRing A'] {o : PadicComplexIntegers₃ p →+* A} {o' : PadicComplexIntegers₃ p →+* A'}
    (c : PerfectTestObject p) (g : A →+* A') (g' : A' →+* c.A) (k : A →+* c.A) (h h' h'') (e : ∀ x, k x = g' (g x)) :
    tilt.to (o := o) c k h'' = tilt.map g h ≫ tilt.to (o := o') c g' h' := by
  rw [tilt.to, tilt.to, tilt.map_comp g g' k h h' h'' e, Category.assoc]
theorem tilt.to_nat {A : Type} [CommRing A] {o : PadicComplexIntegers₃ p →+* A} {c c' : PerfectTestObject p} (a : c ⟶ c')
    (g : A →+* c.A) (k : A →+* c'.A) (h h') (e : ∀ x, k x = a.g (g x)) :
    tilt.to (o := o) c' k h' = tilt.to c g h ≫ a.f := PerfectTestObject.toTilt_cancel (by
  rw [Category.assoc, PerfectTestObject.toTilt_naturality, ← Category.assoc, tilt.tilt_to_comp_toTilt, tilt.tilt_to_comp_toTilt]
  exact tilt.map_comp _ _ _ _ _ _ e)
theorem PerfectTestObject.map_mono {c c' : PerfectTestObject p} (a : c ⟶ c') (τ : Fin d → c.T) (m) :
    a.g (c.sh (c.mono τ m)) = c'.sh (c'.mono (fun j => a.f.f (τ j)) m) := by
  rw [(basic c).hom_sh, Pf.map_mono]
theorem TestObjectOver.ro_naturality {c c' : TestObjectOver ι R} (a : c ⟶ c') (x) : a.1.g (c.ro x) = c'.ro x :=
  RingHom.congr_fun (IntegralBaseChange.ext (f := a.1.g.comp c.ro) (g := c'.ro)
    (fun x => by rw [RingHom.comp_apply, c.ro_apply_o, c'.ro_apply_o]; exact RingHom.congr_fun (PerfectTestObject.Hom.ho a.1) x)
    fun x => by
      rw [RingHom.comp_apply, c.ro_apply_r, c'.ro_apply_r]
      exact congrArg (fun y : (ptR ι R).obj c'.1 => y.1 x) a.2) x
theorem ToricTowerRing.ev_nat {c c' : TestObjectOver ι R} (a : c ⟶ c') (τ x) :
    ToricTowerRing.ev c' ((compatibleRootsFunctor ι T).map a τ) x = a.1.g (ToricTowerRing.ev c τ x) :=
  RingHom.congr_fun (ToricTowerRing.ext (g := a.1.g.comp (ToricTowerRing.ev c τ))
    (fun x => by rw [RingHom.comp_apply, ToricTowerRing.ev_alg, ToricTowerRing.ev_alg, TestObjectOver.ro_naturality])
    fun x => by rw [RingHom.comp_apply, ToricTowerRing.ev_X, ToricTowerRing.ev_X, PerfectTestObject.map_mono]; rfl) x
theorem ToricTowerRing.ev_act (c : TestObjectOver ι R) (τ γ x) :
    ToricTowerRing.ev c (compatibleRootsFunctor.act γ τ) x = ToricTowerRing.ev c τ (ToricTowerRing.act ι T γ x) :=
  RingHom.congr_fun (ToricTowerRing.ext (g := (ToricTowerRing.ev c τ).comp (ToricTowerRing.act ι T γ).toRingHom)
    (fun x => by simp [ToricTowerRing.ev_alg])
    fun x => by
      have : c.1.mono (compatibleRootsFunctor.act γ τ).1 x = c.1.s (tiltMonomial (fun j => eps (γ j)) x) * c.1.mono τ.1 x := by
        rw [c.1.structureMap_tiltMonomial, ← Pf.mono_mul]; rfl
      change _ = ToricTowerRing.ev c τ (ToricTowerRing.act ι T γ _)
      rw [ToricTowerRing.act_X, map_mul, ToricTowerRing.ev_X, ToricTowerRing.ev_X, this, map_mul, (basic c.1).sh_s,
        ← RingHom.comp_apply, ToricTowerRing.ev_o]; rfl) x
theorem TiltedToricTower.e_nat {c c' : TestObjectOver ι R} (a : c ⟶ c') (τ) :
    TiltedToricTower.e c' ((compatibleRootsFunctor ι T).map a τ) = TiltedToricTower.e c τ ≫ a.1.f := 
  tilt.to_nat a.1 _ _ _ _ (ToricTowerRing.ev_nat a τ)
theorem TiltedToricTower.e_act (c : TestObjectOver ι R) (τ γ) : TiltedToricTower.e c (compatibleRootsFunctor.act γ τ) = TiltedToricTower.σ ι T γ ≫ TiltedToricTower.e c τ :=
  tilt.map_to c.1 _ _ _ _ _ _ (ToricTowerRing.ev_act c τ γ)
omit hp in
theorem NatAwayP.den (a : Multiplicative (Fin d → NatAwayP p)) :
    ∃ (k : ℕ) (m : Fin d → ℕ), ∀ j, (a.toAdd j : ℚ) * p ^ k = m j := by
  choose n m h using fun j => (a.toAdd j).2
  refine ⟨∑ j, n j, fun j => m j * p ^ (∑ j, n j - n j), fun j => ?_⟩
  have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  push_cast
  rw [← h, mul_assoc, ← pow_add, Nat.add_sub_cancel' this]
theorem Pf.mono_eq (B : Pf p) (τ : Fin d → B.T) (a) {k : ℕ} {m : Fin d → ℕ}
    (h : ∀ j, (a.toAdd j : ℚ) * p ^ k = m j) : B.mono τ a = ∏ j, B.rt k (τ j) ^ m j :=
  show ∏ j, B.qp (τ j) (a.toAdd j) = _ from
    Finset.prod_congr rfl fun j _ => (B.qp_eq _ _ (h j)).trans (map_pow _ _ _)
theorem compatibleRootsFunctor.Cl.mono {c : TestObjectOver ι R} {τ τ' : (compatibleRootsFunctor ι T).obj c} {k k' : ℕ} (e : k ≤ k')
    (h : compatibleRootsFunctor.Cl k' τ τ') : compatibleRootsFunctor.Cl k τ τ' := fun j => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le e
  rw [← c.1.iterateRoot_add_pow k m, map_pow, h j, ← map_pow, c.1.iterateRoot_add_pow]
theorem ToricTowerRing.ev_cont (x : ToricTowerRing ι T) : ∃ k, ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → ToricTowerRing.ev c τ x = ToricTowerRing.ev c τ' x := by
  induction x using ToricTowerRing.ind with
  | h0 => exact ⟨0, fun _ _ _ _ => by simp⟩
  | ha x y a b =>
    obtain ⟨k, a⟩ := a
    obtain ⟨k', b⟩ := b
    exact ⟨max k k', fun c τ τ' h => by
      rw [map_add, map_add, a c τ τ' (h.mono (le_max_left _ _)), b c τ τ' (h.mono (le_max_right _ _))]⟩
  | h r a =>
    obtain ⟨k, m, e⟩ := NatAwayP.den a
    exact ⟨k, fun c τ τ' h => by
      simp only [map_mul, ToricTowerRing.ev_alg, ToricTowerRing.ev_X, Pf.mono_eq _ _ _ e, map_prod, map_pow, h _]⟩
theorem chi_dvd (a : Multiplicative (Fin d → NatAwayP p)) {k : ℕ} {m : Fin d → ℕ}
    (h : ∀ j, (a.toAdd j : ℚ) * p ^ k = m j) (γ : Gam p d) :
    chi γ a = ∏ j, (zeta p k ^ (PadicInt.toZModPow k (γ j)).val) ^ m j := by
  have : tiltMonomial (fun j => eps (γ j)) a = ∏ j, rtF k (eps (γ j)) ^ m j := (Pf.O p).mono_eq _ a h
  simp only [chi, MonoidHom.comp_apply, this, map_prod, map_pow, untilt_tiltRoot_eps]
theorem ToricTowerRing.act_cont (x : ToricTowerRing ι T) :
    ∃ k, ∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → ToricTowerRing.act ι T γ x = x := by
  induction x using ToricTowerRing.ind with
  | h0 => exact ⟨0, fun _ _ => by simp⟩
  | ha x y a b =>
    obtain ⟨k, a⟩ := a
    obtain ⟨k', b⟩ := b
    exact ⟨max k k', fun γ h => by
      rw [map_add, a γ fun j => (pow_dvd_pow _ (le_max_left _ _)).trans (h j),
        b γ fun j => (pow_dvd_pow _ (le_max_right _ _)).trans (h j)]⟩
  | h r a =>
    obtain ⟨k, m, e⟩ := NatAwayP.den a
    refine ⟨k, fun γ h => ?_⟩
    have : ∀ j, PadicInt.toZModPow k (γ j) = 0 := fun j => by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, mem_span_singleton]; exact h j
    simp [ToricTowerRing.act_X, chi_dvd a e, this]
theorem L.sm {N : Type*} [AddCommGroup N] [Module S N] (ρ : Multiplicative (Gam p d) →* Module.End S N)
    (x : N) (k : ℕ) (h : ∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → ρ (.ofAdd γ) x = x) :
    IsOpen {g : Gam p d | ρ (.ofAdd g) x = x} := by
  refine Metric.isOpen_iff.2 fun g hg => ⟨(p : ℝ) ^ (-k : ℤ), zpow_pos (by exact_mod_cast hp.out.pos) _,
    fun g' hg' => ?_⟩
  have : g' = g + (g' - g) := by abel
  change ρ (.ofAdd g') x = x
  rw [this, ofAdd_add, map_mul, Module.End.mul_apply, h _ fun j => ?_]
  · exact hg
  rw [← mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (norm_le_pi_norm _ j).trans (by rw [← dist_eq_norm]; exact le_of_lt hg')

section
variable (ι T) (F : Pf p ⥤ ModuleCat.{0} S)
def TiltedToricTower.ρ : Multiplicative (Gam p d) →* Module.End S (F.obj (TiltedToricTower ι T)) where
  toFun γ := (F.map (TiltedToricTower.σ ι T γ.toAdd)).hom
  map_one' := by rw [toAdd_one, TiltedToricTower.σ_zero, F.map_id]; rfl
  map_mul' γ γ' := by rw [toAdd_mul, TiltedToricTower.σ_add, F.map_comp]; rfl
def TiltedToricTower.ToricActionContinuity : Prop := ∀ x : F.obj (TiltedToricTower ι T), ∃ k,
  (∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → F.map (TiltedToricTower.σ ι T γ) x = x) ∧
  ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → F.map (TiltedToricTower.e c τ) x = F.map (TiltedToricTower.e c τ') x
def toricTowerTiltData (h : TiltedToricTower.ToricActionContinuity ι T F) : Dat T (onE (ptR ι R) F) where
  N := ⟨F.obj (TiltedToricTower ι T), TiltedToricTower.ρ ι T F, fun x => (h x).elim fun k e => L.sm _ x k e.1⟩
  ev c τ := (F.map (TiltedToricTower.e c τ)).hom
  nat a τ x := by rw [TiltedToricTower.e_nat, F.map_comp]; rfl
  act c τ γ x := by rw [TiltedToricTower.e_act, F.map_comp]; rfl
  cont x := (h x).imp fun _ e => e.2
def RelativeTestRingModPow (c : TestObjectOver ι R) (n : ℕ) : Type := c.1.A ⧸ span {(p : c.1.A) ^ n}
instance (c : TestObjectOver ι R) (n : ℕ) : CommRing (RelativeTestRingModPow ι c n) := inferInstanceAs (CommRing (_ ⧸ _))
def RelativeTestRingModPow.mk (c : TestObjectOver ι R) (n : ℕ) : c.1.A →+* RelativeTestRingModPow ι c n := Ideal.Quotient.mk _
instance (c : TestObjectOver ι R) (n : ℕ) : Algebra (IntegralBaseChange ι R) (RelativeTestRingModPow ι c n) := ((RelativeTestRingModPow.mk ι c n).comp c.ro).toAlgebra
def RelativeTestRingModPow.map {c c' : TestObjectOver ι R} (a : c ⟶ c') (n : ℕ) : RelativeTestRingModPow ι c n →ₐ[IntegralBaseChange ι R] RelativeTestRingModPow ι c' n :=
  ⟨Ideal.quotientMap _ a.1.g (by simp [span_le]), fun x => congrArg (RelativeTestRingModPow.mk ι c' n) (TestObjectOver.ro_naturality a x)⟩
variable (R) in
def RelativeModPowFunctor (n : ℕ) : TestObjectOver ι R ⥤ ModuleCat.{0} (IntegralBaseChange ι R) where
  obj c := ModuleCat.of _ (RelativeTestRingModPow ι c n)
  map a := ModuleCat.ofHom (RelativeTestRingModPow.map ι a n).toLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
abbrev ToricTowerModPow (n : ℕ) : Type := ToricTowerRing ι T ⧸ span {(p : ToricTowerRing ι T) ^ n}
def ToricTowerModPow.act (n : ℕ) (γ : Gam p d) : ToricTowerModPow ι T n →ₐ[IntegralBaseChange ι R] ToricTowerModPow ι T n :=
  Ideal.quotientMapₐ _ (ToricTowerRing.act ι T γ) (by simp [span_le])
def ToricTowerModPow.sm (n : ℕ) : Sm.{0} (IntegralBaseChange ι R) (Gam p d) where
  N := ToricTowerModPow ι T n
  ρ := { toFun γ := (ToricTowerModPow.act ι T n γ.toAdd).toLinearMap
         map_one' := LinearMap.ext fun x => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact congrArg (Ideal.Quotient.mk _) (ToricTowerRing.act_zero ι T y)
         map_mul' γ γ' := LinearMap.ext fun x => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact congrArg (Ideal.Quotient.mk _) (ToricTowerRing.act_add ι T _ _ y) }
  sm x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, h⟩ := ToricTowerRing.act_cont y
    exact L.sm _ _ k fun γ e => congrArg (Ideal.Quotient.mk _) (h γ e)
variable {ι T} in
def ToricTowerModPow.ev (n : ℕ) (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) : ToricTowerModPow ι T n →ₐ[IntegralBaseChange ι R] RelativeTestRingModPow ι c n :=
  ⟨Ideal.quotientMap _ (ToricTowerRing.ev c τ) (by simp [span_le]),
    fun x => congrArg (RelativeTestRingModPow.mk ι c n) (ToricTowerRing.ev_alg c τ x)⟩
def toricTowerModPowData (n : ℕ) : Dat T (RelativeModPowFunctor ι R n) where
  N := ToricTowerModPow.sm ι T n
  ev c τ := (ToricTowerModPow.ev n c τ).toLinearMap
  nat a τ x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (RelativeTestRingModPow.mk ι _ n) (ToricTowerRing.ev_nat a τ y)
  act c τ γ x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (RelativeTestRingModPow.mk ι _ n) (ToricTowerRing.ev_act c τ γ y)
  cont x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, h⟩ := ToricTowerRing.ev_cont y
    exact ⟨k, fun c τ τ' e => congrArg (RelativeTestRingModPow.mk ι _ n) (h c τ τ' e)⟩
end
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
variable (p) in
abbrev FractionalExponent : Type := {a : NatAwayP p // (a : ℚ) < 1}
abbrev FractionalExponent.m (a : Fin d → FractionalExponent p) : Multiplicative (Fin d → NatAwayP p) := .ofAdd fun j => (a j).1
def compatibleRootsFunctor.Rel {T : Fin d → R} {c : TestObjectOver ι R} (τ τ' : (compatibleRootsFunctor ι T).obj c)
    (g : C(PrimeSpectrum c.1.A, Gam p d)) : Prop := ∀ q k j,
  c.1.Near c.1.θ q (c.1.sh (c.1.rt k (τ'.1 j))) (c.1.sh (c.1.rt k ((compatibleRootsFunctor.act (g q) τ).1 j)))
namespace L
variable (T : Fin d → R)
structure Tor : Prop where
  prim : ∀ k, IsPrimitiveRoot (zeta p k) (p ^ k)
  ex : ∀ (c : TestObjectOver ι R) (τ τ' : (compatibleRootsFunctor ι T).obj c), ∃! g, compatibleRootsFunctor.Rel ι τ τ' g
  ex' : ∀ (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) g, ∃! τ', compatibleRootsFunctor.Rel ι τ τ' g
structure A : Prop where
  tf : (TiltedToricTower ι T).IsTiltParameterTorsionFree
  cpl : IsAdicComplete (TiltedToricTower ι T).tI (TiltedToricTower ι T).T
  crp : ∃ r : CorepresentationOver (compatibleRootsFunctor ι T) (TiltedToricTower ι T), r.e = TiltedToricTower.e
  evalTiltedCoordinate : ∀ c τ j, (TiltedToricTower.e c τ).f (TiltedToricTower.TiltedCoordinate ι T j) = τ.1 j
  actionTiltedCoordinate : ∀ γ j, (TiltedToricTower.σ ι T γ).f (TiltedToricTower.TiltedCoordinate ι T j) = (TiltedToricTower ι T).s (eps (γ j)) * TiltedToricTower.TiltedCoordinate ι T j
  cont : ∀ (x : (TiltedToricTower ι T).T) (N : ℕ), ∃ k,
    (∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → (TiltedToricTower ι T).t ^ N ∣ (TiltedToricTower.σ ι T γ).f x - x) ∧
    ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → c.1.t ^ N ∣ (TiltedToricTower.e c τ).f x - (TiltedToricTower.e c τ').f x
  ct : ∀ (S : Type) [CommRing S] (F : Pf p ⥤ ModuleCat.{0} S), IsFinitaryFunctor F → TiltedToricTower.ToricActionContinuity ι T F
  okP : ∀ (S : Type) [CommRing S] [Algebra (Ainf p) S] (F : Pf p ⥤ ModuleCat.{0} S) h,
    Good F → IsFinitaryFunctor F → (toricTowerTiltData ι T F h).Ok
structure C : Prop where
  bas : ∃ b : Module.Basis (Fin d → FractionalExponent p) (IntegralBaseChange ι R) (ToricTowerRing ι T), ∀ a, b a = ToricTowerRing.X ι T (FractionalExponent.m a)
  tf : ∀ x : ToricTowerRing ι T, p * x = 0 → x = 0
  tfR : ∀ x : IntegralBaseChange ι R, p * x = 0 → x = 0
  surj : ∀ n, Function.Surjective (TiltedToricTower.θ ι T n)
  ker : ∀ n, RingHom.ker (TiltedToricTower.θ ι T n) =
    span {(p : WittVector p (TiltedToricTower ι T).T) ^ n, WittVector.map (TiltedToricTower ι T).s (xi p)}
  ker1 : RingHom.ker (FrobeniusLimitModP.cf 0 : (TiltedToricTower ι T).T →+* QuotientModP p (ToricTowerRing ι T)) = (TiltedToricTower ι T).tI
  surj1 : Function.Surjective (FrobeniusLimitModP.cf 0 : (TiltedToricTower ι T).T →+* QuotientModP p (ToricTowerRing ι T))
  θ_s : ∀ n a, TiltedToricTower.θ ι T n (WittVector.map (TiltedToricTower ι T).s a) = Ideal.Quotient.mk _ (ToricTowerRing.o ι T (θ p a))
  θ_X : ∀ n a, TiltedToricTower.θ ι T n (teichmuller p ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) a)) =
    Ideal.Quotient.mk _ (ToricTowerRing.X ι T a)
  θ_σ : ∀ n γ w, TiltedToricTower.θ ι T n (WittVector.map (TiltedToricTower.σ ι T γ).f w) = ToricTowerModPow.act ι T n γ (TiltedToricTower.θ ι T n w)
  θ_e : ∀ n c τ w, RelativeTestRingModPow.mk ι c n (c.1.θ (WittVector.map (TiltedToricTower.e c τ).f w)) = ToricTowerModPow.ev n c τ (TiltedToricTower.θ ι T n w)
structure Chg {T' : Fin d → R'} (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) : Prop where
  act : ∀ γ x, ToricTowerRing.map ι φ h (ToricTowerRing.act ι T γ x) = ToricTowerRing.act ι T' γ (ToricTowerRing.map ι φ h x)
  ev : ∀ c τ x, ToricTowerRing.ev c τ (ToricTowerRing.map ι φ h x) = ToricTowerRing.ev _ (compatibleRootsFunctor.G φ h τ) x
  σ : ∀ γ, TiltedToricTower.σ ι T γ ≫ TiltedToricTower.map ι φ h = TiltedToricTower.map ι φ h ≫ TiltedToricTower.σ ι T' γ
  e : ∀ c τ, TiltedToricTower.map ι φ h ≫ TiltedToricTower.e c τ = TiltedToricTower.e _ (compatibleRootsFunctor.G φ h τ)
  θ : ∀ n w x, TiltedToricTower.θ ι T n w = Ideal.Quotient.mk _ x →
    TiltedToricTower.θ ι T' n (WittVector.map (TiltedToricTower.map ι φ h).f w) = Ideal.Quotient.mk _ (ToricTowerRing.map ι φ h x)
structure ModPowCoefficientComparison : Prop where
  an : ∀ n, ∃ a : ∀ c : TestObjectOver ι R, (onE (ptR ι R) (UntiltModPowFunctor p n)).obj c →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] RelativeTestRingModPow ι c n,
    (∀ c, Function.Bijective (a c)) ∧
    (∀ c (w : c.1.W), a c (Submodule.Quotient.mk w) = RelativeTestRingModPow.mk ι c n (c.1.θ w)) ∧
    ∀ {c c'} (u : c ⟶ c') x, a c' ((onE (ptR ι R) (UntiltModPowFunctor p n)).map u x) = (RelativeModPowFunctor ι R n).map u (a c x)
  ft : ∃ a : ∀ c : TestObjectOver ι R, (onE (ptR ι R) (TiltModTFunctor p)).obj c →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] RelativeTestRingModPow ι c 1,
    (∀ c, Function.Bijective (a c)) ∧
    (∀ c (w : c.1.W), a c (Submodule.Quotient.mk w) = RelativeTestRingModPow.mk ι c 1 (c.1.θ w)) ∧
    ∀ {c c'} (u : c ⟶ c') x, a c' ((onE (ptR ι R) (TiltModTFunctor p)).map u x) = (RelativeModPowFunctor ι R 1).map u (a c x)
variable (p)
structure FinitaryCoefficientFunctors : Prop where
  ft : IsFinitaryFunctor (TiltModTFunctor p)
  an : ∀ n, IsFinitaryFunctor (UntiltModPowFunctor p n)
  mn : ∀ n, IsFinitaryFunctor (AmaxModPowFunctor p n)
  sum : ∀ (S : Type) [CommRing S] (F : Pf p ⥤ ModuleCat.{0} S) (J : Type), IsFinitaryFunctor F → IsFinitaryFunctor (F ⋙ sf S J)
def Den : Prop := ∀ {d : ℕ} (a : Multiplicative (Fin d → NatAwayP p)) (j : Fin d) (m : ℕ),
  (∀ n : ℕ, (a.toAdd j : ℚ) * p ^ m ≠ n) → chi (Pi.single j 1) a - 1 ∣ zeta p (m + 1) - 1
def TorAll : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R]
  [Algebra R₀ R] (T : Fin d → R), (∀ j, IsUnit (T j)) → Tor ι T
def ChartCohomologyComparison : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R]
  [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → A ι T ∧ C ι T ∧
    ∀ n, Good (UntiltModPowFunctor p n) → IsFinitaryFunctor (UntiltModPowFunctor p n) → (toricTowerModPowData ι T n).Ok
def Cmp : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R]
  [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ {S : Type} [CommRing S] [Algebra (Ainf p) S]
  {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} (D : Dat T F), D.Ok → D.IsEvaluationCochainMap D.j ∧ (∀ a, IsAlmostIso p (D.j.f a)) ∧
    (∀ q a, IsAlmostZero p S (FunctorExtGroup ((compatibleRootsFunctor.nv ι T).X a) F (q + 1))) ∧ ∀ q, IsAlmostIso p (D.cmp q)
def Nat : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R R' : Type} [CommRing R]
  [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] {T : Fin d → R} {T' : Fin d → R'}, Chart R₀ T →
  Chart R₀ T' → ∀ (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j) {S S' : Type} [CommRing S]
  [Algebra (Ainf p) S] [CommRing S'] [Algebra (Ainf p) S'] {σ : S →+* S'}
  {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} {F' : TestObjectOver ι R' ⥤ ModuleCat.{0} S'} (D : Dat T F) (D' : Dat T' F'),
  D.Ok → D'.Ok → ∀ (u : TestObjectOver.G ι φ ⋙ (ab S).obj F ⟶ (ab S').obj F') (f : D.N.N →ₛₗ[σ] D'.N.N)
  (e : ∀ g x, f (D.N.ρ g x) = D'.N.ρ g (f x)),
  (∀ c τ x, u.app c ⟨D.ev _ (compatibleRootsFunctor.G φ h τ) x⟩ = ⟨D'.ev c τ (f x)⟩) →
  ∀ q x, pull (TestObjectOver.G ι φ) u q (D.cmp q x) = D'.cmp q ((Sm.contMap f e).H q x)
def ChartComparisonNaturality : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R]
  [Algebra R₀ R] {T : Fin d → R}, Chart R₀ T → ∀ {S S' : Type} [CommRing S]
  [Algebra (Ainf p) S] [CommRing S'] [Algebra (Ainf p) S'] {σ : S →+* S'}
  {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} {F' : TestObjectOver ι R ⥤ ModuleCat.{0} S'} (D : Dat T F) (D' : Dat T F'),
  D.Ok → D'.Ok → ∀ (u : (ab S).obj F ⟶ (ab S').obj F') (hu : Semi σ u) (f : D.N.N →ₛₗ[σ] D'.N.N)
  (e : ∀ g x, f (D.N.ρ g x) = D'.N.ρ g (f x)),
  (∀ c τ x, u.app c ⟨D.ev c τ x⟩ = ⟨D'.ev c τ (f x)⟩) →
  ∀ q x, FunctorExtGroup.semilinearMap₂ u hu (D.cmp q x) = D'.cmp q ((Sm.contMap f e).H q x)
def ChgAll : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R R' : Type} [CommRing R]
  [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] (T : Fin d → R) {T' : Fin d → R'} (φ : R →ₐ[R₀] R')
  (h : ∀ j, φ (T j) = T' j), Chg ι T φ h
def ModPowCoefficientComparisonAll : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (R : Type) [CommRing R]
  [Algebra R₀ R], ModPowCoefficientComparison (R := R) ι
end L
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge
open scoped TensorProduct

namespace PerfectRingCohomology.L
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
theorem sub_pow {A : Type} [CommRing A] (h : (p : A) = 0) (x y : A) : (x - y) ^ p = x ^ p - y ^ p := by
  rw [sub_eq_add_neg, L.add_pow h, L.neg_pow h, sub_eq_add_neg]
theorem bij {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Etale) (h0 : (p : B) = 0)
    (hs : ∀ b, ∃ a, f a = b ^ p) (hk : ∀ a, f a = 0 → a ^ p = 0) : Function.Bijective f := by
  algebraize [f]
  have s : Function.Surjective (algebraMap A B) := by
    have : Algebra.IsIntegral A B := ⟨fun b => by
      obtain ⟨a, e⟩ := hs b
      exact IsIntegral.of_pow hp.out.pos (e ▸ isIntegral_algebraMap)⟩
    have : Module.Finite A B := Algebra.IsIntegral.finite
    refine Algebra.isEpi_iff_surjective_algebraMap_of_finite.1
      ((Algebra.isEpi_iff_forall_one_tmul_eq _ _).2 fun b => ?_)
    have h1 : KaehlerDifferential.ideal A B ≤ nilradical _ := by
      rw [← KaehlerDifferential.span_range_eq_ideal, span_le]
      rintro _ ⟨s, rfl⟩
      obtain ⟨a, e⟩ := hs s
      refine mem_nilradical.2 ⟨p, ?_⟩
      rw [sub_pow (by rw [← map_natCast (algebraMap B (B ⊗[A] B)), h0, map_zero]),
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← e, sub_eq_zero]
      exact (Algebra.TensorProduct.algebraMap_apply' a).symm.trans
        (Algebra.TensorProduct.algebraMap_apply a)
    have h2 : IsNilpotent (1 - Algebra.FormallyUnramified.elem A B) := h1 (by
      rw [KaehlerDifferential.ideal, RingHom.mem_ker, map_sub, map_one,
        Algebra.FormallyUnramified.lmul_elem, sub_self])
    have h3 := h2.isUnit_one_sub
    rw [sub_sub_cancel] at h3
    exact sub_eq_zero.1 (h3.mul_left_eq_zero.1
      (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem b))
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, s⟩
  obtain ⟨e, he, h⟩ := (isIdempotentElem_iff_of_fg _
    (Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B) s)).1
    ((Algebra.FormallyEtale.iff_of_surjective s).1 inferInstance)
  have e0 : e = 0 := (he.pow_eq hp.out.ne_zero).symm.trans
    (hk e (show e ∈ RingHom.ker _ from h.ge (Submodule.mem_span_singleton_self e)))
  have := h.le (show a ∈ RingHom.ker _ from ha)
  rwa [e0, Submodule.span_zero_singleton] at this
variable (p) in
structure IntegralPerfectoid {S : Type} [CommRing S] (w : S) : Prop where
  tf : ∀ x : S, p * x = 0 → x = 0
  wp : w ^ p = p
  fr : ∀ x : S, ∃ y, (p : S) ∣ y ^ p - x
  rt : ∀ x : S, (p : S) ∣ x ^ p → w ∣ x
def frobeniusQuotientMap {S : Type} [CommRing S] {w : S} (h : w ^ p = p) : S ⧸ span {w} →+* QuotientModP p S :=
  Ideal.Quotient.lift _ (RingHom.mk' ((powMonoidHom p).comp (Ideal.Quotient.mk _).toMonoidHom)
    fun x y => by simpa using L.add_pow QuotientModP.p_zero (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y))
    fun a ha => by
      obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
      change (Ideal.Quotient.mk _ (w * b)) ^ p = 0
      rw [← map_pow, mul_pow, h, map_mul, map_natCast, QuotientModP.p_zero, zero_mul]
theorem frobeniusQuotient_mk {S : Type} [CommRing S] {w : S} (h : w ^ p = p) (x : S) :
    frobeniusQuotientMap h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x ^ p) := rfl
theorem frobeniusQuotient_bijective_iff {S : Type} [CommRing S] {w : S} (h : w ^ p = p) : Function.Bijective (frobeniusQuotientMap h) ↔
    (∀ x : S, (p : S) ∣ x ^ p → w ∣ x) ∧ ∀ x : S, ∃ y, (p : S) ∣ y ^ p - x := by
  refine and_congr ((injective_iff_map_eq_zero _).trans ?_) ?_
  · simp only [Ideal.Quotient.mk_surjective.forall, frobeniusQuotient_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton]
  · simp only [Function.Surjective, Ideal.Quotient.mk_surjective.forall,
      Ideal.Quotient.mk_surjective.exists, frobeniusQuotient_mk, Ideal.Quotient.eq, mem_span_singleton]
theorem etale_q {P S : Type} [CommRing P] [CommRing S] (f : P →+* S) (hf : f.Etale) (a : P) (b : S)
    (e : f a = b) (h) : (Ideal.quotientMap (I := span {a}) (span {b}) f h).Etale := by
  algebraize [f]
  have e' : (span {a}).map (algebraMap P S) = span {b} := by
    rw [map_span, Set.image_singleton]; exact congrArg (fun x => span {x}) e
  have : Algebra.Etale (P ⧸ span {a}) (S ⧸ (span {a}).map (algebraMap P S)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (span {a})).symm
  have := RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 this)
    (RingHom.Etale.of_bijective (f := (quotEquivOfEq e').toRingHom) (quotEquivOfEq e').bijective)
  convert this using 1
  ext x; rfl
theorem IntegralPerfectoid.etale {P S : Type} [CommRing P] [CommRing S] {w : P} (h : IntegralPerfectoid p w) (f : P →+* S)
    (hf : f.Etale) : IntegralPerfectoid p (f w) := by
  have wp : f w ^ p = p := by rw [← map_pow, h.wp, map_natCast]
  have b : Function.Bijective (frobeniusQuotientMap wp) := by
    have e1 := etale_q f hf w _ rfl (by simp [span_le])
    have e2 := RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective ((frobeniusQuotient_bijective_iff h.wp).2 ⟨h.rt, h.fr⟩))
      (etale_q f hf p _ (map_natCast f p) (by simp [span_le]))
    refine bij _ ?_ QuotientModP.p_zero (fun b => ?_) fun a ha => ?_
    · algebraize [Ideal.quotientMap (I := span {w}) (span {f w}) f (by simp [span_le]), frobeniusQuotientMap wp,
        (Ideal.quotientMap (I := span {(p : P)}) (span {(p : S)}) f (by simp [span_le])).comp (frobeniusQuotientMap h.wp)]
      have : IsScalarTower (P ⧸ span {w}) (S ⧸ span {f w}) (QuotientModP p S) := .of_algebraMap_eq fun x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk _) (map_pow f x p)
      have : Algebra.Etale (P ⧸ span {w}) (QuotientModP p S) := e2
      exact Algebra.Etale.of_restrictScalars (P ⧸ span {w}) _ _
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨Ideal.Quotient.mk _ b, rfl⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [frobeniusQuotient_mk, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, ← wp] at ha
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
      exact (dvd_pow_self _ hp.out.ne_zero).trans ha
  refine ⟨fun x hx => ?_, wp, ((frobeniusQuotient_bijective_iff wp).1 b).2, ((frobeniusQuotient_bijective_iff wp).1 b).1⟩
  algebraize [f]
  have r : IsRegular (p : P) := (Commute.isRegular_iff (Commute.all _)).2 fun x y (e : _ * _ = _ * _) =>
    sub_eq_zero.1 (h.tf _ (by rw [mul_sub, e, sub_self]))
  exact Module.Flat.isSMulRegular_of_isRegular (M := S) r
    (show (p : P) • x = (p : P) • 0 by rw [smul_zero, Algebra.smul_def, map_natCast, hx])
variable (p) in
def w (n : ℕ) : PadicComplexIntegers₃ p := (rtF n (pb p)).untilt
theorem w_zero : w p 0 = p := (fl1 (p := p)).pb
theorem w_succ (n : ℕ) : w p (n + 1) ^ p = w p n := by simpa [w] using untilt_tiltRoot_add_pow n 1 (pb p)
theorem integralPerfectoid_integerRing : IntegralPerfectoid p (w p 1) where
  tf x h := (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)
  wp := (w_succ 0).trans w_zero
  fr x := by
    obtain ⟨x, rfl⟩ := (fl1 (p := p)).surj x
    exact ⟨(rtF 1 x).untilt, by
      rw [← map_pow, show rtF 1 x ^ p = x by simpa using tiltRoot_pow 1 x, sub_self]; exact dvd_zero _⟩
  rt x h := by
    obtain ⟨x, rfl⟩ := (fl1 (p := p)).surj x
    rw [← map_pow, ← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      PreTilt.mk_untilt_eq_coeff_zero, ← map_zero (PreTilt.coeff 0), (fl1 (p := p)).coeff, sub_zero] at h
    have : pb p ∣ x ^ p := ((fl1 (p := p)).dvd _ _).2 (by simpa [nF, (fl1 (p := p)).pb] using h)
    have := map_dvd (rtF 1) this
    rw [map_pow, show rtF 1 x ^ p = x by simpa using tiltRoot_pow 1 x] at this
    exact map_dvd (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) this
theorem dvd_add_pow {A : Type} [CommRing A] (x y : A) : (p : A) ∣ (x + y) ^ p - (x ^ p + y ^ p) := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out x y
  exact ⟨x * y * r, by rw [e]; ring⟩
open AddMonoidAlgebra in
theorem IntegralPerfectoid.alg {A M : Type} [CommRing A] [AddCommMonoid M] {w : A} (h : IntegralPerfectoid p w)
    (hM : Function.Bijective fun a : M => p • a) : IntegralPerfectoid p (algebraMap A (AddMonoidAlgebra A M) w) := by
  classical
  have k : ∀ (a : A) (x : AddMonoidAlgebra A M), algebraMap A _ a ∣ x ↔ ∀ m, a ∣ x.coeff m := by
    refine fun a x => ⟨?_, fun e => ?_⟩
    · rintro ⟨y, rfl⟩ m
      rw [← Algebra.smul_def]; exact dvd_mul_right _ _
    · rw [← x.sum_coeff_single]
      refine Finset.dvd_sum fun m _ => ?_
      obtain ⟨c, hc⟩ := e m
      exact ⟨single m c, by rw [← Algebra.smul_def, smul_single, smul_eq_mul, hc]⟩
  have kp : ∀ x : AddMonoidAlgebra A M, (p : AddMonoidAlgebra A M) ∣ x ↔ ∀ m, (p : A) ∣ x.coeff m :=
    fun x => by rw [← k, map_natCast]
  refine ⟨fun x hx => ?_, by rw [← map_pow, h.wp, map_natCast], fun x => ?_, fun x hx => ?_⟩
  · rw [← map_natCast (algebraMap A _), ← Algebra.smul_def] at hx
    ext m; exact h.tf _ (congrArg (fun y => y.coeff m) hx)
  · induction x using induction_linear with
    | zero => exact ⟨0, by simp [hp.out.ne_zero]⟩
    | add x y a b =>
      obtain ⟨x', a⟩ := a
      obtain ⟨y', b⟩ := b
      exact ⟨x' + y', by convert dvd_add (dvd_add_pow x' y') (dvd_add a b) using 1; ring⟩
    | single m r =>
      obtain ⟨m, rfl⟩ := hM.2 m
      obtain ⟨s, c, hs⟩ := h.fr r
      refine ⟨single m s, single (p • m) c, ?_⟩
      rw [single_pow, ← single_sub, hs, ← map_natCast (algebraMap A (AddMonoidAlgebra A M)),
        ← Algebra.smul_def, smul_single, smul_eq_mul]
  · have : ∀ (x : AddMonoidAlgebra A M) m, (p : A) ∣ (x ^ p).coeff (p • m) - x.coeff m ^ p := by
      intro x m
      induction x using induction_linear with
      | zero => simp [hp.out.ne_zero]
      | add x y a b =>
        have c := (kp _).1 (dvd_add_pow x y) (p • m)
        have d := dvd_add_pow (p := p) (x.coeff m) (y.coeff m)
        simp only [coeff_sub, coeff_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
          Pi.add_apply] at c ⊢
        convert dvd_sub (dvd_add c (dvd_add a b)) d using 1; ring
      | single m' r =>
        have : p • m' = p • m ↔ m' = m := hM.1.eq_iff
        rw [single_pow, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        simp only [this]
        split_ifs <;> simp [hp.out.ne_zero]
    refine (k _ _).2 fun m => h.rt _ ?_
    simpa using dvd_sub ((kp _).1 hx (p • m)) (this x m)
theorem Np_nsmul_bijective : Function.Bijective fun a : NatAwayP p => p • a := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨fun a b h => Subtype.ext (mul_left_cancel₀ this (by simpa using congrArg Subtype.val h)),
    fun ⟨a, n, m, h⟩ => ⟨⟨a / p, n + 1, m, by rw [← h]; field_simp; ring⟩, Subtype.ext ?_⟩⟩
  simp; field_simp
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
variable (T : Fin d → R)
def toS : AddMonoidAlgebra (PadicComplexIntegers₃ p) (Fin d → NatAwayP p) →+* ToricTowerRing ι T :=
  AddMonoidAlgebra.liftNCRingHom (ToricTowerRing.o ι T) (ToricTowerRing.X ι T) fun _ _ => Commute.all _ _
theorem toS_single (m r) : toS ι T (.single m r) = ToricTowerRing.o ι T r * ToricTowerRing.X ι T (.ofAdd m) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _
variable {ι T} in
theorem toricTowerRing_hom_ext {A : Type} [CommRing A] {f g : ToricTowerRing ι T →+* A} (h : ∀ a, f (ToricTowerRing.o ι T a) = g (ToricTowerRing.o ι T a))
    (h' : ∀ a, f (ToricTowerRing.r ι T a) = g (ToricTowerRing.r ι T a)) (h'' : ∀ a, f (ToricTowerRing.X ι T a) = g (ToricTowerRing.X ι T a)) : f = g :=
  ToricTowerRing.ext (RingHom.congr_fun (IntegralBaseChange.ext (f := f.comp (algebraMap (IntegralBaseChange ι R) _))
    (g := g.comp (algebraMap (IntegralBaseChange ι R) _)) h h')) h''
theorem univ {A : Type} [CommRing A] (o : PadicComplexIntegers₃ p →+* A) (y : R →+* A)
    (u : Multiplicative (Fin d → NatAwayP p) →* A) (h : y.comp (algebraMap R₀ R) = o.comp ι)
    (h' : ∀ j, u (ej j 0) = y (T j)) : ∃ f : ToricTowerRing ι T →+* A, (∀ a, f (ToricTowerRing.o ι T a) = o a) ∧
      (∀ a, f (ToricTowerRing.r ι T a) = y a) ∧ ∀ a, f (ToricTowerRing.X ι T a) = u a :=
  have k : ∀ j, u (ej j 0) = IntegralBaseChange.lift o y h (IntegralBaseChange.r ι (T j)) := fun j => by rw [IntegralBaseChange.lift_r, h']
  ⟨ToricTowerRing.lift (IntegralBaseChange.lift o y h) u k, fun _ => (ToricTowerRing.lift_alg _ u k _).trans (IntegralBaseChange.lift_o _ _ _ _),
    fun _ => (ToricTowerRing.lift_alg _ u k _).trans (IntegralBaseChange.lift_r _ _ _ _), ToricTowerRing.lift_X _ u k⟩
theorem toS_etale (h : (MvPolynomial.aeval (R := R₀) T).toRingHom.Etale) : (toS ι T).Etale := by
  let P := AddMonoidAlgebra (PadicComplexIntegers₃ p) (Fin d → NatAwayP p)
  let g : MvPolynomial (Fin d) R₀ →+* P :=
    MvPolynomial.eval₂Hom ((algebraMap (PadicComplexIntegers₃ p) P).comp ι) fun j => AddMonoidAlgebra.of _ _ (ej j 0)
  have c : ∀ r, toS ι T (algebraMap (PadicComplexIntegers₃ p) P r) = ToricTowerRing.o ι T r := fun r =>
    (toS_single ι T 0 r).trans (by simp)
  have x : ∀ m, toS ι T (AddMonoidAlgebra.of _ _ m) = ToricTowerRing.X ι T m := fun r =>
    (toS_single ι T _ 1).trans (by simp)
  have e : (toS ι T).comp g = (ToricTowerRing.r ι T).comp (MvPolynomial.aeval (R := R₀) T).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by
      simp only [g, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, c, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact congrArg (algebraMap (IntegralBaseChange ι R) _) (RingHom.congr_fun (IntegralBaseChange.ro ι) r).symm)
      fun j => by
        simp only [g, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', x, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, ToricTowerRing.toricTowerRing_X_basis_zero]
  algebraize [g, (MvPolynomial.aeval (R := R₀) T).toRingHom, toS ι T, ToricTowerRing.r ι T, (toS ι T).comp g]
  have : IsScalarTower (MvPolynomial (Fin d) R₀) R (ToricTowerRing ι T) := .of_algebraMap_eq' e
  have : Algebra.IsPushout (MvPolynomial (Fin d) R₀) R P (ToricTowerRing ι T) := by
    have : ∀ s : Limits.PushoutCocone (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin d) R₀) R))
        (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin d) R₀) P)), _ := fun s =>
      univ ι T (s.inr.hom.comp (algebraMap (PadicComplexIntegers₃ p) P)) s.inl.hom
        (s.inr.hom.toMonoidHom.comp (AddMonoidAlgebra.of _ _)) (by
          ext r
          simpa [RingHom.algebraMap_toAlgebra, g] using
            congrArg (fun u => u.hom (MvPolynomial.C r)) s.condition) fun j => by
          have := congrArg (fun u => u.hom (MvPolynomial.X j)) s.condition.symm
          simp [RingHom.algebraMap_toAlgebra, g] at this
          exact this
    choose l l1 l2 l3 using this
    refine CommRingCat.isPushout_iff_isPushout.1 ⟨⟨congrArg CommRingCat.ofHom e.symm⟩,
      ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom (l s)) ?_ ?_ ?_⟩⟩
    · intro s; ext r; exact l2 s r
    · intro s
      refine CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun m => ?_)
      · exact (congrArg (l s) (c r)).trans (l1 s r)
      · exact (congrArg (l s) (x (.ofAdd m))).trans (l3 s _)
    · intro s m h1 h2
      refine CommRingCat.hom_ext (toricTowerRing_hom_ext (fun a => ?_) (fun a => ?_) fun a => ?_)
      · refine Eq.trans ?_ (l1 s a).symm
        rw [← h2]; exact congrArg m.hom (c a).symm
      · refine Eq.trans ?_ (l2 s a).symm
        rw [← h1]; rfl
      · refine Eq.trans ?_ (l3 s a).symm
        rw [← h2]; exact congrArg m.hom (x a).symm
  exact RingHom.Etale.isStableUnderBaseChange (MvPolynomial (Fin d) R₀) R P (ToricTowerRing ι T) h
theorem integralPerfectoid_toricTowerRing (h : (MvPolynomial.aeval (R := R₀) T).toRingHom.Etale) : IntegralPerfectoid p (ToricTowerRing.o ι T (w p 1)) := by
  have := (integralPerfectoid_integerRing.alg (Function.Bijective.piMap fun _ : Fin d => Np_nsmul_bijective (p := p))).etale _ (toS_etale ι T h)
  rwa [show toS ι T (algebraMap (PadicComplexIntegers₃ p) _ (w p 1)) = ToricTowerRing.o ι T (w p 1) from
    (toS_single ι T 0 _).trans (by simp)] at this
end
end PerfectRingCohomology.L
end
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology.L
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] {o : PadicComplexIntegers₃ p →+* S}
theorem w_add (n m : ℕ) : w p (n + m) ^ p ^ m = w p n := untilt_tiltRoot_add_pow n m _
theorem map_rootP_pow_eq_p (n : ℕ) : o (w p n) ^ p ^ n = p := by
  have := w_add (p := p) 0 n
  rw [zero_add] at this
  rw [← map_pow, this, w_zero, map_natCast]
variable (o) in
def cf (n : ℕ) : (tilt o).T →+* QuotientModP p S := FrobeniusLimitModP.cf n
variable (o) in
def mkT (f : ℕ → QuotientModP p S) (h : ∀ n, f (n + 1) ^ p = f n) : (tilt o).T := (⟨f, h⟩ : FrobeniusLimitModP p S)
theorem cf_mkT_eq (f h n) : cf o n (mkT o f h) = f n := rfl
theorem tiltCoeff_structureMap (n : ℕ) (x : Fl p) :
    cf o n ((tilt o).s x) = Ideal.Quotient.mk _ (o (rtF n x).untilt) := by
  change QuotientModP.map o (PreTilt.coeff n x) = _
  rw [← mk_untilt_tiltRoot]; rfl
theorem tiltCoeff_pseudoUniformizer (n : ℕ) : cf o n (tilt o).t = Ideal.Quotient.mk _ (o (w p n)) := tiltCoeff_structureMap n _
theorem tiltCoeff_ext {x y : (tilt o).T} (h : ∀ n, cf o n x = cf o n y) : x = y := Subtype.ext (funext h)
theorem tiltCoeff_succ_pow (n : ℕ) (x : (tilt o).T) : cf o (n + 1) x ^ p = cf o n x := x.2 n
theorem tiltCoeff_add_pow (n m : ℕ) (x : (tilt o).T) : cf o (n + m) x ^ p ^ m = cf o n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, tiltCoeff_succ_pow, ih]
theorem tiltCoeff_root (n m : ℕ) (x : (tilt o).T) : cf o m ((tilt o).rt n x) = cf o (m + n) x := by
  have := tiltCoeff_add_pow m n ((tilt o).rt n x)
  have e := congrArg (cf o (m + n)) ((tilt o).iterateRoot_pow_self n x)
  exact this.symm.trans ((map_pow _ _ _).symm.trans e)
omit hp in
theorem mk_eq {a b : S} : (Ideal.Quotient.mk _ a : QuotientModP p S) = Ideal.Quotient.mk _ b ↔ (p : S) ∣ a - b := by
  rw [Ideal.Quotient.eq, mem_span_singleton]
omit hp in
theorem mk_zero {a : S} : (Ideal.Quotient.mk _ a : QuotientModP p S) = 0 ↔ (p : S) ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
theorem theta_teichmuller_of_tiltCoeff (n : ℕ) (x : (tilt o).T) (s : S) (h : cf o n x = Ideal.Quotient.mk _ s) :
    tilt.θ o n (teichmuller p x) = Ideal.Quotient.mk _ (s ^ p ^ n) := by
  have : WittVector.map (cf o n) (teichmuller p x) =
      WittVector.map (Ideal.Quotient.mk _) (teichmuller p s) := by
    rw [map_teichmuller, map_teichmuller, ← h]
  have : ghostComponentModPPow n (WittVector.map (cf o n) (teichmuller p x)) =
      Ideal.Quotient.mk _ (s ^ p ^ n) := by
    rw [this, ghostComponentModPPow_map_mk, ghostComponent_teichmuller]
  exact congrArg (Ideal.Quotient.factor (T := span {(p : S) ^ n}) (by
    rw [span_singleton_pow]; exact span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))) this
omit hp in
theorem q_haus {A : Type} [CommRing A] (n : ℕ) (x : A ⧸ span {(p : A) ^ n})
    (h : ∀ m, (p : A ⧸ span {(p : A) ^ n}) ^ m ∣ x) : x = 0 := by
  have := h n
  rwa [← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _), zero_dvd_iff] at this
theorem θ_s (n : ℕ) (a : Ainf p) :
    tilt.θ o n (WittVector.map (tilt o).s a) = Ideal.Quotient.mk _ (o (θ p a)) :=
  RingHom.congr_fun ((Pf.O p).W_ext (q_haus n) ((tilt.θ o n).comp (WittVector.map (tilt o).s))
    ((Ideal.Quotient.mk _).comp (o.comp (θ p))) fun x : Fl p => by
      change tilt.θ o n (WittVector.map (tilt o).s (teichmuller p x)) =
        Ideal.Quotient.mk _ (o (θ p (teichmuller p x)))
      rw [map_teichmuller, theta_teichmuller_of_tiltCoeff n _ _ (tiltCoeff_structureMap n x), fontaineTheta_teichmuller, ← map_pow, ← map_pow,
        tiltRoot_pow]) a
theorem θ_xi (n : ℕ) : tilt.θ o n (WittVector.map (tilt o).s (xi p)) = 0 := by
  rw [θ_s, show θ p (xi p) = 0 from by
    rw [← RingHom.mem_ker, (ai (p := p)).ker]; exact mem_span_singleton_self _, map_zero, map_zero]
theorem θ_map {o' : PadicComplexIntegers₃ p →+* S'} (g : S →+* S') (h : g.comp o = o') (n : ℕ) (h') (x) :
    tilt.θ o' n (WittVector.map (tilt.map g h).f x) =
      Ideal.quotientMap (span {(p : S') ^ n}) g h' (tilt.θ o n x) :=
  RingHom.congr_fun ((tilt o).W_ext (q_haus n) ((tilt.θ o' n).comp (WittVector.map (tilt.map g h).f))
    ((Ideal.quotientMap _ g h').comp (tilt.θ o n)) fun x => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cf o n x)
      rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller, theta_teichmuller_of_tiltCoeff n x s hs.symm,
        theta_teichmuller_of_tiltCoeff n _ (g s) (congrArg (QuotientModP.map g) hs.symm), ← map_pow]; rfl) x
theorem θ_succ (n : ℕ) (x) (s : S) (h : tilt.θ o (n + 1) x = Ideal.Quotient.mk _ s) :
    tilt.θ o n x = Ideal.Quotient.mk _ s := by
  have := RingHom.congr_fun ((tilt o).W_ext (q_haus n) (tilt.θ o n) ((Ideal.Quotient.factor
    (span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))).comp (tilt.θ o (n + 1))) fun x => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cf o (n + 1) x)
      rw [RingHom.comp_apply, theta_teichmuller_of_tiltCoeff _ x s hs.symm, theta_teichmuller_of_tiltCoeff n x (s ^ p) (by rw [map_pow, hs, tiltCoeff_succ_pow]),
        ← pow_mul, ← pow_succ']; rfl) x
  rw [this, RingHom.comp_apply, h]; rfl
theorem θ_c0 (n : ℕ) (x) (s : S) (h : tilt.θ o (n + 1) x = Ideal.Quotient.mk _ s) :
    cf o 0 ((tilt o).c0 x) = Ideal.Quotient.mk _ s := by
  have := RingHom.congr_fun ((tilt o).W_ext (S := QuotientModP p S)
    (fun x h => by simpa [QuotientModP.p_zero] using h 1) ((cf o 0).comp (tilt o).c0) ((Ideal.Quotient.factor
    (span_singleton_le_span_singleton.2 (dvd_pow_self _ n.succ_ne_zero))).comp (tilt.θ o (n + 1)))
    fun x => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cf o (n + 1) x)
      have := tiltCoeff_add_pow 0 (n + 1) x
      rw [zero_add, ← hs, ← map_pow] at this
      rw [RingHom.comp_apply, RingHom.comp_apply, theta_teichmuller_of_tiltCoeff _ x s hs.symm, Pf.constantCoeff_teichmuller₃]; exact this.symm) x
  exact this.trans (by rw [RingHom.comp_apply, h]; rfl)
theorem theta_map_toTilt (c : PerfectTestObject p) (n : ℕ) (x) :
    tilt.θ c.o n (WittVector.map c.toTilt₂.f x) = Ideal.Quotient.mk _ (c.θ x) :=
  RingHom.congr_fun (c.W_ext (q_haus n) ((tilt.θ c.o n).comp (WittVector.map c.toTilt₂.f))
    ((Ideal.Quotient.mk _).comp c.θ) fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller,
        theta_teichmuller_of_tiltCoeff n _ (c.sh (c.rt n x)) rfl, ← map_pow, c.iterateRoot_pow_self]; rfl) x
theorem θ_to (c : PerfectTestObject p) (g : S →+* c.A) (h : g.comp o = c.o) (n : ℕ) (h') (x) :
    Ideal.Quotient.mk _ (c.θ (WittVector.map (tilt.to c g h).f x)) =
      Ideal.quotientMap (span {(p : c.A) ^ n}) g h' (tilt.θ o n x) := by
  rw [← theta_map_toTilt, ← θ_map g h n h', ← tilt.tilt_to_comp_toTilt]
  exact congrArg _ (WittVector.ext fun _ => rfl)
theorem θ_to' (c : PerfectTestObject p) (g : S →+* c.A) (h : g.comp o = c.o) (n : ℕ) (x s)
    (e : tilt.θ o n x = Ideal.Quotient.mk _ s) :
    (p : c.A) ^ n ∣ c.θ (WittVector.map (tilt.to c g h).f x) - g s := by
  rw [← mem_span_singleton, ← Ideal.Quotient.eq, θ_to c g h n (by simp [span_le]), e]; rfl
namespace IntegralPerfectoid
variable (h : IntegralPerfectoid p (o (w p 1)))
include h
theorem dvd_of_pow_mul_dvd_pow_mul (n k : ℕ) {a b : S} (e : o (w p n) ^ k * a ∣ o (w p n) ^ k * b) : a ∣ b := by
  have z : ∀ x, o (w p n) * x = 0 → x = 0 := fun x hx => h.tf x (by
    rw [← map_rootP_pow_eq_p (o := o) n, ← Nat.succ_pred_eq_of_pos (pow_pos hp.out.pos n), pow_succ, mul_assoc, hx,
      mul_zero])
  induction k with
  | zero => simpa using e
  | succ k ih =>
    obtain ⟨c, e⟩ := e
    exact ih ⟨c, sub_eq_zero.1 (z _ (by linear_combination e))⟩
theorem root_dvd_of_p_dvd_pow (n : ℕ) : ∀ x : S, (p : S) ∣ x ^ p ^ n → o (w p n) ∣ x := by
  induction n with
  | zero => intro x e; simpa [w_zero] using e
  | succ n ih =>
    intro x e
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp.out.pos n).ne'
    have a := ih (x ^ p) (by rwa [← pow_mul, ← pow_succ'])
    have b := h.rt (o (w p (n + 1)) ^ m * x) (by
      rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, ← map_pow, w_succ, ← map_rootP_pow_eq_p (o := o) n, hm, pow_succ]
      exact mul_dvd_mul_left _ a)
    rw [← w_add 1 n, add_comm 1, map_pow, hm, pow_succ] at b
    exact h.dvd_of_pow_mul_dvd_pow_mul _ _ b
theorem K (n : ℕ) (D : S) (e : (p : S) ∣ o (w p (n + 1)) * D) : (p : S) ∣ D ^ p := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp.out.pos (n + 1)).ne'
  rw [← map_rootP_pow_eq_p (o := o) (n + 1)] at e ⊢
  rw [hm, pow_succ'] at e
  have := pow_dvd_pow_of_dvd (h.dvd_of_pow_mul_dvd_pow_mul (n + 1) 1 (by simpa using e)) p
  rw [← pow_mul] at this
  refine (pow_dvd_pow _ ?_).trans this
  have h2 := hp.out.two_le
  have h3 : p ≤ p ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero p
  nlinarith
theorem tilt_torsionFree : (tilt o).IsTiltParameterTorsionFree := fun x hx => tiltCoeff_ext fun n => by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cf o (n + 1) x)
  have := congrArg (cf o (n + 1)) hx
  rw [map_mul, map_zero, tiltCoeff_pseudoUniformizer, ← hs, ← map_mul, mk_zero] at this
  rw [map_zero, ← tiltCoeff_succ_pow, ← hs, ← map_pow, mk_zero]
  exact h.K n s this
theorem surj0 : Function.Surjective (cf o 0) := fun x => by
  have : ∀ x : QuotientModP p S, ∃ y, y ^ p = x := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, e⟩ := h.fr x
    exact ⟨Ideal.Quotient.mk _ y, by rw [← map_pow, mk_eq]; exact e⟩
  choose r hr using this
  exact ⟨mkT o (fun n => r^[n] x) fun n => by rw [Function.iterate_succ_apply', hr], rfl⟩
theorem tiltCoeff_zero_eq_zero_iff (x : (tilt o).T) : cf o 0 x = 0 ↔ (tilt o).t ∣ x := by
  refine ⟨fun e => ?_, ?_⟩
  · choose s hs using fun n => Ideal.Quotient.mk_surjective (cf o n x)
    choose c hc using fun n => h.root_dvd_of_p_dvd_pow n (s n) (by
      have := tiltCoeff_add_pow 0 n x
      rwa [zero_add, ← hs, e, ← map_pow, mk_zero] at this)
    have a : ∀ n, (p : S) ∣ o (w p n) * (c (n + 1) ^ p - c n) := fun n => by
      rw [mul_sub, ← hc, ← w_succ, map_pow, ← mul_pow, ← hc, ← mk_eq, map_pow, hs, hs, tiltCoeff_succ_pow]
    refine ⟨mkT o (fun n => Ideal.Quotient.mk _ (c (n + 1) ^ p)) fun n => ?_, tiltCoeff_ext fun n => ?_⟩
    · rw [← sub_eq_zero, map_pow _ (c (n + 1)), ← L.sub_pow QuotientModP.p_zero, ← map_sub, ← map_pow, mk_zero]
      exact h.K n _ (a _)
    · rw [map_mul, tiltCoeff_pseudoUniformizer, ← tiltCoeff_succ_pow, ← hs, hc, ← map_pow, mul_pow, ← map_pow, w_succ, map_mul]; rfl
  · rintro ⟨y, rfl⟩
    rw [map_mul, tiltCoeff_pseudoUniformizer, w_zero, map_natCast, mk_zero.2 dvd_rfl, zero_mul]
theorem kern (n : ℕ) (x : (tilt o).T) : cf o n x = 0 ↔ (tilt o).t ^ p ^ n ∣ x := by
  have := tiltCoeff_root n 0 x
  rw [zero_add] at this
  rw [← this, h.tiltCoeff_zero_eq_zero_iff]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa [Pf.iterateRoot_pow_self] using pow_dvd_pow_of_dvd e (p ^ n)
  · simpa only [Pf.iterateRoot_of_pow] using map_dvd ((tilt o).rt n) e
theorem tilt_isAdicComplete : IsAdicComplete (span {(tilt o).t}) (tilt o).T := by
  refine complete_of _ (fun x e => tiltCoeff_ext fun n => ?_) fun x e => ?_
  · simp only [span_singleton_pow, mem_span_singleton] at e
    exact ((h.kern n x).2 (e _)).trans (map_zero _).symm
  · simp only [span_singleton_pow, mem_span_singleton] at e ⊢
    have k : ∀ n {a b : (tilt o).T}, cf o n a = cf o n b ↔ (tilt o).t ^ p ^ n ∣ a - b :=
      fun n a b => by rw [← h.kern, ← sub_eq_zero]; exact Iff.of_eq (congrArg (· = 0) (map_sub _ _ _).symm)
    let L := mkT o (fun n => cf o n (x (p ^ n))) fun n => (tiltCoeff_succ_pow _ _).trans ((k n).2
      (e _ _ (pow_le_pow_right₀ hp.out.one_le n.le_succ))).symm
    refine ⟨L, fun n => ?_⟩
    simpa using dvd_add (e n _ (self_le_prime_pow (p := p) n))
      ((pow_dvd_pow _ (self_le_prime_pow (p := p) n)).trans ((k n (a := x (p ^ n)) (b := L)).1 rfl))
theorem θ_surj (n : ℕ) : Function.Surjective (tilt.θ o n) := fun x => by
  have : ∀ m (x : S), ∃ a y, Ideal.Quotient.mk _ x =
      tilt.θ o (n + 1) a + (p : S ⧸ span {(p : S) ^ (n + 1)}) ^ m * Ideal.Quotient.mk _ y := by
    intro m
    induction m with
    | zero => exact fun x => ⟨0, x, by simp⟩
    | succ m ih =>
      intro x
      obtain ⟨a, y, e⟩ := ih x
      obtain ⟨b, hb⟩ := h.surj0 (Ideal.Quotient.mk _ y)
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (tilt.θ o (n + 1) (teichmuller p b))
      have := θ_c0 n _ s hs.symm
      rw [Pf.constantCoeff_teichmuller₃, hb, mk_eq] at this
      obtain ⟨z, hz⟩ := this
      refine ⟨a + p ^ m * teichmuller p b, z, ?_⟩
      rw [e, map_add, map_mul, map_pow, map_natCast, ← hs, sub_eq_iff_eq_add.1 hz, map_add, map_mul,
        map_natCast]; ring
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, y, e⟩ := this (n + 1) x
  rw [q_haus (n + 1) (_ * _) fun _ => by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow _ _ (n + 1),
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _), zero_mul]; exact dvd_zero _,
    add_zero] at e
  exact ⟨a, θ_succ n a x e.symm⟩
theorem θ_ker (n : ℕ) : RingHom.ker (tilt.θ o n) =
    span {(p : WittVector p (tilt o).T) ^ n, WittVector.map (tilt o).s (xi p)} := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · induction n with
    | zero => intro x _; exact mem_span_pair.2 ⟨x, 0, by simp⟩
    | succ n ih =>
      intro x hx
      have hx : tilt.θ o (n + 1) x = 0 := hx
      obtain ⟨b, hb⟩ := (h.tiltCoeff_zero_eq_zero_iff _).1 ((θ_c0 n x 0 (hx.trans (map_zero _).symm)).trans (map_zero _))
      obtain ⟨y, hy⟩ := ((tilt o).W_dvd (x + WittVector.map (tilt o).s (xi p) * (tilt o).tm b)).2 (by
        rw [Pf.xi_eq, map_add, map_mul, map_sub, map_natCast, Pf.p_zero, hb, Pf.constantCoeff_teichmuller₃, Pf.constantCoeff_teichmuller₃]; ring)
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (tilt.θ o (n + 1) y)
      have e := congrArg (tilt.θ o (n + 1)) hy
      rw [map_add, map_mul, hx, θ_xi, map_mul, map_natCast, ← hs, zero_mul, zero_add,
        ← map_natCast (Ideal.Quotient.mk _), ← map_mul, eq_comm, Ideal.Quotient.eq_zero_iff_mem,
        mem_span_singleton] at e
      obtain ⟨z, hz⟩ := e
      have : s = p ^ n * z := sub_eq_zero.1 (h.tf _ (by linear_combination hz))
      obtain ⟨u, v, e⟩ := mem_span_pair.1 (ih (show y ∈ RingHom.ker _ from (θ_succ n y s hs.symm).trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 ⟨z, this⟩))))
      exact mem_span_pair.2 ⟨u, p * v - (tilt o).tm b, by
        linear_combination (p : WittVector p (tilt o).T) * e - hy⟩
  · rintro _ (rfl | rfl)
    · change tilt.θ o n _ = 0
      rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)]
    · exact θ_xi n
theorem θ_ex (n : ℕ) (s : S) : ∃ x, tilt.θ o n x = Ideal.Quotient.mk _ s := h.θ_surj n _
theorem to_inj (c : PerfectTestObject p) {g g' : S →+* c.A} {e e'} (k : tilt.to (o := o) c g e = tilt.to c g' e') :
    g = g' := RingHom.ext fun s => sub_eq_zero.1 (c.haus _ fun n => by
  obtain ⟨x, hx⟩ := h.θ_ex n s
  have a := θ_to' c g e n x s hx
  rw [k] at a
  simpa using dvd_sub (θ_to' c g' e' n x s hx) a)
theorem to_surj (c : PerfectTestObject p) (f : tilt o ⟶ c.toPf) : ∃ g e, tilt.to c g e = f := by
  let G := c.θ.comp (WittVector.map f.f)
  have Gs : ∀ a, G (WittVector.map (tilt o).s a) = c.o (θ p a) := fun a =>
    (congrArg c.θ (WittVector.ext fun _ => RingHom.congr_fun f.hs _)).trans
      (RingHom.congr_fun c.ho a).symm
  have k : ∀ n x y, tilt.θ o n x = tilt.θ o n y → (p : c.A) ^ n ∣ G x - G y := fun n x y e => by
    obtain ⟨u, v, e⟩ := mem_span_pair.1 ((h.θ_ker n).le ((RingHom.sub_mem_ker_iff _).2 e))
    rw [← map_sub, ← e, map_add, map_mul, map_mul, Gs, show θ p (xi p) = 0 from by
      rw [← RingHom.mem_ker, (ai (p := p)).ker]; exact mem_span_singleton_self _]
    simp
  have ex : ∀ s, ∃ a, ∀ n x, tilt.θ o n x = Ideal.Quotient.mk _ s → (p : c.A) ^ n ∣ G x - a := fun s => by
    choose x hx using fun n => h.θ_ex n s
    obtain ⟨a, ha⟩ := prec_dvd (p : c.A) (fun n => G (x n)) fun n =>
      k n _ _ ((θ_succ n _ s (hx _)).trans (hx n).symm)
    exact ⟨a, fun n y e => by simpa using dvd_sub (k n _ _ (e.trans (hx n).symm)) (ha n)⟩
  choose g hg using ex
  have uq : ∀ s a, (∀ n, ∃ x, tilt.θ o n x = Ideal.Quotient.mk _ s ∧ (p : c.A) ^ n ∣ G x - a) → g s = a :=
    fun s a e => sub_eq_zero.1 (c.haus _ fun n => by
      obtain ⟨x, e1, e2⟩ := e n
      simpa using dvd_sub e2 (hg s n x e1))
  let g' : S →+* c.A := RingHom.mk' ⟨⟨g, uq _ _ fun n => ⟨1, by simp, by simp⟩⟩, fun s s' =>
    uq _ _ fun n => by
      obtain ⟨x, hx⟩ := h.θ_ex n s
      obtain ⟨y, hy⟩ := h.θ_ex n s'
      refine ⟨x * y, by rw [map_mul, hx, hy, map_mul], ?_⟩
      convert dvd_add ((hg s n x hx).mul_right (G y)) ((hg s' n y hy).mul_left (g s)) using 1
      rw [map_mul]; ring⟩ fun s s' => uq _ _ fun n => by
      obtain ⟨x, hx⟩ := h.θ_ex n s
      obtain ⟨y, hy⟩ := h.θ_ex n s'
      refine ⟨x + y, by rw [map_add, hx, hy, map_add], ?_⟩
      convert dvd_add (hg s n x hx) (hg s' n y hy) using 1
      change _ - (g s + g s') = _
      rw [map_add]; ring
  have e : g'.comp o = c.o := RingHom.ext fun a => by
    obtain ⟨a, rfl⟩ := (ai (p := p)).surj a
    exact uq _ _ fun n => ⟨_, θ_s n a, by rw [Gs, sub_self]; exact dvd_zero _⟩
  refine ⟨g', e, Pf.Hom.ext ((c.adj _ G).unique (RingHom.ext fun x => ?_) rfl)⟩
  refine sub_eq_zero.1 (c.haus _ fun n => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (tilt.θ o n x)
  have := dvd_sub (θ_to' c g' e n x s hs.symm) (hg s n x hs.symm)
  rwa [show g' s = g s from rfl, sub_sub_sub_cancel_right] at this
end IntegralPerfectoid
end
end PerfectRingCohomology.L
end
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
def Pf.lc (B : Pf p) (G : Type) [TopologicalSpace G] : Pf p where
  T := LocallyConstant G B.T
  s := LocallyConstant.constRingHom.comp B.s
  perf := ⟨fun _ _ h => LocallyConstant.ext fun g => B.perf.1 (congrArg (fun u => u g) h),
    fun x => ⟨x.map (B.rt 1), LocallyConstant.ext fun g => B.iterateRoot_succ_pow 0 (x g)⟩⟩
  tI := _
  htI := rfl
def Pf.lcEv (B : Pf p) {G : Type} [TopologicalSpace G] (g : G) : B.lc G ⟶ B :=
  ⟨LocallyConstant.evalRingHom g, rfl⟩
namespace L
variable (p)
def RootNerveCorepresented : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R]
  [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ a,
  ∃ r : CorepresentationOver (cechNerveTuples (compatibleRootsFunctor.u ι T) a) ((TiltedToricTower ι T).lc (Fin a → Gam p d)),
    ∀ c z (g : C(PrimeSpectrum c.1.A, Fin a → Gam p d)),
      (∀ i : Fin a, compatibleRootsFunctor.Rel ι (z.1 0) (z.1 i.succ) ((ContinuousMap.eval i).comp g)) →
      ∀ φ : LocallyConstant (Fin a → Gam p d) (TiltedToricTower ι T).T,
        (r.e c z).f φ = c.1.lc c.1.c0 (TiltedToricTower.e c (z.1 0)).f (φ.comap g)
def LcF : Prop := ∀ (S : Type) [CommRing S] (F : Pf p ⥤ ModuleCat.{0} S), IsFinitaryFunctor F → ∀ B : Pf p, B.IsTiltParameterTorsionFree →
  ∀ (G : Type) [TopologicalSpace G] [CompactSpace G], (B.lc G).IsTiltParameterTorsionFree ∧
    Function.Injective (fun (x : F.obj (B.lc G)) g => F.map (B.lcEv g) x) ∧
    ∀ ψ : G → F.obj B, IsLocallyConstant ψ ↔ ∃ x, ∀ g, F.map (B.lcEv g) x = ψ g
end L
end
end PerfectRingCohomology
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace ToricTowerCochains
def fn (B : Pf p) (P : Type) : Pf p where
  T := P → B.T
  s := RingHom.pi fun _ => B.s
  perf := ⟨fun _ _ h => funext fun g => B.perf.1 (congrFun h g),
    fun x => ⟨fun g => B.rt 1 (x g), funext fun g => B.iterateRoot_succ_pow 0 (x g)⟩⟩
  tI := _
  htI := rfl
def fnEv (B : Pf p) {P : Type} (u : P) : fn B P ⟶ B := ⟨Pi.evalRingHom _ u, rfl⟩
variable {B : Pf p} {G : Type} [TopologicalSpace G]
def pl {P : Type} (π : G → P) (h : IsLocallyConstant π) : fn B P ⟶ B.lc G where
  f := { toFun := fun x => LocallyConstant.map x ⟨π, h⟩
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
  hs := rfl
def rest {P : Type} (σ : P → G) : B.lc G ⟶ fn B P where
  f := { toFun := fun (φ : LocallyConstant G B.T) u => φ (σ u)
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
  hs := rfl
variable {S : Type} [CommRing S] {F : Pf p ⥤ ModuleCat.{0} S}
theorem eval_aux_map_apply {P : Type} (π : G → P) (h) (g : G) : pl (B := B) π h ≫ B.lcEv g = fnEv B (π g) := rfl
theorem ev_rest {P : Type} (σ : P → G) (u : P) : rest (B := B) σ ≫ fnEv B u = B.lcEv (σ u) := rfl
theorem locallyConstant_torsionFree (hB : B.IsTiltParameterTorsionFree) : (B.lc G).IsTiltParameterTorsionFree := fun _ h =>
  LocallyConstant.ext fun g => hB _ (congrArg (fun y : LocallyConstant G B.T => y g) h)
theorem descend [CompactSpace G] (hF : IsFinitaryFunctor F) (hB : B.IsTiltParameterTorsionFree) (x : F.obj (B.lc G)) :
    ∃ (P : Type) (_ : Finite P) (π : G → P) (h : IsLocallyConstant π) (σ : P → G),
      F.map (pl π h) (F.map (rest σ) x) = x := by
  obtain ⟨s, N, hs⟩ := hF.fin (B.lc G) (locallyConstant_torsionFree hB) x
  let π₀ : G → (s → B.T) := fun g φ => (show LocallyConstant G B.T from φ.1) g
  have h₀ : IsLocallyConstant π₀ := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    have := Filter.eventually_all.2 fun φ : s => (show LocallyConstant G B.T from φ.1).isLocallyConstant.eventually_eq g
    filter_upwards [this] with y hy
    exact funext hy
  let π : G → Set.range π₀ := Set.rangeFactorization π₀
  have h : IsLocallyConstant π := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [h₀.eventually_eq g] with y hy
    exact Subtype.ext hy
  have : Finite (Set.range π₀) := h₀.range_finite
  obtain ⟨σ, hσ⟩ : ∃ σ : Set.range π₀ → G, ∀ u, π (σ u) = u := ⟨fun u => u.2.choose, fun u =>
    Subtype.ext u.2.choose_spec⟩
  refine ⟨_, this, π, h, σ, ?_⟩
  have := hs (B.lc G) (locallyConstant_torsionFree hB) (rest σ ≫ pl π h) (𝟙 _) fun φ hφ => ?_
  · exact ((F.map_comp_apply _ _ x).symm.trans this).trans (F.map_id_apply _ x)
  · have : (rest σ ≫ pl π h).f φ = φ := LocallyConstant.ext fun g =>
      congrFun (congrArg Subtype.val (hσ (π g))) ⟨φ, hφ⟩
    rw [this]
    exact ⟨0, by rw [mul_zero]; exact sub_self _⟩
end ToricTowerCochains
namespace L
open ToricTowerCochains in
theorem lcF : LcF p := by
  intro S _ F hF B hB G _ _
  have pr : ∀ (P : Type) [Finite P], Bijective fun (y : F.obj (fn B P)) (u : P) => F.map (fnEv B u) y :=
    fun P _ => hF.prod P (fn B P) (fun _ => B) (fun u => fnEv B u) (fun _ => hB) bijective_id
  refine ⟨locallyConstant_torsionFree hB, ?_, fun ψ => ⟨fun h => ?_, ?_⟩⟩
  · intro x y e
    have hz : ∀ g, F.map (B.lcEv g) (x - y) = 0 := fun g => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun e g)
    obtain ⟨P, _, π, h, σ, e'⟩ := descend hF hB (x - y)
    have z0 : F.map (rest σ) (x - y) = 0 := (pr P).1 (funext fun u => by
      change F.map (fnEv B u) (F.map (rest σ) (x - y)) = F.map (fnEv B u) 0
      rw [← F.map_comp_apply, ev_rest, map_zero]
      exact hz (σ u))
    rw [z0, map_zero] at e'
    exact sub_eq_zero.1 e'.symm
  · have hr : Finite (Set.range ψ) := h.range_finite
    obtain ⟨y, hy⟩ := (pr (Set.range ψ)).2 fun u => u.1
    have hπ : IsLocallyConstant (Set.rangeFactorization ψ) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
        filter_upwards [h.eventually_eq g] with y hy
        exact Subtype.ext hy
    refine ⟨F.map (pl _ hπ) y, fun g => ?_⟩
    rw [← F.map_comp_apply, eval_aux_map_apply]
    exact congrFun hy _
  · rintro ⟨x, hx⟩
    obtain ⟨P, _, π, h, σ, e⟩ := descend hF hB x
    have : ψ = (fun u => F.map (fnEv B u) (F.map (rest σ) x)) ∘ π := funext fun g => by
      rw [← hx, Function.comp_apply]
      conv_lhs => rw [← e]
      rw [← F.map_comp_apply, eval_aux_map_apply]
    rw [this]
    exact h.comp _
end L
end
end PerfectRingCohomology
end
section

open CategoryTheory Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace ToricTowerCochains
theorem zeta_zero : zeta p 0 = 1 := by simpa using zeta_pow (p := p) 0
theorem zeta_one : zeta p 1 = (ep p).untilt := by
  have : rtF 1 (ε₀ p) = ep p := (Pf.O p).perf.1 (by
    have := tiltRoot_pow 1 (ε₀ p)
    rw [pow_one] at this
    exact this)
  rw [zeta, this]
theorem prim (k : ℕ) : IsPrimitiveRoot (zeta p k) (p ^ k) := by
  cases k with
  | zero => simp [zeta_zero]
  | succ k =>
    have h1 : zeta p (k + 1) ^ p ^ (k + 1) = 1 := zeta_pow _
    have h2 : ¬ zeta p (k + 1) ^ p ^ k = 1 := by
      rw [add_comm k 1, zeta_add, zeta_one]; exact (fl1 (p := p)).ep.2
    have := orderOf_eq_prime_pow h2 h1
    exact this ▸ IsPrimitiveRoot.orderOf _
theorem mono_off {d : ℕ} (B : Pf p) (τ : Fin d → B.T) (j : Fin d) (h : ∀ i, i ≠ j → τ i = 1) (a) :
    B.mono τ a = B.qp (τ j) (a.toAdd j) := by
  change ∏ i, B.qp (τ i) (a.toAdd i) = _
  exact Finset.prod_eq_single j (fun i _ e => by rw [h i e, B.one_fractionalPow]) (by simp)
theorem chi_single_one {d : ℕ} (a : Multiplicative (Fin d → NatAwayP p)) (j : Fin d) :
    chi (Pi.single j 1) a = (show Fl p from (Pf.O p).qp (ε₀ p) (a.toAdd j)).untilt := by
  have := mono_off (Pf.O p) (fun i => eps ((Pi.single j 1 : Gam p d) i)) j
    (fun i e => by change eps _ = 1; rw [Pi.single_eq_of_ne e, eps_zero]; rfl) a
  refine (congrArg (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) this).trans ?_
  change PreTilt.untilt (show Fl p from (Pf.O p).qp (eps ((Pi.single j 1 : Gam p d) j)) _) = _
  rw [Pi.single_eq_same, eps_one]
theorem den_aux (x : NatAwayP p) (m : ℕ) (h : ∀ n : ℕ, (x : ℚ) * p ^ m ≠ n) :
    ∃ (n₀ M : ℕ), (x : ℚ) * p ^ (n₀ + m + 1) = M ∧ ¬ p ∣ M := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ex : ∃ n M : ℕ, (x : ℚ) * p ^ n = M := x.2
  have hn := Nat.find_spec ex
  obtain ⟨M, hM⟩ := hn
  have hmin := fun k => Nat.find_min ex (m := k)
  set n := Nat.find ex with hn'
  have hle : m + 1 ≤ n := by
    by_contra lt
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (not_le.1 lt))
    exact h (M * p ^ e) (by push_cast; rw [← hM, he, pow_add]; ring)
  obtain ⟨n₀, he⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨n₀, M, by rw [← hM, he]; congr 2; ring, fun ⟨M', e⟩ => ?_⟩
  refine hmin (n - 1) (by omega) ⟨M', ?_⟩
  have : (x : ℚ) * p ^ (n - 1) * p = M' * p := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), hM, e]; push_cast; ring
  exact mul_right_cancel₀ hp0 this
theorem den : L.Den p := by
  intro d a j m h
  obtain ⟨n₀, M, hM, hp'⟩ := den_aux (a.toAdd j) m h
  have e1 : chi (Pi.single j 1) a = zeta p (n₀ + m + 1) ^ M := by
    refine (chi_single_one a j).trans ?_
    refine (congrArg (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) ((Pf.O p).qp_eq (ε₀ p) (a.toAdd j) hM)).trans ?_
    exact (congrArg (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) (map_pow (rtF (n₀ + m + 1)) (ε₀ p) M)).trans
      (map_pow (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) _ _)
  have cop : Nat.Coprime M (p ^ (m + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hp').symm
  have h1 : 1 < p ^ (m + 1) := Nat.one_lt_pow (by omega) hp.out.one_lt
  obtain ⟨M', -, hM'⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop h1
  have e2 : zeta p (m + 1) = (zeta p (n₀ + m + 1) ^ M) ^ (p ^ n₀ * M') := by
    rw [← pow_mul, show M * (p ^ n₀ * M') = p ^ n₀ * (M * M') by ring, pow_mul,
      show n₀ + m + 1 = (m + 1) + n₀ by ring, zeta_add, pow_eq_pow_mod _ (zeta_pow (m + 1)), hM', pow_one]
  rw [e1]
  conv_rhs => rw [e2]
  simpa using sub_dvd_pow_sub_pow (zeta p (n₀ + m + 1) ^ M) 1 (p ^ n₀ * M')
def compatibleResidues : Subring (∀ k, ZMod (p ^ k)) where
  carrier := {x | ∀ k m, ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k m)) (ZMod (p ^ k)) (x (k + m)) = x k}
  mul_mem' a b k m := by rw [Pi.mul_apply, map_mul, a, b, Pi.mul_apply]
  one_mem' k m := map_one _
  add_mem' a b k m := by rw [Pi.add_apply, map_add, a, b, Pi.add_apply]
  zero_mem' k m := map_zero _
  neg_mem' a k m := by rw [Pi.neg_apply, map_neg, a, Pi.neg_apply]
theorem lim (x : ∀ k, ZMod (p ^ k))
    (h : ∀ k m, ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k m)) (ZMod (p ^ k)) (x (k + m)) = x k) :
    ∃ a : ℤ_[p], ∀ k, PadicInt.toZModPow k a = x k := by
  have c : ∀ (k1 k2) (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp
      ((Pi.evalRingHom (fun k => ZMod (p ^ k)) k2).comp (compatibleResidues (p := p)).subtype) =
      (Pi.evalRingHom (fun k => ZMod (p ^ k)) k1).comp (compatibleResidues (p := p)).subtype := by
    intro k1 k2 hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact RingHom.ext fun y => y.2 k1 m
  exact ⟨PadicInt.lift c ⟨x, h⟩, fun k => RingHom.congr_fun (PadicInt.lift_spec c k) ⟨x, h⟩⟩
theorem eq_of_dist {a b : ℤ_[p]} {k : ℕ} (h : dist a b ≤ (p : ℝ) ^ (-(k : ℤ))) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub] at h
  exact sub_eq_zero.1 h
theorem dist_of_eq {a b : ℤ_[p]} {k : ℕ} (h : PadicInt.toZModPow k a = PadicInt.toZModPow k b) :
    dist a b ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, h, sub_self]
theorem pow_cast {M : Type} [Monoid M] {z : M} {k m : ℕ} (h : z ^ p ^ k = 1) (a : ZMod (p ^ (k + m))) :
    z ^ a.val = z ^ (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k m)) (ZMod (p ^ k)) a).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ h]
end ToricTowerCochains
end
end PerfectRingCohomology
end
section

open CategoryTheory Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace ToricTowerCochains
open PerfectTestObject
def Sys {A : Type} [CommRing A] (p : ℕ) (u : ℕ → A) : Prop := ∀ n, u (n + 1) ^ p = u n
omit hp in
theorem Sys.pow {A : Type} [CommRing A] {u : ℕ → A} (h : Sys p u) (k m : ℕ) :
    u (k + m) ^ p ^ m = u k := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', pow_mul, h, ih]
theorem near_eq (c : PerfectTestObject p) {k : ℕ} {u : c.A} (hu : IsUnit u) {q} {a b : ZMod (p ^ k)}
    (h : c.Near c.θ q (c.o (zeta p k) ^ a.val * u) (c.o (zeta p k) ^ b.val * u)) : a = b := by
  obtain ⟨e, he, hq, h⟩ := h
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  by_contra ne
  obtain ⟨N, hN⟩ := U.fin_dvd (fun i : Fin (p ^ k) => zeta p k ^ i.1) fun i j h =>
    Fin.ext ((prim k).pow_inj i.2 j.2 h)
  obtain ⟨y, hy⟩ : c.o (zeta p k) ^ a.val - c.o (zeta p k) ^ b.val ∣ (p : c.A) ^ N := by
    simpa using map_dvd c.o (hN ⟨_, a.val_lt⟩ ⟨_, b.val_lt⟩ fun k =>
      ne (ZMod.val_injective _ (Fin.mk.inj k)))
  rw [← mul_assoc, ← mul_assoc] at h
  have h := hu.mul_right_cancel h
  refine hq (Eq.symm (mem_nonZeroDivisors_iff_left.1 (pow_mem (mem_nonZeroDivisors_iff_left.2 c.nzd) N)
    (c.sh e) (by rw [hy, c.sh_def]; linear_combination y * h)) ▸ zero_mem _)
abbrev zf (c : PerfectTestObject p) (k : ℕ) (a : ZMod (p ^ k)) : c.A := c.o (zeta p k) ^ a.val
theorem zf_pow_eq_zf_castHom (c : PerfectTestObject p) (k m : ℕ) (a : ZMod (p ^ (k + m))) :
    zf c (k + m) a ^ p ^ m =
      zf c k (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k m)) (ZMod (p ^ k)) a) := by
  have h : c.o (zeta p k) ^ p ^ k = 1 := by rw [← map_pow, zeta_pow, map_one]
  rw [zf, ← pow_mul, mul_comm, pow_mul, ← map_pow, zeta_add, zf, pow_cast h]
theorem ex_fun (c : PerfectTestObject p) {u u' : ℕ → c.A} (hu : Sys p u) (hu' : Sys p u') (h0 : u 0 = u' 0)
    (un : IsUnit (u 0)) : ∃ g : C(PrimeSpectrum c.A, ℤ_[p]), ∀ q k,
      c.Near c.θ q (u' k) (zf c k (PadicInt.toZModPow k (g q)) * u k) := by
  have un' : ∀ k, IsUnit (u k) := fun k => by
    have := hu.pow 0 k
    rw [zero_add] at this
    exact (isUnit_pow_iff (pow_pos hp.out.pos k).ne').1 (this ▸ un)
  choose v hv using fun k => (un' k).exists_right_inv
  have hv0 : ∀ k, u 0 * v k ^ p ^ k = 1 := fun k => by
    have := hu.pow 0 k
    rw [zero_add] at this
    rw [← this, ← mul_pow, hv, one_pow]
  let η : ℕ → c.A := fun k => u' k * v k
  have hη : ∀ k, η k ^ p ^ k = 1 := fun k => by
    have := hu'.pow 0 k
    rw [zero_add] at this
    rw [mul_pow, this, ← h0, hv0]
  choose f hf _ using fun k => (lc c).mu k (zeta p k) (prim k) (η k) (hη k)
  have sp : ∀ k q, c.Near c.θ q (η k) (zf c k (f k q)) := fun k q => by
    have := PerfectTestObject.lc_spec c.θ (fun a : ZMod (p ^ k) => c.o (zeta p k) ^ a.val) (f k) q
    rwa [hf] at this
  have hηp : ∀ k m, η (k + m) ^ p ^ m = η k := fun k m => by
    have e : v (k + m) ^ p ^ m = v k := by
      have h1 : u k * v (k + m) ^ p ^ m = 1 := by rw [← hu.pow k m, ← mul_pow, hv, one_pow]
      calc v (k + m) ^ p ^ m = (u k * v k) * v (k + m) ^ p ^ m := by rw [hv, one_mul]
        _ = v k * (u k * v (k + m) ^ p ^ m) := by ring
        _ = v k := by rw [h1, mul_one]
    rw [mul_pow, hu'.pow, e]
  have cmp : ∀ q k m, ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k m)) (ZMod (p ^ k)) (f (k + m) q) =
      f k q := fun q k m => by
    have := (sp (k + m) q).pow (p ^ m)
    rw [hηp, zf_pow_eq_zf_castHom] at this
    refine near_eq c isUnit_one (q := q) ?_
    simp only [mul_one]
    exact this.symm.trans (sp k q)
  choose g hg using fun q => lim (p := p) (fun k => f k q) (cmp q)
  have cont : Continuous g := continuous_iff_continuousAt.2 fun q => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(f k).isLocallyConstant.eventually_eq q] with x hx
    exact lt_of_le_of_lt (dist_of_eq (by rw [hg, hg]; exact hx)) hk
  refine ⟨⟨g, cont⟩, fun q k => ?_⟩
  have e : u' k = η k * u k := by
    change u' k = u' k * v k * u k
    rw [mul_assoc, mul_comm (v k), hv, mul_one]
  rw [e]
  change c.Near c.θ q _ (zf c k (PadicInt.toZModPow k (g q)) * u k)
  rw [hg]
  exact (sp k q).mul (Near.refl _)
theorem ex_sys (c : PerfectTestObject p) {u : ℕ → c.A} (hu : Sys p u) (g : C(PrimeSpectrum c.A, ℤ_[p])) :
    ∃ w : ℕ → c.A, Sys p w ∧ w 0 = u 0 ∧ ∀ q k,
      c.Near c.θ q (w k) (zf c k (PadicInt.toZModPow k (g q)) * u k) := by
  have lcf : ∀ k : ℕ, IsLocallyConstant fun q => (PadicInt.toZModPow (p := p) k (g q)) := fun k =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun q => by
      filter_upwards [(g.continuous.tendsto q).eventually (Metric.ball_mem_nhds _
        (show (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) by have := hp.out.pos; positivity))] with x hx
      exact eq_of_dist (Metric.mem_ball.1 hx).le
  let F : ∀ k, LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ k)) := fun k => ⟨_, lcf k⟩
  let w : ℕ → c.A := fun k => c.lc c.θ (zf c k) (F k) * u k
  have sp : ∀ q k, c.Near c.θ q (w k) (zf c k (PadicInt.toZModPow k (g q)) * u k) := fun q k =>
    (PerfectTestObject.lc_spec c.θ (zf c k) (F k) q).mul (Near.refl _)
  refine ⟨w, fun k => Near.ext (π := c.θ) fun q => ?_, Near.ext (π := c.θ) fun q => ?_, sp⟩
  · have := (sp q (k + 1)).pow p
    have e : (zf c (k + 1) (PadicInt.toZModPow (k + 1) (g q)) * u (k + 1)) ^ p =
        zf c k (PadicInt.toZModPow k (g q)) * u k := by
      have := zf_pow_eq_zf_castHom c k 1 (PadicInt.toZModPow (k + 1) (g q))
      rw [pow_one] at this
      rw [mul_pow, this, hu, ← RingHom.comp_apply,
        PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_add_right k 1)]
    rw [e] at this
    exact this.trans (sp q k).symm
  · have := sp q 0
    simpa [zf, zeta_zero] using this
theorem rt0 (B : Pf p) (x : B.T) : B.rt 0 x = x := by simpa using B.iterateRoot_pow_self 0 x
theorem compatibleSystem_sharp_root (c : PerfectTestObject p) (x : c.T) : Sys p fun n => c.sh (c.rt n x) := fun n => by
  rw [← map_pow, c.iterateRoot_succ_pow]
section
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
variable {T : Fin d → R}
theorem sharp_root_act {c : TestObjectOver ι R} (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) (k j) :
    c.1.sh (c.1.rt k ((compatibleRootsFunctor.act γ τ).1 j)) =
      zf c.1 k (PadicInt.toZModPow k (γ j)) * c.1.sh (c.1.rt k (τ.1 j)) := by
  have e := untilt_tiltRoot_eps (γ j) k
  have := congrArg c.1.o e
  rw [map_pow, ← (basic c.1).sh_s] at this
  change c.1.sh (c.1.rt k (c.1.s _ * _)) = _
  rw [map_mul, map_mul, ← c.1.structureMap_tiltRoot, this]
theorem rel_iff {c : TestObjectOver ι R} {τ τ' : (compatibleRootsFunctor ι T).obj c} {g : C(PrimeSpectrum c.1.A, Gam p d)} :
    compatibleRootsFunctor.Rel ι τ τ' g ↔ ∀ q k j, c.1.Near c.1.θ q (c.1.sh (c.1.rt k (τ'.1 j)))
      (zf c.1 k (PadicInt.toZModPow k (g q j)) * c.1.sh (c.1.rt k (τ.1 j))) := by
  simp only [compatibleRootsFunctor.Rel, sharp_root_act]
theorem isUnit_sharp_root (hT : ∀ j, IsUnit (T j)) {c : TestObjectOver ι R} (τ : (compatibleRootsFunctor ι T).obj c) (k j) :
    IsUnit (c.1.sh (c.1.rt k (τ.1 j))) := by
  refine (isUnit_pow_iff (pow_pos hp.out.pos k).ne').1 ?_
  rw [← map_pow, c.1.iterateRoot_pow_self, τ.2]; exact (hT j).map _
theorem rel_uniq (hT : ∀ j, IsUnit (T j)) {c : TestObjectOver ι R} {τ τ' : (compatibleRootsFunctor ι T).obj c}
    {g g' : C(PrimeSpectrum c.1.A, Gam p d)} (h : compatibleRootsFunctor.Rel ι τ τ' g) (h' : compatibleRootsFunctor.Rel ι τ τ' g') :
    g = g' := by
  rw [rel_iff] at h h'
  refine ContinuousMap.ext fun q => funext fun j => PadicInt.ext_of_toZModPow.1 fun k => ?_
  exact near_eq c.1 (isUnit_sharp_root hT τ k j) ((h q k j).symm.trans (h' q k j))
theorem rel_uniq' {c : TestObjectOver ι R} {τ τ₁ τ₂ : (compatibleRootsFunctor ι T).obj c} {g : C(PrimeSpectrum c.1.A, Gam p d)}
    (h₁ : compatibleRootsFunctor.Rel ι τ τ₁ g) (h₂ : compatibleRootsFunctor.Rel ι τ τ₂ g) : τ₁ = τ₂ := by
  rw [rel_iff] at h₁ h₂
  exact Subtype.ext (funext fun j => ((basic c.1).seq (fun n => c.1.sh (c.1.rt n (τ₁.1 j))) (compatibleSystem_sharp_root c.1 (τ₁.1 j))).unique (fun _ => rfl)
    fun n => Near.ext (π := c.1.θ) fun q => (h₂ q n j).trans (h₁ q n j).symm)
theorem tor (hT : ∀ j, IsUnit (T j)) : L.Tor ι T where
  prim := prim
  ex c τ τ' := by
    have h0 : ∀ j, c.1.sh (c.1.rt 0 (τ.1 j)) = c.1.sh (c.1.rt 0 (τ'.1 j)) := fun j => by
      rw [rt0, rt0, τ.2, τ'.2]
    choose g hg using fun j => ex_fun c.1 (compatibleSystem_sharp_root c.1 (τ.1 j)) (compatibleSystem_sharp_root c.1 (τ'.1 j)) (h0 j)
      (isUnit_sharp_root hT τ 0 j)
    have r : compatibleRootsFunctor.Rel ι τ τ' ⟨fun q j => g j q, continuous_pi fun j => (g j).continuous⟩ :=
      rel_iff.2 fun q k j => hg j q k
    exact ⟨_, r, fun g' h => rel_uniq hT h r⟩
  ex' c τ g := by
    choose w hw h0 hn using fun j => ex_sys c.1 (compatibleSystem_sharp_root c.1 (τ.1 j))
      ⟨fun q => g q j, (continuous_apply j).comp g.continuous⟩
    choose τ' hτ' _ using fun j => (basic c.1).seq (w j) (hw j)
    have hs : ∀ j, c.1.sh (τ' j) = c.2.1 (T j) := fun j => by
      have := hτ' j 0
      rw [rt0, h0, rt0] at this
      exact this.trans (τ.2 j)
    have r : compatibleRootsFunctor.Rel ι τ ⟨τ', hs⟩ g := rel_iff.2 fun q k j => by
      change c.1.Near c.1.θ q (c.1.sh (c.1.rt k (τ' j))) _
      rw [hτ' j k]; exact hn j q k
    exact ⟨_, r, fun y h => rel_uniq' h r⟩
end
end ToricTowerCochains
namespace L
theorem torAll : TorAll p := by
  intro R₀ _ ι d R _ _ T hT
  exact ToricTowerCochains.tor hT
theorem den : Den p := ToricTowerCochains.den
end L
end
end PerfectRingCohomology
end
section

open CategoryTheory Function Ideal PadicHodge WittVector
open TopologicalSpace
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace ToricTowerCochains
open PerfectTestObject
variable {B : Pf p} {G : Type} [TopologicalSpace G] {c c' : PerfectTestObject p}
def cst (B : Pf p) (G : Type) [TopologicalSpace G] : B ⟶ B.lc G := ⟨LocallyConstant.constRingHom, rfl⟩
def lcF (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) : (B.lc G).T →+* c.T :=
  ((lc c).hom c.T c.c0 B.T e.f).choose.comp (LocallyConstant.comapRingHom g)
theorem locallyConstantEvalFun_apply (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) (φ : LocallyConstant G B.T) :
    lcF e g φ = c.lc c.c0 e.f (φ.comap g) :=
  ((lc c).hom c.T c.c0 B.T e.f).choose_spec _
def locallyConstantEvalHom (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) : B.lc G ⟶ c.toPf where
  f := lcF e g
  hs := RingHom.ext fun x => (locallyConstantEvalFun_apply e g _).trans (lc_eq fun _ => by
    have : e.f (B.s x) = c.s x := RingHom.congr_fun e.hs x
    exact this ▸ Near.refl _)
theorem locallyConstantEvalHom_apply (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) (φ : LocallyConstant G B.T) :
    (locallyConstantEvalHom e g).f φ = c.lc c.c0 e.f (φ.comap g) := locallyConstantEvalFun_apply e g φ
theorem locallyConstantEvalHom_near (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) (φ : LocallyConstant G B.T) (q) :
    c.Near c.c0 q ((locallyConstantEvalHom e g).f φ) (e.f (φ (g q))) := by
  rw [locallyConstantEvalHom_apply]; exact lc_spec c.c0 e.f _ q
theorem const_comp_locallyConstantEvalHom (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) : cst B G ≫ locallyConstantEvalHom e g = e :=
  Pf.Hom.ext (RingHom.ext fun _ => (locallyConstantEvalFun_apply e g _).trans (lc_eq fun _ => Near.refl _))
def cm (a : c ⟶ c') : C(PrimeSpectrum c'.A, PrimeSpectrum c.A) :=
  ⟨PrimeSpectrum.comap a.g, PrimeSpectrum.continuous_comap a.g⟩
theorem locallyConstantEvalHom_naturality (a : c ⟶ c') (e : B ⟶ c.toPf) (g : C(PrimeSpectrum c.A, G)) :
    locallyConstantEvalHom (e ≫ a.f) (g.comp (cm a)) = locallyConstantEvalHom e g ≫ a.f :=
  Pf.Hom.ext (RingHom.ext fun φ => (locallyConstantEvalFun_apply _ _ φ).trans (Eq.trans (by rfl) (((lc c).nat c' a c.T c'.T c.c0 c'.c0
    a.f.f (RingHom.ext fun x => (WittVector.map_coeff _ x 0).symm) B.T e.f (φ.comap g)).symm.trans
    (congrArg a.f.f (locallyConstantEvalFun_apply e g φ).symm))))
theorem near_map (a : c ⟶ c') {q} {x y : c.A} (h : c.Near c.θ (cm a q) x y) :
    c'.Near c'.θ q (a.g x) (a.g y) := by
  obtain ⟨e, he, hq, h⟩ := h
  have k : a.g (c.θ (teichmuller p e)) = c'.θ (teichmuller p (a.f.f e)) := (basic c).hom_sh c' a e
  refine ⟨a.f.f e, he.map _, fun m => hq ?_, ?_⟩
  · change a.g (c.sh e) ∈ q.asIdeal
    rw [(basic c).hom_sh c' a e]; exact m
  · have := congrArg a.g h
    rwa [map_mul, map_mul, k] at this
theorem near_c0 {q} {x y : c.T} {e : c.T} (he : e ∈ (c.ult q).U) (h : e * x = e * y) :
    c.Near c.c0 q x y :=
  ⟨e, he.1, he.2, by rwa [show c.c0 (teichmuller p e) = e from teichmuller_coeff_zero p e]⟩
theorem near_ne {q} (h : c.Near c.c0 q (1 : c.T) 0) : False := by
  obtain ⟨e, a, b, k⟩ := h
  rw [show c.c0 (teichmuller p e) = e from teichmuller_coeff_zero p e, mul_one, mul_zero] at k
  exact (c.ult q).nz (k ▸ ⟨a, b⟩)
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem locallyConstantEvalHom_inj {e : B ⟶ c.toPf} {g g' : C(PrimeSpectrum c.A, G)} (h : locallyConstantEvalHom e g = locallyConstantEvalHom e g') :
    g = g' := by
  refine ContinuousMap.ext fun q => ?_
  by_contra ne
  obtain ⟨V, hV, hx, hy⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1
    (isOpen_compl_singleton.mem_nhds (show g q ∈ ({g' q} : Set G)ᶜ from ne))
  have h1 := locallyConstantEvalHom_near e g (LocallyConstant.charFn B.T hV) q
  have h2 := locallyConstantEvalHom_near e g' (LocallyConstant.charFn B.T hV) q
  have y' : g' q ∉ V := fun m => hy m rfl
  rw [← h] at h2
  have := h1.symm.trans h2
  rw [LocallyConstant.coe_charFn, Set.indicator_of_mem hx, Set.indicator_of_notMem y'] at this
  have e1 : e.f ((1 : G → B.T) (g q)) = 1 := map_one e.f
  have e0 : e.f 0 = 0 := map_zero e.f
  rw [e1, e0] at this
  exact near_ne this
theorem ex_g (b : B.lc G ⟶ c.toPf) : ∃ g, b = locallyConstantEvalHom (cst B G ≫ b) g := by
  classical
  let bf : LocallyConstant G B.T →+* c.T := b.f
  let χ : Clopens G → LocallyConstant G B.T := fun U => LocallyConstant.charFn B.T U.isClopen
  have χv : ∀ U x, χ U x = if x ∈ U then 1 else 0 := fun U x => by
    change (LocallyConstant.charFn B.T U.isClopen : G → B.T) x = _
    rw [LocallyConstant.coe_charFn]
    simp only [Set.indicator, Pi.one_apply]; rfl
  have m_inf : ∀ (U V : Clopens G) x, x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := fun _ _ _ => Iff.rfl
  have m_cmp : ∀ (U : Clopens G) x, x ∈ Uᶜ ↔ x ∉ U := fun _ _ => Iff.rfl
  have m_top : ∀ x, x ∈ (⊤ : Clopens G) := fun _ => trivial
  have m_bot : ∀ x, x ∉ (⊥ : Clopens G) := fun _ h => h
  have χ_inf : ∀ U V, χ (U ⊓ V) = χ U * χ V := fun U V => LocallyConstant.ext fun x => by
    rw [LocallyConstant.coe_mul, Pi.mul_apply, χv, χv, χv]
    by_cases h : x ∈ U <;> by_cases h' : x ∈ V <;> simp [h, h', m_inf]
  have χ_top : χ ⊤ = 1 := LocallyConstant.ext fun x => by rw [χv]; simp [m_top]
  have χ_cmp : ∀ U, χ Uᶜ = 1 - χ U := fun U => LocallyConstant.ext fun x => by
    rw [LocallyConstant.coe_sub, Pi.sub_apply, χv, χv]
    by_cases h : x ∈ U <;> simp [h, m_cmp]
  have χ_bot : χ ⊥ = 0 := LocallyConstant.ext fun x => by rw [χv]; simp [m_bot]
  let E : Clopens G → c.T := fun U => bf (χ U)
  have idem : ∀ U, IsIdempotentElem (E U) := fun U => by
    change bf (χ U) * bf (χ U) = bf (χ U)
    rw [← map_mul, ← χ_inf, inf_idem]
  have key : ∀ q, ∃ x, ∀ U : Clopens G, x ∈ U ↔ E U ∈ (c.ult q).U := fun q => by
    let t : {U : Clopens G // E U ∈ (c.ult q).U} → Set G := fun U => U.1
    have fin : ∀ u : Finset {U : Clopens G // E U ∈ (c.ult q).U},
        ∃ W : Clopens G, E W ∈ (c.ult q).U ∧ (W : Set G) ⊆ ⋂ i ∈ u, t i := fun u => by
      induction u using Finset.induction_on with
      | empty => exact ⟨⊤, by
          change bf (χ ⊤) ∈ _
          rw [χ_top, map_one]; exact (c.ult q).one, by simp⟩
      | insert i s _ ih =>
        obtain ⟨W, h1, h2⟩ := ih
        refine ⟨W ⊓ i.1, ?_, ?_⟩
        · change bf (χ _) ∈ _
          rw [χ_inf, map_mul]; exact (c.ult q).mul _ h1 _ i.2
        · intro x hx
          simp only [Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
          have hx' := (m_inf _ _ _).1 hx
          exact ⟨hx'.2, fun j hj => Set.mem_iInter₂.1 (h2 hx'.1) j hj⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty t (fun i => i.1.isClopen.1) fun u => by
      obtain ⟨W, h1, h2⟩ := fin u
      have : (W : Set G).Nonempty := by
        by_contra ne
        have : W = ⊥ := Clopens.ext (Set.not_nonempty_iff_eq_empty.1 ne)
        rw [this] at h1
        change bf (χ ⊥) ∈ _ at h1
        rw [χ_bot, map_zero] at h1
        exact (c.ult q).nz h1
      obtain ⟨x, hx⟩ := this
      exact ⟨x, trivial, h2 hx⟩
    refine ⟨x, fun U => ⟨fun h => ?_, fun h => Set.mem_iInter.1 hx ⟨U, h⟩⟩⟩
    rcases (c.ult q).tot (E U) (idem U) with h' | h'
    · exact h'
    · have : E Uᶜ = 1 - E U := by
        change bf (χ _) = 1 - bf (χ U)
        rw [χ_cmp, map_sub, map_one]
      exact ((m_cmp _ _).1 (Set.mem_iInter.1 hx ⟨Uᶜ, this ▸ h'⟩) h).elim
  choose g hg using key
  have cont : Continuous g := isTopologicalBasis_isClopen.continuous_iff.2 fun s hs => by
    have : g ⁻¹' s = PrimeSpectrum.basicOpen (c.sh (E ⟨s, hs⟩)) := Set.ext fun q =>
      (hg q ⟨s, hs⟩).trans ⟨fun h => h.2, fun h => ⟨idem _, h⟩⟩
    rw [this]; exact PrimeSpectrum.isOpen_basicOpen
  refine ⟨⟨g, cont⟩, Pf.Hom.ext (RingHom.ext fun (φ : LocallyConstant G B.T) =>
    Near.ext (π := c.c0) fun q => Near.trans ?_ (locallyConstantEvalHom_near _ _ φ q).symm)⟩
  let U : Clopens G := ⟨φ ⁻¹' {φ (g q)}, φ.isLocallyConstant.isClopen_fiber _⟩
  have hU : E U ∈ (c.ult q).U := (hg q U).1 rfl
  refine near_c0 hU ?_
  change bf (χ U) * bf φ = bf (χ U) * bf (LocallyConstant.const G (φ (g q)))
  rw [← map_mul, ← map_mul]
  refine congrArg bf (LocallyConstant.ext fun y => ?_)
  rw [LocallyConstant.coe_mul, LocallyConstant.coe_mul, Pi.mul_apply, Pi.mul_apply, χv]
  by_cases h : y ∈ U
  · have : φ y = φ (g q) := h
    simp [this]
  · simp [h]
end ToricTowerCochains
end
end PerfectRingCohomology
end
