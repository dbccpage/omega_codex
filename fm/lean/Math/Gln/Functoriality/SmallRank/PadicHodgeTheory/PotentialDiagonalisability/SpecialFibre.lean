import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Mathlib
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
section tuples
variable {n N : ℕ} {T : Type} [CommRing T]
def Dm (n : ℕ) (d : T) (a : ℕ) : Matrix (Fin n) (Fin n) T :=
  Matrix.diagonal fun l => if l.val < a then d else 1
def tup (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D : Fin N → Matrix (Fin n) (Fin n) T) :
    Matrix (Fin n) (Fin n) T := h 0 * (List.ofFn fun i => D i * h i.succ).prod
def pm (T : Type) [CommRing T] (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) T :=
  Matrix.of fun i j => if i = w j then 1 else 0
def dgT (w : Fin N → Equiv.Perm (Fin n)) (v : Fin n → T) (i : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) T :=
  pm T ((Fin.cons 1 w : Fin (N + 1) → _) i)⁻¹ * pm T ((Fin.snoc w 1 : Fin (N + 1) → _) i) *
    if i = Fin.last N then Matrix.diagonal v else 1
end tuples

structure SpecialFibreDatum (V : Type) [CommRing V] (n N : ℕ) where
  J : Type
  prev : J → J
  φ : V →+* V
  inj : Function.Injective φ
  d : J → Fin N → V
  a : Fin N → ℕ
namespace SpecialFibreDatum
open Polynomial
variable {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (S : SpecialFibreDatum V n N)
abbrev Tp (T : Type) [CommRing T] : Type := S.J → Fin (N + 1) → GL (Fin n) T
def mat (h : S.Tp V) (ψ : S.J) : Matrix (Fin n) (Fin n) V :=
  tup (fun i => (h ψ i).val) fun i => Dm n (S.d ψ i) (S.a i)
def familyFrobeniusMatrix (h : S.Tp V[X]) (ψ : S.J) : Matrix (Fin n) (Fin n) V[X] :=
  tup (fun i => (h ψ i).val) fun i => Dm n (C (S.d ψ i)) (S.a i)
def φF : FractionRing V →+* FractionRing V := IsFractionRing.map S.inj
def Sol (h : S.Tp V) : Prop := ∃ g : S.J → GL (Fin n) (FractionRing V), ∀ ψ,
  (g (S.prev ψ)).val.map S.φF = (g ψ).val * (S.mat h ψ).map (algebraMap _ _)
def SolX (h : S.Tp V[X]) : Prop := ∃ g : S.J → GL (Fin n) (FractionRing V)[X], ∀ ψ,
  (g (S.prev ψ)).val.map (mapRingHom S.φF) =
    (g ψ).val * (S.familyFrobeniusMatrix h ψ).map (mapRingHom (algebraMap _ _))
def SameLatticeChain (h h' : S.Tp V) : Prop := ∃ (c : S.J → GL (Fin n) V) (q q' : S.J → Fin N → GL (Fin n) V),
  (∀ ψ i, (q' ψ i).val * Dm n (S.d ψ i) (S.a i) = Dm n (S.d ψ i) (S.a i) * (q ψ i).val) ∧
  ∀ ψ i, h' ψ i = ((Fin.cons (c ψ) (q ψ) : Fin (N + 1) → _) i)⁻¹ * h ψ i *
    (Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) : Fin (N + 1) → _) i
def IsFamilyEndpoints (h h' : S.Tp V) : Prop := ∃ H : S.Tp V[X], S.SolX H ∧ ∀ ψ i,
  (H ψ i).val.map (eval 0) = (h ψ i).val ∧ (H ψ i).val.map (eval 1) = (h' ψ i).val
def Conn : S.Tp V → S.Tp V → Prop :=
  Relation.ReflTransGen fun h h' => S.SameLatticeChain h h' ∨ S.IsFamilyEndpoints h h' ∨ S.IsFamilyEndpoints h' h
def Act (u : V) (act : S.J → Fin N → Prop) : Prop := u ≠ 0 ∧ ¬ IsUnit u ∧
  ∀ ψ i, (act ψ i → Associated (S.d ψ i) u) ∧ (¬ act ψ i → IsUnit (S.d ψ i))
def IsDiagonalChain (w : S.J → Fin N → Equiv.Perm (Fin n)) (h : S.Tp V) : Prop :=
  ∃ v : S.J → Fin n → V, ∀ ψ i, (h ψ i).val = dgT (w ψ) (v ψ) i
end SpecialFibreDatum

variable {p : ℕ} [Fact p.Prime]
instance : Algebra ℤ_[p] (Fl p) :=
  (WittVector.constantCoeff.comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra
instance instAlgebraPadicIntPadicComplex : Algebra ℤ_[p] ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
abbrev IntegersTensorAinf (E : PadicCoeffField p) : Type := OE E ⊗[ℤ_[p]] Ainf p
abbrev SpecialFibreComponents (E : PadicCoeffField p) : Type := OE E →ₐ[ℤ_[p]] Fl p
theorem frob_alg (a : ℤ_[p]) : frobenius (Fl p) p (algebraMap ℤ_[p] (Fl p) a) = algebraMap _ _ a :=
  congrArg (fun x : Ainf p => x.coeff 0) (φA.commutes a)
def frobeniusInvComponent {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) : SpecialFibreComponents E :=
  ⟨(frobeniusEquiv (Fl p) p).symm.toRingHom.comp ψ.toRingHom, fun a => by
    apply (frobeniusEquiv (Fl p) p).injective
    simpa using (frob_alg a).symm⟩
def red {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) : IntegersTensorAinf E →ₐ[ℤ_[p]] Fl p :=
  Algebra.TensorProduct.productMap ψ ⟨WittVector.constantCoeff, fun _ => rfl⟩
def IsTh {E : PadicCoeffField p} (σ : Sg E) (f : IntegersTensorAinf E →+* ℂ_[p]) : Prop :=
  ∀ (a : OE E) x, f (a ⊗ₜ x) = ((σ ⟨a, a.2.1⟩ : Qp p) : ℂ_[p]) * (θ p x : ℂ_[p])
def Nice {E : PadicCoeffField p} (r : IntegersTensorAinf E) : Prop :=
  (∃ x, nF x < 1 ∧ (1 : OE E) ⊗ₜ[ℤ_[p]] tm x ∣ r - coeffTensorMap _ (piA p) r) ∧
  Smooth (fun g => coeffTensorMap (OE E) (σA g)) (coeffTensorMap _ (piA p) r)
def toR {E : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) :
    IntegersTensorAinf E →+* AinfWithCoefficients p A := (mx o).R.comp (algebraMap _ _)
def tensorAinfInclusion {E E' : PadicCoeffField p} (h : E ≤ E') : IntegersTensorAinf E →ₐ[ℤ_[p]] IntegersTensorAinf E' :=
  Algebra.TensorProduct.map (inc h) (AlgHom.id _ _)

structure XiGeneratorFamily (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] where
  ξ : Sg E → IntegersTensorAinf E
  j : Sg E → SpecialFibreComponents E
  u : Fl p
  nice : ∀ σ, Nice (ξ σ)
  ker : ∀ σ f, IsTh σ f → RingHom.ker f = span {ξ σ}
  prod : Associated (∏ σ, ξ σ) ((1 : OE E) ⊗ₜ xi p)
  u0 : u ≠ 0
  u1 : nF u < 1
  act : ∀ σ, Associated (red (j σ) (ξ σ)) u
  inact : ∀ σ ψ, ψ ≠ j σ → IsUnit (red ψ (ξ σ))
  j_spec : ∀ σ (a : OE E) (x : Fl p), ‖((σ ⟨a, a.2.1⟩ : Qp p) : ℂ_[p]) - x.untilt‖ < 1 →
    nF (j σ a - x) < 1
  dR : ∀ σ, Associated (coeffAinfToBdRPlus p _ (algebraMap _ _ (ξ σ))) (1 - eS E σ + eS E σ * xiD p _)

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
def lamOf (n : ℕ) (st : Fin N → Sg E × ℕ) (σ : Sg E) (l : Fin n) : ℕ :=
  (Finset.univ.filter fun i => (st i).1 = σ ∧ l.val < (st i).2).card
def XiGeneratorFamily.sf (X : XiGeneratorFamily E) (n : ℕ) (st : Fin N → Sg E × ℕ) : SpecialFibreDatum (Fl p) n N :=
  ⟨SpecialFibreComponents E, frobeniusInvComponent, frobenius _ p, (frobeniusEquiv _ p).injective,
    fun ψ i => red ψ (X.ξ (st i).1), fun i => (st i).2⟩
def XiGeneratorFamily.mat (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) :
    Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := tup (fun i => (h i).val) fun i => Dm n (X.ξ (st i).1) (st i).2
def tupleReduction (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) :
    (X.sf n st).Tp (Fl p) := fun ψ i => Matrix.GeneralLinearGroup.map (red ψ).toRingHom (h i)

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def Exact (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) :
    Prop := ∃ H H' : GL (Fin n) (BdRPlusWithCoefficients p A), 𝒜.map (coeffAinfToBdRPlus p A) = H.val * Del lam o * H'.val
def IsNiceBreuilKisinFargues (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) : Prop := (∀ i j, IsNiceWithCoefficients (𝒜 i j)) ∧
  ∃ (Z Y ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (h : ℕ), Z.map (mφ p A).R = Z * 𝒜 ∧
    Z * Y = iR p A (mu1 p) ^ h • (1 : Matrix _ _ _) ∧ 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _)
def IsFrobeniusGaugeMatrix (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (X : GL (Fin n) (BmaxPlusWithCoefficients p A)) : Prop :=
  (∃ x, nF x < 1 ∧ ∀ i j, rB p A (iR p A (tm x)) ∣ (X.val - 1) i j) ∧
  X.val * 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) =
    𝒜.map ((rB p A).comp (mφ p A).R) * X.val.map (mφ p A).B
def IsDatOf {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (δ : Dat lam o) : Prop := ∃ (X : GL (Fin n) (BmaxPlusWithCoefficients p A)) (H : GL (Fin n) (BdRPlusWithCoefficients p A)), IsFrobeniusGaugeMatrix 𝒜 X ∧
  δ.A0.val = 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) ∧
  𝒜.map (coeffAinfToBdRPlus p A) * X.val.map (iota p A) * δ.γ.val = H.val * Del lam o
end
def IsAttachedToMatrix (lam : Sg E → Fin n → ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (ρ : LRep p n) : Prop :=
  ∃ δ : Dat lam (AlgHom.id ℤ_[p] (OE E)), IsDatOf (𝒜.map (algebraMap _ _)) δ ∧ IsAttachedToDatum δ ρ
def XiGeneratorFamily.Pt (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) : Prop :=
  (∀ i a b, Nice ((h i).val a b)) ∧
    Exact (lamOf n st) (AlgHom.id ℤ_[p] (OE E)) ((X.mat st h).map (algebraMap _ _))
def dgL (χ : Fin n → Γ p → (Qp p)ˣ) : LRep p n := fun g =>
  ⟨Matrix.diagonal fun l => (χ l g : Qp p), Matrix.diagonal fun l => ((χ l g)⁻¹ : (Qp p)ˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
theorem compMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (I : Ideal R) (J : Ideal S)
    (K : Ideal T) (f : R →+* S) (g : S →+* T) (k : R →+* T) (hf hg hk) (e : ∀ x, g (f x) = k x) (x) :
    compMap J K g hg (compMap I J f hf x) = compMap I K k hk x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_compMap, evalₐ_compMap, compLev, RingHom.comp_apply]
  erw [evalₐ_compMap]
  simp only [compLev, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ I n).toRingHom x)
  rw [← hy]
  simp [e]

theorem compMap_id {R : Type} [CommRing R] (I : Ideal R) (f : R →+* R) (hf) (e : ∀ x, f x = x) (x) :
    compMap I I f hf x = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_compMap, compLev, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  erw [← hy]
  simp [e]

variable {p : ℕ} [Fact p.Prime] {A A' A'' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A'] [CommRing A''] [Algebra ℤ_[p] A'']
namespace Mor
section
variable (m : Mor p A A') (m' : Mor p A' A'') (k : Mor p A A'')
  (hx : ∀ a, m'.x (m.x a) = k.x a) (hf : ∀ a, m'.f (m.f a) = k.f a)
include hx hf
theorem R_comp (r) : m'.R (m.R r) = k.R r :=
  compMap_comp _ _ _ _ _ _ _ _ _ (fun z => by
    induction z with
    | tmul a b => simp [hx, hf]
    | add a b ha hb => simp only [map_add, ha, hb]) r
theorem P_comp (r) : m'.P (m.P r) = k.P r :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AinfWithCoefficients p A))
    (j := m'.P.comp m.P) (k := k.P) (RingHom.ext fun y => by
      simp [P_alg, R_comp m m' k hx hf])) r
theorem M_comp (r) : m'.M (m.M r) = k.M r :=
  compMap_comp _ _ _ _ _ _ _ _ _ (fun z => Subtype.ext (P_comp m m' k hx hf z.1)) r
end
theorem B_alg (m : Mor p A A') (z : AmaxWithCoefficients p A) : m.B (algebraMap _ _ z) = algebraMap _ _ (m.M z) :=
  IsLocalization.map_eq _ _
theorem M_alg (m : Mor p A A') (r : AinfWithCoefficients p A) : m.M (algebraMap _ _ r) = algebraMap _ _ (m.R r) := by
  refine (compMap_of _ _ _ _ (algebraMap (AinfWithCoefficients p A) (M0 p A) r)).trans ?_
  exact congrArg (algebraMap (M0 p A') (AmaxWithCoefficients p A')) (Subtype.ext (m.P_alg r))
theorem morphism_map_toBmax (m : Mor p A A') (r : AinfWithCoefficients p A) : m.B (rB p A r) = rB p A' (m.R r) := by
  simp [rB, B_alg, M_alg]
theorem morphism_map_toDeRham (m : Mor p A A') (h) (r : AinfWithCoefficients p A) : m.D h (coeffAinfToBdRPlus p A r) = coeffAinfToBdRPlus p A' (m.R r) :=
  (compMap_of _ _ _ _ _).trans (congrArg (algebraMap (RP p A') (BdRPlusWithCoefficients p A')) (m.P_alg r))
section
variable (m : Mor p A A') (m' : Mor p A' A'') (k : Mor p A A'')
  (hx : ∀ a, m'.x (m.x a) = k.x a) (hf : ∀ a, m'.f (m.f a) = k.f a)
include hx hf
theorem B_comp (r) : m'.B (m.B r) = k.B r :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p A))
    (j := m'.B.comp m.B) (k := k.B) (RingHom.ext fun y => by
      simp [B_alg, M_comp m m' k hx hf])) r
theorem D_comp (h h' h'') (r) : m'.D h' (m.D h r) = k.D h'' r :=
  compMap_comp _ _ _ _ _ _ _ _ _ (P_comp m m' k hx hf) r
end
section
variable (m : Mor p A A) (hx : ∀ a, m.x a = a) (hf : ∀ a, m.f a = a)
include hx hf
theorem R_id (r) : m.R r = r :=
  compMap_id _ _ _ (fun z => by
    induction z with
    | tmul a b => simp [hx, hf]
    | add a b ha hb => simp only [map_add, ha, hb]) r
theorem P_id (r) : m.P r = r :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AinfWithCoefficients p A))
    (j := m.P) (k := RingHom.id _) (RingHom.ext fun y => by simp [P_alg, R_id m hx hf])) r
theorem M_id (r) : m.M r = r := compMap_id _ _ _ (fun z => Subtype.ext (P_id m hx hf z.1)) r
theorem B_id (r) : m.B r = r :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p A))
    (j := m.B) (k := RingHom.id _) (RingHom.ext fun y => by simp [B_alg, M_id m hx hf])) r
theorem D_id (h) (r) : m.D h r = r := compMap_id _ _ _ (P_id m hx hf) r
end
def comp (m' : Mor p A' A'') (m : Mor p A A') : Mor p A A'' :=
  ⟨m'.x.comp m.x, m'.f.comp m.f, fun a h => m'.hf _ (m.hf a h)⟩
theorem sq {A₂ : Type} [CommRing A₂] [Algebra ℤ_[p] A₂] (m : Mor p A A') (m' : Mor p A' A'')
    (k : Mor p A A₂) (k' : Mor p A₂ A'') (hx : ∀ a, m'.x (m.x a) = k'.x (k.x a))
    (hf : ∀ a, m'.f (m.f a) = k'.f (k.f a)) :
    (∀ r, m'.R (m.R r) = k'.R (k.R r)) ∧ (∀ r, m'.M (m.M r) = k'.M (k.M r)) ∧
    (∀ r, m'.B (m.B r) = k'.B (k.B r)) ∧
    ∀ h h' l l' r, m'.D h' (m.D h r) = k'.D l' (k.D l r) :=
  ⟨fun r => (R_comp m m' (k'.comp k) hx hf r).trans
      (R_comp k k' (k'.comp k) (fun _ => rfl) (fun _ => rfl) r).symm,
    fun r => (M_comp m m' (k'.comp k) hx hf r).trans
      (M_comp k k' (k'.comp k) (fun _ => rfl) (fun _ => rfl) r).symm,
    fun r => (B_comp m m' (k'.comp k) hx hf r).trans
      (B_comp k k' (k'.comp k) (fun _ => rfl) (fun _ => rfl) r).symm,
    fun h h' l l' r => (D_comp m m' (k'.comp k) hx hf h h' (fun a e => l' _ (l a e)) r).trans
      (D_comp k k' (k'.comp k) (fun _ => rfl) (fun _ => rfl) l l' _ r).symm⟩
end Mor

theorem σA_φA (g : Γ p) (a) : σA g (φA a) = φA (σA g a) :=
  WittVector.ext fun _ => map_pow (σF g) _ _
theorem σB_mul (g h : Γ p) (y) : (mσ A (g * h)).B y = (mσ A g).B ((mσ A h).B y) :=
  (Mor.B_comp _ _ _ (fun _ => rfl) (fun a => (σA_mul g h a).symm) y).symm
theorem σR_mul (g h : Γ p) (y) : (mσ A (g * h)).R y = (mσ A g).R ((mσ A h).R y) :=
  (Mor.R_comp _ _ _ (fun _ => rfl) (fun a => (σA_mul g h a).symm) y).symm
theorem gD_mul_apply (g h : Γ p) (y) : gD A (g * h) y = gD A g (gD A h y) :=
  (Mor.D_comp _ _ _ (fun _ => rfl) (fun a => (σA_mul g h a).symm) _ _ _ y).symm
theorem gD_one_apply (y) : gD A (1 : Γ p) y = y := Mor.D_id _ (fun _ => rfl) σA_one _ y
theorem σB_one (y) : (mσ A (1 : Γ p)).B y = y := Mor.B_id _ (fun _ => rfl) σA_one y
theorem σB_φB (g : Γ p) (y) : (mσ A g).B ((mφ p A).B y) = (mφ p A).B ((mσ A g).B y) :=
  (Mor.sq (mφ p A) (mσ A g) (mσ A g) (mφ p A)
    (fun _ => rfl) (σA_φA g)).2.2.1 y
theorem σR_φR (g : Γ p) (y) : (mσ A g).R ((mφ p A).R y) = (mφ p A).R ((mσ A g).R y) :=
  (Mor.sq (mφ p A) (mσ A g) (mσ A g) (mφ p A)
    (fun _ => rfl) (σA_φA g)).1 y
theorem coeffMap_frobenius_comm (x : A →ₐ[ℤ_[p]] A') (y) : (mx x).B ((mφ p A).B y) = (mφ p A').B ((mx x).B y) :=
  (Mor.sq (mφ p A) (mx x) (mx x) (mφ p A')
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
theorem mx_R_comm_frobenius (x : A →ₐ[ℤ_[p]] A') (y) : (mx x).R ((mφ p A).R y) = (mφ p A').R ((mx x).R y) :=
  (Mor.sq (mφ p A) (mx x) (mx x) (mφ p A')
    (fun _ => rfl) (fun _ => rfl)).1 y
theorem coeffMap_galois_comm (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (y) :
    (mx x).B ((mσ A g).B y) = (mσ A' g).B ((mx x).B y) :=
  (Mor.sq (mσ A g) (mx x) (mx x) (mσ A' g)
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
theorem mx_R_comm_galois (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (y) :
    (mx x).R ((mσ A g).R y) = (mσ A' g).R ((mx x).R y) :=
  (Mor.sq (mσ A g) (mx x) (mx x) (mσ A' g)
    (fun _ => rfl) (fun _ => rfl)).1 y
theorem xD_gD_comm (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (y) : xD x (gD A g y) = gD A' g (xD x y) :=
  (Mor.sq (mσ A g) (mx x) (mx x) (mσ A' g)
    (fun _ => rfl) (fun _ => rfl)).2.2.2 _ _ _ _ y
theorem xD_xD_eq_comp (x : A →ₐ[ℤ_[p]] A') (x' : A' →ₐ[ℤ_[p]] A'') (y) : xD x' (xD x y) = xD (x'.comp x) y :=
  Mor.D_comp _ _ _ (fun _ => rfl) (fun _ => rfl) _ _ _ y
theorem mx_B_mx_B_eq_comp (x : A →ₐ[ℤ_[p]] A') (x' : A' →ₐ[ℤ_[p]] A'') (y) :
    (mx x').B ((mx x).B y) = (mx (x'.comp x)).B y := Mor.B_comp _ _ _ (fun _ => rfl) (fun _ => rfl) y
theorem mx_R_mx_R_eq_comp (x : A →ₐ[ℤ_[p]] A') (x' : A' →ₐ[ℤ_[p]] A'') (y) :
    (mx x').R ((mx x).R y) = (mx (x'.comp x)).R y := Mor.R_comp _ _ _ (fun _ => rfl) (fun _ => rfl) y
theorem xD_id_apply (y) : xD (AlgHom.id ℤ_[p] A) y = y := Mor.D_id _ (fun _ => rfl) (fun _ => rfl) _ y
theorem coeffMap_id_apply (y) : (mx (AlgHom.id ℤ_[p] A)).B y = y := Mor.B_id _ (fun _ => rfl) (fun _ => rfl) y
theorem mx_id_R_apply (y) : (mx (AlgHom.id ℤ_[p] A)).R y = y := Mor.R_id _ (fun _ => rfl) (fun _ => rfl) y
theorem xD_rD_eq_rD_mx (x : A →ₐ[ℤ_[p]] A') (r) : xD x (coeffAinfToBdRPlus p A r) = coeffAinfToBdRPlus p A' ((mx x).R r) := Mor.morphism_map_toDeRham _ _ r
theorem gD_rD_eq_rD_galois (g : Γ p) (r) : gD A g (coeffAinfToBdRPlus p A r) = coeffAinfToBdRPlus p A ((mσ A g).R r) := Mor.morphism_map_toDeRham _ _ r
theorem xD_xiD (x : A →ₐ[ℤ_[p]] A') : xD x (xiD p A) = xiD p A' := by
  rw [xiD, xD_rD_eq_rD_mx, Mor.morphism_map_ainf]; rfl
theorem coeffMap_period_t (x : A →ₐ[ℤ_[p]] A') : (mx x).B (tB p A) = tB p A' := by
  rw [tB, Mor.B_alg, tB]
  refine congrArg _ (compMap_comp _ _ _ _ _ _ _ _ _ (fun z => Subtype.ext ?_) _)
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (mx x).P.comp (iP p A)) (k := iP p A') (RingHom.ext fun y => by
      simp [iP_algebraMap, Mor.P_alg, Mor.morphism_map_ainf, mx])) z.1
theorem xD_jD_eq_jD (x : A →ₐ[ℤ_[p]] A') (b) : xD x (jD p A b) = jD p A' b :=
  compMap_comp _ _ _ _ _ _ _ _ _ (fun z =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
      (j := (mx x).P.comp (iP p A)) (k := iP p A') (RingHom.ext fun y => by
        simp [iP_algebraMap, Mor.P_alg, Mor.morphism_map_ainf, mx])) z) b
theorem jD_aD_eq_rD_iR (a) : jD p A (aD p a) = coeffAinfToBdRPlus p A (iR p A a) :=
  (compMap_of _ _ _ _ _).trans (congrArg (algebraMap (RP p A) (BdRPlusWithCoefficients p A)) (iP_algebraMap p A a))
end
end PadicHodge
end
section

open scoped Matrix

namespace PadicHodge
structure Ab (B D : Type) [CommRing B] [CommRing D] where
  π : B
  ι : B →+* D
  φ : B →+* B
  ξ : D
  F : ℤ → AddSubgroup B
  G : ℕ → ℤ → AddSubgroup D
  Fmono : ∀ {a b}, a ≤ b → F b ≤ F a
  Gmono : ∀ {κ κ' a b}, κ ≤ κ' → a ≤ b → G κ' b ≤ G κ a
  Filtration_mul_mem : ∀ {κ a b x y}, x ∈ G κ a → y ∈ G κ b → x * y ∈ G κ (a + b)
  Gxi : ∀ κ a d, ξ ^ κ * d ∈ G κ a
  φF : ∀ {a x}, x ∈ F a → φ x ∈ F a
  πF : ∀ {a x}, x ∈ F a → π * x ∈ F a
  complete : ∀ (a : ℤ) (f : ℕ → B), (∀ k : ℕ, f (k + 1) - f k ∈ F (a + k)) →
    ∃ L, ∀ k : ℕ, L - f k ∈ F (a + k)
  sepB : ∀ (a : ℤ) x, (∀ k : ℕ, x ∈ F (a + k)) → x = 0
  iota : ∀ κ {a x}, x ∈ F a → ι x ∈ G κ (a - κ)
  bdd : ∀ κ y, ∃ a, y ∈ G κ a
  sep : ∀ κ (a : ℤ) y, (∀ k : ℕ, y ∈ G κ (a + k)) → ξ ^ κ ∣ y
  div : ∀ h a z, ξ ^ h * z ∈ G (2 * h) a → z ∈ G h a
  fs1 : ∀ h, ∃ c : ℕ, ∀ a, ∀ y ∈ G h a, ∃ x ∈ F (a - c), φ x = π ^ h * x ∧ ξ ^ h ∣ ι x - y

namespace Ab
variable {B D : Type} [CommRing B] [CommRing D] (S : Ab B D) {n : ℕ}
def HasEntriesInFiltration (a : ℤ) (X : Matrix (Fin n) (Fin n) B) : Prop := ∀ i j, X i j ∈ S.F a
def HasEntriesInLattice (κ : ℕ) (a : ℤ) (X : Matrix (Fin n) (Fin n) D) : Prop := ∀ i j, X i j ∈ S.G κ a
variable {S}
theorem HasEntriesInLattice.mul {κ a b} {X Y : Matrix (Fin n) (Fin n) D} (hX : S.HasEntriesInLattice κ a X) (hY : S.HasEntriesInLattice κ b Y) :
    S.HasEntriesInLattice κ (a + b) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => S.Filtration_mul_mem (hX i k) (hY k j)
theorem HasEntriesInLattice.mono {κ κ' a b} {X : Matrix (Fin n) (Fin n) D} (hX : S.HasEntriesInLattice κ' b X) (h : κ ≤ κ') (h' : a ≤ b) :
    S.HasEntriesInLattice κ a X := fun i j => S.Gmono h h' (hX i j)
theorem HasEntriesInLattice.add {κ a} {X Y : Matrix (Fin n) (Fin n) D} (hX : S.HasEntriesInLattice κ a X) (hY : S.HasEntriesInLattice κ a Y) :
    S.HasEntriesInLattice κ a (X + Y) := fun i j => add_mem (hX i j) (hY i j)
theorem HasEntriesInLattice.xi (κ a) (X : Matrix (Fin n) (Fin n) D) : S.HasEntriesInLattice κ a (S.ξ ^ κ • X) := fun _ _ => S.Gxi κ a _
theorem HasEntriesInFiltration.iota (κ) {a} {X : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) :
    S.HasEntriesInLattice κ (a - κ) (X.map S.ι) := fun i j => S.iota κ (hX i j)
theorem exists_hasEntriesInLattice (κ) (X : Matrix (Fin n) (Fin n) D) : ∃ a, S.HasEntriesInLattice κ a X := by
  choose a ha using fun i j => S.bdd κ (X i j)
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : Fin n × Fin n => a x.1 x.2).bddBelow
  exact ⟨b, fun i j => S.Gmono le_rfl (hb ⟨(i, j), rfl⟩) (ha i j)⟩
theorem eq_xi_pow_smul_of_hasEntriesInLattice (κ) (a : ℤ) (X : Matrix (Fin n) (Fin n) D) (h : ∀ k : ℕ, S.HasEntriesInLattice κ (a + k) X) :
    ∃ Y, X = S.ξ ^ κ • Y := by
  choose y hy using fun i j => S.sep κ a (X i j) fun k => h k i j
  exact ⟨Matrix.of y, Matrix.ext fun i j => hy i j⟩

theorem step {h c : ℕ} (hc : ∀ a, ∀ y ∈ S.G h a, ∃ x ∈ S.F (a - c), S.φ x = S.π ^ h * x ∧
    S.ξ ^ h ∣ S.ι x - y) {Q : Matrix (Fin n) (Fin n) D} {bQ} (hQ : S.HasEntriesInLattice (2 * h) bQ Q) (a : ℤ)
    (w w' : Matrix (Fin n) (Fin n) D) (hw : S.HasEntriesInLattice h a w) (e : Q * w = S.ξ ^ h • w') :
    ∃ (N : Matrix (Fin n) (Fin n) B) (z v : Matrix (Fin n) (Fin n) D), S.HasEntriesInFiltration (a - c) N ∧
      N.map S.φ = S.π ^ h • N ∧ N.map S.ι + w = S.ξ ^ h • v ∧ Q * N.map S.ι = S.ξ ^ h • z ∧
      S.HasEntriesInLattice h (bQ + (a - c - (2 * h : ℕ))) z := by
  choose x hx h1 v hv using fun i j => hc a (-w i j) (neg_mem (hw i j))
  have e1 : (Matrix.of x).map S.ι + w = S.ξ ^ h • Matrix.of v := Matrix.ext fun i j => by
    simpa using hv i j
  have e2 : Q * (Matrix.of x).map S.ι = S.ξ ^ h • (Q * Matrix.of v - w') := by
    rw [smul_sub, ← e, ← Matrix.mul_smul, ← e1, Matrix.mul_add, add_sub_cancel_right]
  refine ⟨Matrix.of x, _, Matrix.of v, hx, Matrix.ext fun i j => h1 i j, e1, e2, fun i j => ?_⟩
  have := hQ.mul (HasEntriesInFiltration.iota (2 * h) (X := Matrix.of x) hx) i j
  rw [e2] at this
  exact S.div h _ _ this

theorem exists_N (h : ℕ) (P Q y₀ : Matrix (Fin n) (Fin n) D) (hQP : Q * P = S.ξ ^ h • 1) (s : ℤ) :
    ∃ m : ℤ, ∀ η, S.HasEntriesInLattice h m η → ∃ (N : Matrix (Fin n) (Fin n) B) (z v : Matrix (Fin n) (Fin n) D),
      S.HasEntriesInFiltration s N ∧ N.map S.φ = S.π ^ h • N ∧ Q * N.map S.ι = S.ξ ^ h • z ∧
      N.map S.ι + P * η * (y₀ + z) = S.ξ ^ h • v := by
  obtain ⟨c, hc⟩ := S.fs1 h
  obtain ⟨bP, hP⟩ := exists_hasEntriesInLattice (S := S) h P
  obtain ⟨bQ, hQ⟩ := exists_hasEntriesInLattice (S := S) (2 * h) Q
  obtain ⟨b0, h0⟩ := exists_hasEntriesInLattice (S := S) h y₀
  refine ⟨max (c + 2 * h - bQ - bP + 1) (s + c - bP - b0), fun η hη => ?_⟩
  have hη1 := hη.mono le_rfl (le_max_left _ _)
  have hη2 := hη.mono le_rfl (le_max_right _ _)
  have hq : ∀ z, Q * (P * η * z) = S.ξ ^ h • (η * z) := fun z => by
    rw [Matrix.mul_assoc P, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul]
  let St : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D → Prop := fun k x =>
    x.1.map S.φ = S.π ^ h • x.1 ∧ Q * x.1.map S.ι = S.ξ ^ h • x.2 ∧
      S.HasEntriesInLattice h (s + c + k) (x.1.map S.ι + P * η * (y₀ + x.2))
  have st0 : St 0 (0, 0) := ⟨by simp, by simp, by
    simpa using ((hP.mul hη2).mul h0).mono le_rfl (by omega)⟩
  have nxt : ∀ k x, St k x → ∃ x', St (k + 1) x' ∧ S.HasEntriesInFiltration (s + k) (x'.1 - x.1) := by
    rintro k ⟨N, z⟩ ⟨a1, a2, a3⟩
    obtain ⟨N', z', v, b1, b2, b3, b4, b5⟩ := step hc hQ _ _ (z + η * (y₀ + z)) a3
      (by rw [Matrix.mul_add, a2, hq, smul_add])
    refine ⟨(N + N', z + z'), ⟨?_, ?_, ?_⟩, fun i j => ?_⟩
    · simp only [Matrix.map_add _ (map_add _), a1, b2, smul_add]
    · simp only [Matrix.map_add _ (map_add _), Matrix.mul_add, a2, b4, smul_add]
    · have : (N + N').map S.ι + P * η * (y₀ + (z + z')) = S.ξ ^ h • v + P * η * z' := by
        rw [← b3, Matrix.map_add _ (map_add _)]; simp only [Matrix.mul_add]; abel
      simp only [this]
      exact (HasEntriesInLattice.xi _ _ _).add (((hP.mul hη1).mul b5).mono le_rfl (by push_cast; omega))
    · simpa using S.Fmono (by omega) (b1 i j)
  choose! f hf1 hf2 using nxt
  let x : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D := fun k =>
    Nat.rec (motive := fun _ => _ × _) (0, 0) (fun k y => f k y) k
  have hx : ∀ k, St k (x k) := fun k => Nat.rec st0 (fun k ih => hf1 k _ ih) k
  choose L hL using fun i j => S.complete s (fun k => (x k).1 i j) fun k => hf2 k _ (hx k) i j
  have hL' : ∀ k : ℕ, S.HasEntriesInFiltration (s + k) (Matrix.of L - (x k).1) := fun k i j => hL i j k
  have hι : ∀ k, (Matrix.of L).map S.ι = (x k).1.map S.ι + (Matrix.of L - (x k).1).map S.ι :=
    fun k => by rw [← Matrix.map_add _ (map_add _), add_sub_cancel]
  obtain ⟨z, hz⟩ := eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (bQ + (s - h)) (Q * (Matrix.of L).map S.ι) fun k => by
    rw [hι k, Matrix.mul_add, (hx k).2.1]
    exact (HasEntriesInLattice.xi _ _ _).add (((hQ.mono (by omega) le_rfl).mul ((hL' k).iota h)).mono le_rfl (by omega))
  have hz' : ∀ k : ℕ, S.HasEntriesInLattice h (bQ + (s + k - (2 * h : ℕ))) (z - (x k).2) := fun k i j => by
    have := hQ.mul ((hL' k).iota (2 * h)) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, hz, (hx k).2.1, ← smul_sub] at this
    exact S.div h _ _ this
  obtain ⟨v, hv⟩ := eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (s - h) ((Matrix.of L).map S.ι + P * η * (y₀ + z)) fun k => by
    have : (Matrix.of L).map S.ι + P * η * (y₀ + z) = ((x k).1.map S.ι + P * η * (y₀ + (x k).2)) +
        ((Matrix.of L - (x k).1).map S.ι + P * η * (z - (x k).2)) := by
      rw [hι k]; simp only [Matrix.mul_add, Matrix.mul_sub, ← hι k]; rw [hι k]; abel
    rw [this]
    exact ((hx k).2.2.mono le_rfl (by omega)).add ((((hL' k).iota h).mono le_rfl (by omega)).add
      (((hP.mul hη1).mul (hz' k)).mono le_rfl (by push_cast; omega)))
  refine ⟨Matrix.of L, z, v, fun i j => by simpa [x] using hL i j 0, Matrix.ext fun i j => ?_, hz, hv⟩
  refine sub_eq_zero.1 (S.sepB s _ fun k => ?_)
  have e := congrFun (congrFun (hx k).1 i) j
  have hp : ∀ (m : ℕ) y, y ∈ S.F (s + k) → S.π ^ m * y ∈ S.F (s + k) := fun m y hy => by
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ', mul_assoc]; exact S.πF ih
  have := sub_mem (S.φF (hL i j k)) (hp h _ (hL i j k))
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at e ⊢
  convert this using 1
  rw [map_sub, e]; ring
end Ab
end PadicHodge
end
