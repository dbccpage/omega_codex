import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Ideal

namespace BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure Tower (R A : Type) [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A]
    (I : ℕ → Ideal R) (f : R →ₐ[ℤ_[p]] A) : Prop where
  anti : Antitone I
  ff : ∀ m, FF p (R ⧸ I m)
  ffA : FF p A
  powDvdOfMemIdeal : ∀ k : ℕ, ∃ m, ∀ r ∈ I m, (p : A) ^ k ∣ f r
def Sep {E : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A)
    (S : ∀ E' : PadicCoeffField p, (A →ₐ[ℤ_[p]] OE E') → Prop) : Prop :=
  ∀ a : A, a ≠ 0 → ∃ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
    FiniteDimensional ℚ_[p] E' ∧ x.comp o = inc h ∧ x a ≠ 0 ∧ S E' x
section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
def Act (δ : Dat lam o) (H : Subgroup (Γ p)) (r : Γ p → GL (Fin n) (BmaxPlusWithCoefficients p A))
    (ρ : Γ p → GL (Fin n) A) : Prop :=
  ∀ g ∈ H, (ρ g).val.map (aB A) * δ.P.map (gB A g) = δ.P * (r g).val
abbrev rD' (r : GL (Fin n) (BmaxPlusWithCoefficients p A)) : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) := r.val.map (iota p A)
end
structure Pt (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) (OE E)) where
  lam : Sg E → Fin n → ℕ
  δ : Dat lam (AlgHom.id ℤ_[p] (OE E))
  N : Subgroup (Γ p)
  r : Γ p → GL (Fin n) (BmaxPlusWithCoefficients p (OE E))
  le : N ≤ H
  nor : ∀ g ∈ H, ∀ x ∈ N, g * x * g⁻¹ ∈ N
  gal : GalOn δ N ρ
  hom : Hom H ρ
  act : Act δ H r ρ
structure IsDatumDeformation₂ {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup (Γ p)} {ρ}
    (x : Pt E n H ρ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
    (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A))
    (δ' : Dat x.lam o) : Prop where
  A0 : δ'.A0.val = (1 + η₁) * x.δ.A0.val.map (mx o).B
  γ : δ'.γ.val = (1 + η₂) * x.δ.γ.val.map (xD o)
structure Eqv {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup (Γ p)} {ρ}
    (x : Pt E n H ρ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A)
    (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) : Prop where
  e1 : ∀ g ∈ H, (x.r g).val.map (mx o).B * η₁.map (gB A g) = η₁ * (x.r g).val.map (mx o).B
  e2 : ∀ g ∈ H, (rD' (x.r g)).map (xD o) * η₂.map (gD A g) = η₂ * (rD' (x.r g)).map (xD o)
structure Thick {E : PadicCoeffField p} {C : Type} [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C)
    (x : C →ₐ[ℤ_[p]] OE E) : Prop where
  ff : FF p C
  sec : x.comp o = AlgHom.id _ _
  nil : ∀ c, x c = 0 → IsNilpotent c
def Tate (E : PadicCoeffField p) (m : ℕ) : Type := PadicCompletionRing₂ p (MvPolynomial (Fin m) (OE E))
instance (E : PadicCoeffField p) (m : ℕ) : CommRing (Tate E m) := inferInstanceAs (CommRing (PadicCompletionRing₂ p _))
instance (E : PadicCoeffField p) (m : ℕ) : Algebra (MvPolynomial (Fin m) (OE E)) (Tate E m) :=
  inferInstanceAs (Algebra _ (PadicCompletionRing₂ p _))
instance (E : PadicCoeffField p) (m : ℕ) : Algebra ℤ_[p] (Tate E m) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p _))
instance (E : PadicCoeffField p) (m : ℕ) : IsScalarTower ℤ_[p] (MvPolynomial (Fin m) (OE E)) (Tate E m) :=
  .of_algebraMap_eq fun _ => rfl
def integersToTateAlgebra (E : PadicCoeffField p) (m : ℕ) : OE E →ₐ[ℤ_[p]] Tate E m :=
  (IsScalarTower.toAlgHom ℤ_[p] (MvPolynomial (Fin m) (OE E)) _).comp
    (IsScalarTower.toAlgHom ℤ_[p] (OE E) _)
def sT (E : PadicCoeffField p) (m : ℕ) (i : Fin m) : Tate E m :=
  algebraMap (MvPolynomial (Fin m) (OE E)) _ (MvPolynomial.X i)
def Bdd {E : PadicCoeffField p} {A B : Type} [CommRing A] [CommRing B] (o : OE E →+* B) (F : A →+* B) : Prop :=
  ∃ (k : ℕ) (b : Fin k → B), ∀ a, ∃ c : Fin k → OE E, F a = ∑ i, o (c i) * b i
def Like {n : ℕ} (H : Subgroup (Γ p)) (x y : LRep p n) : Prop :=
  DeR H y ∧ (∀ γ M, HasHT H x γ M → HasHT H y γ M) ∧ ∀ H' ≤ H, Crys H' x → Crys H' y

namespace T
variable (p)
def Lim : Prop := ∀ (R A : Type) [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A]
  (I : ℕ → Ideal R) (f : R →ₐ[ℤ_[p]] A) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) R),
  IsOpen (H : Set (Γ p)) → Tower R A I f →
  (∀ m, IsCrystallineWithBasis H (psh (Ideal.Quotient.mk (I m)) ρ) h) → TPowMemSpanInvariants H (psh f.toRingHom ρ) h
def LimitHodgeTateWeights₂ : Prop := ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (E E' : PadicCoeffField p) (le : E ≤ E')
  (o : OE E →ₐ[ℤ_[p]] R) (I : ℕ → Ideal R) (f : R →ₐ[ℤ_[p]] OE E') (n h : ℕ) (H : Subgroup (Γ p))
  (ρ : Γ p → GL (Fin n) R) (M : Γ p → Multiset ℤ), FiniteDimensional ℚ_[p] E' →
  f.comp o = inc le → Tower R (OE E') I f → (∀ γ γ', (∀ a ∈ E, γ⁻¹ a = γ'⁻¹ a) → M γ = M γ') →
  (∀ m, IsCrystallineWithBasis H (psh (Ideal.Quotient.mk (I m)) ρ) h) →
  (∀ m, Sep ((Ideal.Quotient.mkₐ ℤ_[p] (I m)).comp o) fun _ x =>
    IsRepL H (toL (psh (x.toRingHom.comp (Ideal.Quotient.mk (I m))) ρ)) ∧
    ∀ γ, HasHT H (toL (psh (x.toRingHom.comp (Ideal.Quotient.mk (I m))) ρ)) γ (M γ)) →
  (∃ m, I m ≠ ⊤) → IsRepL H (toL (psh f.toRingHom ρ)) → IsCrystallineWithBasis H (psh f.toRingHom ρ) h →
  ∀ γ, HasHT H (toL (psh f.toRingHom ρ)) γ (M γ)
def TateAlgebraProperties₃ : Prop := ∀ (E : PadicCoeffField p) (m : ℕ), FiniteDimensional ℚ_[p] E → Coef p (Tate E m) ∧
  Sep (integersToTateAlgebra E m) (fun _ _ => True) ∧
  (∀ (B : Type) [CommRing B] (o : OE E →+* B) (b : Fin m → B), IsUnit (p : B) →
    (∀ i, IsNilpotent (b i)) → ∃ F : Tate E m →+* B, F.comp (integersToTateAlgebra E m).toRingHom = o ∧
      (∀ i, F (sT E m i) = b i) ∧ Bdd o F) ∧
  (∀ (B : Type) [CommRing B] (o : OE E →+* B) (F F' : Tate E m →+* B), IsUnit (p : B) →
    F.comp (integersToTateAlgebra E m).toRingHom = o → F'.comp (integersToTateAlgebra E m).toRingHom = o → Bdd o F → Bdd o F' →
    (∀ i, F (sT E m i) = F' (sT E m i)) → F = F') ∧
  ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C) (c : Fin m → C), Coef p C →
    ∃ F : Tate E m →ₐ[ℤ_[p]] C, F.comp (integersToTateAlgebra E m) = o ∧ ∀ i, F (sT E m i) = c i
def Fam : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (H : Subgroup (Γ p)) ρ
  (x : Pt E n H ρ), IsOpen (H : Set (Γ p)) → ∃ κ m : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) η₁ η₂, Coef p A → Eqv x o η₁ η₂ → (∀ i j, IsPowMultipleOfAmax p A m (η₁ i j)) →
    (∀ i j, IsSmallInDeRham p A κ m (η₂ i j)) → ∃ (δ' : Dat x.lam o) (ρ' : Γ p → GL (Fin n) A),
      IsDatumDeformation₂ x η₁ η₂ δ' ∧ Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx o).B (x.r g)) ρ' ∧
      Hom H ρ' ∧ GalOn δ' x.N ρ' ∧ (∀ g ∈ H, ∀ i j, (p : A) ∣ (ρ' g).val i j - o ((ρ g).val i j)) ∧
      ∀ y : A →ₐ[ℤ_[p]] OE E, y.comp o = AlgHom.id _ _ → η₁.map (mx y).B = 0 → η₂.map (xD y) = 0 →
        ∃ c : Matrix (Fin n) (Fin n) (OE E), δ'.P.map (mx y).B = (1 + (p : OE E) • c).map (aB _) * x.δ.P
def FPt : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (le : E ≤ E') (n : ℕ)
  (H : Subgroup (Γ p)) ρ (x : Pt E n H ρ) (δ' : Dat x.lam (inc le)) (ρ' : Γ p → GL (Fin n) (OE E')),
  IsOpen (H : Set (Γ p)) → FiniteDimensional ℚ_[p] E' →
  Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx (inc le)).B (x.r g)) ρ' → Hom H ρ' →
  GalOn δ' x.N ρ' → IsRepL H (toL ρ') ∧ Like H (toL ρ) (toL ρ')
def ThickeningDeformationLifts : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n h : ℕ) (H N₀ : Subgroup (Γ p))
  (C : Type) [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C) (y : C →ₐ[ℤ_[p]] OE E)
  (ρ : Γ p → GL (Fin n) C), IsOpen (H : Set (Γ p)) → IsOpen (N₀ : Set (Γ p)) → N₀ ≤ H → Thick o y →
  Hom H ρ → IsPadicContinuousAtOne H ρ → TPowMemSpanInvariants N₀ ρ h → IsCrystallineWithBasis N₀ (psh y.toRingHom ρ) h →
  ∃ (x : Pt E n H (psh y.toRingHom ρ)) (δ' : Dat x.lam o) (m a : ℕ) (c : Fin m → C)
    (w₁ : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (w₂ : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p C))
    (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p C)), IsDatumDeformation₂ x η₁ η₂ δ' ∧ δ'.P.map (mx y).B = x.δ.P ∧
    Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx o).B (x.r g)) ρ ∧ (∀ i, y (c i) = 0) ∧
    (∀ i, Eqv x (AlgHom.id _ _) (w₁ i) (w₂ i)) ∧
    (p : BmaxPlusWithCoefficients p C) ^ a • η₁ = ∑ i, aB (p := p) C (c i) • (w₁ i).map (mx o).B ∧
    (p : BdRPlusWithCoefficients p C) ^ a • η₂ = ∑ i, coeffAinfToBdRPlus p C (aR p C (c i)) • (w₂ i).map (xD o)
def Loc : Prop := ∀ (E : PadicCoeffField p) (n h : ℕ) (H N₀ : Subgroup (Γ p))
  (C : Type) [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C) (y : C →ₐ[ℤ_[p]] OE E)
  (ρ : Γ p → GL (Fin n) C), FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) →
  IsOpen (N₀ : Set (Γ p)) → N₀ ≤ H → Thick o y →
  Hom H ρ → IsPadicContinuousAtOne H ρ → TPowMemSpanInvariants N₀ ρ h → IsCrystallineWithBasis N₀ (psh y.toRingHom ρ) h →
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (oA : OE E →ₐ[ℤ_[p]] A)
    (ρA : Γ p → GL (Fin n) A), Coef p A ∧ Hom H ρA ∧ IsPadicContinuousAtOne H ρA ∧
    (∀ g ∈ H, ∀ i j, (p : A) ∣ (ρA g).val i j - oA (y ((ρ g).val i j))) ∧
    Sep oA (fun _ x => IsRepL H (toL (psh x.toRingHom ρA)) ∧
      Like H (toL (psh y.toRingHom ρ)) (toL (psh x.toRingHom ρA))) ∧
    ∀ (B C₁ : Type) [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE E →+* B) (q : C →+* C₁),
      IsUnit (p : B) → Function.Surjective φ → (∀ b, φ b = 0 → IsNilpotent b) →
      φ.comp oB = q.comp o.toRingHom → ∃ F : A →+* B, F.comp oA.toRingHom = oB ∧ Bdd oB F ∧
        ∀ g ∈ H, psh (φ.comp F) ρA g = psh q ρ g
end T

open CharactersWithLocalConditions AutomorphyLiftingStatement in
def CrystallineQuotientIdeal {n : ℕ} {E : LocalLiftingRing.Cf p} (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (k k' : Fld) (P : Ideal Zb)
    (h : LocalLiftingRing.HodgeTateWeightFamily p) : Ideal R.R := sInf {J | ∃ (x : R.R →ₐ[LocalLiftingRing.OE E] Ql p) (σ : Rep n (Ol p)),
      LocalLiftingRing.IsPt (loc k P) ρ (x : R.R →+* Ql p) σ ∧ D.S k k' P h σ ∧ J = RingHom.ker x}
namespace T
open CharactersWithLocalConditions AutomorphyLiftingStatement
def Cl : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k k' : Fld) (P : Ideal Zb) (E : LocalLiftingRing.Cf p)
  (ρb : Rep n (kl p)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (h : LocalLiftingRing.HodgeTateWeightFamily p), LocalLiftingRing.At p k P →
  FiniteDimensional ℚ_[p] E → LocalLiftingRing.Large E k P → LocalLiftingRing.IsUniv E (loc k P) ρb R ρ → k ≤ k' →
  FiniteDimensional ℚ k' → LocalLiftingRing.IsQuot (loc k P) R ρ (D.S k k' P h) (CrystallineQuotientIdeal R ρ k k' P h) ∧
    ∀ j : Qb →+* Ql p, Ind j P → ∃ (a h₀ : ℕ), ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (f : R.R →+* C), FF p C →
      (∀ r ∈ IsLocalRing.maximalIdeal R.R, ∃ m, (p : C) ∣ f r ^ m) → CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker f →
      TPowMemSpanInvariants (localGaloisComap j k' P) (tw (-a) (psh f fun g => ρ (res j g))) h₀ ∧
      TPowMemSpanInvariants (localGaloisComap j k' P) (dualCyclotomicTwist h₀ (tw (-a) (psh f fun g => ρ (res j g)))) h₀
end T
end
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_mem {K : PadicCoeffField p} {a : Qp p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact fun g => h g.1 g.2
theorem K_open (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : IsOpen (K.fixingSubgroup : Set (Γ p)) :=
  K.fixingSubgroup_isOpen

def kS (K : PadicCoeffField p) : Subring (Fl p) where
  carrier := {x | IsFrobeniusPeriodic x ∧ ∀ g ∈ K.fixingSubgroup, σF g x = x}
  mul_mem' := fun a b => ⟨a.1.mul b.1, fun g hg => by rw [map_mul, a.2 g hg, b.2 g hg]⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun g hg => by rw [map_add, a.2 g hg, b.2 g hg]⟩
  one_mem' := ⟨⟨1, one_pos, one_pow _⟩, fun g _ => map_one _⟩
  zero_mem' := ⟨⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩, fun g _ => map_zero _⟩
  neg_mem' := fun {x} a => ⟨by
    obtain ⟨n, h, e⟩ := a.1
    exact ⟨n, h, (map_neg (iterateFrobenius (Fl p) p n) x).trans (congrArg _ e)⟩, fun g hg => by rw [map_neg, a.2 g hg]⟩

theorem fin_k (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : Finite (kS K) := by
  by_contra hc
  rw [not_finite_iff_infinite] at hc
  let x := Infinite.natEmbedding (kS K)
  have : ∀ n, ∃ u : OE K, ((u : Qp p) : ℂ_[p]) = (x n : Fl p).untilt := fun n => by
    obtain ⟨a, h1, h2⟩ := (tate _ (K_open K) ((x n : Fl p).untilt : ℂ_[p])).1 fun g hg => by
      have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g (x n : Fl p))
      rw [(x n).2.2 g hg] at this
      exact this.symm
    refine ⟨⟨a, fix_mem h1, ?_⟩, h2.symm⟩
    rw [← PadicComplex.norm_extends, ← h2]
    exact nOC _
  choose u hu using this
  obtain ⟨m, n, h, e⟩ := pigeonE K u one_pos
  refine h.ne (x.injective (Subtype.ext (IsFrobeniusPeriodic.eq (x m).2.1 (x n).2.1 ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_))))
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub] at e
  rw [← hu, ← hu]
  exact e

theorem mem_wittResidue_iff_coeff_mem {K : PadicCoeffField p} {a : Ainf p} : a ∈ WittResidueFieldSet K ↔ ∀ i, a.coeff i ∈ kS K := Iff.rfl

theorem range_W (K : PadicCoeffField p) :
    ((WittVector.map (p := p) (kS K).subtype).range : Set (Ainf p)) = WittResidueFieldSet K := by
  ext a
  refine ⟨?_, fun h => ⟨WittVector.mk p fun i => ⟨a.coeff i, h i⟩, WittVector.ext fun _ => rfl⟩⟩
  rintro ⟨b, rfl⟩ i
  exact (b.coeff i).2

theorem rt_one_mem_kS {K : PadicCoeffField p} {x : Fl p} (h : x ∈ kS K) : rt 1 x ∈ kS K := by
  refine ⟨?_, fun g hg => by rw [← rt_galois_comm, h.2 g hg]⟩
  obtain ⟨n, h1, e⟩ := h.1
  exact ⟨n, h1, by rw [← map_pow, e]⟩

theorem φA_inj : Function.Injective (φA (p := p)) :=
  WittVector.map_injective _ (frobeniusEquiv (Fl p) p).injective

theorem isAdicComplete_span_singleton_of_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R)
    [IsAdicComplete (span {a}) R] : IsAdicComplete (span {e a}) S := by
  have d : ∀ n x, e a ^ n ∣ x ↔ a ^ n ∣ e.symm x := fun n x => by
    rw [← map_dvd_iff e, map_pow, e.apply_symm_apply]
  refine complete_of _ (fun x h => ?_) fun x h => ?_
  · simp only [mem_span_singleton_pow_iff_pow_dvd, d] at h
    simpa using haus_dvd a h
  · simp only [mem_span_singleton_pow_iff_pow_dvd, d] at h ⊢
    obtain ⟨L, hL⟩ := prec_dvd a (fun n => e.symm (x n)) fun n => by
      rw [← dvd_neg, neg_sub, ← map_sub]; exact h _ _ n.le_succ
    exact ⟨e L, fun n => by rw [← dvd_neg, map_sub, neg_sub, e.symm_apply_apply]; exact hL n⟩

theorem _root_.BreuilKisin.wkR : T.WkR p := fun K _ => by
  have := fin_k K
  let _ : Field (kS K) := (Finite.isField_of_domain (kS K)).toField
  have : CharP (kS K) p := (kS K).subtype.charP (kS K).subtype_injective p
  have : PerfectRing (kS K) p := PerfectRing.ofFiniteOfIsReduced p _
  let f := WittVector.map (p := p) (kS K).subtype
  let e : WittVector p (kS K) ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => WittVector.map_injective _ (kS K).subtype_injective (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  have ep : e p = p := map_natCast _ _
  refine ⟨f.range, range_W K, ?_, ?_, ?_, ?_, ⟨fun a h i => ?_, φA_inj.injOn, fun a h => ?_⟩, ?_⟩
  · exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  · rw [← ep]; exact (MulEquiv.irreducible_iff e).2 (WittVector.irreducible p)
  · rw [← ep]; exact isAdicComplete_span_singleton_of_ringEquiv e _
  · refine Finite.of_surjective (fun x : kS K => Ideal.Quotient.mk _ (e (WittVector.teichmuller p x))) ?_
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨y, rfl⟩ := e.surjective y
    refine ⟨y.coeff 0, Ideal.Quotient.eq.2 ?_⟩
    have : WittVector.teichmuller p (y.coeff 0) - y ∈ span {(p : WittVector p (kS K))} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact WittVector.teichmuller_coeff_zero p _
    rw [mem_span_singleton] at this ⊢
    rw [← map_sub, ← ep]
    exact map_dvd e this
  · exact pow_mem (mem_wittResidue_iff_coeff_mem.1 h i) p
  · exact ⟨Ψ 1 a, fun i => rt_one_mem_kS (h i), by simpa using (Φ_eq 1 _).trans (ΦΨ 1 a)⟩
  · rintro a h b rfl i
    have := rt_one_mem_kS (mem_wittResidue_iff_coeff_mem.1 h (i + 1))
    rw [mul_comm, WittVector.mul_charP_coeff_succ] at this
    have e := tiltRoot_apply_pow 1 (b.coeff i)
    rw [pow_one] at e
    exact e ▸ this
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W Ideal

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem cl_mul {R : Type} [CommRing R] {S : Set R} (h : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {x y : R}
    (hx : x ∈ AddSubgroup.closure S) (hy : y ∈ AddSubgroup.closure S) : x * y ∈ AddSubgroup.closure S := by
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem a b ha hb => exact AddSubgroup.subset_closure (h a ha b hb)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | neg_left _ _ _ _ a => rw [neg_mul]; exact neg_mem a
  | neg_right _ _ _ _ a => rw [mul_neg]; exact neg_mem a

def WittSubring₃ (K : PadicCoeffField p) : Subring (Ainf p) := (WittVector.map (p := p) (kS K).subtype).range
theorem mem_wittSubring_iff {K : PadicCoeffField p} {a} : a ∈ WittSubring₃ K ↔ a ∈ WittResidueFieldSet K := by rw [← range_W]; rfl

variable (A) in
def CoefficientWittSubring (K : PadicCoeffField p) : Subring (BmaxPlusWithCoefficients p A) where
  toAddSubmonoid := (AddSubgroup.closure {y | ∃ a, ∃ w ∈ WittResidueFieldSet K, y = aB A a * iB A w}).toAddSubmonoid
  neg_mem' := fun h => neg_mem (s := AddSubgroup.closure _) h
  one_mem' := AddSubgroup.subset_closure ⟨1, 1, mem_wittSubring_iff.1 (one_mem _), by simp⟩
  mul_mem' := cl_mul (by
    rintro _ ⟨a, w, h, rfl⟩ _ ⟨a', w', h', rfl⟩
    exact ⟨a * a', w * w', mem_wittSubring_iff.1 (mul_mem (mem_wittSubring_iff.2 h) (mem_wittSubring_iff.2 h')), by
      simp only [map_mul]; ring⟩)

variable (A) in
def CoefficientUnramifiedSubring (K : PadicCoeffField p) : Subring (BmaxPlusWithCoefficients p A) where
  carrier := {b | ∃ c : ℕ, (p : BmaxPlusWithCoefficients p A) ^ c * b ∈ CoefficientWittSubring A K}
  mul_mem' := fun {a b} ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c', by convert mul_mem h h' using 1; ring⟩
  add_mem' := fun {a b} ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c', by
    convert add_mem (mul_mem (pow_mem (natCast_mem _ p) c') h) (mul_mem (pow_mem (natCast_mem _ p) c) h')
      using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨c, h⟩ => ⟨c, by rw [mul_neg]; exact neg_mem h⟩
theorem mem_coefficientUnramifiedSubring_iff {K : PadicCoeffField p} {b} : b ∈ CoefficientUnramifiedSubring A K ↔ b ∈ K0 A K := Iff.rfl
theorem mem_KS_of_p_pow_mul_mem {K : PadicCoeffField p} {b} {c : ℕ} (h : (p : BmaxPlusWithCoefficients p A) ^ c * b ∈ CoefficientUnramifiedSubring A K) : b ∈ CoefficientUnramifiedSubring A K :=
  let ⟨c', h⟩ := h; ⟨c' + c, by rwa [pow_add, mul_assoc]⟩
theorem mul_mem_coefficientUnramifiedSubring {K : PadicCoeffField p} (a : A) {w} (h : w ∈ WittResidueFieldSet K) : aB A a * iB A w ∈ CoefficientUnramifiedSubring A K :=
  ⟨0, by rw [pow_zero, one_mul]; exact AddSubgroup.subset_closure ⟨a, w, h, rfl⟩⟩

theorem B_a {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (a) :
    m.B (aB A a) = aB A' (m.x a) := (m.morphism_map_toBmax _).trans (congrArg _ (m.morphism_map_coeff a))
theorem B_i {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (a) :
    m.B (iB A a) = iB A' (m.f a) := (m.morphism_map_toBmax _).trans (congrArg _ (m.morphism_map_ainf a))

theorem map_mem_KS {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') {K : PadicCoeffField p}
    (h : ∀ w ∈ WittResidueFieldSet K, m.f w ∈ WittResidueFieldSet K) {b} (hb : b ∈ CoefficientUnramifiedSubring A K) : m.B b ∈ CoefficientUnramifiedSubring A' K := by
  obtain ⟨c, hb⟩ := hb
  refine mem_KS_of_p_pow_mul_mem (c := c) ?_
  rw [← map_natCast m.B, ← map_pow, ← map_mul]
  refine (AddSubgroup.closure_le (K := ((CoefficientUnramifiedSubring A' K).comap m.B).toAddSubgroup)).2 ?_ hb
  rintro _ ⟨a, w, hw, rfl⟩
  change m.B _ ∈ CoefficientUnramifiedSubring A' K
  rw [map_mul, B_a, B_i]
  exact mul_mem_coefficientUnramifiedSubring _ (h w hw)
theorem map_eq_self_of_mem_KS (m : Mor p A A) {K : PadicCoeffField p} (hx : ∀ a, m.x a = a)
    (h : ∀ w ∈ WittResidueFieldSet K, m.f w = w) {b} (hb : b ∈ CoefficientUnramifiedSubring A K) : m.B b = b := by
  obtain ⟨c, hb⟩ := hb
  refine (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel ?_
  conv_lhs => rw [← map_natCast m.B, ← map_pow, ← map_mul]
  refine (AddSubgroup.closure_le (K := (m.B.eqLocus (RingHom.id _)).toAddSubgroup)).2 ?_ hb
  rintro _ ⟨a, w, hw, rfl⟩
  change m.B _ = _
  rw [map_mul, B_a, B_i, hx, h w hw]; rfl

theorem π_M (z : AmaxWithCoefficients p ℤ_[p]) : ∃ r, (mP p).M z = aM p _ r := by
  obtain ⟨r, w, e⟩ := M_dec' (mP p).M.toAddMonoidHom 0 (by simp) (fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, hj, e⟩ := hn n le_rfl
    have : (mP p).R j ∈ span {(p : AinfWithCoefficients p ℤ_[p])} ^ n := map_mem_pow _ (fun x hx => by
      refine mem_comap.1 ((map_le_iff_le_comap (K := comap (mP p).R _)).2 (fun b hb => ?_) hx)
      rw [mem_comap, mem_comap, Mor.morphism_map_ainf, mem_span_singleton, ← map_natCast (iR p ℤ_[p])]
      refine map_dvd _ ((p_dvd_iff _).2 (pi0_eq (r := 0) (x := c0 b) (kS (p := p) ⊤).zero_mem.1 ?_))
      rw [sub_zero]
      exact ((tilt_dvd_iff_nF_le _ _).1 ((mem_J b).1 hb)).trans_lt (tiltNorm_pFlat₄ (p := p) ▸ norm_p_lt)) hj
    obtain ⟨r, hr⟩ := mem_span_singleton_pow_iff_pow_dvd.1 this
    refine ⟨r, 0, amax_p_pow_mul_cancel (n := n) ?_⟩
    have e2 := congrArg (fun x => (mP p).M (m0 p _ x)) e
    simp only [map_mul, map_pow, map_natCast, m0_a0, Mor.M_alg, hr] at e2
    simpa using e2) z
  exact ⟨r, by simpa using e⟩

theorem padicInt_isFiniteFlatAlgebra : FF p ℤ_[p] := ⟨inferInstance, inferInstance⟩

theorem exists_eq_iR (hF : T.Fn p) (r : AinfWithCoefficients p ℤ_[p]) : ∃ a, r = iR p _ a := by
  obtain ⟨b, hb⟩ := ((hF _ padicInt_isFiniteFlatAlgebra).2 1 (Module.Basis.singleton _ _)).R.2 r
  exact ⟨b 0, by simpa using hb.symm⟩

theorem injective_iB : Function.Injective (iB (p := p) ℤ_[p]) := fun a b h => by
  have := congrArg ιp h
  rw [RingHom.comp_apply, RingHom.comp_apply, ιp_i, ιp_i, ← sub_eq_zero, ← map_sub] at this
  have h2 : ∀ n, xi p ^ n ∣ a - b := fun n => by
    have h3 : ∀ n (x : Ainf p), aD p x = 0 → xi p ^ n ∣ x := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro x hx
        obtain ⟨y, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := x) (hx ▸ dvd_zero _)
        rw [map_mul] at hx
        rw [pow_succ']
        exact mul_dvd_mul_left _ (ih y (eq_zero_of_xB_mul_eq_zero _ hx))
    exact h3 n _ this
  have := A_complete (p := p)
  exact sub_eq_zero.1 (haus_eq (J0 p) fun n => mem_of_dvd _ (h2 n) (pow_mem_pow xi_mem_J n))

theorem mem_coefficientUnramifiedSubring_of_invariant (hF : T.Fn p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {b : B0 p}
    (h : ∀ g ∈ K.fixingSubgroup, gB _ g b = b) : b ∈ CoefficientUnramifiedSubring ℤ_[p] K := by
  obtain ⟨c, z, e⟩ := exists_p_pow_mul_eq_mB b
  obtain ⟨r, hr⟩ := π_M z
  obtain ⟨a, rfl⟩ := exists_eq_iR hF r
  have h1 : ∀ m : Mor p ℤ_[p] ℤ_[p], m.B b = b → m.B ((p : B0 p) ^ c * b) = p ^ c * b := fun m h => by
    rw [map_mul, map_pow, map_natCast, h]
  have h2 := h1 (mP p) (π_inv (K_open K) h)
  have h3 : (p : B0 p) ^ c * b = iB _ a := by rw [← h2, e, Mor.B_alg, hr]; rfl
  refine mem_KS_of_p_pow_mul_mem (c := c) ?_
  rw [h3] at h1 h2 ⊢
  have := mul_mem_coefficientUnramifiedSubring (A := ℤ_[p]) (K := K) 1 (w := a) fun i => ⟨?_, fun g hg => ?_⟩
  · simpa using this
  · rw [B_i] at h2
    rw [← injective_iB h2]
    exact (pi0_spec _).2
  · have := h1 _ (h g hg)
    rw [B_i] at this
    exact congrArg (·.coeff i) (injective_iB this)

theorem frobenius_padicInt_scalar (a) : fB A (zB p A a) = zB p A a := (B_i _ _).trans (congrArg _ (φA.commutes a))

theorem semi_φ {g : Γ p} {b : BmaxPlusWithCoefficients p A} {z} (h : gB A g b = zB p A z * b) (m : ℕ) :
    gB A g ((fB A)^[m] b) = zB p A z * (fB A)^[m] b := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply', σB_φB, ih, map_mul, frobenius_padicInt_scalar]

theorem t_cancel (hA : Coef p A) {d : ℕ} {x y : BmaxPlusWithCoefficients p A} (h : tB p A ^ d * x = tB p A ^ d * y) : x = y :=
  (mul_cancel_left_mem_nonZeroDivisors (pow_mem (PadicHodge.max A hA).t_nzd d)).1 h
theorem chi_unit (g : Γ p) : IsUnit (zB p A (chi g)) := (Units.isUnit _).map _

theorem exists_eq_t_pow_mul_of_semiInvariant (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (d : ℕ) {b : B0 p}
    (h : ∀ g ∈ K.fixingSubgroup, gB _ g b = zB p _ (chi g) ^ d * b) :
    ∃ b' ∈ CoefficientUnramifiedSubring ℤ_[p] K, b = tB p _ ^ d * b' := by
  obtain ⟨b', rfl⟩ := (hR _ coef_padicInt₂).tcrit d b fun m => by
    rw [← coe_bmaxToDeRham_eq_iota coef_padicInt₂, ← dvd_ι]
    refine (pow_dvd_pow_of_dvd Z.associated_tBdRPlus_xi.symm.dvd d).trans (tate_dvd (K_open K) d d _ (fun g hg => ?_) d le_rfl
      (.inl le_rfl))
    rw [← ιp_σ, semi_φ (by rw [map_pow]; exact h g hg), map_mul, ιp_z, map_pow, map_pow, cyclotomicCharacter_val_eq_algebraMap, sub_self]
    exact dvd_zero _
  refine ⟨b', mem_coefficientUnramifiedSubring_of_invariant hF fun g hg => t_cancel coef_padicInt₂ (d := d) (((chi_unit g).pow d).mul_left_cancel ?_), rfl⟩
  rw [← h g hg, map_mul, map_pow, W.σ_t, mul_pow, mul_assoc]
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

section mat
variable {R : Type} [CommRing R] {n d d' : ℕ} {t : R}
theorem smul_cancel (ht : t ∈ nonZeroDivisors R) {X Y : Matrix (Fin d) (Fin d') R} (h : t • X = t • Y) :
    X = Y := Matrix.ext fun i j =>
  (mul_cancel_left_mem_nonZeroDivisors ht).1 (congrFun (congrFun h i) j)
theorem left_cancel (ht : t ∈ nonZeroDivisors R) {P Q : Matrix (Fin n) (Fin n) R} (h : P * Q = t • 1)
    {X Y : Matrix (Fin n) (Fin d) R} (e : P * X = P * Y) : X = Y := by
  have h1 := congrArg det h
  rw [det_mul, det_smul, det_one, mul_one] at h1
  have h2 : P.det ∈ nonZeroDivisors R := (mul_mem_nonZeroDivisors.1 (h1 ▸ pow_mem ht _)).1
  refine smul_cancel h2 ?_
  have := congrArg (adjugate P * ·) e
  simpa only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] using this
theorem swap (ht : t ∈ nonZeroDivisors R) {P Q : Matrix (Fin n) (Fin n) R} (h : P * Q = t • 1) :
    Q * P = t • 1 := left_cancel ht h (by rw [← Matrix.mul_assoc, h]; simp)
theorem quot_semi (ht : t ∈ nonZeroDivisors R) (g : R →+* R) {P Q ρ : Matrix (Fin n) (Fin n) R}
    (h : P * Q = t • 1) {P' : Matrix (Fin n) (Fin d) R} {u b : R} (hg : g t = u * t)
    (h1 : ρ * P.map g = P) (h2 : ρ * P'.map g = b • P') : (Q * P').map g = (u * b) • (Q * P') := by
  have h3 := congrArg (fun X => ρ * X.map g) h
  simp only [Matrix.map_mul, ← Matrix.mul_assoc, h1, Matrix.map_smul' _ _ _ (map_mul g),
    Matrix.map_one g (map_zero _) (map_one _), hg] at h3
  have h4 : Q.map g = u • (Q * ρ) := left_cancel ht h (by
    rw [h3, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, h]; simp [smul_smul])
  rw [Matrix.map_mul, h4, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, smul_smul]
end mat

abbrev periodRingBaseChange₂ (A : Type) [CommRing A] [Algebra ℤ_[p] A] : B0 p →+* BmaxPlusWithCoefficients p A := (mx (Algebra.ofId ℤ_[p] A)).B
theorem baseChange_padicInt_scalar {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (a) :
    (mx x).B (zB p A a) = zB p A' a := B_i _ _
theorem t_pow_mem_nonZeroDivisors₂ (hA : Coef p A) (d : ℕ) : tB p A ^ d ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A) := pow_mem (PadicHodge.max A hA).t_nzd d
theorem galois_t_pow (g : Γ p) (d : ℕ) : gB A g (tB p A ^ d) = zB p A (chi g) ^ d * tB p A ^ d := by
  rw [map_pow, W.σ_t, mul_pow]

theorem semi_A (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hA : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (d : ℕ)
    {b : BmaxPlusWithCoefficients p A} (h : ∀ g ∈ K.fixingSubgroup, gB A g b = zB p _ (chi g) ^ d * b) :
    ∃ b' ∈ CoefficientUnramifiedSubring A K, b = tB p _ ^ d * b' := by
  have := hA.1; have := hA.2
  have bij := ((hF A hA).2 _ (Module.finBasis ℤ_[p] A)).B
  obtain ⟨c, rfl⟩ := bij.2 b
  have : ∀ i, ∃ b' ∈ CoefficientUnramifiedSubring ℤ_[p] K, c i = tB p _ ^ d * b' := fun i => exists_eq_t_pow_mul_of_semiInvariant hR hF d fun g hg => by
    have := bij.1 (a₁ := fun i => gB _ g (c i)) (a₂ := fun i => zB p _ (chi g) ^ d * c i) (by
      have := h g hg
      simp only [map_sum, map_mul, σ_a, RingHom.comp_apply, Finset.mul_sum] at this
      simp only [map_mul, map_pow, baseChange_padicInt_scalar, coeffMap_galois_comm, RingHom.comp_apply, this]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    exact congrFun this i
  choose c' h1 h2 using this
  refine ⟨∑ i, aB A (Module.finBasis ℤ_[p] A i) * periodRingBaseChange₂ A (c' i), sum_mem fun i _ => mul_mem ?_ ?_, ?_⟩
  · simpa using mul_mem_coefficientUnramifiedSubring (K := K) (Module.finBasis ℤ_[p] A i) (mem_wittSubring_iff.1 (one_mem _))
  · exact map_mem_KS _ (fun _ h => h) (h1 i)
  · simp only [h2, map_mul, map_pow, coeffMap_period_t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem frobenius_mem_wittResidue {K : PadicCoeffField p} (w) (h : w ∈ WittResidueFieldSet K) : φA w ∈ WittResidueFieldSet K := fun i => pow_mem (mem_wittResidue_iff_coeff_mem.1 h i) p
theorem galois_fixes_coefficientUnramifiedSubring {K : PadicCoeffField p} {b} (hb : b ∈ CoefficientUnramifiedSubring A K) {g} (hg : g ∈ K.fixingSubgroup) : gB A g b = b :=
  map_eq_self_of_mem_KS _ (fun _ => rfl) (fun _ h => WittVector.ext fun i => (h i).2 g hg) hb

theorem gD_rD_aR₂ (g : Γ p) (a) : gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a) :=
  (gD_rD_eq_rD_galois g _).trans (congrArg _ (Mor.morphism_map_coeff _ a))

theorem exists_eq_of_invariant_BdR {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {x : BdRPlus p}
    (h : ∀ g ∈ H, σDp g x = x) : ∃ a, (∀ g ∈ H, g a = a) ∧ x = fD p a := by
  obtain ⟨a, ha⟩ := W.D_inv ho (dD p x) fun g hg => by rw [sD_d, h g hg]
  obtain rfl : x = fD p a := dD_injective ha
  exact ⟨a, fun g hg => (fD p).injective (by rw [← galois_algClosureToBdRPlus, h g hg]), rfl⟩

theorem exists_smul_eq_mul_coefficientUnramified (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hA : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K]
    {n d c : ℕ} {ρ : Γ p → GL (Fin n) A} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    {P' : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)} {u : BmaxPlusWithCoefficients p A} (hu : IsUnit u) (hu' : u ∈ CoefficientUnramifiedSubring A K)
    (h1 : Inv K.fixingSubgroup ρ P) (h : P * Q = (u * tB p A ^ c) • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : Inv K.fixingSubgroup ρ P') :
    ∃ a : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A), (∀ i j, a i j ∈ CoefficientUnramifiedSubring A K) ∧ u • P' = P * a := by
  have hC := (hF A hA).1
  have nz : u * tB p A ^ c ∈ nonZeroDivisors _ := mul_mem hu.mem_nonZeroDivisors (t_pow_mem_nonZeroDivisors₂ hC c)
  have : ∀ i j, ∃ b' ∈ CoefficientUnramifiedSubring A K, (Q * P') i j = tB p _ ^ c * b' := fun i j => semi_A hR hF hA c fun g hg => by
    have := quot_semi nz (gB A g) h (u := zB p A (chi g) ^ c) (b := 1)
      (by rw [map_mul, galois_t_pow, galois_fixes_coefficientUnramifiedSubring hu' hg]; ring) (h1 g hg) (by rw [one_smul]; exact h2 g hg)
    rw [mul_one] at this
    exact congrFun (congrFun this i) j
  choose a a1 a2 using this
  refine ⟨Matrix.of a, a1, smul_cancel (t_pow_mem_nonZeroDivisors₂ hC c) ?_⟩
  have : Q * P' = tB p A ^ c • Matrix.of a := Matrix.ext a2
  rw [← Matrix.mul_smul, ← this, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]

theorem frobenius_coefficient (a) : fB (p := p) A (aB A a) = aB A a := B_a _ _
theorem Inv_φ {H : Subgroup (Γ p)} {n d : ℕ} {ρ : Γ p → GL (Fin n) A} {P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)}
    (h : Inv H ρ P) : Inv H ρ (P.map (fB A)) := fun g hg => by
  conv_rhs => rw [← h g hg, Matrix.map_mul]
  congr 1
  · exact Matrix.ext fun _ _ => (frobenius_coefficient _).symm
  · exact Matrix.ext fun _ _ => σB_φB _ _

theorem _root_.BreuilKisin.iv (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) : T.PeriodRingInvariantsAll p := fun A _ _ K hA _ =>
  { B := fun d b h => semi_A hR hF hA d h
    fix := fun b hb => ⟨map_eq_self_of_mem_KS _ (by rw [mπ, dif_pos pi_J]; exact fun _ => rfl) (fun w h => by
        rw [mπ, dif_pos pi_J]
        exact WittVector.ext fun i => pi0_eq (h i).1 (by rw [sub_self, tiltNorm_zero]; exact one_pos)) hb,
      map_mem_KS _ frobenius_mem_wittResidue hb, fun _ hg => galois_fixes_coefficientUnramifiedSubring hb hg⟩
    D := fun y h => by
      have := hA.1; have := hA.2
      have bij := ((hF A hA).2 _ (Module.finBasis ℤ_[p] A)).D
      obtain ⟨c, rfl⟩ := bij.2 y
      refine sum_mem fun i _ => AddSubgroup.subset_closure ?_
      obtain ⟨a, h1, h2⟩ := exists_eq_of_invariant_BdR (K_open K) (x := c i) fun g hg => by
        have := bij.1 (a₁ := fun i => σDp g (c i)) (a₂ := c) (by
          simpa only [map_sum, map_mul, gD_rD_aR₂, jσ] using h g hg)
        exact congrFun this i
      exact ⟨_, a, fix_mem h1, by rw [h2, coe_algClosureToBdRPlus]⟩
    phi := fun n c ρ P Q h1 h => by
      have hC := (hF A hA).1
      have h' : P.map (fB A) * Q.map (fB A) = ((p : BmaxPlusWithCoefficients p A) ^ c * tB p A ^ c) • (1 : Matrix _ _ _) := by
        rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_one _ (map_zero _) (map_one _), map_pow, t_phi, mul_pow]
      obtain ⟨a, a1, a2⟩ := exists_smul_eq_mul_coefficientUnramified hR hF hA isUnit_one (one_mem _) h1 (by rw [one_mul, h]) (Inv_φ h1)
      obtain ⟨b, b1, b2⟩ := exists_smul_eq_mul_coefficientUnramified hR hF hA (isUnit_p_bmaxPlusWithCoefficients.pow c) (pow_mem (natCast_mem _ p) c) (Inv_φ h1) h' h1
      obtain ⟨u, hu⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow c
      rw [one_smul] at a2
      have e : a * (u⁻¹.val • b) = 1 := left_cancel (t_pow_mem_nonZeroDivisors₂ hC c) h (by
        rw [← Matrix.mul_assoc, ← a2, Matrix.mul_smul, ← b2, smul_smul, ← hu]; simp)
      refine ⟨⟨a, u⁻¹.val • b, e, mul_eq_one_comm.1 e⟩, a2, fun i j => ⟨a1 i j, mem_KS_of_p_pow_mul_mem (c := c) ?_⟩⟩
      change _ * (u⁻¹.val * b i j) ∈ _
      rw [← hu, Units.mul_inv_cancel_left]
      exact b1 i j }
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

set_option linter.unusedSectionVars false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ext_loc {M B Y : Type} [CommRing M] [CommRing B] [CommRing Y] (f : M →+* B)
    (hf : Function.Injective f) (hs : ∀ b, ∃ (n : ℕ) (m : M), (p : B) ^ n * b = f m) (hp : IsUnit (p : Y))
    (l : M →+ Y) : ∃ L : B →+ Y, ∀ m, L (f m) = l m := by
  have lp : ∀ (n : ℕ) m, l ((p : M) ^ n * m) = (p : Y) ^ n * l m := fun n m => by
    have := map_nsmul l (p ^ n) m
    simpa using this
  have : ∀ b, ∃ y, ∀ (n : ℕ) m, (p : B) ^ n * b = f m → (p : Y) ^ n * y = l m := fun b => by
    obtain ⟨n, m, e⟩ := hs b
    obtain ⟨u, hu⟩ := (hp.pow n).exists_right_inv
    refine ⟨u * l m, fun n' m' e' => (hp.pow n).mul_left_cancel ?_⟩
    have : (p : M) ^ n' * m = p ^ n * m' := hf (by simp only [map_mul, map_pow, map_natCast, ← e, ← e']; ring)
    rw [← lp, ← this, lp]
    linear_combination (p : Y) ^ n' * l m * hu
  choose L hL using this
  refine ⟨AddMonoidHom.mk' L fun a b => ?_, fun m => by simpa using hL (f m) 0 m (by simp)⟩
  obtain ⟨n, m, e⟩ := hs a
  obtain ⟨n', m', e'⟩ := hs b
  refine (hp.pow (n + n')).mul_left_cancel ?_
  rw [hL (a + b) (n + n') (p ^ n' * m + p ^ n * m') (by
    simp only [map_add, map_mul, map_pow, map_natCast, ← e, ← e']; ring), map_add, lp, lp, ← hL a n m e,
    ← hL b n' m' e']
  ring
theorem nat_lin {B Y : Type} [CommRing B] [CommRing Y] (L : B →+ Y) (n : ℕ) (b : B) :
    L ((p : B) ^ n * b) = (p : Y) ^ n * L b := by simpa using map_nsmul L (p ^ n) b

theorem exists_addMonoidHom_extension_by_continuity {P A X : Type} [AddCommGroup P] [CommRing A] [CommRing X] [IsAdicComplete (span {(p : X)}) X]
    (g : P →+ A) (g' : P →+ X) (hd : ∀ k a, ∃ f, (p : A) ^ k ∣ a - g f)
    (h : ∀ k f, (p : A) ^ k ∣ g f → (p : X) ^ k ∣ g' f) :
    ∃ s : A →+ X, ∀ k a f, (p : A) ^ k ∣ a - g f → (p : X) ^ k ∣ s a - g' f := by
  have c : ∀ {n s r r'}, (p : A) ^ n ∣ s - g r → (p : A) ^ n ∣ s - g r' → (p : X) ^ n ∣ g' r' - g' r :=
    fun a b => by
      rw [← map_sub]
      refine h _ _ ?_
      simpa using dvd_sub a b
  have : ∀ s, ∃ t, ∀ n r, (p : A) ^ n ∣ s - g r → (p : X) ^ n ∣ t - g' r := fun s => by
    choose r hr using fun k => hd k s
    obtain ⟨t, ht⟩ := prec_dvd (p : X) (fun n => g' (r n)) fun n =>
      c (hr n) ((pow_dvd_pow _ n.le_succ).trans (hr (n + 1)))
    exact ⟨t, fun n r' e => by simpa using dvd_add (ht n) (c e (hr n))⟩
  choose G hG using this
  refine ⟨AddMonoidHom.mk' G fun a b => sub_eq_zero.1 (haus_dvd (p : X) fun n => ?_), fun n s r => hG s n r⟩
  obtain ⟨x, hx⟩ := hd n a
  obtain ⟨y, hy⟩ := hd n b
  have := hG (a + b) n (x + y) (by rw [map_add, add_sub_add_comm]; exact dvd_add hx hy)
  have := dvd_sub this (dvd_add (hG a n x hx) (hG b n y hy))
  rw [map_add] at this
  convert this using 1; ring

theorem avg (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    ∃ (m : ℕ) (w w' : Fin m → F), ∑ k, w k * w' k = 1 ∧ ∀ (X Y : Type) [CommRing X] [CommRing Y]
      (α : F →+* X) (β : F →+* Y) (l : X →+ Y),
      (∀ q x, l (α (algebraMap ℚ_[p] F q) * x) = β (algebraMap ℚ_[p] F q) * l x) → ∀ a x,
      ∑ k, β (w k) * l (α (w' k) * (α a * x)) = β a * ∑ k, β (w k) * l (α (w' k) * x) := by
  obtain ⟨t, h1, h2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := ℚ_[p]) (S := F)).1
    (Algebra.FormallyUnramified.of_isSeparable _ _)
  obtain ⟨m, w, w', rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  refine ⟨m, w, w', by simpa using h2, fun X Y _ _ α β l hl a x => ?_⟩
  let Φ : F →+ F →+ Y := AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => β u * l (α v * x))
    fun _ _ => by simp [add_mul, mul_add]) fun _ _ => by ext; simp [add_mul]
  have := congrArg (TensorProduct.liftAddHom (R := ℚ_[p]) Φ fun r u v => by
    simp only [Φ, AddMonoidHom.mk'_apply, Algebra.smul_def, map_mul, mul_assoc, hl]; ring) (h1 a)
  simp only [sub_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sub, map_sum,
    TensorProduct.liftAddHom_tmul, map_zero, Φ, AddMonoidHom.mk'_apply, one_mul, map_mul, Finset.sum_sub_distrib] at this
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) ((sub_eq_zero.1 this).trans
    (Finset.sum_congr rfl fun k _ => ?_))
  · rw [mul_comm (α a) (α (w' k)), mul_assoc]
  · ring

theorem fg {L : Type} [AddCommGroup L] [Module ℤ_[p] L] (tf : ∀ x : L, (p : ℤ_[p]) • x = 0 → x = 0)
    (sep : ∀ x : L, (∀ k, ∃ y, x = (p : ℤ_[p]) ^ k • y) → x = 0) (r : ℕ)
    (hr : ∀ (d : ℕ) (v : Fin d → L), LinearIndependent ℤ_[p] v → d ≤ r) :
    ∃ (d : ℕ) (v : Fin d → L), ∀ x, ∃ a : Fin d → ℤ_[p], x = ∑ i, a i • v i := by
  classical
  let Q : ℕ → Prop := fun d => ∃ v : Fin d → L, ∀ (a : Fin d → ℤ_[p]) y,
    ∑ i, a i • v i = (p : ℤ_[p]) • y → ∀ i, (p : ℤ_[p]) ∣ a i
  have hz := padicInt_isAdicComplete_span_p (p := p)
  have hQ : ∀ d, Q d → d ≤ r := by
    rintro d ⟨v, hv⟩
    refine hr d v (Fintype.linearIndependent_iff.2 fun a ha i => haus_dvd (p : ℤ_[p]) fun k => ?_)
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      choose b hb using hv a 0 (by rw [ha, smul_zero])
      rw [hb, pow_succ']
      refine mul_dvd_mul_left _ (ih b (tf _ ?_))
      rw [← ha, Finset.smul_sum]; simp only [hb, mul_smul]
  obtain ⟨d, ⟨v, hv⟩, hn⟩ : ∃ d, Q d ∧ ¬ Q (d + 1) := ⟨Nat.findGreatest Q r,
    Nat.findGreatest_spec (Nat.zero_le r) ⟨Fin.elim0, fun _ _ _ i => i.elim0⟩, fun h => by
    have := Nat.le_findGreatest (hQ _ h) h
    omega⟩
  have step : ∀ x, ∃ (a : Fin d → ℤ_[p]) (y : L), x = ∑ i, a i • v i + (p : ℤ_[p]) • y := fun x => by
    by_contra! hx
    refine hn ⟨Fin.cons x v, fun a y e => ?_⟩
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.cons_zero, Fin.cons_succ] at e
    have h0 : (p : ℤ_[p]) ∣ a 0 := by
      by_contra h0
      obtain ⟨u, hu⟩ : IsUnit (a 0) := by
        rwa [← mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, not_not] at h0
      refine hx (fun i => -(u⁻¹.val * a i.succ)) (u⁻¹.val • y) ?_
      have : x = u⁻¹.val • (a 0 • x) := by rw [← hu, smul_smul]; simp
      rw [this, eq_sub_of_add_eq e, smul_sub, smul_comm, Finset.smul_sum]
      simp [mul_smul]; abel
    obtain ⟨c, hc⟩ := h0
    refine Fin.cases ⟨c, hc⟩ (hv (fun i => a i.succ) (y - c • x) ?_)
    rw [smul_sub, ← e, hc, mul_smul]; abel
  refine ⟨d, v, fun x => ?_⟩
  choose A Y hA using step
  have e : ∀ k, x = ∑ i, (∑ j ∈ Finset.range k, (p : ℤ_[p]) ^ j * A (Y^[j] x) i) • v i +
      (p : ℤ_[p]) ^ k • Y^[k] x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      conv_lhs => rw [ih, hA (Y^[k] x)]
      simp only [Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum,
        mul_smul, pow_succ, add_assoc]
  choose a ha using fun i => sum_lim (p : ℤ_[p]) fun j => A (Y^[j] x) i
  refine ⟨a, sub_eq_zero.1 (sep _ fun k => ?_)⟩
  choose c hc using fun i => ha i k
  refine ⟨Y^[k] x - ∑ i, c i • v i, ?_⟩
  conv_lhs => rw [e k]
  simp only [hc, add_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul]
  abel

theorem indep {K Λ V G ι : Type} [Field K] [CommRing Λ] [IsDomain Λ] [Algebra K Λ] [AddCommGroup V]
    [Module Λ V] [Module K V] [IsScalarTower K Λ V] [Module.IsTorsionFree Λ V] (σ : G → Λ →+* Λ) (τ : G → V →+ V)
    (hτ : ∀ g c v, τ g (c • v) = σ g c • τ g v)
    (hK : ∀ a b : Λ, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ κ : K, a = κ • b)
    (m : ι → V) (hm : ∀ g l, τ g (m l) = m l) (h : LinearIndependent K m) : LinearIndependent Λ m := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro c e l₀ hl
  by_contra h0
  have key : ∀ g, ∀ l ∈ s, σ g (c l) * c l₀ = c l * σ g (c l₀) := fun g l hl' => by
    by_cases h1 : l = l₀
    · rw [h1, mul_comm]
    have e2 := congrArg (τ g) e
    simp only [map_sum, hτ, hm, map_zero] at e2
    refine sub_eq_zero.1 (ih (s.erase l₀) (Finset.erase_ssubset hl)
      (fun l => σ g (c l) * c l₀ - c l * σ g (c l₀)) ?_ l (Finset.mem_erase.2 ⟨h1, hl'⟩))
    rw [Finset.sum_erase _ (by simp [mul_comm])]
    simp only [sub_smul, Finset.sum_sub_distrib, mul_comm _ (c l₀), mul_comm _ (σ g (c l₀)), mul_smul,
      ← Finset.smul_sum, e, e2, smul_zero, sub_zero]
  choose! κ hκ using fun l hl => hK (c l) (c l₀) h0 fun g => key g l hl
  have e3 : c l₀ • ∑ l ∈ s, κ l • m l = 0 := by
    rw [← e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [hκ l hl, smul_assoc, smul_comm]
  have := h s κ ((smul_eq_zero.1 e3).resolve_left h0) l₀ hl
  exact h0 (by rw [hκ l₀ hl, this, zero_smul])

def DvdMatrix {R m n : Type} [CommRing R] (c : R) (X : Matrix m n R) : Prop := ∀ i j, c ∣ X i j
namespace DvdMatrix
variable {R S m n o : Type} [CommRing R] [CommRing S] {c : R} {X Y : Matrix m n R}
theorem add (h : DvdMatrix c X) (h' : DvdMatrix c Y) : DvdMatrix c (X + Y) := fun i j => dvd_add (h i j) (h' i j)
theorem sub (h : DvdMatrix c X) (h' : DvdMatrix c Y) : DvdMatrix c (X - Y) := fun i j => dvd_sub (h i j) (h' i j)
theorem mul_l [Fintype m] (h : DvdMatrix c X) (Z : Matrix o m R) : DvdMatrix c (Z * X) :=
  fun _ j => Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem mul_r [Fintype n] (h : DvdMatrix c X) (Z : Matrix n o R) : DvdMatrix c (X * Z) :=
  fun i _ => Finset.dvd_sum fun k _ => (h i k).mul_right _
theorem smul (h : DvdMatrix c X) (a : R) : DvdMatrix c (a • X) := fun i j => (h i j).mul_left a
theorem map {k : ℕ} (h : DvdMatrix ((p : R) ^ k) X) (f : R →+* S) : DvdMatrix ((p : S) ^ k) (X.map f) :=
  fun i j => by simpa using map_dvd f (h i j)
theorem sum {ι : Type} {s : Finset ι} {F : ι → Matrix m n R} (h : ∀ i ∈ s, DvdMatrix c (F i)) :
    DvdMatrix c (∑ i ∈ s, F i) := fun i j => by
  rw [Matrix.sum_apply]; exact Finset.dvd_sum fun k hk => h k hk i j
theorem ex (h : DvdMatrix c X) : ∃ Z, X = c • Z := by
  choose Z hZ using h
  exact ⟨Matrix.of Z, by ext i j; simp [hZ]⟩
theorem of_smul (Z : Matrix m n R) : DvdMatrix c (c • Z) := fun _ _ => dvd_mul_right _ _
end DvdMatrix
end
end BreuilKisin.LimitsOfData
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coord' {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) :
    ∃ (I : Type) (e : I → A) (l : I → A →ₗ[ℤ_[p]] ℤ_[p]), ∀ a k, ∃ F : Finset I,
      (∀ j ∉ F, (p : ℤ_[p]) ^ k ∣ l j a) ∧ ∀ F' ⊇ F, (p : A) ^ k ∣ a - ∑ j ∈ F', algebraMap _ _ (l j a) * e j := by
  classical
  obtain ⟨I, e, l, h1, h2⟩ := ex_coord hA
  refine ⟨I, e, l, fun a k => ?_⟩
  obtain ⟨f, c, hc⟩ := h2 k a
  have h3 : ∀ j, l j a = f j + p ^ k * l j c := fun j => by
    have : (p : A) ^ k * c = ((p : ℤ_[p]) ^ k) • c := by simp [Algebra.smul_def]
    rw [sub_eq_iff_eq_add'.1 hc, map_add, this, map_smul, Finsupp.linearCombination_apply, map_finsuppSum]
    simp [h1, Finsupp.sum]
    intro h; exact h.symm
  refine ⟨f.support, fun j hj => ⟨l j c, by rw [h3, Finsupp.notMem_support_iff.1 hj, zero_add]⟩,
    fun F' hF => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hF _ (by simp)] at hc
  refine ⟨c - ∑ j ∈ F', algebraMap _ _ (l j c) * e j, ?_⟩
  simp only [h3, map_add, map_mul, map_pow, map_natCast, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, Algebra.smul_def] at hc ⊢
  linear_combination hc

variable (p) in
abbrev M0' : Type := AmaxWithCoefficients p ℤ_[p]
def zM : ℤ_[p] →+* M0' p := (aM p _).comp (aR p _)
theorem periodMap_padicInt_eq (a : ℤ_[p]) : mB p _ (zM a) = aB ℤ_[p] a := rfl
theorem aB_z (a : ℤ_[p]) : aB ℤ_[p] a = W.zB p ℤ_[p] a := congrArg (rB p _) ((coord _ coef_padicInt₂).alg a)
theorem ι_aB (a : ℤ_[p]) : ιp (aB ℤ_[p] a) = fD p (algebraMap _ _ a) := by rw [aB_z, ιp_z]
theorem g_aB (g : Γ p) (a : ℤ_[p]) : gB _ g (aB ℤ_[p] a) = aB _ a := by rw [aB_z, W.σ_z]
abbrev gM (g : Γ p) : M0' p →+* M0' p := (mσ _ g).M
theorem galois_mB (g : Γ p) (m) : gB _ g (mB p _ m) = mB p _ (gM g m) := Mor.B_alg _ _
theorem galois_zM (g : Γ p) (a) : gM g (zM a) = zM a := amax_to_bmaxPlus_injective (by rw [← galois_mB, periodMap_padicInt_eq, g_aB])

theorem ratio {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (a b : BdRPlus p) (hb : b ≠ 0)
    (h : ∀ g ∈ K.fixingSubgroup, σDp g a * b = a * σDp g b) : ∃ κ ∈ K, a = fD p κ * b := by
  obtain ⟨u, hu⟩ : IsUnit (W.dD p b) := by
    obtain ⟨n, v, rfl⟩ := D_fac hb
    rw [map_mul, map_pow]; exact (W.isUnit_dD_xB.pow n).mul (v.isUnit.map _)
  have hx : ∀ g ∈ K.fixingSubgroup, σD g (W.dD p a * u⁻¹.val) = W.dD p a * u⁻¹.val := fun g hg => by
    have h1 := congrArg (W.dD p) (h g hg)
    simp only [map_mul, ← W.sD_d, ← hu] at h1
    have h2 : σD g u.val * σD g u⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h3 := u.mul_inv
    rw [map_mul]
    linear_combination (σD g u⁻¹.val * u⁻¹.val) * h1 - σD g (W.dD p a) * σD g u⁻¹.val * h3 +
      W.dD p a * u⁻¹.val * h2
  obtain ⟨κ, hκ⟩ := W.D_inv K.fixingSubgroup_isOpen _ hx
  refine ⟨κ, ?_, W.dD_injective ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro g hg
    have := hx g hg
    rw [hκ, W.fZ_σ] at this
    exact (W.fZ p).toRingHom.injective this
  · rw [map_mul, ← hu]; change _ = W.fZ p κ * _
    rw [← hκ, Units.inv_mul_cancel_right]

theorem ex_F (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ (F : PadicCoeffField p) (β : F →+* B0 p), FiniteDimensional ℚ_[p] F ∧
    (∀ q, β (algebraMap ℚ_[p] F q) = padicToBmaxPlus q) ∧
    ∀ b, (∀ g ∈ K.fixingSubgroup, gB _ g b = b) ↔ ∃ a, b = β a := by
  let S : Subalgebra ℚ_[p] (Qp p) :=
    { carrier := {a | a ∈ K ∧ ∃ b, ιp b = fD p a}
      mul_mem' := fun ⟨a, x, hx⟩ ⟨b, y, hy⟩ => ⟨mul_mem a b, x * y, by simp [hx, hy]⟩
      add_mem' := fun ⟨a, x, hx⟩ ⟨b, y, hy⟩ => ⟨add_mem a b, x + y, by simp [hx, hy]⟩
      algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, padicToBmaxPlus q, by rw [ιp_q, algClosureToBdRPlus_padic]⟩ }
  let F : PadicCoeffField p := S.toIntermediateField fun x hx =>
    S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  have le : F ≤ K := fun _ h => h.1
  choose β hβ using fun a : F => a.2.2
  refine ⟨F, ⟨⟨⟨β, ιp_inj (by simp [hβ])⟩, fun a b => ιp_inj (by simp [hβ])⟩, ιp_inj (by simp [hβ]),
    fun a b => ιp_inj (by simp [hβ])⟩, FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion_injective le), fun q => ιp_inj ((hβ _).trans ?_), fun b => ⟨fun h => ?_, ?_⟩⟩
  · rw [ιp_q, ← algClosureToBdRPlus_padic]; rfl
  · obtain ⟨κ, h1, h2⟩ := ratio (K := K) (ιp b) 1 one_ne_zero fun g hg => by
      rw [← ιp_σ, h g hg, map_one]
    rw [mul_one] at h2
    exact ⟨⟨κ, h1, b, h2⟩, ιp_inj (h2.trans (hβ ⟨κ, h1, b, h2⟩).symm)⟩
  · rintro ⟨a, rfl⟩ g hg
    refine ιp_inj ((ιp_σ g _).trans ?_)
    change σDp g (ιp (β a)) = ιp (β a)
    rw [hβ, galois_algClosureToBdRPlus, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ a.2.1]

theorem q_lin {X Y : Type} [CommRing X] [CommRing Y] (α : ℚ_[p] →+* X) (β : ℚ_[p] →+* Y) (l : X →+ Y)
    (h : ∀ (z : ℤ_[p]) x, l (α z * x) = β z * l x) (q : ℚ_[p]) (x) : l (α q * x) = β q * l x := by
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) q
  have hb : IsUnit (β (b : ℤ_[p])) := (IsLocalization.map_units ℚ_[p] b).map β
  refine hb.mul_left_cancel ?_
  change q * ((b : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) at e
  rw [← h, ← mul_assoc, ← map_mul, mul_comm _ q, e, h, ← mul_assoc, ← map_mul, mul_comm _ q, e]

theorem den {ι : Type} [Fintype ι] (b : ι → B0 p) : ∃ (c : ℕ) (u : ι → M0' p), ∀ i, (p : B0 p) ^ c * b i = mB p _ (u i) := by
  choose n z h using fun i => exists_p_pow_mul_eq_mB (b i)
  refine ⟨Finset.univ.sup n, fun i => p ^ (Finset.univ.sup n - n i) * z i, fun i => ?_⟩
  rw [map_mul, ← h, map_pow, map_natCast, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]

theorem funs (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ (c : ℕ) (I : Type) (e : I → M0' p)
    (μ : I → B0 p →+ B0 p) (ν : I → M0' p → M0' p),
    (∀ j a b, (∀ g ∈ K.fixingSubgroup, gB _ g a = a) → μ j (a * b) = a * μ j b) ∧
    (∀ j b, ∀ g ∈ K.fixingSubgroup, gB _ g (μ j b) = μ j b) ∧ (∀ j m, μ j (mB p _ m) = mB p _ (ν j m)) ∧
    ∀ m k, ∃ F : Finset I, (∀ j ∉ F, (p : M0' p) ^ k ∣ ν j m) ∧
      ∀ F' ⊇ F, (p : M0' p) ^ k ∣ p ^ c * m - ∑ j ∈ F', ν j m * e j := by
  classical
  letI : Algebra ℤ_[p] (M0' p) := zM.toAlgebra
  obtain ⟨I, e, l, hl⟩ := coord' (p := p) (A := M0' p) ⟨amax_eq_zero_of_p_mul_eq_zero₃, isAdicComplete_MA_span_p⟩
  obtain ⟨F, β, _, hq, hβ⟩ := ex_F K
  obtain ⟨m, w, w', h1, h2⟩ := avg (p := p) F
  choose L hL using fun j => ext_loc (p := p) (mB p ℤ_[p]) amax_to_bmaxPlus_injective exists_p_pow_mul_eq_mB (isUnit_p_bmaxPlusWithCoefficients (A := ℤ_[p]))
    ((aB ℤ_[p]).toAddMonoidHom.comp (l j).toAddMonoidHom)
  replace hL : ∀ j m, L j (mB p _ m) = aB _ (l j m) := hL
  have Lz : ∀ j (z : ℤ_[p]) x, L j (padicToBmaxPlus z * x) = padicToBmaxPlus z * L j x := fun j z x => by
    obtain ⟨n, y, hy⟩ := exists_p_pow_mul_eq_mB x
    refine (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_left_cancel ?_
    rw [← nat_lin, mul_left_comm, mul_left_comm _ (padicToBmaxPlus _), ← nat_lin, hy, hL, qB_coe_eq_zB, ← aB_z, ← periodMap_padicInt_eq, ← map_mul, hL,
      show zM z * y = z • y from rfl, map_smul, smul_eq_mul, map_mul, periodMap_padicInt_eq]
  have Li : ∀ j x g, gB _ g (L j x) = L j x := fun j x g => by
    obtain ⟨n, y, hy⟩ := exists_p_pow_mul_eq_mB x
    refine (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_left_cancel ?_
    have := g_aB g (l j y)
    rw [← hL, ← hy, nat_lin, map_mul, map_pow, map_natCast] at this
    exact this
  obtain ⟨c, u, hu⟩ := den (fun k => β (w k))
  obtain ⟨c', u', hu'⟩ := den (fun k => β (w' k))
  have hs : ∑ k, u k * u' k = p ^ (c + c') := amax_to_bmaxPlus_injective (by
    have := congrArg β h1
    simp only [map_sum, map_mul, map_one] at this
    simp only [map_sum, map_mul, ← hu, ← hu', map_pow, map_natCast]
    rw [← mul_one (_ ^ (c + c')), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  let μ : I → B0 p →+ B0 p := fun j => AddMonoidHom.mk'
    (fun x => p ^ (c + c') * ∑ k, β (w k) * L j (β (w' k) * x)) fun a b => by
      simp [mul_add, Finset.sum_add_distrib]
  refine ⟨c + c', I, e, μ, fun j x => ∑ k, u k * zM (l j (u' k * x)), fun j a b ha => ?_, fun j b g hg => ?_,
    fun j x => ?_, fun x k => ?_⟩
  · obtain ⟨a, rfl⟩ := (hβ a).1 ha
    simp only [μ, AddMonoidHom.mk'_apply]
    rw [h2 _ _ β β (L j) (fun q x => by rw [hq]; exact q_lin _ _ _ (Lz j) q x), mul_left_comm]
  · simp only [μ, AddMonoidHom.mk'_apply, map_mul, map_sum, map_pow, map_natCast, Li,
      (hβ _).2 ⟨_, rfl⟩ g hg]
  · simp only [μ, AddMonoidHom.mk'_apply, map_mul, map_sum, periodMap_padicInt_eq, ← hL, ← hu, ← hu', mul_assoc, nat_lin,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · choose F h3 h4 using fun i => hl (u' i * x) k
    refine ⟨Finset.univ.biUnion F, fun j hj => Finset.dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _, fun F' hF => ?_⟩
    · simpa using map_dvd zM (h3 i j fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    · have := Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (h4 i F'
        ((Finset.subset_biUnion_of_mem F (Finset.mem_univ i)).trans hF)).mul_left (u i)
      convert this using 1
      simp only [← hs, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]; rfl

theorem rank_bd (F K : Type) {Λ G : Type} [Field F] [Field K] [CommRing Λ] [IsDomain Λ] [Algebra F K] [Algebra K Λ]
    [Algebra F Λ] [IsScalarTower F K Λ] [Module.Finite F K] {N : ℕ} (σ : G → Λ →+* Λ)
    (ρ : G → Matrix (Fin N) (Fin N) Λ)
    (hK : ∀ a b : Λ, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ κ : K, a = κ • b)
    (hf : ∀ g (z : K), σ g (algebraMap K Λ z) = algebraMap K Λ z) : ∃ r, ∀ (d : ℕ) (v : Fin d → Fin N → Λ),
      (∀ g i, ρ g *ᵥ (σ g ∘ v i) = v i) → LinearIndependent F v → d ≤ r := by
  let τ : G → (Fin N → Λ) →+ (Fin N → Λ) := fun g =>
    ((ρ g).mulVecLin.toAddMonoidHom).comp ((σ g).toAddMonoidHom.compLeft _)
  have τe : ∀ g v, τ g v = ρ g *ᵥ (σ g ∘ v) := fun _ _ => rfl
  have hτ : ∀ g (c : Λ) v, τ g (c • v) = σ g c • τ g v := fun g c v => by
    rw [τe, τe, ← Matrix.mulVec_smul]; congr 1; ext; simp
  let L' : Submodule K (Fin N → Λ) :=
    { carrier := {x | ∀ g, τ g x = x}
      zero_mem' := fun g => map_zero _
      add_mem' := fun {x y} a b g => by rw [map_add, a, b]
      smul_mem' := fun z x a g => by rw [← algebraMap_smul Λ, hτ, a, hf] }
  have fin : Module.Finite K L' := by
    rw [← Module.rank_lt_aleph0_iff]
    refine (rank_le (n := N) fun s hs => ?_).trans_lt Cardinal.natCast_lt_aleph0
    have := indep σ τ hτ hK _ (fun g (l : s) => l.1.2 g) (hs.map' L'.subtype L'.ker_subtype)
    simpa using this.fintype_card_le_finrank
  haveI : Module.Finite F L' := Module.Finite.trans K L'
  refine ⟨Module.finrank F L', fun d v h1 h2 => ?_⟩
  have : LinearIndependent F fun i => (⟨v i, fun g => h1 g i⟩ : L') :=
    LinearIndependent.of_comp (L'.subtype.restrictScalars F) h2
  simpa using this.fintype_card_le_finrank

theorem inv_fg (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (N : ℕ) (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map zM * P.map (gM g) = P) ∧ ∀ x : Fin N → M0' p,
        (∀ g ∈ K.fixingSubgroup, (ρ g).map zM *ᵥ (gM g ∘ x) = x) → ∃ a : Fin d → ℤ_[p], x = P *ᵥ (zM ∘ a) := by
  letI : Algebra ℤ_[p] (M0' p) := zM.toAlgebra
  have zs : ∀ (z : ℤ_[p]) (x : Fin N → M0' p), z • x = zM z • x := fun _ _ => rfl
  have gs : ∀ g (z : ℤ_[p]) (x : Fin N → M0' p), gM g ∘ (zM z • x) = zM z • (gM g ∘ x) := fun g z x => by
    ext; simp [galois_zM]
  let L : Submodule ℤ_[p] (Fin N → M0' p) :=
    { carrier := {x | ∀ g ∈ K.fixingSubgroup, (ρ g).map zM *ᵥ (gM g ∘ x) = x}
      zero_mem' := fun g _ => by ext; simp [Matrix.mulVec, dotProduct]
      add_mem' := fun {x y} a b g hg => by
        rw [show gM g ∘ (x + y) = gM g ∘ x + gM g ∘ y by ext; simp, Matrix.mulVec_add, a g hg, b g hg]
      smul_mem' := fun z x a g hg => by rw [zs, gs, Matrix.mulVec_smul, a g hg] }
  letI : Algebra K (BdRPlus p) := ((fD p).comp (algebraMap K (Qp p))).toAlgebra
  haveI : IsScalarTower ℚ_[p] K (BdRPlus p) := .of_algebraMap_eq fun q => (algClosureToBdRPlus_padic q).symm
  let κ : M0' p →+* BdRPlus p := ιp.comp (mB p _)
  have κg : ∀ g x, κ (gM g x) = σDp g (κ x) := fun g x => (congrArg ιp (galois_mB g x).symm).trans (ιp_σ g _)
  have κz : ∀ z, κ (zM z) = qD p z := fun z => (ι_aB z).trans ((algClosureToBdRPlus_padicInt z).trans (qD_eq_aD_algebraMap z).symm)
  obtain ⟨r, hr⟩ := rank_bd ℚ_[p] K (fun g : K.fixingSubgroup => σDp g) (fun g => (ρ g).map (κ.comp zM))
    (fun a b hb h => by
      obtain ⟨κ, h1, h2⟩ := ratio (K := K) a b hb fun g hg => h ⟨g, hg⟩
      exact ⟨⟨κ, h1⟩, h2⟩) fun g z =>
    (galois_algClosureToBdRPlus _ _).trans (congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ z.2))
  obtain ⟨d, v, hv⟩ := fg (p := p) (L := L) (fun x h => Subtype.ext (funext fun i => amax_eq_zero_of_p_mul_eq_zero₃ _ (by
      have : zM p * x.1 i = 0 := congrFun (congrArg Subtype.val h) i
      rwa [map_natCast] at this)))
    (fun x h => Subtype.ext (funext fun i => M_haus fun k => by
      obtain ⟨y, rfl⟩ := h k
      exact ⟨y.1 i, show zM (p ^ k) * y.1 i = _ by simp⟩)) r fun d v hv => by
    refine hr d (fun i => κ ∘ (v i).1) (fun g i => ?_) (Fintype.linearIndependent_iff.2 fun a ha i => ?_)
    · ext j
      have := congrArg κ (congrFun ((v i).2 g g.2) j)
      simpa [Matrix.mulVec, dotProduct, κg] using this
    · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) a
      choose z hz using hb
      have hz' : ∀ i, (z i : ℚ_[p]) = (b : ℤ_[p]) * a i := hz
      have h0 := Fintype.linearIndependent_iff.1 hv z (Subtype.ext (funext fun j => amax_to_bmaxPlus_injective (ιp_inj (by
        have := congrArg (qD p b * ·) (congrFun ha j)
        change κ _ = κ 0
        simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Submodule.coe_smul, zs, Pi.smul_apply,
          smul_eq_mul, map_sum, map_mul, κz, hz', map_zero, mul_assoc, ← Finset.mul_sum]
        simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using this)))) i
      have := hz' i
      rw [h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (by simpa using nonZeroDivisors.ne_zero b.2)
  refine ⟨d, Matrix.of fun i j => (v j).1 i, fun g hg => ?_, fun x hx => ?_⟩
  · ext i j; exact congrFun ((v j).2 g hg) i
  · obtain ⟨a, ha⟩ := hv ⟨x, hx⟩
    refine ⟨a, funext fun i => ?_⟩
    simpa [zs, Matrix.mulVec, dotProduct, mul_comm] using congrFun (congrArg Subtype.val ha) i
end
end BreuilKisin.LimitsOfData
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

set_option linter.unusedSectionVars false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isFiniteFlatAlgebra_padicInt_self : FF p ℤ_[p] := ⟨inferInstance, inferInstance⟩
theorem map_smul' {R S m n : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R) (X : Matrix m n R) :
    (c • X).map f = f c • X.map f := by ext; simp
theorem smul_cancel {R m n : Type} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0) {X Y : Matrix m n R}
    (h : c • X = c • Y) : X = Y := by
  ext i j; exact mul_left_cancel₀ hc (congrFun (congrFun h i) j)
theorem map_g {m n : Type} (g : Γ p) (T : Matrix m n ℤ_[p]) : (T.map (aB (p := p) ℤ_[p])).map (gB ℤ_[p] g) = T.map (aB (p := p) ℤ_[p]) := by
  ext; exact g_aB _ _

theorem ex_a (hI : T.PeriodRingInvariantsAll p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {N N' d c h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} {ρ' : Γ p → GL (Fin N') ℤ_[p]} {P Q : Matrix (Fin N) (Fin N) (B0 p)}
    {P' : Matrix (Fin N') (Fin d) (B0 p)} (T : Matrix (Fin N) (Fin N') ℤ_[p])
    (hT : ∀ g ∈ K.fixingSubgroup, T * (ρ' g).val = (ρ g).val * T) (h1 : Inv K.fixingSubgroup ρ P)
    (h2 : P * Q = ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N) (Fin N) _))
    (h3 : Inv K.fixingSubgroup ρ' P') : ∃ a : Matrix (Fin N) (Fin d) (B0 p),
      (∀ i j, ∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g (a i j) = a i j) ∧
      Q * T.map (aB (p := p) ℤ_[p]) * P' = ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • a := by
  have nz : (p : B0 p) ^ c * tB p ℤ_[p] ^ h ≠ 0 := mul_ne_zero (isUnit_p_bmaxPlusWithCoefficients.pow c).ne_zero (pow_ne_zero _ tBmax_ne_zero)
  have h4 := mul_comm_of_smul (mem_nonZeroDivisors_of_ne_zero nz) h2
  have gQ : ∀ g ∈ K.fixingSubgroup, Q.map (gB ℤ_[p] g) = W.zB p _ (chi g) ^ h • (Q * (ρ g).val.map (aB (p := p) ℤ_[p])) :=
    fun g hg => smul_cancel nz (by
      have e := congrArg (·.map (gB ℤ_[p] g)) h2
      simp only [Matrix.map_mul, map_smul', Matrix.map_one _ (map_zero _) (map_one _), map_mul, map_pow,
        map_natCast, W.σ_t] at e
      rw [← Matrix.one_mul (Q.map _), ← Matrix.smul_mul, ← h4]
      conv_lhs => rw [← h1 g hg]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      congr 1; ring)
  have I := hI _ K isFiniteFlatAlgebra_padicInt_self inferInstance
  have gW : ∀ g ∈ K.fixingSubgroup, (Q * T.map (aB (p := p) ℤ_[p]) * P').map (gB ℤ_[p] g) =
      W.zB p _ (chi g) ^ h • (Q * T.map (aB (p := p) ℤ_[p]) * P') := fun g hg => by
    rw [Matrix.map_mul, Matrix.map_mul, gQ g hg, map_g, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Q,
      ← Matrix.map_mul, ← hT g hg, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (P'.map _), h3 g hg]
  choose a h5 h6 using fun i j => I.B h ((Q * T.map (aB (p := p) ℤ_[p]) * P') i j) fun g hg => congrFun (congrFun (gW g hg) i) j
  obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c).exists_right_inv
  refine ⟨Matrix.of fun i j => u * a i j, fun i j g hg => ?_, ?_⟩
  · have := congrArg (gB ℤ_[p] g) hu
    rw [map_mul, map_pow, map_natCast, map_one] at this
    rw [Matrix.of_apply, map_mul, (I.fix _ (h5 i j)).2.2 g hg, (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (this.trans hu.symm)]
  · ext i j
    rw [h6, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination (-tB p ℤ_[p] ^ h * a i j) * hu

theorem map_lin {H : Subgroup (Γ p)} {μ : B0 p →+ B0 p}
    (hμ : ∀ a b, (∀ g ∈ H, gB ℤ_[p] g a = a) → μ (a * b) = a * μ b) {l m n : Type} [Fintype m] :
    (∀ (a : Matrix l m (B0 p)) (X : Matrix m n (B0 p)), (∀ i j, ∀ g ∈ H, gB ℤ_[p] g (a i j) = a i j) →
      (a * X).map μ = a * X.map μ) ∧ ∀ (a : Matrix m n (B0 p)) (X : Matrix l m (B0 p)),
      (∀ i j, ∀ g ∈ H, gB ℤ_[p] g (a i j) = a i j) → (X * a).map μ = X.map μ * a := by
  refine ⟨fun a X h => ?_, fun a X h => ?_⟩ <;> ext i j <;>
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact hμ _ _ (h _ _)
  · rw [mul_comm, hμ _ _ (h _ _), mul_comm]

theorem canon (hI : T.PeriodRingInvariantsAll p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {N N' c h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} {ρ' : Γ p → GL (Fin N') ℤ_[p]} {P Q : Matrix (Fin N) (Fin N) (B0 p)}
    {P' Q' : Matrix (Fin N') (Fin N') (B0 p)} (T : Matrix (Fin N) (Fin N') ℤ_[p])
    (hT : ∀ g ∈ K.fixingSubgroup, T * (ρ' g).val = (ρ g).val * T) (h1 : Inv K.fixingSubgroup ρ P)
    (h2 : P * Q = ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N) (Fin N) _))
    (h3 : Inv K.fixingSubgroup ρ' P')
    (h4 : P' * Q' = ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N') (Fin N') _)) {μ : B0 p →+ B0 p}
    (hμ : ∀ a b, (∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g a = a) → μ (a * b) = a * μ b) :
    P * Q.map μ * T.map (aB (p := p) ℤ_[p]) = T.map (aB (p := p) ℤ_[p]) * (P' * Q'.map μ) := by
  have nz : (p : B0 p) ^ c * tB p ℤ_[p] ^ h ≠ 0 := mul_ne_zero (isUnit_p_bmaxPlusWithCoefficients.pow c).ne_zero (pow_ne_zero _ tBmax_ne_zero)
  obtain ⟨a, ha, e⟩ := ex_a hI T hT h1 h2 h3
  have e1 : P * a = T.map (aB (p := p) ℤ_[p]) * P' := smul_cancel nz (by
    rw [← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul])
  have e2 : a * Q' = Q * T.map (aB (p := p) ℤ_[p]) := smul_cancel nz (by
    rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc, h4, Matrix.mul_smul, Matrix.mul_one])
  rw [Matrix.mul_assoc, ← (map_lin hμ).2 (T.map (aB (p := p) ℤ_[p])) _ (fun i j g _ => g_aB _ _), ← e2, (map_lin hμ).1 _ _ ha,
    ← Matrix.mul_assoc, e1, Matrix.mul_assoc]

theorem matrix_map_mB_injective {m n : Type} {X Y : Matrix m n (M0' p)} (h : X.map (mB p ℤ_[p]) = Y.map (mB p ℤ_[p])) : X = Y := by
  ext i j; exact amax_to_bmaxPlus_injective (congrFun (congrFun h i) j)
theorem matrix_map_zM_map_mB {m n : Type} (X : Matrix m n ℤ_[p]) : (X.map zM).map (mB p ℤ_[p]) = X.map (aB (p := p) ℤ_[p]) := rfl
theorem matrix_map_galois_map_mB {m n : Type} (g : Γ p) (X : Matrix m n (M0' p)) :
    (X.map (gM g)).map (mB p ℤ_[p]) = (X.map (mB p ℤ_[p])).map (gB ℤ_[p] g) := by ext; exact (galois_mB _ _).symm
theorem mat_lim {R m n : Type} [CommRing R] [IsAdicComplete (span {(p : R)}) R] (X : ℕ → Matrix m n R)
    (h : ∀ k, DvdMatrix ((p : R) ^ k) (X (k + 1) - X k)) : ∃ L, ∀ k, DvdMatrix ((p : R) ^ k) (L - X k) := by
  choose L hL using fun i j => prec_dvd (p : R) (fun k => X k i j) fun k => h k i j
  exact ⟨Matrix.of L, fun k i j => hL i j k⟩
theorem mat_sep {R m n : Type} [CommRing R] [IsAdicComplete (span {(p : R)}) R] {X Y : Matrix m n R}
    (h : ∀ k, DvdMatrix ((p : R) ^ k) (X - Y)) : X = Y := by
  ext i j; exact sub_eq_zero.1 (haus_dvd (p : R) fun k => h k i j)

theorem fin_Q (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {N n : ℕ} (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p])
    {I : Type} (e : I → M0' p) (D : I → Matrix (Fin N) (Fin n) (M0' p)) (X : Matrix (Fin N) (Fin n) (M0' p))
    (h1 : ∀ j, ∀ g ∈ K.fixingSubgroup, (ρ g).map zM * (D j).map (gM g) = D j)
    (h2 : ∀ k, ∃ F : Finset I, (∀ j ∉ F, DvdMatrix ((p : M0' p) ^ k) (D j)) ∧
      ∀ F' ⊇ F, DvdMatrix ((p : M0' p) ^ k) (X - ∑ j ∈ F', e j • D j)) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)) (Q : Matrix (Fin d) (Fin n) (M0' p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map zM * P.map (gM g) = P) ∧ P * Q = X := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨d, P, hP, hg⟩ := inv_fg K N ρ
  have key : ∀ k j, DvdMatrix ((p : M0' p) ^ k) (D j) → ∃ q : Matrix (Fin d) (Fin n) (M0' p),
      D j = (p : M0' p) ^ k • (P * q) := fun k j hj => by
    obtain ⟨Z, hZ⟩ := hj.ex
    have hi : ∀ g ∈ K.fixingSubgroup, (ρ g).map zM * Z.map (gM g) = Z := fun g hg => by
      have := h1 j g hg
      rw [hZ, map_smul', map_pow, map_natCast, Matrix.mul_smul] at this
      ext a b; exact amax_p_pow_mul_cancel (congrFun (congrFun this a) b)
    choose a ha using fun b => hg (fun i => Z i b) fun g hg' => funext fun i => congrFun (congrFun (hi g hg') i) b
    refine ⟨Matrix.of fun i b => zM (a b i), hZ.trans (congrArg _ ?_)⟩
    ext i b; exact congrFun (ha b) i
  choose F h3 h4 using h2
  have step : ∀ k (F' F'' : Finset I), F k ⊆ F' → F' ⊆ F'' → ∃ q : Matrix (Fin d) (Fin n) (M0' p), ∑ j ∈ F'', e j • D j =
      ∑ j ∈ F', e j • D j + (p : M0' p) ^ k • (P * q) := fun k F' F'' a b => by
    choose! q hq using fun j (hj : j ∉ F k) => key k j (h3 k j hj)
    refine ⟨∑ j ∈ F'' \ F', e j • q j, ?_⟩
    rw [← Finset.sum_sdiff b, add_comm, Matrix.mul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hq j fun h => (Finset.mem_sdiff.1 hj).2 (a h), Matrix.mul_smul, smul_comm]
  let G : ℕ → Finset I := fun k => (Finset.range (k + 1)).biUnion F
  have hG : ∀ k, F k ⊆ G k := fun k => Finset.subset_biUnion_of_mem F (by simp)
  choose q hq using fun k => step k (G k) (G (k + 1)) (hG k)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (by simp))
  choose q0 hq0 using fun j => key 0 j (fun _ _ => by simp)
  let Y : ℕ → Matrix (Fin d) (Fin n) (M0' p) := fun k =>
    ∑ j ∈ G 0, e j • q0 j + ∑ i ∈ Finset.range k, (p : M0' p) ^ i • q i
  have hY : ∀ k, P * Y k = ∑ j ∈ G k, e j • D j := fun k => by
    induction k with
    | zero => simp [Y, Matrix.mul_sum, hq0]
    | succ k ih => rw [hq, ← ih]; simp [Y, Finset.sum_range_succ, Matrix.mul_add, add_assoc]
  obtain ⟨Q, hQ⟩ := mat_lim (p := p) Y fun k => by
    simpa [Y, Finset.sum_range_succ] using DvdMatrix.of_smul (q k)
  refine ⟨d, P, Q, hP, mat_sep (p := p) fun k => ?_⟩
  have := ((hQ k).mul_l P).sub (h4 k _ (hG k))
  rw [Matrix.mul_sub, hY] at this
  convert this using 1; abel

theorem lim0 (hI : T.PeriodRingInvariantsAll p) (hU : T.CrystallineUniformBound p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) {N n : ℕ}
    (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) (U : Matrix (Fin N) (Fin n) ℤ_[p]) (Nk : ℕ → ℕ)
    (ρk : ∀ k, Γ p → GL (Fin (Nk k)) ℤ_[p]) (Uk : ∀ k, Matrix (Fin (Nk k)) (Fin n) ℤ_[p])
    (G : ∀ k, Matrix (Fin N) (Fin (Nk k)) ℤ_[p]) (T : ∀ k, Matrix (Fin (Nk k)) (Fin (Nk (k + 1))) ℤ_[p])
    (adm : ∀ k, IsCrystallineWithBasis K.fixingSubgroup (ρk k) h)
    (t1 : ∀ k, ∀ g ∈ K.fixingSubgroup, T k * (ρk (k + 1) g).val = (ρk k g).val * T k)
    (t2 : ∀ k, T k * Uk (k + 1) = Uk k) (g1 : ∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (G (k + 1) - G k * T k))
    (g2 : ∀ k, ∀ g ∈ K.fixingSubgroup, DvdMatrix ((p : ℤ_[p]) ^ k) (ρ g * G k - G k * (ρk k g).val))
    (g3 : ∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (U - G k * Uk k)) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (B0 p)) (Q : Matrix (Fin d) (Fin n) (B0 p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map (aB (p := p) ℤ_[p]) * P.map (gB ℤ_[p] g) = P) ∧
      P * Q = tB p ℤ_[p] ^ h • U.map (aB (p := p) ℤ_[p]) := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨c, hc⟩ := hU K h inferInstance
  obtain ⟨c', I, e, μ, ν, m1, m2, m3, m4⟩ := funs K
  choose P Q p1 p2 p3 using fun k => hc _ _ (adm k)
  choose P₀ hP using fun k i j => (p3 k i j).1
  choose Q₀ hQ using fun k i j => (p3 k i j).2
  have eP : ∀ k, (Matrix.of (P₀ k)).map (mB p ℤ_[p]) = P k := fun k => by ext i j; simp [hP]
  have eQ : ∀ k, (Matrix.of (Q₀ k)).map (mB p ℤ_[p]) = Q k := fun k => by ext i j; simp [hQ]
  have eQ' : ∀ k j, ((Matrix.of (Q₀ k)).map (ν j)).map (mB p ℤ_[p]) = (Q k).map (μ j) := fun k j => by
    ext a b; simp [hQ, m3]
  let D : ∀ k, I → Matrix (Fin (Nk k)) (Fin n) (M0' p) := fun k j =>
    Matrix.of (P₀ k) * (Matrix.of (Q₀ k)).map (ν j) * (Uk k).map zM
  have eD : ∀ k j, (D k j).map (mB p ℤ_[p]) = P k * (Q k).map (μ j) * (Uk k).map (aB (p := p) ℤ_[p]) := fun k j => by
    simp only [D, Matrix.map_mul, eP, eQ', matrix_map_zM_map_mB]
  have d1 : ∀ k j, D k j = (T k).map zM * D (k + 1) j := fun k j => matrix_map_mB_injective (by
    rw [eD, Matrix.map_mul, eD, matrix_map_zM_map_mB, ← t2, Matrix.map_mul, ← Matrix.mul_assoc,
      canon hI (T k) (t1 k) (p1 k) (p2 k) (p1 (k + 1)) (p2 (k + 1)) (m1 j), Matrix.mul_assoc])
  have d2 : ∀ k j, ∀ g ∈ K.fixingSubgroup, (ρk k g).val.map zM * (D k j).map (gM g) = D k j :=
    fun k j g hg => matrix_map_mB_injective (by
      have : ((Q k).map (μ j)).map (gB ℤ_[p] g) = (Q k).map (μ j) := by ext; exact m2 _ _ g hg
      rw [eD, Matrix.map_mul, matrix_map_galois_map_mB, eD, matrix_map_zM_map_mB, Matrix.map_mul, Matrix.map_mul, map_g, this,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1 k g hg])
  choose L hL using fun j => mat_lim (p := p) (fun k => (G k).map zM * D k j) fun k => by
    have := ((g1 k).map zM).mul_r (D (k + 1) j)
    rwa [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.map_mul, Matrix.mul_assoc, ← d1] at this
  let τ : M0' p := (p : M0' p) ^ c * cM p ℤ_[p] (tC p) ^ h
  have hτ : ∀ k, Matrix.of (P₀ k) * Matrix.of (Q₀ k) = τ • (1 : Matrix _ _ _) := fun k => matrix_map_mB_injective (by
    rw [Matrix.map_mul, eP, eQ, p2, map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [τ, tB])
  obtain ⟨d, P', Q', q1, q2⟩ := fin_Q K ρ e L (((p : M0' p) ^ c' * τ) • U.map zM) (fun j g hg => mat_sep (p := p) fun k => by
      have := ((((hL j k).map (gM g)).mul_l ((ρ g).map zM)).add
        (((g2 k g hg).map zM).mul_r ((D k j).map (gM g)))).sub (hL j k)
      have e : ((G k).map zM).map (gM g) = (G k).map zM := by ext; exact galois_zM _ _
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        d2 k j g hg, e] at this
      convert this using 1; abel) fun k => by
    choose F f1 f2 using fun z : Fin (Nk k) × Fin (Nk k) => m4 (Q₀ k z.1 z.2) k
    have hF : ∀ z, F z ⊆ Finset.univ.biUnion F := fun z => Finset.subset_biUnion_of_mem F (Finset.mem_univ z)
    refine ⟨Finset.univ.biUnion F, fun j hj => ?_, fun F' hF' => ?_⟩
    · have h0 : DvdMatrix ((p : M0' p) ^ k) ((Matrix.of (Q₀ k)).map (ν j)) := fun a b => f1 (a, b) j fun h => hj (hF _ h)
      simpa [D] using (hL j k).add (((h0.mul_l (Matrix.of (P₀ k))).mul_r ((Uk k).map zM)).mul_l ((G k).map zM))
    · have h0 : DvdMatrix ((p : M0' p) ^ k) ((p : M0' p) ^ c' • Matrix.of (Q₀ k) -
          ∑ j ∈ F', e j • (Matrix.of (Q₀ k)).map (ν j)) := fun a b => by
        simpa [Matrix.sum_apply, mul_comm] using f2 (a, b) F' ((hF _).trans hF')
      have := ((((h0.mul_l (Matrix.of (P₀ k))).mul_r ((Uk k).map zM)).mul_l ((G k).map zM)).add
        (((g3 k).map zM).smul ((p : M0' p) ^ c' * τ))).sub (DvdMatrix.sum fun j (_ : j ∈ F') => (hL j k).smul (e j))
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, hτ, Matrix.one_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sub, Finset.sum_sub_distrib,
        smul_smul, D] at this
      convert this using 1; abel
  obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow (c' + c)).exists_right_inv
  refine ⟨d, P'.map (mB p ℤ_[p]), u • Q'.map (mB p ℤ_[p]), fun g hg => ?_, ?_⟩
  · rw [← matrix_map_galois_map_mB, ← matrix_map_zM_map_mB, ← Matrix.map_mul, q1 g hg]
  · rw [Matrix.mul_smul, ← Matrix.map_mul, q2, map_smul', matrix_map_zM_map_mB, smul_smul]
    congr 1
    simp only [τ, map_mul, map_pow, map_natCast]
    change _ * (_ * (_ * tB p ℤ_[p] ^ h)) = _
    linear_combination tB p ℤ_[p] ^ h * hu
end
end BreuilKisin.LimitsOfData
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

set_option linter.unusedSectionVars false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  {d d' : ℕ}

def bb (n : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A) : Module.Basis (Fin (n * d)) ℤ_[p] (Fin n → A) :=
  ((Pi.basis fun _ : Fin n => e).reindex (Equiv.sigmaEquivProd _ _)).reindex finProdFinEquiv
variable {n : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) (e' : Module.Basis (Fin d') ℤ_[p] A')
theorem bb_finProdFinEquiv_eq_single (i : Fin n) (k) : bb n e (finProdFinEquiv (i, k)) = Pi.single i (e k) := by
  simp [bb]
theorem bb_equivFun_symm_eq_sum (y : Fin (n * d) → ℤ_[p]) (i) :
    (bb n e).equivFun.symm y i = ∑ k, y (finProdFinEquiv (i, k)) • e k := by
  rw [Module.Basis.equivFun_symm_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [bb_finProdFinEquiv_eq_single, Finset.sum_apply, Pi.single_apply, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
def rM (a : Matrix (Fin n) (Fin n) A) : Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] :=
  LinearMap.toMatrix (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p])
def uM (n : ℕ) : Matrix (Fin (n * d)) (Fin n) ℤ_[p] :=
  LinearMap.toMatrix (Pi.basisFun _ _) (bb n e) ((Algebra.linearMap ℤ_[p] A).compLeft _)
def gMt (n : ℕ) (φ : A →ₗ[ℤ_[p]] A') : Matrix (Fin (n * d')) (Fin (n * d)) ℤ_[p] :=
  LinearMap.toMatrix (bb n e) (bb n e') (φ.compLeft _)

theorem x_aB (x : A →ₐ[ℤ_[p]] A') (a : A) : (mx x).B (aB A a) = aB (p := p) A' (x a) :=
  (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_coeff _ _))
theorem aB_inj (hA : Coef p A) : Function.Injective (aB (p := p) A) := (completedAinf_to_bmaxPlus_injective hA).comp (coord _ hA).inj

set_option maxHeartbeats 400000 in
theorem res (hO : T.Ops p) (hA : Coef p A) (ρ : Γ p → GL (Fin n) A) (H : Subgroup (Γ p)) (h : ℕ) :
    ∃ ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p], (∀ g, (ρ₀ g).val = rM e (ρ g).val) ∧ (IsCrystallineWithBasis H ρ h → IsCrystallineWithBasis H ρ₀ h) ∧
      ∀ (s : ℕ) (P : Matrix (Fin (n * d)) (Fin s) (B0 p)) (Q : Matrix (Fin s) (Fin n) (B0 p)),
        (∀ g ∈ H, (rM e (ρ g).val).map (aB (p := p) ℤ_[p]) * P.map (gB ℤ_[p] g) = P) →
        P * Q = tB p ℤ_[p] ^ h • (uM e n).map (aB (p := p) ℤ_[p]) → TPowMemSpanInvariants H ρ h := by
  obtain ⟨r, r₀, c, c1, c2, c3, c4, -, c6⟩ := hO.res A n d e
  have c0 : ∀ y : Fin (n * d) → ℤ_[p], c (aB ℤ_[p] ∘ y) = aB A ∘ (bb n e).equivFun.symm y := fun y => by
    ext i
    simp only [c1, Function.comp_apply, x_aB, bb_equivFun_symm_eq_sum, map_sum, Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hr : ∀ a, r₀ a = rM e a := fun a => Matrix.toLin'.injective (LinearMap.ext fun y => by
    have := c2 (a.map (aB A)) (aB ℤ_[p] ∘ y)
    rw [c3, c0, show (r₀ a).map (aB (p := p) ℤ_[p]) *ᵥ (aB ℤ_[p] ∘ y) = aB ℤ_[p] ∘ (r₀ a *ᵥ y) from
      funext fun i => (RingHom.map_mulVec _ _ _ _).symm, c0] at this
    have h2 : (bb n e).equivFun.symm (r₀ a *ᵥ y) = a *ᵥ (bb n e).equivFun.symm y := funext fun i =>
      aB_inj hA ((congrFun this i).trans (RingHom.map_mulVec _ _ _ _).symm)
    obtain ⟨x, rfl⟩ := (bb n e).equivFun.surjective y
    simp only [Matrix.toLin'_apply, rM]
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply] at h2
    rw [h2]
    exact (LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p]) x).symm)
  refine ⟨fun g => Units.map r₀.toMonoidHom (ρ g), fun g => hr _, ?_, fun s P Q h1 h2 => ?_⟩
  · rintro ⟨P, Q, h1, h2⟩
    refine ⟨r P, r Q, fun g hg => ?_, ?_⟩
    · have := congrArg r (h1 g hg)
      rw [map_mul, c3, c4] at this
      exact this
    · rw [← map_mul, h2, ← c6, map_pow, coeffMap_period_t]
  have cg : ∀ g y, c (gB ℤ_[p] g ∘ y) = gB A g ∘ c y := fun g y => by
    ext i
    simp only [c1, Function.comp_apply, map_sum, map_mul, coeffMap_galois_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show gB A g (aB A (e k)) = aB A (e k) from (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_coeff _ _))]
  have cs : ∀ b y, c (b • y) = (mx (Algebra.ofId ℤ_[p] A)).B b • c y := fun b y => by
    ext i; simp [c1, Finset.mul_sum, mul_left_comm]
  refine ⟨s, Matrix.of fun i j => c (fun a => P a j) i, Q.map (mx (Algebra.ofId ℤ_[p] A)).B, fun g hg => ?_, ?_⟩
  · ext i j
    have := c2 ((ρ g).val.map (aB A)) (gB ℤ_[p] g ∘ fun a => P a j)
    have e1 : (rM e (ρ g).val).map (aB (p := p) ℤ_[p]) *ᵥ (gB ℤ_[p] g ∘ fun a => P a j) = fun a => P a j := by
      ext a
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply] using
        congrFun (congrFun (h1 g hg) a) j
    rw [c3, hr, cg, e1] at this
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Matrix.of_apply] using (congrFun this i).symm
  · ext i j
    have e1 : ∑ k, Q k j • (fun a => P a k) = tB p ℤ_[p] ^ h • (aB ℤ_[p] ∘ fun a => uM e n a j) := by
      ext a
      simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun h2 a) j
    have e2 : (bb n e).equivFun.symm (fun a => uM e n a j) = Pi.single j 1 := by
      rw [LinearEquiv.symm_apply_eq]; ext a
      simp only [uM, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
      congr 2; ext b; by_cases b = j <;> simp [*]
    have := congrFun (congrArg c e1) i
    rw [map_sum, cs, c0, e2, map_pow, coeffMap_period_t] at this
    simp only [cs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (c (fun a => P a k) i) _, this]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem dvdMatrix_toMatrix_sub {V ι κ : Type} [AddCommGroup V] [Module ℤ_[p] V] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Module.Basis ι ℤ_[p] V) (b' : Module.Basis κ ℤ_[p] (Fin n → A)) (φ ψ : V →ₗ[ℤ_[p]] (Fin n → A)) (k : ℕ)
    (h : ∀ v i, (p : A) ^ k ∣ φ v i - ψ v i) :
    DvdMatrix ((p : ℤ_[p]) ^ k) (LinearMap.toMatrix b b' φ - LinearMap.toMatrix b b' ψ) := fun i j => by
  choose z hz using h (b j)
  have : φ (b j) - ψ (b j) = ((p : ℤ_[p]) ^ k) • z := by ext i; simp [hz, Algebra.smul_def]
  rw [← map_sub, LinearMap.toMatrix_apply, LinearMap.sub_apply, this, map_smul]
  exact dvd_mul_right _ _
theorem exists_basis_of_isFiniteFlatAlgebra (h : FF p A) : ∃ d, Nonempty (Module.Basis (Fin d) ℤ_[p] A) :=
  have := h.1; have := h.2; ⟨_, ⟨Module.finBasis _ _⟩⟩
end
end BreuilKisin.LimitsOfData

namespace BreuilKisin
open LimitsOfData
variable {p : ℕ} [Fact p.Prime]
theorem lim (hF : T.Fn p) (hI : T.PeriodRingInvariantsAll p) (hO : T.Ops p) (hU : T.CrystallineUniformBound p) : T.Lim p := by
  intro R A _ _ _ _ I f n h H ρ ho tw adm
  obtain ⟨K, _, rfl⟩ := (trans p).fixed H ho
  choose m₀ hm₀ using tw.powDvdOfMemIdeal
  let m : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup m₀
  have hm : ∀ k, ∀ r ∈ I (m k), (p : A) ^ k ∣ f r := fun k r hr =>
    hm₀ k r (tw.anti (Finset.le_sup (f := m₀) (by simp)) hr)
  have le : ∀ k, I (m (k + 1)) ≤ I (m k) := fun k => tw.anti (Finset.sup_mono (by simp))
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra tw.ffA
  choose dk ek using fun k => exists_basis_of_isFiniteFlatAlgebra (tw.ff (m k))
  replace ek := fun k => (ek k).some
  obtain ⟨-, -, -, fin⟩ := res e hO (hF _ tw.ffA).1 (psh f.toRingHom ρ) K.fixingSubgroup h
  choose ρk r1 r2 r3 using fun k => res (ek k) hO (hF _ (tw.ff (m k))).1 (psh (Ideal.Quotient.mk (I (m k))) ρ)
    K.fixingSubgroup h
  have sec : ∀ k, ∃ φ : (R ⧸ I (m k)) →ₗ[ℤ_[p]] A, ∀ r, (p : A) ^ k ∣ f r - φ (Ideal.Quotient.mk _ r) := fun k => by
    have := (tw.ff (m k)).2
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ ℤ_[p] (I (m k))).toLinearMap
      LinearMap.id Ideal.Quotient.mk_surjective
    refine ⟨f.toLinearMap ∘ₗ s, fun r => ?_⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_sub]
    exact hm k _ (Ideal.Quotient.eq.1 (LinearMap.congr_fun hs (Ideal.Quotient.mk _ r)).symm)
  choose φ hφ using sec
  have sur : ∀ k (v : Fin n → R ⧸ I (m k)), ∃ w : Fin n → R, v = Ideal.Quotient.mk _ ∘ w := fun k v => by
    choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    exact ⟨w, funext fun i => (hw i).symm⟩
  obtain ⟨s, P, Q, h1, h2⟩ := lim0 hI hU K h (fun g => rM e (psh f.toRingHom ρ g).val) (uM e n) _ ρk
    (fun k => uM (ek k) n) (fun k => gMt (ek k) e n (φ k))
    (fun k => gMt (ek (k + 1)) (ek k) n (Ideal.Quotient.factorₐ ℤ_[p] (le k)).toLinearMap)
    (fun k => r2 k (adm _)) (fun k g _ => by
      simp only [r1, rM, gMt, ← LinearMap.toMatrix_comp]
      congr 1; refine LinearMap.ext fun v => funext fun i => ?_
      simp [Matrix.mulVec, dotProduct]) (fun k => by
      simp only [uM, gMt, ← LinearMap.toMatrix_comp]
      congr 1) (fun k => by
      simp only [gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      obtain ⟨w, rfl⟩ := sur _ v
      simpa using dvd_sub (hφ k (w i)) ((pow_dvd_pow _ k.le_succ).trans (hφ (k + 1) (w i)))) (fun k g _ => by
      simp only [r1, rM, gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      obtain ⟨w, rfl⟩ := sur _ v
      have := dvd_sub (hφ k (((ρ g).val *ᵥ w) i)) (Finset.dvd_sum fun j (_ : j ∈ Finset.univ) =>
        (hφ k (w j)).mul_left (f ((ρ g).val i j)))
      simpa [Matrix.mulVec, dotProduct, mul_sub] using this) (fun k => by
      simp only [uM, gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      simpa using hφ k (algebraMap _ _ (v i)))
  exact fin s P Q h1 h2
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance : Algebra ℤ_[p] (PadicComplexIntegers₃ p) := ((θ p).comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra
theorem coe_algebraMap_padicComplexIntegers (a : ℤ_[p]) : ((algebraMap ℤ_[p] (PadicComplexIntegers₃ p) a : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap _ _ a := θ_alg a
theorem coef_padicComplexIntegers : Coef p (PadicComplexIntegers₃ p) := ⟨fun a h => (mul_eq_zero.1 h).resolve_left fun e =>
  p_ne_zero (by simpa using congrArg Subtype.val e), inferInstance⟩
theorem th_bd {c κ : ℕ} {y d : BdRPlus p} {r} (e : (p : BdRPlus p) ^ c * y = aD p r + xiBdRPlus p ^ (κ + 1) * d) :
    (p : ℂ_[p]) ^ c * thD p y = θ p r := by
  have := congrArg (thD p) e
  rwa [map_mul, map_pow, map_natCast, map_add, map_mul, map_pow, thetaBdR_xi, thetaBdR_ainfToBdRPlus, zero_pow κ.succ_ne_zero,
    zero_mul, add_zero] at this
theorem C_surj (b : ℂ_[p]) : ∃ (n : ℕ) (m : PadicComplexIntegers₃ p), (p : ℂ_[p]) ^ n * b = (𝓞_ℂ_[p]).subtype m := by
  obtain ⟨y, rfl⟩ := thetaBdR_surjective b
  obtain ⟨c, r, d, e⟩ := D_bdd y 1
  exact ⟨c, θ p r, th_bd e⟩

def Bd (κ c : ℕ) (y : BdRPlus p) : Prop := ∃ r d, (p : BdRPlus p) ^ c * y = aD p r + xiBdRPlus p ^ κ * d
namespace Bd
variable {κ c c' : ℕ} {x y : BdRPlus p}
theorem add (h : Bd κ c x) (h' : Bd κ c y) : Bd κ c (x + y) := by
  obtain ⟨r, d, e⟩ := h; obtain ⟨r', d', e'⟩ := h'
  exact ⟨r + r', d + d', by rw [map_add]; linear_combination e + e'⟩
theorem neg (h : Bd κ c x) : Bd κ c (-x) := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; linear_combination -e⟩
theorem mul (h : Bd κ c x) (h' : Bd κ c' y) : Bd κ (c + c') (x * y) := by
  obtain ⟨r, d, e⟩ := h; obtain ⟨r', d', e'⟩ := h'
  exact ⟨r * r', d * aD p r' + aD p r * d' + xiBdRPlus p ^ κ * d * d', by
    rw [map_mul, pow_add, mul_mul_mul_comm, e, e']; ring⟩
theorem int (r) : Bd κ 0 (aD p r) := ⟨r, 0, by simp⟩
theorem mono (h : Bd κ c x) (le : c ≤ c') : Bd κ c' x := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨p ^ k * r, p ^ k * d, by rw [map_mul, map_pow, map_natCast]; linear_combination (p : BdRPlus p) ^ k * e⟩
theorem anti {κ'} (h : Bd κ c x) (le : κ' ≤ κ) : Bd κ' c x := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨r, xiBdRPlus p ^ k * d, by rw [e]; ring⟩
theorem sum {ι : Type} {s : Finset ι} {F : ι → BdRPlus p} (h : ∀ i ∈ s, Bd κ c (F i)) : Bd κ c (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) ⟨0, 0, by simp⟩ h
theorem shift (h : Bd κ c ((p : BdRPlus p) ^ c' * x)) : Bd κ (c + c') x := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨r, d, by rw [← e]; ring⟩
end Bd
theorem ι_bd (κ : ℕ) (z : M0' p) : Bd κ κ (ιp (mB p ℤ_[p] z)) := by
  obtain ⟨r, d, e⟩ := (isIota_bmaxToDeRham (coef_padicInt₂ (p := p))).2 κ _ ⟨z, rfl⟩
  obtain ⟨r, rfl⟩ := FreenessAndGeneration.iR_padicInt_surjective₂ r
  obtain ⟨d, rfl⟩ := jD_padicInt_bijective.2 d
  refine ⟨r, d, jD_padicInt_bijective.1 ?_⟩
  simpa [jD_iota_eq_io, jD_aD_eq_rD_iR, xiD] using e

theorem exists_additive_section_theta : ∃ s : ℂ_[p] →+ BdRPlus p, (∀ x, thD p (s x) = x) ∧
    (∀ (q : ℚ_[p]) x, s (algebraMap _ _ q * x) = qD p q * s x) ∧ ∀ x : PadicComplexIntegers₃ p, ∃ r, s x = aD p r := by
  classical
  obtain ⟨I, e, l, h1, h2⟩ := ex_coord (coef_padicComplexIntegers (p := p))
  choose u hu using fun i => θ_surj (e i)
  have := (ai (p := p)).complete
  have := complete_span (J0 p) p_mem_J
  obtain ⟨s, hs⟩ := exists_addMonoidHom_extension_by_continuity (p := p) (Finsupp.linearCombination ℤ_[p] e).toAddMonoidHom
    (Finsupp.linearCombination ℤ_[p] u).toAddMonoidHom h2 fun k f ⟨c, hc⟩ => by
      change Finsupp.linearCombination _ _ f = _ at hc
      change _ ∣ Finsupp.linearCombination _ _ f
      rw [Finsupp.linearCombination_apply] at hc ⊢
      refine Finset.dvd_sum fun j _ => ?_
      have h3 := congrArg (l j) hc
      rw [show (p : PadicComplexIntegers₃ p) ^ k * c = ((p : ℤ_[p]) ^ k) • c by simp [Algebra.smul_def], map_smul,
        map_finsuppSum] at h3
      have : f j = p ^ k * l j c := by
        rw [← smul_eq_mul, ← h3]; simp [h1, Finsupp.sum]
      simp only [this, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
      exact dvd_mul_right _ _
  replace hs : ∀ k a f, (p : PadicComplexIntegers₃ p) ^ k ∣ a - Finsupp.linearCombination ℤ_[p] e f →
    (p : Ainf p) ^ k ∣ s a - Finsupp.linearCombination ℤ_[p] u f := hs
  have s1 : ∀ a, θ p (s a) = a := fun a => sub_eq_zero.1 (haus_dvd (p : PadicComplexIntegers₃ p) fun k => by
    obtain ⟨f, hf⟩ := h2 k a
    have := map_dvd (θ p) (hs k a f hf)
    rw [map_pow, map_natCast, map_sub, show θ p (Finsupp.linearCombination ℤ_[p] u f) =
      Finsupp.linearCombination ℤ_[p] e f by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Algebra.smul_def, map_mul, hu]
        rfl] at this
    simpa using dvd_sub this hf)
  have s2 : ∀ (z : ℤ_[p]) a, s (algebraMap _ _ z * a) = algebraMap _ _ z * s a := fun z a =>
    sub_eq_zero.1 (haus_dvd (p : Ainf p) fun k => by
      obtain ⟨f, hf⟩ := h2 k a
      have := dvd_sub (hs k (algebraMap _ _ z * a) (z • f) (by
        rw [map_smul, Algebra.smul_def, ← mul_sub]; exact hf.mul_left _))
        ((hs k a f hf).mul_left (algebraMap _ _ z))
      rw [map_smul, Algebra.smul_def] at this
      convert this using 1; ring)
  obtain ⟨L, hL⟩ := ext_loc (p := p) (𝓞_ℂ_[p]).subtype Subtype.val_injective C_surj G.isUnit_p_bdRPlus
    ((aD p).toAddMonoidHom.comp s)
  replace hL : ∀ m : PadicComplexIntegers₃ p, L ((𝓞_ℂ_[p]).subtype m) = aD p (s m) := hL
  refine ⟨L, fun x => ?_, q_lin _ _ _ fun z x => ?_, fun x => ⟨_, hL x⟩⟩
  · obtain ⟨n, y, hy⟩ := C_surj x
    refine mul_left_cancel₀ (pow_ne_zero n (p_ne_zero (p := p))) ?_
    have := congrArg (thD p) (hL y)
    rw [← hy, nat_lin, map_mul, map_pow, map_natCast, thetaBdR_ainfToBdRPlus, s1] at this
    rw [this, hy]; rfl
  · obtain ⟨n, y, hy⟩ := C_surj x
    refine (G.isUnit_p_bdRPlus.pow n).mul_left_cancel ?_
    rw [← nat_lin, mul_left_comm, mul_left_comm _ (qD p _), ← nat_lin, hy, hL, qD_eq_aD_algebraMap, ← map_mul, ← s2, ← hL,
      map_mul (𝓞_ℂ_[p]).subtype]
    congr 2
    exact (coe_algebraMap_padicComplexIntegers z).symm

theorem sec (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ s : ℂ_[p] →+ BdRPlus p, (∀ x, thD p (s x) = x) ∧
    (∀ a ∈ K, ∀ x, s ((a : ℂ_[p]) * x) = fD p a * s x) ∧ ∀ κ, ∃ c, ∀ x : PadicComplexIntegers₃ p, Bd κ c (s x) := by
  obtain ⟨s, s1, s2, s3⟩ := exists_additive_section_theta (p := p)
  obtain ⟨m, w, w', h1, h2⟩ := avg (p := p) K
  let α : K →+* ℂ_[p] := (algebraMap (Qp p) _).comp (algebraMap K _)
  let β : K →+* BdRPlus p := (fD p).comp (algebraMap K _)
  refine ⟨AddMonoidHom.mk' (fun x => ∑ k, β (w k) * s (α (w' k) * x)) fun a b => by
    simp [mul_add, Finset.sum_add_distrib], fun x => ?_, fun a ha x => ?_, fun κ => ?_⟩
  · have := congrArg α h1
    simp only [map_sum, map_mul, map_one] at this
    simp only [AddMonoidHom.mk'_apply, map_sum, map_mul, s1, ← mul_assoc, ← Finset.sum_mul]
    conv_rhs => rw [← one_mul x, ← this]
    simp only [β, RingHom.comp_apply, thetaBdR_algClosureToBdRPlus]; rfl
  · exact h2 _ _ α β s (fun q x => (s2 q x).trans (congrArg (· * _) (algClosureToBdRPlus_padic q).symm)) ⟨a, ha⟩ x
  · choose c hc using fun k => D_bdd (β (w k)) κ
    choose n y hy using fun k => C_surj (α (w' k))
    refine ⟨Finset.univ.sup fun k => c k + (0 + n k), fun x => Bd.sum fun k hk =>
      (Bd.mul (hc k) (Bd.shift ?_)).mono (Finset.le_sup (f := fun k => c k + (0 + n k)) hk)⟩
    obtain ⟨r, hr⟩ := s3 (y k * x)
    rw [← nat_lin, ← mul_assoc, hy]
    exact (show s _ = _ from hr) ▸ Bd.int r

theorem der (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ D : BdRPlus p →+ BdRPlus p,
    (∀ a ∈ K, ∀ x, D (fD p a * x) = fD p a * D x) ∧
    (∀ j ≤ h, ∀ y, xiBdRPlus p ^ (j + 1) ∣ D (xiBdRPlus p ^ j * y) - j * (xiBdRPlus p ^ j * y)) ∧
    ∃ c, ∀ z : M0' p, Bd (h + 1) c (D (ιp (mB p ℤ_[p] z))) := by
  obtain ⟨s, s1, s2, s3⟩ := sec K
  choose δ₀ hδ using fun x : BdRPlus p => (thetaBdR_eq_zero_iff_xi_dvd (x - s (thD p x))).1 (by rw [map_sub, s1, sub_self])
  let δ : BdRPlus p →+ BdRPlus p := AddMonoidHom.mk' δ₀ fun a b => mul_left_cancel₀ xB_ne_zero (by
    rw [mul_add, ← hδ, ← hδ, ← hδ, map_add, map_add]; ring)
  replace hδ : ∀ x, x - s (thD p x) = xiBdRPlus p * δ x := hδ
  have d1 : ∀ y, δ (xiBdRPlus p * y) = y := fun y => mul_left_cancel₀ xB_ne_zero (by
    rw [← hδ, map_mul, thetaBdR_xi, zero_mul, map_zero, sub_zero])
  have d2 : ∀ a ∈ K, ∀ x, δ (fD p a * x) = fD p a * δ x := fun a ha x => mul_left_cancel₀ xB_ne_zero (by
    rw [← hδ, mul_left_comm, ← hδ, map_mul, thetaBdR_algClosureToBdRPlus, s2 a ha, mul_sub])
  have d3 : ∀ κ c, ∃ c', ∀ y, Bd (κ + 1) c y → Bd κ c' (δ y) := fun κ c => by
    obtain ⟨c₁, h1⟩ := s3 (κ + 1)
    refine ⟨c₁ + c, fun y hy => ?_⟩
    have : Bd (κ + 1) (c₁ + c) (y - s (thD p y)) := by
      rw [sub_eq_add_neg]
      refine (hy.mono (by omega)).add (Bd.shift ?_).neg
      obtain ⟨r, d, e⟩ := hy
      rw [← nat_lin, th_bd e]; exact h1 _
    obtain ⟨r, d, e⟩ := this
    rw [hδ] at e
    obtain ⟨r', rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := r) ⟨p ^ (c₁ + c) * δ y - xiBdRPlus p ^ κ * d, by linear_combination -e⟩
    exact ⟨r', d, mul_left_cancel₀ xB_ne_zero (by rw [map_mul] at e; linear_combination e)⟩
  have e1 : ∀ i y, δ^[i] (xiBdRPlus p ^ i * y) = y := fun i y => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Function.iterate_succ_apply, mul_assoc, d1, ih]
  have e2 : ∀ i, ∀ a ∈ K, ∀ x, δ^[i] (fD p a * x) = fD p a * δ^[i] x := fun i a ha x => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, d2 a ha]
  have e3 : ∀ i κ c, ∃ c', ∀ y, Bd (κ + i) c y → Bd κ c' (δ^[i] y) := fun i => by
    induction i with
    | zero => exact fun κ c => ⟨c, fun y h => h⟩
    | succ i ih =>
      intro κ c
      obtain ⟨c₁, h1⟩ := d3 (κ + i) c
      obtain ⟨c₂, h2⟩ := ih κ c₁
      exact ⟨c₂, fun y hy => h2 _ (h1 _ hy)⟩
  refine ⟨AddMonoidHom.mk' (fun x => ∑ i ∈ Finset.range h, xiBdRPlus p ^ (i + 1) * δ^[i + 1] x) fun a b => by
    simp only [iterate_map_add, mul_add, Finset.sum_add_distrib], fun a ha x => ?_, fun j hj y => ?_, ?_⟩
  · simp only [AddMonoidHom.mk'_apply, e2 _ a ha, Finset.mul_sum, mul_left_comm (fD p a)]
  · rw [AddMonoidHom.mk'_apply, ← Finset.sum_range_add_sum_Ico _ hj, Finset.sum_congr rfl
      (g := fun _ => xiBdRPlus p ^ j * y) fun i hi => ?_]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_sub_cancel_left]
      exact Finset.dvd_sum fun i hi => (pow_dvd_pow _ (by have := Finset.mem_Ico.1 hi; omega)).mul_right _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
      rw [pow_add (xiBdRPlus p) i.succ, mul_assoc, e1]
  · choose c hc using fun i => e3 (i + 1) (h + 1) (h + 1 + (i + 1))
    refine ⟨(Finset.range h).sup fun i => 0 + c i, fun z => Bd.sum fun i hi =>
      (Bd.mul ?_ (hc i _ (ι_bd _ z))).mono (Finset.le_sup (f := fun i => 0 + c i) hi)⟩
    rw [← map_pow]; exact Bd.int _
end
end BreuilKisin.LimitsOfData
end
section

open IsLocalRing Ideal

namespace BreuilKisin.PointClosedness
theorem mem_of_sup {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {I J : Ideal R}
    (hJ : J ≠ ⊤) {x : R} (h : ∀ k, x ∈ I ⊔ J ^ k) : x ∈ I := by
  have := IsHausdorff.of_isLocalRing J (R ⧸ I) hJ
  refine Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus this _ fun k => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h k)
  rw [SModEq.zero, map_add, Quotient.eq_zero_iff_mem.2 ha, zero_add]
  have := Submodule.smul_mem_smul (N := (⊤ : Submodule R (R ⧸ I))) (n := 1) hb trivial
  rwa [Algebra.smul_def, mul_one] at this

theorem chevalley_finset_inf_le_iInf_sup_pow {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} (S : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {ι : Type} (J : ι → Ideal S.R)
    (x₀ : ι) (h0 : J x₀ ≠ ⊤) (N : ℕ) :
    ∃ F : Finset ι, F.inf J ≤ iInf J ⊔ maximalIdeal S.R ^ N := by
  classical
  have := S.complete
  have key : ∀ N, ∃ F : Finset ι, ∀ F' : Finset ι,
      F.inf J ≤ F'.inf J ⊔ maximalIdeal S.R ^ (N + 1) := fun N => by
    obtain ⟨K, ⟨-, F, hF⟩, h⟩ := LocalLiftingRing.A.least S N (fun K => ∃ F : Finset ι, F.inf J ≤ K)
      ⟨{x₀}, by simpa using le_maximalIdeal h0⟩ fun K K' _ _ ⟨F, a⟩ ⟨F', b⟩ =>
        ⟨F ∪ F', by rw [Finset.inf_union]; exact inf_le_inf a b⟩
    exact ⟨F, fun F' => hF.trans (h _ le_sup_right ⟨F', le_sup_left⟩)⟩
  choose F hF using key
  refine ⟨F N, fun r hr => ?_⟩
  have step : ∀ i (a : ↥((F (N + i)).inf J)), ∃ b : ↥((F (N + (i + 1))).inf J),
      a.1 - b.1 ∈ maximalIdeal S.R ^ (N + i) := fun i a => by
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 (hF _ (F (N + (i + 1))) a.2)
    exact ⟨⟨b, hb⟩, by rw [← e]; simpa using pow_le_pow_right (Nat.le_succ _) hc⟩
  choose s hs using step
  let f : ∀ i, ↥((F (N + i)).inf J) := fun i => Nat.rec ⟨r, hr⟩ s i
  have hf : ∀ i, (f i).1 - (f (i + 1)).1 ∈ maximalIdeal S.R ^ (N + i) := fun i => hs i _
  obtain ⟨L, hL⟩ := LocalLiftingRing.prec_ex (I := maximalIdeal S.R) (fun i => (f i).1)
    (LocalLiftingRing.cauchy_of fun i => pow_le_pow_right (Nat.le_add_left _ _) (hf i))
  have h1 : ∀ i, r - (f i).1 ∈ maximalIdeal S.R ^ N := fun i => by
    induction i with
    | zero => exact (sub_self r).symm ▸ zero_mem _
    | succ i ih => simpa using add_mem ih (pow_le_pow_right (Nat.le_add_right _ _) (hf i))
  have h2 : L ∈ iInf J := mem_iInf.2 fun x => mem_of_sup (maximalIdeal.isMaximal _).ne_top fun k => by
    have a := hF _ {x} (f k).2
    rw [Finset.inf_singleton] at a
    have b := (sup_le_sup le_rfl (pow_le_pow_right (show k ≤ N + k + 1 by omega)) :
      J x ⊔ _ ≤ J x ⊔ maximalIdeal S.R ^ k) a
    simpa using sub_mem b (mem_sup_right (hL k))
  simpa using add_mem (mem_sup_right (S := iInf J) (add_mem (h1 N) (hL N))) (mem_sup_left h2)

theorem fin_quot {O T : Type} [CommRing O] [CommRing T] [Algebra O T] [IsNoetherianRing T]
    (y : T →+* O) (hy : ∀ o, y (algebraMap O T o) = o) {N : ℕ} {K : Ideal T}
    (hK : RingHom.ker y ^ N ≤ K) : Module.Finite O (T ⧸ K) := by
  have key : ∀ N, ∃ S : Submodule O T, S.FG ∧ ∀ b, ∃ t ∈ S, b - t ∈ RingHom.ker y ^ N := fun N => by
    induction N with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun b => ⟨0, by simp⟩⟩
    | succ N ih =>
      obtain ⟨S, a, b⟩ := ih
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker y ^ N)
      have c : ∀ z ∈ Submodule.span T (s : Set T), ∃ w ∈ Submodule.span O (s : Set T),
          z - w ∈ RingHom.ker y ^ (N + 1) := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem x hx => exact ⟨x, Submodule.subset_span hx, by simp⟩
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add x x' _ _ u v =>
          obtain ⟨w, u1, u2⟩ := u
          obtain ⟨w', v1, v2⟩ := v
          exact ⟨w + w', add_mem u1 v1, by convert add_mem u2 v2 using 1; ring⟩
        | smul c x hx u =>
          obtain ⟨w, u1, u2⟩ := u
          refine ⟨y c • w, Submodule.smul_mem _ _ u1, ?_⟩
          have : (c - algebraMap O T (y c)) * x ∈ RingHom.ker y ^ (N + 1) := by
            rw [pow_succ']
            exact mul_mem_mul (by simp [RingHom.mem_ker, hy]) (hs ▸ hx)
          convert add_mem this (mul_mem_left _ (algebraMap O T (y c)) u2) using 1
          rw [smul_eq_mul, Algebra.smul_def]; ring
      refine ⟨S ⊔ Submodule.span O s, a.sup (Submodule.fg_span s.finite_toSet), fun x => ?_⟩
      obtain ⟨t, t1, t2⟩ := b x
      obtain ⟨w, w1, w2⟩ := c _ (hs ▸ t2)
      exact ⟨t + w, Submodule.add_mem_sup t1 w1, by rwa [← sub_sub]⟩
  obtain ⟨S, a, b⟩ := key N
  refine ⟨?_⟩
  have : S.map (Quotient.mkₐ O K).toLinearMap = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨t, t1, t2⟩ := b x
    exact ⟨t, t1, (Ideal.Quotient.eq.2 (hK t2)).symm⟩
  exact this ▸ a.map _

theorem compl_of {A : Type} [CommRing A] {I J : Ideal A} [IsAdicComplete J A] (k : ℕ)
    (h1 : I ^ (k + 1) ≤ J) (h2 : J ≤ I) : IsAdicComplete I A :=
  { LocalLiftingRing.prec_cof k h1 h2, LocalLiftingRing.haus_of (I := I) (fun x hx => by
      simpa using LocalLiftingRing.haus_eq (I := J) (x := x) (y := 0) fun n => by
        have := hx ((k + 1) * n)
        rw [pow_mul] at this
        simpa using pow_right_mono h1 n this) with }

theorem padicInt_ringHom_ext_of_isHausdorff {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [IsHausdorff (span {(p : C)}) C]
    (f g : ℤ_[p] →+* C) : f = g := RingHom.ext fun z => LocalLiftingRing.haus_eq (I := span {(p : C)}) fun k => by
  obtain ⟨w, hw⟩ := mem_span_singleton.1 (PadicInt.appr_spec k z)
  rw [sub_eq_iff_eq_add.1 hw, span_singleton_pow, mem_span_singleton]
  exact ⟨f w - g w, by simp; ring⟩

theorem pow_dvd {R A : Type} [CommRing R] [CommRing A] [IsNoetherianRing R] (p : ℕ) (𝔪 : Ideal R)
    (f : R →+* A) (h : ∀ r ∈ 𝔪, ∃ m, (p : A) ∣ f r ^ m) (k : ℕ) :
    ∃ N, ∀ N' ≥ N, ∀ r ∈ 𝔪 ^ N', (p : A) ^ k ∣ f r := by
  obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg (I := 𝔪) (J := (span {(p : A)}).comap f)
    (fun r hr => (h r hr).imp fun m e => by simpa [mem_span_singleton] using e)
    (IsNoetherian.noetherian _)
  refine ⟨N * k, fun N' e r hr => ?_⟩
  have := pow_le_pow_right e hr
  rw [pow_mul] at this
  have := le_comap_pow f k (pow_right_mono hN k this)
  rwa [mem_comap, span_singleton_pow, mem_span_singleton] at this

theorem bdd_haus {p : ℕ} {O : Type} [CommRing O] [IsNoetherianRing O]
    [IsAdicComplete (span {(p : O)}) O] {A A' C : Type} [CommRing A] [CommRing A'] [CommRing C]
    {o : O →+* C} {F : A →+* C} {F' : A' →+* C}
    (h : ∃ (k : ℕ) (b : Fin k → C), ∀ a, ∃ c : Fin k → O, F a = ∑ i, o (c i) * b i)
    (h' : ∃ (k : ℕ) (b : Fin k → C), ∀ a, ∃ c : Fin k → O, F' a = ∑ i, o (c i) * b i) {d : C}
    (hd : ∀ k : ℕ, ∃ a a', d = (p : C) ^ k * (F a - F' a')) : d = 0 := by
  let := o.toAlgebra
  obtain ⟨m, b, hb⟩ := h
  obtain ⟨m', b', hb'⟩ := h'
  let L := Submodule.span O (Set.range b ∪ Set.range b')
  have : Module.Finite O L :=
    .span_of_finite _ ((Set.finite_range _).union (Set.finite_range _))
  have hL : ∀ a a', F a - F' a' ∈ L := fun a a' => by
    obtain ⟨c, e⟩ := hb a
    obtain ⟨c', e'⟩ := hb' a'
    rw [e, e']
    exact sub_mem (sum_mem fun i _ => L.smul_mem (c i) (Submodule.subset_span (.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => L.smul_mem (c' i) (Submodule.subset_span (.inr ⟨i, rfl⟩)))
  have hH := IsHausdorff.of_le_jacobson (span {(p : O)}) L (IsAdicComplete.le_jacobson_bot _)
  have d0 : d ∈ L := by obtain ⟨a, a', e⟩ := hd 0; rw [e]; simpa using hL a a'
  refine congrArg Subtype.val (IsHausdorff.haus hH ⟨d, d0⟩ fun k => ?_)
  obtain ⟨a, a', e⟩ := hd k
  have : (⟨d, d0⟩ : L) = (p : O) ^ k • ⟨_, hL a a'⟩ :=
    Subtype.ext (by rw [Submodule.coe_smul, Algebra.smul_def]; simpa using e)
  rw [SModEq.zero, this]
  exact Submodule.smul_mem_smul (pow_mem_pow (mem_span_singleton_self _) k) trivial

theorem loc_krull {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (I : Ideal T)
    {r : T} (h : ∀ N, algebraMap T (Localization.AtPrime 𝔭) r ∈
      (I ⊔ 𝔭 ^ (N + 1)).map (algebraMap T (Localization.AtPrime 𝔭))) : ∃ c ∉ 𝔭, c * r ∈ I := by
  have := mem_of_sup (I := I.map (algebraMap T (Localization.AtPrime 𝔭)))
    (maximalIdeal.isMaximal _).ne_top (x := algebraMap T _ r) fun k => by
      have := h k
      rw [Ideal.map_sup, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at this
      revert this
      exact fun h => SetLike.le_def.1 (sup_le_sup le_rfl (pow_le_pow_right k.le_succ)) h
  obtain ⟨c, hc, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl _ _ _).1 this
  exact ⟨c, hc, e⟩
end BreuilKisin.PointClosedness
end
