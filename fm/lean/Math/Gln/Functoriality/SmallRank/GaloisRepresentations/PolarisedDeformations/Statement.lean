import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Module

namespace PolarisedDeformation
namespace D
def Univ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q), Res F L T E ρb → Q.Ok F L T ρb N →
  (∃ R r, IsUnivG F L T ρb Q R r) ∧ ∀ R r, IsUnivG F L T ρb Q R r → ∀ (x : R.R) (n : ℕ),
    ∃ b ∈ Algebra.adjoin (OE E) {t : R.R | ∃ g ∈ Gal L, t = (r g).val.trace},
      x - b ∈ maximalIdeal R.R ^ n
def Schur : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (H : Subgroup G) (ρb : Rep a (kl l))
  (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), FiniteDimensional ℚ_[l] E → 0 < a → Irr H ρb →
  IsLift E H ρb (maximalIdeal A.R) r →
  (∀ X : Matrix (Fin a) (Fin a) A.R, (∀ g ∈ H, X * (r g).val = (r g).val * X) →
    ∃ c : A.R, X = Matrix.scalar _ c) ∧
  (Submodule.span A.R {X | ∃ g ∈ H, X = (r g).val} = ⊤) ∧
  ∀ r', IsLift E H ρb (maximalIdeal A.R) r' → (∀ g ∈ H, (r' g).val.trace = (r g).val.trace) →
    ∃ β, One A β ∧ ∀ g ∈ H, r' g = cj β r g
def Pts : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) (σ : Rep a (Ol l)) (τ : Fin q → G) (c : Fin q → Ql l),
  Res F L T E ρb → Q.Ok F L T ρb N → GPt F L T ρb Q.P σ → (∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L) →
  (∀ i, IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) σ (τ i) (c i)) →
  ∃ (A : CompleteNoetherianLocalAlgebra E) (y : Pt A) (r : Rep a A.R), Function.Injective y ∧ PolarisedTaylorWilesLift F L T ρb Q A r ∧
    IsPt (Gal L) r (y : A.R →+* Ql l) σ ∧
    ∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → y (ψ (τ i)) = c i
def TWb : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R),
  Res F L T E ρb → Q.Ok F L T ρb N →
  (PolarisedTaylorWilesLift F L T ρb Q A r → (∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ →
    ∀ τ ∈ Ine (Q.P i) ⊓ Gal L, ψ τ - 1 ∈ maximalIdeal A.R ∧
      ∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R) e' ψ', One B β →
        (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) →
        IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) B r' e' ψ' → f (ψ τ) = ψ' τ) ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R), One B β →
      (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) → PolarisedTaylorWilesLift F L T ρb Q B r') ∧
    ∀ y : Pt A, ∃ σ, IsPt (Gal L) r (y : A.R →+* Ql l) σ ∧ GPt F L T ρb Q.P σ) ∧
  (PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r → PolarisedTaylorWilesLift F L T ρb Q A r ∧
    ∀ i, ∃ e, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e 1)
def Frm : Prop := ∀ (a : ℕ) (T : Finset (Ideal Zb)) (h₀ : ℕ), 0 < a → h₀ + 1 = a ^ 2 * T.card →
  ∃ Γ : T → Fin a → Fin a → Option (Fin h₀),
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) R r
    (C : CompleteNoetherianLocalAlgebra E) (j : R.R →ₐ[OE E] C.R) (X : Fin h₀ → C.R), Res F L T E ρb → Q.Ok F L T ρb N →
    IsUnivG F L T ρb Q R r → IsCop (fun _ : Unit => R) h₀ C (fun _ => j) X →
    ∃ γ : T → GL (Fin a) C.R, (∀ P i i', ((γ P).val - 1) i i' = ((Γ P i i').map X).getD 0) ∧
      IsFrm F L T ρb Q C (push (j : R.R →+* C.R) r) γ
def AdEx : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)), Res F L T E ρb → Nonempty (Ad E F L ρb) ∧ ∀ D : Ad E F L ρb,
    GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T ∧
    (∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → GreenbergWilesCohomology.rk D.ad c = a * (a - 1) / 2) ∧
    (l = 2 → ∃ τ : Matrix (Fin a) (Fin a) D.k →ₗ[D.k] D.k, (∀ g ∈ Gal F, ∀ m, τ (D.ad g m) = τ m) ∧
      ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c ∧ ∃ m, m + D.ad c m = 0 ∧ τ m ≠ 0) ∧
    ∀ (q N : ℕ) (Q : TaylorWilesData₂ E q) e, Q.Ok F L T ρb N → D.Prj Q e →
      GreenbergWilesCohomology.Reps F Q.set ∧ Q.set.card = q ∧ (∀ P ∈ Q.set, GreenbergWilesCohomology.Out F T P ∧ loc F P ≤ Gal (cyc (l ^ 2)) ∧
        ∀ g ∈ loc F P, D.ad g (e P) = e P ∧ ∃ n : ℕ, ¬ l ∣ n ∧ D.ad g ^ n = 1)
def TaylorWilesDataExist₂ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (D : Ad E F L ρb) (q N : ℕ), Res F L T E ρb → IsAdequateWithEigenvalues L E ρb →
  Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)) ≤ q →
  ∃ (Q : TaylorWilesData₂ E q) (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k), Q.Ok F L T ρb N ∧ D.Prj Q e ∧
    finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P))) ≤
      a ^ 2 + if l = 2 then 1 else 0
def Gen : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (D : Ad E F L ρb) (q N g : ℕ) (Q : TaylorWilesData₂ E q) e (Rv : T → CompleteNoetherianLocalAlgebra E) ρv C r γ f,
  Res F L T E ρb → Q.Ok F L T ρb N → D.Prj Q e → AreUniversalLocalLifts L ρb Rv ρv → IsFrm F L T ρb Q C r γ →
  Cls L ρv r γ f → Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ g + a ^ 2 + 1 →
  ∃ x : Fin g → C.R, (∀ i, x i ∈ maximalIdeal C.R) ∧
    maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C
def Rel : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Rv : T → CompleteNoetherianLocalAlgebra E) ρv C r γ f, Res F L T E ρb → l ≠ 2 →
  (∃ g ∈ Gal L, g ∉ Gal (cyc l)) → AreUniversalLocalLifts L ρb Rv ρv → IsFrm F L T ρb (TaylorWilesData₂.nil E) C r γ →
  Cls L ρv r γ f → ∃ (g n : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R)
    (π : R.R →ₐ[OE E] C.R) (b : Fin n → R.R), IsCop Rv g R f' x ∧ Function.Surjective π ∧
    (∀ P, π.comp (f' P) = f P) ∧ RingHom.ker π = Ideal.span (Set.range b) ∧
    n ≤ g + 1 + finrank ℚ F * (a * (a - 1) / 2)
def HeckeOperatorsExtend : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) (M : Type) [AddCommGroup M]
  [Module (OE E) M] [Module.Finite (OE E) M] [Module.Free (OE E) M] (X : Type) [Finite X]
  (r : X → Rep a (Ol l)) (W : X → Submodule (Ql l) (Ql l ⊗[OE E] M)) (t : G → Module.End (OE E) M)
  (Dn : Set G), FiniteDimensional ℚ_[l] E → Dn ⊆ Gal L → (Gal L : Set G) ⊆ closure Dn →
  (∀ x, IsRep (Gal L) (r x)) → ⨆ x, W x = ⊤ →
  (∀ g ∈ Dn, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql l) w = (gen (r x) g).val.trace • w) →
  ∃ t' : G → Module.End (OE E) M, (∀ g ∈ Dn, t' g = t g) ∧
    (∀ g ∈ Gal L, ∀ x, ∀ w ∈ W x, (t' g).baseChange (Ql l) w = (gen (r x) g).val.trace • w) ∧
    ∀ g ∈ Gal L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal L → ∀ m, ∃ m',
      t' g' m - t' g m = ((l : OE E) ^ n) • m'
end D

def GaloisPatchingTheorem : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (κ : Type) [Finite κ] (S : κ → Ideal Zb → Rep a (Ol l) → Prop) (d : ℕ)
  (M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)) (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep a (Rv P).R)
  (J : κ → ∀ P, Ideal (Rv P).R), Res F L T E ρb → IsAdequateWithEigenvalues L E ρb → Sys F L T ρb S M₀ →
  AreUniversalLocalLifts L ρb Rv ρv → (∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P)) →
  ∃ (g h : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R)
    (φ : PS E h →ₐ[OE E] R.R) (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E h)),
    IsCop Rv g R f x ∧ g + (a ^ 2 * T.card + finrank ℚ F * (a * (a - 1) / 2)) ≤ h ∧
    (∀ k, Mod R h d φ (ψ k) ∧ loI f (J k) ≤ RingHom.ker (ψ k)) ∧
    (∀ k k' r i j, ψ k r i j - ψ k' r i j ∈ maximalIdealExtension E (PS E h)) ∧
    (∀ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : T, IsPt (loc L P.1) (ρv P) (y.comp (f P) : (Rv P).R →+* Ql l) σ) ∧
      ∀ k, y ∈ V R (RingHom.ker (ψ k)) ↔ ∃ z, Iso (Gal L) (gen σ) (gen ((M₀ k).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
      ∃ (z : R.R →ₐ[OE E] A.R) (γ : T → GL (Fin a) A.R), (∀ P, One A (γ P)) ∧
        Cls L ρv r γ (fun P => z.comp (f P)) ∧ (∀ i, z (φ (MvPowerSeries.X i)) = 0) ∧
        ∀ g ∈ Gal L, ∀ i, (r g).val.charpoly.coeff i ∈ z.range

def KhareWintenbergerGaloisForm : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep a (Rv P).R) (Z : ∀ P, Set (Pt (Rv P)))
  (e : T → ℕ), Res F L T E ρb → l ≠ 2 → (∃ g ∈ Gal L, g ∉ Gal (cyc l)) → AreUniversalLocalLifts L ρb Rv ρv →
  (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P))) →
  a ^ 2 * T.card + finrank ℚ F * (a * (a - 1) / 2) ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R) (γ : T → GL (Fin a) A.R) f, PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
    (∀ P, One A (γ P)) → Cls L ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal L, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ ∧ ∀ P : T, ∃ (γ : GL (Fin a) (Ol l))
    (y : Pt (Rv P)), y ∈ V _ (van _ (Z P)) ∧ IsPt (loc L P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)

end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ}

section MI
variable {R : Type} [CommRing R] {I J : Ideal R} {X Y : Matrix (Fin a) (Fin a) R}
def EntriesMemIdeal₂ (I : Ideal R) (X : Matrix (Fin a) (Fin a) R) : Prop := ∀ i j, X i j ∈ I
theorem EntriesMemIdeal₂.add (h : EntriesMemIdeal₂ I X) (h' : EntriesMemIdeal₂ I Y) : EntriesMemIdeal₂ I (X + Y) := fun i j => by
  simpa using I.add_mem (h i j) (h' i j)
theorem EntriesMemIdeal₂.sub (h : EntriesMemIdeal₂ I X) (h' : EntriesMemIdeal₂ I Y) : EntriesMemIdeal₂ I (X - Y) := fun i j => by
  simpa using I.sub_mem (h i j) (h' i j)
theorem EntriesMemIdeal₂.neg (h : EntriesMemIdeal₂ I X) : EntriesMemIdeal₂ I (-X) := fun i j => by simpa using I.neg_mem (h i j)
theorem EntriesMemIdeal₂.mul_left (Z : Matrix (Fin a) (Fin a) R) (h : EntriesMemIdeal₂ I X) : EntriesMemIdeal₂ I (Z * X) := fun i j => by
  rw [Matrix.mul_apply]; exact I.sum_mem fun k _ => I.mul_mem_left _ (h k j)
theorem EntriesMemIdeal₂.mul_right (Z : Matrix (Fin a) (Fin a) R) (h : EntriesMemIdeal₂ I X) : EntriesMemIdeal₂ I (X * Z) := fun i j => by
  rw [Matrix.mul_apply]; exact I.sum_mem fun k _ => I.mul_mem_right _ (h i k)
theorem EntriesMemIdeal₂.mul {m n : ℕ} (h : EntriesMemIdeal₂ (I ^ m) X) (h' : EntriesMemIdeal₂ (I ^ n) Y) : EntriesMemIdeal₂ (I ^ (m + n)) (X * Y) :=
  fun i j => by
    rw [Matrix.mul_apply, pow_add]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem EntriesMemIdeal₂.mono (h : EntriesMemIdeal₂ I X) (e : I ≤ J) : EntriesMemIdeal₂ J X := fun i j => e (h i j)
end MI

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem EntriesMemIdeal₂.eq_zero (A : CompleteNoetherianLocalAlgebra E) {X : Matrix (Fin a) (Fin a) A.R}
    (h : ∀ n, EntriesMemIdeal₂ (maximalIdeal A.R ^ n) X) : X = 0 := by
  have := A.complete
  ext i j; exact haus_eq (I := maximalIdeal A.R) fun n => by simpa using h n i j

theorem MI_maximalIdeal_iff_mapMatrix_eq_zero (A : CompleteNoetherianLocalAlgebra E) {X : Matrix (Fin a) (Fin a) A.R} :
    EntriesMemIdeal₂ (maximalIdeal A.R) X ↔ (rr A).mapMatrix X = 0 := by
  simp only [EntriesMemIdeal₂, ← ker_residueMap, RingHom.mem_ker]
  exact ⟨fun h => by ext i j; exact h i j, fun h i j => congrFun (congrFun h i) j⟩

noncomputable def nw {R : Type} [CommRing R] (X : Matrix (Fin a) (Fin a) R) :
    ℕ → Matrix (Fin a) (Fin a) R
  | 0 => X
  | n + 1 => 3 * nw X n ^ 2 - 2 * nw X n ^ 3

theorem newton (A : CompleteNoetherianLocalAlgebra E) (M X : Matrix (Fin a) (Fin a) A.R) (hX : ∀ Y, Commute M Y → Commute X Y)
    (h0 : EntriesMemIdeal₂ (maximalIdeal A.R) (X * X - X)) :
    ∃ e, e * e = e ∧ EntriesMemIdeal₂ (maximalIdeal A.R) (e - X) ∧ ∀ Y, Commute M Y → Commute e Y := by
  set m := maximalIdeal A.R
  have hc : ∀ n, ∀ Y, Commute M Y → Commute (nw X n) Y := by
    intro n; induction n with
    | zero => exact hX
    | succ n ih =>
      intro Y hY; have := ih Y hY; simp only [nw]
      exact ((Commute.ofNat_left 3 Y).mul_left (this.pow_left 2)).sub_left
        ((Commute.ofNat_left 2 Y).mul_left (this.pow_left 3))
  have hd : ∀ n, EntriesMemIdeal₂ (m ^ (n + 1)) (nw X n * nw X n - nw X n) := by
    intro n; induction n with
    | zero => simpa [nw] using h0
    | succ n ih =>
      have e : nw X (n + 1) * nw X (n + 1) - nw X (n + 1) = (nw X n * nw X n - nw X n) *
          (nw X n * nw X n - nw X n) * (4 * (nw X n * nw X n - nw X n) - 3) := by
        simp only [nw]; noncomm_ring
      rw [e]
      exact ((ih.mul ih).mul_right _).mono (Ideal.pow_le_pow_right (by omega))
  have hs : ∀ n, EntriesMemIdeal₂ (m ^ n) (nw X n - nw X (n + 1)) := fun n => by
    have e : nw X n - nw X (n + 1) = (nw X n * nw X n - nw X n) * (2 * nw X n - 1) := by
      simp only [nw]; noncomm_ring
    rw [e]; exact ((hd n).mul_right _).mono (Ideal.pow_le_pow_right n.le_succ)
  have := A.complete
  choose L hL using fun i j => prec_ex (I := m) (fun n => nw X n i j) (cauchy_of fun n => hs n i j)
  let e : Matrix (Fin a) (Fin a) A.R := Matrix.of L
  have he : ∀ n, EntriesMemIdeal₂ (m ^ n) (nw X n - e) := fun n i j => hL i j n
  refine ⟨e, ?_, ?_, fun Y hY => ?_⟩
  · rw [← sub_eq_zero]; apply EntriesMemIdeal₂.eq_zero A; intro n
    have : e * e - e = -((nw X n - e) * e) - nw X n * (nw X n - e) + (nw X n * nw X n - nw X n) +
        (nw X n - e) := by noncomm_ring
    rw [this]
    exact (((((he n).mul_right _).neg).sub ((he n).mul_left _)).add
      ((hd n).mono (Ideal.pow_le_pow_right n.le_succ))).add (he n)
  · have : e - X = -(nw X 1 - e) - (nw X 0 - nw X 1) := by simp only [nw]; noncomm_ring
    rw [this]
    have h1 := he 1
    rw [pow_one] at h1
    have h2 : EntriesMemIdeal₂ m (nw X 0 - nw X 1) := by
      have e : nw X 0 - nw X 1 = (X * X - X) * (2 * X - 1) := by simp only [nw]; noncomm_ring
      rw [e]; exact h0.mul_right _
    exact h1.neg.sub h2
  · show e * Y = Y * e
    rw [← sub_eq_zero]; apply EntriesMemIdeal₂.eq_zero A; intro n
    have : e * Y - Y * e = -((nw X n - e) * Y) + Y * (nw X n - e) + (nw X n * Y - Y * nw X n) := by
      noncomm_ring
    rw [this, (hc n Y hY).eq, sub_self, add_zero]
    exact (((he n).mul_right _).neg).add ((he n).mul_left _)
end df1
end PolarisedDeformation
end
section

open scoped Matrix

namespace PolarisedDeformation
namespace df1
variable {a : ℕ}

theorem eig_vec {K : Type} [Field K] {S : Matrix (Fin a) (Fin a) K} {α : K} (h : S.charpoly.IsRoot α) :
    ∃ v ≠ 0, S *ᵥ v = α • v := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨v, hv, e⟩ := h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply] at e
  rw [← e]; ext i; simp [Matrix.mulVec_diagonal]

theorem proj {K : Type} [Field K] (S : Matrix (Fin a) (Fin a) K) (d : ℕ) (hd : S ^ d = 1)
    (c α b : K) (hc : c * d = 1) (hb : b * α = 1) (hα : S.charpoly.IsRoot α) :
    (∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j) * (∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j) =
      ∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j ∧
    (S - α • 1) * ∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j = 0 ∧
    IsUnit ((S - α • 1) * (1 - ∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j) +
      ∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j) := by
  obtain ⟨v0, hv0, hS0⟩ := eig_vec hα
  have hpow : ∀ {N : Matrix (Fin a) (Fin a) K} {v} {β : K}, N *ᵥ v = β • v → ∀ k, (N ^ k) *ᵥ v = β ^ k • v :=
      fun {N v β} h k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have hαd : α ^ d = 1 := by
    have := hpow hS0 d
    rw [hd, Matrix.one_mulVec] at this
    have h2 : (α ^ d - 1) • v0 = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  have hbd : b ^ d = 1 := by rw [← one_pow d, ← hb, mul_pow, hαd, mul_one]
  set T := b • S with hTdef
  have hT : T ^ d = 1 := by rw [hTdef, smul_pow, hd, hbd, one_smul]
  set e := ∑ j ∈ Finset.range d, (c * b ^ j) • S ^ j with hedef
  have he : e = c • ∑ j ∈ Finset.range d, T ^ j := by
    simp only [hedef, hTdef, smul_pow, Finset.smul_sum, smul_smul]
  have hsum : ∑ j ∈ Finset.range d, T ^ (j + 1) = ∑ j ∈ Finset.range d, T ^ j := by
    have h1 := Finset.sum_range_succ' (fun j => T ^ j) d
    have h2 := Finset.sum_range_succ (fun j => T ^ j) d
    rw [hT] at h2; rw [pow_zero] at h1
    exact add_right_cancel (h1.symm.trans h2)
  have hTe : T * e = e := by
    rw [he, mul_smul_comm, Finset.mul_sum]
    simp only [← pow_succ']; rw [hsum]
  have hTj : ∀ j, T ^ j * e = e := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hTe, ih]
  have hSα : S = α • T := by rw [hTdef, smul_smul, mul_comm, hb, one_smul]
  have hSe : (S - α • 1) * e = 0 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hSα, smul_mul_assoc, hTe, sub_self]
  have hcomm : Commute S e := by
    rw [he]
    exact (Commute.sum_right _ _ _ fun j _ => ((Commute.refl S).smul_right b).pow_right j).smul_right c
  have hidem : e * e = e := by
    rw [he, smul_mul_assoc, Finset.sum_mul]
    simp only [← he, hTj, Finset.sum_const, Finset.card_range, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, hc, one_smul]
  refine ⟨hidem, hSe, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hU⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have heS : e * (S - α • 1) = 0 := by
    rw [← (hcomm.sub_left ((Commute.one_left e).smul_left α)).eq]; exact hSe
  have hev : e *ᵥ v = 0 := by
    have : e * ((S - α • 1) * (1 - e) + e) = e := by rw [mul_add, ← mul_assoc, heS, zero_mul, zero_add, hidem]
    rw [← this, ← Matrix.mulVec_mulVec, hU, Matrix.mulVec_zero]
  have hSv : S *ᵥ v = α • v := by
    have : (S - α • 1) *ᵥ v = 0 := by
      have h := hU
      rw [Matrix.add_mulVec, hev, add_zero, mul_sub, mul_one, hSe, sub_zero] at h
      exact h
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this
  have hTv : ∀ j, (T ^ j) *ᵥ v = v := fun j => by
    rw [hpow (β := 1) (by rw [hTdef, Matrix.smul_mulVec, hSv, smul_smul, hb]) j, one_pow, one_smul]
  have hsv : ∀ k, (∑ j ∈ Finset.range k, T ^ j) *ᵥ v = (k : K) • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Matrix.add_mulVec, ih, hTv, Nat.cast_succ, add_smul, one_smul]
  have : e *ᵥ v = v := by rw [he, Matrix.smul_mulVec, hsv, smul_smul, hc, one_smul]
  exact hv (this.symm.trans hev)
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem map_smul' (A : CompleteNoetherianLocalAlgebra E) (x : A.R) (X : Matrix (Fin a) (Fin a) A.R) :
    (rr A).mapMatrix (x • X) = rr A x • (rr A).mapMatrix X := by ext i j; simp

theorem map_alg (A : CompleteNoetherianLocalAlgebra E) (α : OE E) :
    (rr A).mapMatrix (algebraMap (OE E) (Matrix (Fin a) (Fin a) A.R) α) = rs E α • 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, residueMap_algebraMap₃, h]

theorem unit_of_map (A : CompleteNoetherianLocalAlgebra E) {X : Matrix (Fin a) (Fin a) A.R} (h : IsUnit ((rr A).mapMatrix X)) :
    IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [← notMem_maximalIdeal, ← ker_residueMap, RingHom.mem_ker, RingHom.map_det]; exact h.ne_zero

theorem isUnit_of_residue_ne_zero₂ (A : CompleteNoetherianLocalAlgebra E) {x : A.R} (h : rr A x ≠ 0) : IsUnit x := by
  rwa [← notMem_maximalIdeal, ← ker_residueMap, RingHom.mem_ker]

theorem ex_e (A : CompleteNoetherianLocalAlgebra E) (M : Matrix (Fin a) (Fin a) A.R) (s : GL (Fin a) (kl l))
    (hM : (rr A).mapMatrix M = s.val) (hs : ¬ l ∣ orderOf s) (α : OE E)
    (hα : s.val.charpoly.IsRoot (rs E α)) :
    ∃ e, e * e = e ∧ (∀ Y, Commute M Y → Commute e Y) ∧
      EntriesMemIdeal₂ (maximalIdeal A.R) ((M - algebraMap (OE E) _ α) * e) ∧
      IsUnit ((M - algebraMap (OE E) _ α) * (1 - e) + e) := by
  set d := orderOf s
  have hsd : s.val ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hdk : (d : kl l) ≠ 0 := fun h => hs ((CharP.cast_eq_zero_iff (kl l) l d).1 h)
  obtain ⟨v0, hv0, hS0⟩ := eig_vec hα
  have hα0 : rs E α ≠ 0 := fun h0 => hv0 (by
    rw [h0, zero_smul] at hS0
    rw [← Matrix.one_mulVec v0, ← s.inv_mul, ← Matrix.mulVec_mulVec, hS0, Matrix.mulVec_zero])
  have hdA : IsUnit (d : A.R) := isUnit_of_residue_ne_zero₂ A (by rwa [map_natCast])
  have hαA : IsUnit (algebraMap (OE E) A.R α) := isUnit_of_residue_ne_zero₂ A (by rwa [residueMap_algebraMap₃])
  set c : A.R := ↑hdA.unit⁻¹
  set b : A.R := ↑hαA.unit⁻¹
  have hc : rr A c * d = 1 := by
    rw [← map_natCast (rr A), ← map_mul, show c * d = 1 from hdA.val_inv_mul, map_one]
  have hb : rr A b * rs E α = 1 := by
    rw [← residueMap_algebraMap₃ A, ← map_mul, show b * algebraMap (OE E) A.R α = 1 from hαA.val_inv_mul, map_one]
  obtain ⟨p1, p2, p3⟩ := proj s.val d hsd (rr A c) (rs E α) (rr A b) hc hb hα
  set E0 := ∑ j ∈ Finset.range d, (c * b ^ j) • M ^ j
  have hE0 : (rr A).mapMatrix E0 = ∑ j ∈ Finset.range d, (rr A c * rr A b ^ j) • s.val ^ j := by
    simp only [E0, map_sum, map_smul', map_pow, hM, map_mul]
  obtain ⟨e, he, hme, hce⟩ := newton A M E0
    (fun Y hY => Commute.sum_left _ _ _ fun j _ => (hY.pow_left j).smul_left _)
    ((MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by rw [map_sub, map_mul, hE0, p1, sub_self]))
  have hee : (rr A).mapMatrix e = (rr A).mapMatrix E0 := by
    rw [← sub_eq_zero, ← map_sub]; exact (MI_maximalIdeal_iff_mapMatrix_eq_zero A).1 hme
  refine ⟨e, he, hce, (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 ?_, unit_of_map A ?_⟩
  · rw [map_mul, map_sub, hM, map_alg, hee, hE0, p2]
  · rw [map_add, map_mul, map_sub, map_sub, map_one, hM, map_alg, hee, hE0]; exact p3

theorem shrink (A : CompleteNoetherianLocalAlgebra E) {C X D : Matrix (Fin a) (Fin a) A.R}
    (h : EntriesMemIdeal₂ (maximalIdeal A.R) C ∨ EntriesMemIdeal₂ (maximalIdeal A.R) D) (e : X = C * X * D) : X = 0 := by
  apply EntriesMemIdeal₂.eq_zero A; intro n
  induction n with
  | zero => intro i j; simp
  | succ n ih =>
    rw [e]
    rcases h with h | h
    · rw [← pow_one (maximalIdeal A.R)] at h
      exact ((h.mul ih).mul_right D).mono (by rw [add_comm])
    · rw [← pow_one (maximalIdeal A.R)] at h
      exact (ih.mul_left C).mul h
    
theorem uniq_e (A : CompleteNoetherianLocalAlgebra E) {N e1 e2 : Matrix (Fin a) (Fin a) A.R} (h1 : e1 * e1 = e1) (h2 : e2 * e2 = e2)
    (c1 : Commute N e1) (c2 : Commute N e2) (m1 : EntriesMemIdeal₂ (maximalIdeal A.R) (N * e1))
    (m2 : EntriesMemIdeal₂ (maximalIdeal A.R) (N * e2)) (u1 : IsUnit (N * (1 - e1) + e1))
    (u2 : IsUnit (N * (1 - e2) + e2)) : e1 = e2 := by
  set f1 := 1 - e1
  set f2 := 1 - e2
  have hf1 : f1 * f1 = f1 := by simp only [f1, mul_sub, sub_mul, mul_one, one_mul, h1]; abel
  have hf2 : f2 * f2 = f2 := by simp only [f2, mul_sub, sub_mul, mul_one, one_mul, h2]; abel
  have hfe2 : f2 * e2 = 0 := by simp only [f2, sub_mul, one_mul, h2, sub_self]
  have hef1 : e1 * f1 = 0 := by simp only [f1, mul_sub, mul_one, h1, sub_self]
  have cf1 : Commute N f1 := (Commute.one_right N).sub_right c1
  have cf2 : Commute N f2 := (Commute.one_right N).sub_right c2
  obtain ⟨V, hV⟩ := u2.exists_right_inv
  obtain ⟨W, hW⟩ := u1.exists_left_inv
  have k1 : f2 * N = N * f2 := cf2.eq.symm
  have k2 : e1 * N = N * e1 := c1.eq.symm
  have k3 : f1 * N = N * f1 := cf1.eq.symm
  have k4 : e2 * N = N * e2 := c2.eq.symm
  have hX : e1 * f2 = 0 := by
    apply shrink A (C := N * e1) (D := V) (Or.inl m1)
    have hXU : e1 * f2 * (N * f2 + e2) = N * (e1 * f2) := by
      calc e1 * f2 * (N * f2 + e2) = e1 * (f2 * N) * f2 + e1 * (f2 * e2) := by noncomm_ring
        _ = (e1 * N) * (f2 * f2) := by rw [hfe2, k1]; noncomm_ring
        _ = N * (e1 * f2) := by rw [hf2, k2, mul_assoc]
    calc e1 * f2 = e1 * f2 * ((N * f2 + e2) * V) := by rw [hV, mul_one]
      _ = N * (e1 * f2) * V := by rw [← mul_assoc, hXU]
      _ = N * e1 * (e1 * f2) * V := by rw [mul_assoc N e1, ← mul_assoc e1 e1, h1]
  have hY : f1 * e2 = 0 := by
    apply shrink A (C := W) (D := N * e2) (Or.inr m2)
    have hUY : (N * f1 + e1) * (f1 * e2) = (f1 * e2) * (N * e2) :=
      calc (N * f1 + e1) * (f1 * e2) = N * (f1 * f1) * e2 + (e1 * f1) * e2 := by noncomm_ring
        _ = f1 * N * e2 := by rw [hef1, hf1, k3]; noncomm_ring
        _ = f1 * e2 * (N * e2) := by
          rw [mul_assoc f1 e2, ← mul_assoc e2 N, k4, mul_assoc N e2 e2, h2, mul_assoc]
    calc f1 * e2 = (W * (N * f1 + e1)) * (f1 * e2) := by rw [hW, one_mul]
      _ = W * (f1 * e2) * (N * e2) := by rw [mul_assoc, hUY, ← mul_assoc]
  have a1 : e1 = e1 * e2 := by
    have : e1 = e1 * e2 + e1 * f2 := by simp only [f2, mul_sub, mul_one]; abel
    rwa [hX, add_zero] at this
  have a2 : e2 = e1 * e2 := by
    have : e2 = e1 * e2 + f1 * e2 := by simp only [f1, sub_mul, one_mul]; abel
    rwa [hY, add_zero] at this
  rw [a1, ← a2]

theorem ne_e (A : CompleteNoetherianLocalAlgebra E) (M e : Matrix (Fin a) (Fin a) A.R) (s : GL (Fin a) (kl l))
    (hM : (rr A).mapMatrix M = s.val) (α : OE E) (hα : s.val.charpoly.IsRoot (rs E α))
    (hu : IsUnit ((M - algebraMap (OE E) _ α) * (1 - e) + e)) : ∃ i j, IsUnit (e i j) := by
  by_contra hne
  push_neg at hne
  have h0 : (rr A).mapMatrix e = 0 := by
    ext i j; simpa [← ker_residueMap] using (mem_maximalIdeal _).2 (hne i j)
  obtain ⟨v, hv, hSv⟩ := eig_vec hα
  have := hu.map (rr A).mapMatrix
  rw [map_add, map_mul, map_sub, map_sub, map_one, hM, map_alg, h0, sub_zero, mul_one, add_zero] at this
  apply hv
  obtain ⟨w, hw⟩ := this
  have h1 : (s.val - rs E α • 1) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hSv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  rw [← Matrix.one_mulVec v, ← w.inv_mul, ← Matrix.mulVec_mulVec, hw, h1, Matrix.mulVec_zero]
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ} {H : Subgroup G} {ρb : Rep a (kl l)}

theorem red_eq {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : IsLift E H ρb (maximalIdeal A.R) r) {g : G}
    (hg : g ∈ H) : Matrix.GeneralLinearGroup.map (rr A) (r g) = ρb g :=
  (red_iff A _ _).1 (hL.red g hg)

theorem hom_b {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : IsLift E H ρb (maximalIdeal A.R) r) :
    IsHom H ρb := fun x hx y hy => by
  rw [← red_eq hL (H.mul_mem hx hy), hL.hom x hx y hy, map_mul, red_eq hL hx, red_eq hL hy]

theorem bas_b (ha : 0 < a) (hH : IsHom H ρb) (hI : Irr H ρb) :
    ∃ g : Fin a × Fin a → G, (∀ p, g p ∈ H) ∧
      IsUnit (Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2) := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent (kl l) ((fun g => (ρb g).val) '' H)
  let B0 := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, burnside ha hH hI])
  let B := B0.reindex (B0.indexEquiv (Matrix.stdBasis (kl l) (Fin a) (Fin a)))
  have hB : ∀ p, ∃ g ∈ H, (ρb g).val = B p := fun p => by
    have hm : B p ∈ b := by
      rw [show B p = ((B0.indexEquiv (Matrix.stdBasis (kl l) (Fin a) (Fin a))).symm p : b) by
        simp [B, B0]]
      exact Subtype.prop _
    obtain ⟨g, hg, e⟩ := hb hm
    exact ⟨g, hg, e⟩
  choose g hg e using hB
  refine ⟨g, hg, ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have := B.linearIndependent.map' (LinearEquiv.curry (kl l) (kl l) (Fin a) (Fin a)).symm.toLinearMap
    (LinearEquiv.ker _)
  convert this using 1 <;> first | rfl | (ext q p; simp [Matrix.col, e]; rfl)

theorem bas_A {A : CompleteNoetherianLocalAlgebra E} {g : Fin a × Fin a → G} (hg : ∀ p, g p ∈ H)
    (hu : IsUnit (Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2)) {r : Rep a A.R}
    (hL : IsLift E H ρb (maximalIdeal A.R) r) (X : Matrix (Fin a) (Fin a) A.R) :
    ∃ c : Fin a × Fin a → A.R, X = ∑ q, c q • (r (g q)).val := by
  let M : Matrix (Fin a × Fin a) (Fin a × Fin a) A.R := Matrix.of fun p q => (r (g q)).val p.1 p.2
  have hM : (rr A).mapMatrix M = Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2 := by
    ext p q
    exact congrArg (fun u : GL (Fin a) (kl l) => u.val p.1 p.2) (red_eq hL (hg q))
  have hdet : IsUnit M.det := by
    rw [← notMem_maximalIdeal, ← ker_residueMap, RingHom.mem_ker, RingHom.map_det, hM]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  refine ⟨M⁻¹ *ᵥ (fun p => X p.1 p.2), ?_⟩
  have h1 : M *ᵥ (M⁻¹ *ᵥ (fun p => X p.1 p.2)) = fun p => X p.1 p.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  ext j k
  have := congrFun h1 (j, k)
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at this
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← this]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem rel {A : CompleteNoetherianLocalAlgebra E} {g : Fin a × Fin a → G} (hg : ∀ p, g p ∈ H)
    (hu : IsUnit (Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2)) {r r' : Rep a A.R}
    (hL : IsLift E H ρb (maximalIdeal A.R) r) (hL' : IsLift E H ρb (maximalIdeal A.R) r')
    (htr : ∀ g ∈ H, (r' g).val.trace = (r g).val.trace) {ι : Type} [Fintype ι] (c : ι → A.R)
    (h : ι → G) (hh : ∀ i, h i ∈ H) (e : ∑ i, c i • (r (h i)).val = 0) :
    ∑ i, c i • (r' (h i)).val = 0 := by
  have ht : ∀ k ∈ H, ((∑ i, c i • (r' (h i)).val) * (r' k).val).trace = 0 := fun k hk => by
    have e1 : ∀ i, (r' (h i)).val * (r' k).val = (r' (h i * k)).val := fun i => by
      rw [← Units.val_mul, ← hL'.hom _ (hh i) _ hk]
    have e2 : ∀ i, (r (h i)).val * (r k).val = (r (h i * k)).val := fun i => by
      rw [← Units.val_mul, ← hL.hom _ (hh i) _ hk]
    have : ((∑ i, c i • (r' (h i)).val) * (r' k).val).trace =
        ((∑ i, c i • (r (h i)).val) * (r k).val).trace := by
      simp only [Finset.sum_mul, Matrix.smul_mul, e1, e2, Matrix.trace_sum, Matrix.trace_smul,
        htr _ (H.mul_mem (hh _) hk)]
    rw [this, e, zero_mul, Matrix.trace_zero]
  ext j k
  obtain ⟨d, hd⟩ := bas_A hg hu hL' (Matrix.single k j 1)
  have := congrArg (fun Z => ((∑ i, c i • (r' (h i)).val) * Z).trace) hd
  simp only [Matrix.trace_mul_single, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, ht _ (hg _), smul_zero, Finset.sum_const_zero] at this
  simpa using this

theorem sum_smul_val_eq_transfer {A : CompleteNoetherianLocalAlgebra E} {g : Fin a × Fin a → G} (hg : ∀ p, g p ∈ H)
    (hu : IsUnit (Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2)) {r r' : Rep a A.R}
    (hL : IsLift E H ρb (maximalIdeal A.R) r) (hL' : IsLift E H ρb (maximalIdeal A.R) r')
    (htr : ∀ g ∈ H, (r' g).val.trace = (r g).val.trace) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → A.R) (h : ι → G) (hh : ∀ i, h i ∈ H) (d : κ → A.R) (k : κ → G) (hk : ∀ i, k i ∈ H)
    (e : ∑ i, c i • (r (h i)).val = ∑ i, d i • (r (k i)).val) :
    ∑ i, c i • (r' (h i)).val = ∑ i, d i • (r' (k i)).val := by
  have := rel hg hu hL hL' htr (Sum.elim c (-d)) (Sum.elim h k) (fun i => by cases i <;> simp [hh, hk])
    (by simp [Fintype.sum_sum_type, neg_smul, e])
  simpa [Fintype.sum_sum_type, neg_smul, sub_eq_zero, ← sub_eq_add_neg] using this

end df1

open df1 in
theorem D.schur : D.Schur := fun l a _ E H ρb A r _ ha hI hL => by
  obtain ⟨g, hg, hu⟩ := bas_b ha (hom_b hL) hI
  refine ⟨fun X hX => ?_, ?_, fun r' hL' htr => ?_⟩
  · have hc : ∀ Y : Matrix (Fin a) (Fin a) A.R, X * Y = Y * X := fun Y => by
      obtain ⟨c, rfl⟩ := bas_A hg hu hL Y
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hX _ (hg _)]
    obtain ⟨c, hc'⟩ := Matrix.mem_range_scalar_of_commute_single (M := X) fun i j _ => (hc _).symm
    exact ⟨c, hc'.symm⟩
  · refine eq_top_iff.2 fun X _ => ?_
    obtain ⟨c, rfl⟩ := bas_A hg hu hL X
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g q, hg q, rfl⟩)
  · let o : Fin a := ⟨0, ha⟩
    choose cI hcI using fun i => bas_A hg hu hL (Matrix.single i o 1)
    let F : Fin a → Matrix (Fin a) (Fin a) A.R := fun i => ∑ q, cI i q • (r' (g q)).val
    let β : Matrix (Fin a) (Fin a) A.R := Matrix.of fun x z => F z x o
    have hst : ∀ h ∈ H, ∀ y, ∑ z, (r h).val z y • F z = (r' h).val * F y := fun h hh y => by
      have := sum_smul_val_eq_transfer hg hu hL hL' htr (fun p : Fin a × (Fin a × Fin a) => (r h).val p.1 y * cI p.1 p.2)
        (fun p => g p.2) (fun p => hg _) (cI y) (fun q => h * g q) (fun q => H.mul_mem hh (hg q)) ?_
      · rw [Fintype.sum_prod_type] at this
        simp only [mul_smul, ← Finset.smul_sum] at this
        have e : ∀ q, (r' (h * g q)).val = (r' h).val * (r' (g q)).val := fun q => by
          rw [hL'.hom _ hh _ (hg q), Units.val_mul]
        simp only [F, this, e, Finset.mul_sum, Matrix.mul_smul]
      · have e1 : ∑ q, cI y q • (r (h * g q)).val = (r h).val * Matrix.single y o 1 := by
          rw [hcI y, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [hL.hom _ hh _ (hg q), Units.val_mul, Matrix.mul_smul]
        rw [e1]
        rw [Fintype.sum_prod_type]
        simp only [mul_smul, ← Finset.smul_sum, ← hcI]
        ext x w
        by_cases hw : o = w <;> simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, hw]
    have hrr : ∀ q x w, rr A ((r' (g q)).val x w) = rr A ((r (g q)).val x w) := fun q x w =>
      (congrArg (fun u : GL (Fin a) (kl l) => u.val x w) (red_eq hL' (hg q))).trans
        (congrArg (fun u : GL (Fin a) (kl l) => u.val x w) (red_eq hL (hg q))).symm
    have hβ : ∀ i j, rr A (β i j) = (1 : GL (Fin a) (kl l)).val i j := fun i j => by
      have := congrArg (fun Z : Matrix (Fin a) (Fin a) A.R => rr A (Z i o)) (hcI j)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at this
      simp only [β, F, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, hrr, ← this]
      simp [Matrix.single_apply, Matrix.one_apply, eq_comm]
    obtain ⟨u, hu⟩ := GL_lift A β 1 hβ
    refine ⟨u, fun i j => ?_, fun h hh => ?_⟩
    · rw [← ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub, hu, hβ]
      rcases eq_or_ne i j with rfl | hij <;> simp [Matrix.one_apply, *]
    · have hc : u.val * (r h).val = (r' h).val * u.val := by
        rw [hu]; ext x y
        have := congrArg (fun Z : Matrix (Fin a) (Fin a) A.R => Z x o) (hst h hh y)
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
        simp only [β, F, Matrix.mul_apply, Matrix.of_apply] at this ⊢
        rw [← this]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [cj, eq_mul_inv_iff_mul_eq]; exact Units.ext (by simp [hc])

end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace df2

theorem mapOne {C : Type} [CommRing C] [IsLocalRing C] {a : ℕ} (M : Matrix (Fin a) (Fin a) C) :
    (∀ i j, (M - 1) i j ∈ maximalIdeal C) ↔ (residue C).mapMatrix M = 1 := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, this, Matrix.one_apply]
    split_ifs <;> simp
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [Matrix.sub_apply, ← residue_eq_zero_iff, map_sub, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

theorem isU {C : Type} [CommRing C] [IsLocalRing C] {a : ℕ} (M : Matrix (Fin a) (Fin a) C)
    (h : (residue C).mapMatrix M = 1) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, h,
    Matrix.det_one]
  exact one_ne_zero

noncomputable def mkU {C : Type} [CommRing C] [IsLocalRing C] {a : ℕ} (M : Matrix (Fin a) (Fin a) C)
    (h : (residue C).mapMatrix M = 1) : GL (Fin a) C := (isU M h).unit

theorem mkU_val {C : Type} [CommRing C] [IsLocalRing C] {a : ℕ} (M : Matrix (Fin a) (Fin a) C)
    (h : (residue C).mapMatrix M = 1) : (mkU M h).val = M := IsUnit.unit_spec _

theorem exGam (a : ℕ) (T : Finset (Ideal Zb)) (h₀ : ℕ) (ha : 0 < a) (hh : h₀ + 1 = a ^ 2 * T.card) :
    ∃ (P₀ : T) (Γ : T → Fin a → Fin a → Option (Fin h₀)) (ι : Fin h₀ → T × Fin a × Fin a),
      (∀ P i i', Γ P i i' = none ↔ (P = P₀ ∧ i = ⟨0, ha⟩ ∧ i' = ⟨0, ha⟩)) ∧
      (∀ P i i' k, Γ P i i' = some k → ι k = (P, i, i')) ∧
      (∀ k, Γ (ι k).1 (ι k).2.1 (ι k).2.2 = some k) := by
  have hT : T.Nonempty := by
    rw [← Finset.card_pos]; rcases Nat.eq_zero_or_pos T.card with h | h
    · simp [h] at hh
    · exact h
  obtain ⟨P₀, hP₀⟩ := hT
  let x₀ : T × Fin a × Fin a := (⟨P₀, hP₀⟩, ⟨0, ha⟩, ⟨0, ha⟩)
  have hc : Fintype.card {x : T × Fin a × Fin a // ¬ x = x₀} = h₀ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    have : T.card * (a * a) = h₀ + 1 := by rw [hh]; ring
    omega
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨⟨P₀, hP₀⟩, fun P i i' => if h : (P, i, i') = x₀ then none else some (e ⟨_, h⟩),
    fun k => (e.symm k).1, ?_, ?_, ?_⟩
  · intro P i i'
    by_cases h : (P, i, i') = x₀
    · simp only [h, dite_true, true_iff]; simp only [x₀, Prod.mk.injEq] at h; exact h
    · simp only [h, dite_false, reduceCtorEq, false_iff]
      intro h'; apply h; simp only [x₀, Prod.mk.injEq]; exact h'
  · intro P i i' k hk
    by_cases h : (P, i, i') = x₀
    · simp [h] at hk
    · simp only [h, dite_false, Option.some.injEq] at hk
      subst hk; exact congrArg Subtype.val (e.symm_apply_apply _)
  · intro k
    have h := (e.symm k).2
    simp only [h, dite_false, Option.some.injEq]
    exact (congrArg e (Subtype.ext rfl)).trans (e.apply_symm_apply k)
end df2
end PolarisedDeformation
end
section

open scoped Matrix
open Module

namespace PolarisedDeformation.df3
variable {k : Type} [Field k] {a : ℕ}

lemma eq_zero_of_forall_trace_mul_eq_zero {X : Matrix (Fin a) (Fin a) k} (h : ∀ Y, (X * Y).trace = 0) : X = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace_mul_single] using this

lemma det_alt (h2 : (2 : k) = 0) (ha : Odd a) {B : Matrix (Fin a) (Fin a) k} (hB : Bᵀ = B)
    (hd : ∀ i, B i i = 0) : B.det = 0 := by
  classical
  rw [Matrix.det_apply]
  have hp : ∀ σ : Equiv.Perm (Fin a), ∏ i, B (σ⁻¹ i) i = ∏ i, B (σ i) i := fun σ => by
    rw [← Equiv.prod_comp σ (fun i => B (σ⁻¹ i) i)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show σ⁻¹ (σ j) = j by simp]
    have := congrFun (congrFun hB (σ j)) j
    rwa [Matrix.transpose_apply] at this
  refine Finset.sum_ninvolution (fun σ => σ⁻¹) (fun σ => ?_) (fun σ hσ => ?_)
    (fun _ => Finset.mem_univ _) (fun σ => inv_inv σ)
  · rw [hp, Equiv.Perm.sign_inv, ← two_smul ℕ, two_smul ℕ]
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat, h2, zero_smul]
  · intro he
    apply hσ
    have h1 : σ ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← he]; exact inv_mul_cancel σ
    have h3 := Equiv.Perm.two_dvd_card_support h1
    have : ∃ i, σ i = i := by
      by_contra hn
      push Not at hn
      have : σ.support = Finset.univ := Finset.eq_univ_of_forall fun i => Equiv.Perm.mem_support.2 (hn i)
      rw [this, Finset.card_univ, Fintype.card_fin] at h3
      exact (Nat.not_even_iff_odd.2 ha) (even_iff_two_dvd.2 h3)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hd]), smul_zero]

lemma exists_diag (h2 : (2 : k) = 0) (ha : Odd a) {B : Matrix (Fin a) (Fin a) k} (hB : Bᵀ = B)
    (hd : B.det ≠ 0) : ∃ i, B i i ≠ 0 := by
  by_contra h; push Not at h; exact hd (det_alt h2 ha hB h)

lemma symm_of (ha : Odd a) (A : GL (Fin a) k)
    (h : ∀ X, A.val * (A.val * Xᵀ * A⁻¹.val)ᵀ * A⁻¹.val = X) : A.valᵀ = A.val := by
  have h1 : A.val * A⁻¹.val = 1 := A.mul_inv
  have h2 : A⁻¹.val * A.val = 1 := A.inv_mul
  set M := A.val * (A⁻¹.val)ᵀ with hM
  have hNM : (A.valᵀ * A⁻¹.val) * M = 1 := by
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹.val, h2, Matrix.one_mul,
      ← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have hc : ∀ X, M * X = X * M := fun X => by
    have e := h X
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at e
    calc M * X = M * X * ((A.valᵀ * A⁻¹.val) * M) := by rw [hNM, Matrix.mul_one]
      _ = (A.val * ((A⁻¹.val)ᵀ * (X * A.valᵀ)) * A⁻¹.val) * M := by
          simp only [hM, Matrix.mul_assoc]
      _ = X * M := by rw [e]
  obtain ⟨c, hcM⟩ := Matrix.mem_range_scalar_of_commute_single (M := M) fun i j _ => (hc _).symm
  have hA : A.val = c • A.valᵀ := by
    calc A.val = M * A.valᵀ := by
          rw [hM, Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one]
      _ = c • A.valᵀ := by rw [← hcM, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hAt : A.valᵀ = c • A.val := by
    conv_lhs => rw [hA]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose]
  have hd : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have hne : A.val ≠ 0 := fun h0 => by
    haveI : Nonempty (Fin a) := ⟨⟨0, ha.pos⟩⟩
    exact hd (by rw [h0, Matrix.det_zero])
  have hc2 : c * c = 1 := by
    have : (c * c - 1) • A.val = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← hAt, ← hA, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hne
  rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
  · rw [hAt, one_smul]
  · have e2 : (2 : k) = 0 := by
      have := congrArg Matrix.det hAt
      rw [Matrix.det_transpose, neg_one_smul, Matrix.det_neg, Fintype.card_fin, ha.neg_one_pow,
        neg_one_mul, eq_neg_iff_add_eq_zero, ← two_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hd
    rw [hAt, neg_one_smul]
    have : ∀ x : k, -x = x := fun x => by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, e2, zero_mul]
    ext i j; simp [this]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module

namespace PolarisedDeformation.df3
variable {k : Type} [Field k] {a : ℕ}

def skewSymmetrization (k : Type) [Field k] (a : ℕ) : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k where
  toFun Y := Y - Yᵀ
  map_add' X Y := by rw [Matrix.transpose_add]; abel
  map_smul' c X := by rw [Matrix.transpose_smul, smul_sub]; rfl

def strictUpperEntries (k : Type) [Field k] (a : ℕ) :
    Matrix (Fin a) (Fin a) k →ₗ[k] ((Σ j : Fin a, Fin j.val) → k) where
  toFun Z p := Z ⟨p.2.val, lt_trans p.2.2 p.1.2⟩ p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_range_skew : finrank k (LinearMap.range (skewSymmetrization k a)) = a * (a - 1) / 2 := by
  let φ := (strictUpperEntries k a).domRestrict (LinearMap.range (skewSymmetrization k a))
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨Z, Y, rfl⟩ hZ
    rw [LinearMap.mem_ker] at hZ
    ext i j : 3
    simp only [Submodule.coe_zero, Matrix.zero_apply]
    have hz : ∀ i j : Fin a, i.val < j.val → skewSymmetrization k a Y i j = 0 := fun i j h => by
      exact congrFun hZ ⟨j, ⟨i.val, h⟩⟩
    show skewSymmetrization k a Y i j = 0
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hz i j h
    · have : i = j := Fin.ext h
      subst this; simp [skewSymmetrization]
    · have := hz j i h
      simp only [skewSymmetrization, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.transpose_apply] at this ⊢
      rw [← neg_sub, this, neg_zero]
  have surj : Function.Surjective φ := by
    intro v
    let Y : Matrix (Fin a) (Fin a) k := Matrix.of fun i j => if h : i.val < j.val then v ⟨j, ⟨i.val, h⟩⟩ else 0
    refine ⟨⟨skewSymmetrization k a Y, Y, rfl⟩, funext fun p => ?_⟩
    obtain ⟨j, i⟩ := p
    have h0 := i.isLt
    have h1 : ¬ (j.val < i.val) := by omega
    show Y _ j - Y j _ = v ⟨j, i⟩
    simp only [Y, Matrix.of_apply]
    rw [dif_pos h0, dif_neg h1, sub_zero]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨inj, surj⟩),
    Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) a, Finset.sum_range_id]

def rmul (A : GL (Fin a) k) : Matrix (Fin a) (Fin a) k ≃ₗ[k] Matrix (Fin a) (Fin a) k where
  toFun X := X * A.val
  invFun X := X * A⁻¹.val
  map_add' X Y := Matrix.add_mul _ _ _
  map_smul' c X := Matrix.smul_mul _ _ _
  left_inv X := by simp [Matrix.mul_assoc]
  right_inv X := by simp [Matrix.mul_assoc]

lemma rk_out (A : GL (Fin a) k) (hA : A.valᵀ = A.val)
    (f : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k)
    (hf : ∀ X, f X = -(A.val * Xᵀ * A⁻¹.val)) :
    finrank k (LinearMap.range (LinearMap.id + f)) = a * (a - 1) / 2 := by
  have e : LinearMap.id + f =
      ((rmul A).symm : _ →ₗ[k] _) ∘ₗ skewSymmetrization k a ∘ₗ (rmul A : _ →ₗ[k] _) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.add_apply, LinearMap.id_apply, hf, LinearMap.comp_apply]
    show X + -(A.val * Xᵀ * A⁻¹.val) = (X * A.val - (X * A.val)ᵀ) * A⁻¹.val
    rw [Matrix.transpose_mul, hA, Matrix.sub_mul, Matrix.mul_assoc X, A.mul_inv, Matrix.mul_one,
      sub_eq_add_neg, Matrix.mul_assoc]
  rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearEquiv.finrank_map_eq, finrank_range_skew]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {a : ℕ}

lemma tr_nd' {X : Matrix (Fin a) (Fin a) k} (h : ∀ Y, (Y * X).trace = 0) : X = 0 :=
  eq_zero_of_forall_trace_mul_eq_zero fun Y => by rw [Matrix.trace_mul_comm]; exact h Y

lemma span_desc (ha : 0 < a) (ι : k →+* kl l) {H : Subgroup G} {ρb : Rep a (kl l)}
    (ρ : G → Matrix (Fin a) (Fin a) k) (hb : IsHom H ρb) (hi : Irr H ρb)
    (he : ∀ g ∈ H, (ρ g).map ι = (ρb g).val) : Submodule.span k (ρ '' H) = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span k (ρ '' H) := by
    by_contra h; push Not at h; exact hne (eq_top_iff.2 fun x _ => h x)
  obtain ⟨f, hf, hf'⟩ := (Submodule.span k (ρ '' H)).exists_dual_map_eq_bot_of_notMem hx
    inferInstance
  let Y : Matrix (Fin a) (Fin a) k := Matrix.of fun j i => f (Matrix.single i j 1)
  have hfY : ∀ X, f X = (X * Y).trace := fun X => by
    have : f X = ∑ i, ∑ j, X i j * f (Matrix.single i j 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this]
    simp [Matrix.trace, Matrix.mul_apply, Y]
  have hz : ∀ g ∈ H, ((ρb g).val * Y.map ι).trace = 0 := fun g hg => by
    have e1 : ((ρ g * Y).map ι).trace = ι ((ρ g * Y).trace) := by
      rw [Matrix.trace, Matrix.trace, map_sum]; rfl
    rw [← he g hg, ← Matrix.map_mul, e1, ← hfY]
    have : f (ρ g) ∈ (Submodule.span k (ρ '' H)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf'] at this
    rw [(Submodule.mem_bot k).1 this, map_zero]
  let Φ : Matrix (Fin a) (Fin a) (kl l) →ₗ[kl l] kl l :=
    Matrix.traceLinearMap (Fin a) (kl l) (kl l) ∘ₗ LinearMap.mulRight (kl l) (Y.map ι)
  have hle : Submodule.span (kl l) ((fun g => (ρb g).val) '' H) ≤ LinearMap.ker Φ :=
    Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact hz g hg)
  rw [burnside ha hb hi, top_le_iff, LinearMap.ker_eq_top] at hle
  have hY : Y.map ι = 0 := tr_nd' fun Z => LinearMap.congr_fun hle Z
  have hY' : Y = 0 := by
    ext i j; have := congrFun (congrFun hY i) j
    simpa using this
  apply hf
  rw [hfY, hY', Matrix.mul_zero, Matrix.trace_zero]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PolarisedDeformation.df3
variable {k : Type} [Field k] {a : ℕ}

lemma brauer_nesbitt_carayol_of_span {H : Subgroup G} (r r' : G → Matrix (Fin a) (Fin a) k)
    (h1 : r 1 = 1) (h1' : r' 1 = 1)
    (hr : ∀ g ∈ H, ∀ h ∈ H, r (g * h) = r g * r h) (hr' : ∀ g ∈ H, ∀ h ∈ H, r' (g * h) = r' g * r' h)
    (hs : Submodule.span k (r '' H) = ⊤) (hs' : Submodule.span k (r' '' H) = ⊤)
    (e : ∀ g ∈ H, (r g).trace = (r' g).trace) :
    ∃ X : GL (Fin a) k, ∀ g ∈ H, r' g = X.val * r g * X⁻¹.val := by
  classical
  let f : MonoidAlgebra k H →ₐ[k] Matrix (Fin a) (Fin a) k := MonoidAlgebra.lift k _ H
    ⟨⟨fun g => r g, h1⟩, fun a b => hr _ a.2 _ b.2⟩
  let f' : MonoidAlgebra k H →ₐ[k] Matrix (Fin a) (Fin a) k := MonoidAlgebra.lift k _ H
    ⟨⟨fun g => r' g, h1'⟩, fun a b => hr' _ a.2 _ b.2⟩
  have hf : ∀ g : H, f (MonoidAlgebra.of k H g) = r g := fun g => by simp [f]
  have hf' : ∀ g : H, f' (MonoidAlgebra.of k H g) = r' g := fun g => by simp [f']
  have sj : ∀ (r : G → Matrix (Fin a) (Fin a) k) (f : MonoidAlgebra k H →ₐ[k] Matrix (Fin a) (Fin a) k),
      Submodule.span k (r '' H) = ⊤ → (∀ g : H, f (MonoidAlgebra.of k H g) = r g) →
      Function.Surjective f := fun r f hs hf X => by
    have : Submodule.span k (r '' H) ≤ LinearMap.range f.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, hf ⟨g, hg⟩⟩)
    exact this (hs ▸ Submodule.mem_top)
  have tr : ∀ a, (f a).trace = (f' a).trace := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [hf, hf', e g g.2]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have kr : ∀ (f f' : MonoidAlgebra k H →ₐ[k] Matrix (Fin a) (Fin a) k), Function.Surjective f →
      (∀ a, (f a).trace = (f' a).trace) → ∀ a, f' a = 0 → f a = 0 := fun f f' hs tr a ha => by
    ext i j
    obtain ⟨b, hb⟩ := hs (Matrix.single j i 1)
    have := tr (a * b)
    rw [map_mul, map_mul, ha, hb] at this
    simpa [Matrix.trace_mul_single] using this
  have hk : RingHom.ker f = RingHom.ker f' := Ideal.ext fun a =>
    ⟨kr f' f (sj r' f' hs' hf') (fun a => (tr a).symm) a, kr f f' (sj r f hs hf) tr a⟩
  let φ : Matrix (Fin a) (Fin a) k ≃ₐ[k] Matrix (Fin a) (Fin a) k :=
    ((Ideal.quotientKerAlgEquivOfSurjective (sj r f hs hf)).symm.trans
      (Ideal.quotientEquivAlgOfEq k hk)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (sj r' f' hs' hf'))
  have hφ : ∀ a, φ (f a) = f' a := fun a => by
    have : (Ideal.quotientKerAlgEquivOfSurjective (sj r f hs hf)).symm (f a) =
        Ideal.Quotient.mk _ a := by rw [AlgEquiv.symm_apply_eq]; rfl
    simp only [φ, AlgEquiv.trans_apply, this]; rfl
  obtain ⟨T, hT⟩ := ((Matrix.toLinAlgEquiv'.symm.trans φ).trans
    Matrix.toLinAlgEquiv').eq_linearEquivConjAlgEquiv
  have key : ∀ M, φ M = LinearMap.toMatrix' (T : (Fin a → k) →ₗ[k] _) * M *
      LinearMap.toMatrix' (T.symm : (Fin a → k) →ₗ[k] _) := fun M => by
    apply Matrix.toLin'.injective
    have := congrArg (fun ψ => ψ (Matrix.toLinAlgEquiv' M)) hT
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    exact this
  refine ⟨⟨LinearMap.toMatrix' (T : (Fin a → k) →ₗ[k] _), LinearMap.toMatrix' (T.symm : (Fin a → k) →ₗ[k] _),
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩,
    fun g hg => ?_⟩
  rw [← hf ⟨g, hg⟩, ← hf' ⟨g, hg⟩, ← hφ, key]
  rfl

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}

lemma cm_sub (h : CM F L) : Gal L ≤ Gal F := Gal_anti h.le
lemma cm_conj (h : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  by_cases hsL : s ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem hsL hg) ((Gal L).inv_mem hsL)
  · refine h.two _ ((Gal F).mul_mem hs (cm_sub h hg)) _ ((Gal F).inv_mem hs) (fun h1 => hsL ?_)
      (fun h1 => hsL (by simpa using (Gal L).inv_mem h1))
    simpa using (Gal L).mul_mem h1 ((Gal L).inv_mem hg)
lemma cm_conj' (h : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) : s⁻¹ * g * s ∈ Gal L := by
  simpa using cm_conj h ((Gal F).inv_mem hs) hg

lemma eps_mul (g h : G) : eps l (g * h) = eps l g * eps l h := by
  simp only [eps]
  rw [show (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv from rfl, map_mul]
  simp
lemma eps_one : eps l 1 = 1 := by
  simp only [eps]
  rw [show (1 : G).toRingEquiv = 1 from rfl, map_one]
  simp
lemma integralCyclotomicChar_mul (g h : G) : integralCyclotomicChar E (g * h) = integralCyclotomicChar E g * integralCyclotomicChar E h := Subtype.ext (eps_mul g h)
lemma integralCyclotomicChar_one : integralCyclotomicChar E 1 = 1 := Subtype.ext eps_one

lemma generalLinearGroup_map_injective₂ {k K : Type} [Field k] [CommRing K] [Nontrivial K] (ι : k →+* K) {X Y : GL (Fin a) k}
    (h : Matrix.GeneralLinearGroup.map ι X = Matrix.GeneralLinearGroup.map ι Y) : X = Y := by
  ext i j
  exact ι.injective (congrArg (fun Z : GL (Fin a) K => Z.val i j) h)

variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)

lemma e_mul (g h : G) : D.e (g * h) = D.e g * D.e h :=
  D.ι.injective (by rw [map_mul, D.e_eq, D.e_eq, D.e_eq, integralCyclotomicChar_mul, map_mul])
lemma e_one : D.e 1 = 1 := D.ι.injective (by rw [map_one, D.e_eq, integralCyclotomicChar_one, map_one])
lemma e_inv (g : G) : D.e g * D.e g⁻¹ = 1 := by rw [← e_mul, mul_inv_cancel, e_one]
lemma e_ne (g : G) : D.e g ≠ 0 := fun h0 => by simpa [h0] using e_inv D g

variable (hR : Res F L T E ρb)
include hR

lemma rho_mul {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) : D.ρ (g * h) = D.ρ g * D.ρ h := by
  apply generalLinearGroup_map_injective₂ D.ι
  have e1 := D.ρ_eq _ ((Gal L).mul_mem hg hh)
  simp only [push] at e1
  rw [e1, hR.ovr.1 g hg h hh, map_mul, ← D.ρ_eq g hg, ← D.ρ_eq h hh]; rfl
lemma rho_one : D.ρ 1 = 1 := by
  have := rho_mul D hR (Gal L).one_mem (Gal L).one_mem
  rw [one_mul] at this
  simpa using this
lemma rho_inv {g : G} (hg : g ∈ Gal L) : (D.ρ g⁻¹).val * (D.ρ g).val = 1 := by
  rw [← Units.val_mul, ← rho_mul D hR ((Gal L).inv_mem hg) hg, inv_mul_cancel, rho_one D hR]; rfl
lemma rho_inv' {g : G} (hg : g ∈ Gal L) : (D.ρ g).val * (D.ρ g⁻¹).val = 1 := by
  simpa using rho_inv D hR ((Gal L).inv_mem hg)

lemma span_rho (ha : 0 < a) : Submodule.span D.k ((fun g => (D.ρ g).val) '' Gal L) = ⊤ :=
  span_desc ha D.ι _ hR.ovr.1 (hR.irr.mono inf_le_left) fun g hg => by
    have := D.ρ_eq g hg; rw [← this]; rfl

lemma rho_inv_eq {g : G} (hg : g ∈ Gal L) : (D.ρ g)⁻¹ = D.ρ g⁻¹ :=
  (eq_inv_of_mul_eq_one_left (Units.ext (rho_inv D hR hg))).symm

lemma ad_rho_in {s h : G} (hs : s ∈ Gal L) (hh : h ∈ Gal L) :
    D.ad s (D.ρ h).val = (D.ρ (s * h * s⁻¹)).val := by
  rw [D.inn s hs, rho_inv_eq D hR hs, ← Units.val_mul, ← Units.val_mul, ← rho_mul D hR hs hh,
    ← rho_mul D hR ((Gal L).mul_mem hs hh) ((Gal L).inv_mem hs)]
lemma ad_rho_out {s h : G} (hs : s ∈ Gal F) (hsL : s ∉ Gal L) (hh : h ∈ Gal L) :
    D.ad s (D.ρ h).val = -(D.e h⁻¹ ^ (a - 1) • (D.ρ (s * h⁻¹ * s⁻¹)).val) := by
  obtain ⟨A, hA, hX⟩ := D.out s hs hsL
  rw [hX]
  congr 1
  have hr := hA _ ((Gal L).inv_mem hh)
  set c := D.e h⁻¹ ^ (a - 1)
  set R := (D.ρ (s * h⁻¹ * s⁻¹)).val
  have hQP : (D.ρ h⁻¹).valᵀ * (D.ρ h).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, rho_inv' D hR hh, Matrix.transpose_one]
  calc A.val * (D.ρ h).valᵀ * A⁻¹.val = c • (R * A.val * (D.ρ h⁻¹).valᵀ) * (D.ρ h).valᵀ * A⁻¹.val := by
        rw [hr]
    _ = c • (R * (A.val * A⁻¹.val)) := by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (R * A.val), hQP, Matrix.mul_one,
          Matrix.mul_assoc]
    _ = c • R := by rw [A.mul_inv, Matrix.mul_one]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)

lemma e_conj (h t : G) : D.e (h * t * h⁻¹) = D.e t := by
  rw [e_mul, e_mul, mul_comm (D.e h), mul_assoc, e_inv, mul_one]

variable (hR : Res F L T E ρb)
include hR

lemma ad_hom (ha : 0 < a) : IsHom (Gal F) D.ad := by
  intro g hg h hh
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on (span_rho D hR ha) ?_
  rintro _ ⟨t, ht, rfl⟩
  show D.ad (g * h) (D.ρ t).val = D.ad g (D.ad h (D.ρ t).val)
  have hgh := (Gal F).mul_mem hg hh
  have hti := (Gal L).inv_mem ht
  by_cases hgL : g ∈ Gal L <;> by_cases hhL : h ∈ Gal L
  · rw [ad_rho_in D hR ((Gal L).mul_mem hgL hhL) ht, ad_rho_in D hR hhL ht,
      ad_rho_in D hR hgL (cm_conj hR.cm hh ht)]
    rw [show g * (h * t * h⁻¹) * g⁻¹ = g * h * t * (g * h)⁻¹ by group]
  · have hghL : g * h ∉ Gal L := fun h1 => hhL (by simpa using (Gal L).mul_mem ((Gal L).inv_mem hgL) h1)
    rw [ad_rho_out D hR hgh hghL ht, ad_rho_out D hR hh hhL ht, map_neg, LinearEquiv.map_smul,
      ad_rho_in D hR hgL (cm_conj hR.cm hh hti)]
    rw [show g * (h * t⁻¹ * h⁻¹) * g⁻¹ = g * h * t⁻¹ * (g * h)⁻¹ by group]
  · have hghL : g * h ∉ Gal L := fun h1 => hgL (by simpa using (Gal L).mul_mem h1 ((Gal L).inv_mem hhL))
    rw [ad_rho_out D hR hgh hghL ht, ad_rho_in D hR hhL ht,
      ad_rho_out D hR hg hgL (cm_conj hR.cm (cm_sub hR.cm hhL) ht)]
    rw [show (h * t * h⁻¹)⁻¹ = h * t⁻¹ * h⁻¹ by group, e_conj,
      show g * (h * t⁻¹ * h⁻¹) * g⁻¹ = g * h * t⁻¹ * (g * h)⁻¹ by group]
  · have hghL : g * h ∈ Gal L := hR.cm.two g hg h hh hgL hhL
    rw [ad_rho_in D hR hghL ht, ad_rho_out D hR hh hhL ht, map_neg, LinearEquiv.map_smul,
      ad_rho_out D hR hg hgL (cm_conj hR.cm hh hti)]
    rw [show (h * t⁻¹ * h⁻¹)⁻¹ = h * t * h⁻¹ by group, e_conj,
      show g * (h * t * h⁻¹) * g⁻¹ = g * h * t * (g * h)⁻¹ by group, smul_neg, neg_neg, smul_smul,
      ← mul_pow, mul_comm, e_inv, one_pow, one_smul]

lemma ad_one : D.ad 1 = 1 := by
  ext X : 1
  rw [D.inn 1 (Gal L).one_mem, rho_one D hR]
  simp

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)

lemma e_cyc {g : G} {n : ℕ} (h : ∀ z : Qb, z ^ l = 1 → g z = z ^ n) : D.e g = n := by
  apply D.ι.injective
  rw [D.e_eq, map_natCast]
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have : rs E (integralCyclotomicChar E g) = IsLocalRing.residue (Ol l) e := by
    simp only [rs, RingHom.comp_apply]
    congr 1
    exact Subtype.ext he.symm
  rw [this, he', modCyclotomicCharacter_eq₂ h, map_natCast]

lemma tr_ad {g : G} (hg : g ∈ Gal F) (m m' : Matrix (Fin a) (Fin a) D.k) :
    (D.ad g m * D.ad g m').trace = (m * m').trace := by
  by_cases hgL : g ∈ Gal L
  · rw [D.inn g hgL, D.inn g hgL]
    have : (D.ρ g).val * m * (D.ρ g)⁻¹.val * ((D.ρ g).val * m' * (D.ρ g)⁻¹.val) =
        (D.ρ g).val * (m * m') * (D.ρ g)⁻¹.val := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (D.ρ g)⁻¹.val, Units.inv_mul, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · obtain ⟨A, -, hX⟩ := D.out g hg hgL
    rw [hX, hX, neg_mul_neg]
    have : A.val * mᵀ * A⁻¹.val * (A.val * m'ᵀ * A⁻¹.val) = A.val * (m' * m)ᵀ * A⁻¹.val := by
      simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      rw [← Matrix.mul_assoc A⁻¹.val, Units.inv_mul, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.trace_transpose, Matrix.trace_mul_comm]

variable (hR : Res F L T E ρb)
include hR

lemma ad_triv {g : G} (hgL : g ∈ Gal L) (h : ρb g = 1) : D.ad g = 1 := by
  have h1 : D.ρ g = 1 := generalLinearGroup_map_injective₂ D.ι (by rw [map_one]; exact (D.ρ_eq g hgL).trans h)
  ext X : 1
  rw [D.inn g hgL, h1]; simp

lemma adjoint_smooth : LocalLiftingRing.Sm (Gal F) D.ad := by
  obtain ⟨N, hN, hN1⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN
  refine ⟨L ⊔ N, inferInstance, fun g hg hgN => ?_⟩
  have hgL : g ∈ Gal L := Gal_anti le_sup_left hgN
  exact ad_triv D hR hgL (hN1 g hgL (Gal_anti le_sup_right hgN))

lemma fin_k : Finite D.k := by
  haveI := (oEx l E hR.fd).1
  have hm : ∀ x, D.ι x ∈ (rs E).range := fun x => by rw [← D.rng]; exact ⟨x, rfl⟩
  exact Finite.of_injective (fun x => (⟨D.ι x, hm x⟩ : (rs E).range))
    fun x y h => D.ι.injective (congrArg Subtype.val h)

theorem setup (ha : 0 < a) : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T where
  prime := Fact.out
  tr := hR.cm.tr
  fin := fin_k D hR
  char := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  fd := inferInstance
  fd' := inferInstance
  hom := ad_hom D hR ha
  hom' := fun g hg h hh => by
    ext X : 1
    rw [D.tw _ ((Gal F).mul_mem hg hh), ad_hom D hR ha g hg h hh, e_mul]
    show _ = D.ad' g (D.ad' h X)
    rw [D.tw h hh, D.tw g hg, LinearEquiv.map_smul, smul_smul]; rfl
  sm := adjoint_smooth D hR
  left m h := eq_zero_of_forall_trace_mul_eq_zero fun Y => by rw [← D.B_eq]; exact h Y
  right m' h := tr_nd' fun Y => by rw [← D.B_eq]; exact h Y
  tw g hg n hn m m' := by
    rw [D.B_eq, D.B_eq, D.tw g hg, Matrix.mul_smul, Matrix.trace_smul, tr_ad D hg, e_cyc D hn,
      smul_eq_mul]
  reps := hR.reps
  ne := hR.ne
  ell := hR.ell
  unr P hP hO g hg := by
    have hgL := hR.cm.unr P hP hg
    exact ad_triv D hR hgL (hR.unr P hP hO (fun i => i.elim0) g ⟨hg.1, hgL⟩)

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)

lemma conj_sq {c : G} (h : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  ext x
  apply φ.injective
  show φ (c (c x)) = φ x
  rw [hφ, hφ, Complex.conj_conj]

lemma inv_symm {k : Type} [Field k] (A : GL (Fin a) k) (hA : A.valᵀ = A.val) :
    A⁻¹.valᵀ = A⁻¹.val := by
  calc A⁻¹.valᵀ = A⁻¹.valᵀ * (A.val * A⁻¹.val) := by rw [A.mul_inv, Matrix.mul_one]
    _ = (A.val * A⁻¹.val)ᵀ * A⁻¹.val := by
        rw [← Matrix.mul_assoc, ← hA, ← Matrix.transpose_mul, hA]
    _ = A⁻¹.val := by rw [A.mul_inv, Matrix.transpose_one, Matrix.one_mul]

variable (hR : Res F L T E ρb)
include hR

lemma conj_A {c : G} (hc : c ∈ Gal F) (hcc : GreenbergWilesCohomology.Conj c) : ∃ A : GL (Fin a) D.k, A.valᵀ = A.val ∧
    ∀ X, D.ad c X = -(A.val * Xᵀ * A⁻¹.val) := by
  obtain ⟨A, -, hX⟩ := D.out c hc (hR.cm.cx c hcc)
  refine ⟨A, symm_of hR.odd A fun X => ?_, hX⟩
  have h1 := ad_hom D hR hR.odd.pos c hc c hc
  rw [conj_sq hcc, ad_one D hR] at h1
  have h2 : D.ad c (D.ad c X) = X := (LinearEquiv.congr_fun h1 X).symm
  have h3 : -(A.val * (-(A.val * Xᵀ * A⁻¹.val))ᵀ * A⁻¹.val) = X := by rw [← hX, ← hX]; exact h2
  simpa [Matrix.transpose_neg] using h3

lemma rk_conj {c : G} (hc : c ∈ Gal F) (hcc : GreenbergWilesCohomology.Conj c) : GreenbergWilesCohomology.rk D.ad c = a * (a - 1) / 2 := by
  obtain ⟨A, hA, hX⟩ := conj_A D hR hc hcc
  exact rk_out A hA _ hX

lemma exists_conj_F : ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, φ, hc⟩
  have := hR.cm.tr.2
  haveI := hR.cm.tr.1
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp F.val.toRingHom)) ⟨x, hx⟩

lemma two_clause (hl : l = 2) : ∃ τ : Matrix (Fin a) (Fin a) D.k →ₗ[D.k] D.k,
    (∀ g ∈ Gal F, ∀ m, τ (D.ad g m) = τ m) ∧
    ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c ∧ ∃ m, m + D.ad c m = 0 ∧ τ m ≠ 0 := by
  have h2 : (2 : D.k) = 0 := by
    have := (congrArg (Nat.cast : ℕ → D.k) hl).symm.trans (setup D hR hR.odd.pos).char
    exact_mod_cast this
  have hneg : ∀ x : D.k, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  refine ⟨Matrix.traceLinearMap (Fin a) D.k D.k, fun g hg m => ?_, ?_⟩
  · simp only [Matrix.traceLinearMap_apply]
    by_cases hgL : g ∈ Gal L
    · rw [D.inn g hgL, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    · obtain ⟨A, -, hX⟩ := D.out g hg hgL
      rw [hX, Matrix.trace_neg, hneg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
        Matrix.one_mul, Matrix.trace_transpose]
  obtain ⟨c, hc, hcc⟩ := exists_conj_F hR
  obtain ⟨A, hA, hX⟩ := conj_A D hR hc hcc
  have hA' := inv_symm A hA
  obtain ⟨i, hi⟩ := exists_diag h2 hR.odd hA'
    ((Matrix.isUnit_iff_isUnit_det _).1 A⁻¹.isUnit).ne_zero
  refine ⟨c, hc, hcc, Matrix.single i i 1 * A⁻¹.val, ?_, ?_⟩
  · rw [hX, Matrix.transpose_mul, hA', Matrix.transpose_single, ← Matrix.mul_assoc, A.mul_inv,
      Matrix.one_mul, add_neg_cancel]
  · simp only [Matrix.traceLinearMap_apply]
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]
    simpa using hi

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)

lemma ad_pow {g : G} (hgL : g ∈ Gal L) (n : ℕ) (X : Matrix (Fin a) (Fin a) D.k) :
    (D.ad g ^ n) X = (D.ρ g ^ n).val * X * (D.ρ g ^ n)⁻¹.val := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    show (D.ad g ^ n) (D.ad g X) = _
    rw [ih, D.inn g hgL, pow_succ]
    simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

lemma cyc_le (N : ℕ) : AutomorphyLiftingStatement.cyc (l ^ 2) ≤ AutomorphyLiftingStatement.cyc (l ^ (N + 2)) :=
  IntermediateField.adjoin.mono _ _ _ fun z (hz : z ^ l ^ 2 = 1) => by
    show z ^ l ^ (N + 2) = 1
    rw [show l ^ (N + 2) = l ^ 2 * l ^ N by ring, pow_mul, hz, one_pow]

variable (hR : Res F L T E ρb)
include hR

theorem tw_clause : ∀ (q N : ℕ) (Q : TaylorWilesData₂ E q) e, Q.Ok F L T ρb N → D.Prj Q e →
    GreenbergWilesCohomology.Reps F Q.set ∧ Q.set.card = q ∧ (∀ P ∈ Q.set, GreenbergWilesCohomology.Out F T P ∧ loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2)) ∧
      ∀ g ∈ loc F P, D.ad g (e P) = e P ∧ ∃ n : ℕ, ¬ l ∣ n ∧ D.ad g ^ n = 1) := by
  intro q N Q e hQ hP
  have hinj : Function.Injective Q.P := fun i j h =>
    hQ.inj i j ⟨1, (Gal F).one_mem, by rw [one_smul, h]⟩
  have mem : ∀ {P}, P ∈ Q.set ↔ ∃ i, Q.P i = P := by simp [TaylorWilesData₂.set]
  refine ⟨⟨fun P hP' => ?_, fun P hP' P' hP'' hS => ?_⟩, ?_, fun P hP' => ?_⟩
  · obtain ⟨i, rfl⟩ := mem.1 hP'; exact hQ.max i
  · obtain ⟨i, rfl⟩ := mem.1 hP'; obtain ⟨j, rfl⟩ := mem.1 hP''; rw [hQ.inj i j hS]
  · rw [TaylorWilesData₂.set, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, rfl⟩ := mem.1 hP'
  refine ⟨hQ.out i, fun g hg => Gal_anti (cyc_le N) (hQ.split i hg).2, fun g hg => ?_⟩
  have hF := hR.cm.tr.1
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  haveI := hQ.max i
  have hφD : Q.φ i ∈ loc F (Q.P i) := ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩
  have hφL : Q.φ i ∈ Gal L := (hQ.split i hφD).1
  obtain ⟨N₀, hN₀, hN₁⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN₀
  obtain ⟨b, σ, u, hσ, hu, huN, rfl⟩ :=
    (LocalLiftingRing.unr F (Q.P i) (Q.φ i) hF (hQ.max i) (hQ.frob i)).1 (L ⊔ N₀) inferInstance g hg
  have hρ : IsHom (Gal L) D.ρ := fun x hx y hy => rho_mul D hR hx hy
  have hσL : σ ∈ Gal L := hR.cm.unr _ (hQ.max i) hσ
  have hσ1 : D.ρ σ = 1 := generalLinearGroup_map_injective₂ D.ι (by
    rw [map_one]
    exact (D.ρ_eq σ hσL).trans (hR.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) σ ⟨hσ.1, hσL⟩))
  have huL : u ∈ Gal L := Gal_anti le_sup_left huN
  have hu1 : D.ρ u = 1 := generalLinearGroup_map_injective₂ D.ι (by
    rw [map_one]; exact (D.ρ_eq u huL).trans (hN₁ u huL (Gal_anti le_sup_right huN)))
  have hφb := (Gal L).pow_mem hφL b
  have hgL : σ * Q.φ i ^ b * u ∈ Gal L := (Gal L).mul_mem ((Gal L).mul_mem hσL hφb) huL
  have hg' : D.ρ (σ * Q.φ i ^ b * u) = D.ρ (Q.φ i) ^ b := by
    rw [hρ _ ((Gal L).mul_mem hσL hφb) _ huL, hρ _ hσL _ hφb, hσ1, hu1, hρ.pow hφL, one_mul, mul_one]
  obtain ⟨α, -, -, he2, he3, -⟩ := hP i
  have hcomm : Commute (D.ρ (Q.φ i)).val (e (Q.P i)) := he2.trans he3.symm
  refine ⟨?_, orderOf (D.ρ (Q.φ i)), ?_, ?_⟩
  · rw [D.inn _ hgL, hg']
    have := (hcomm.pow_left b).eq
    rw [← Units.val_pow_eq_pow_val] at this
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have := hQ.ss i
    rw [← D.ρ_eq _ hφL] at this
    simp only [push] at this
    rwa [orderOf_injective (Matrix.GeneralLinearGroup.map D.ι) (fun x y h => generalLinearGroup_map_injective₂ D.ι h)] at this
  · ext X : 1
    rw [ad_pow D hgL, hg', ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    simp

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
variable {k : Type} [Field k] {ι : k →+* kl l} {ρ : Rep a k} {e : G → k}
  (hρ : ∀ g ∈ Gal L, push ι ρ g = ρb g) (he : ∀ g, ι (e g) = rs E (integralCyclotomicChar E g))
include hρ he

lemma exA (hR : Res F L T E ρb) {s : G} (hs : s ∈ Gal F) (hsL : s ∉ Gal L) :
    ∃ A : GL (Fin a) k, ∀ g ∈ Gal L, e g ^ (a - 1) • ((ρ (s * g * s⁻¹)).val * A.val * (ρ g).valᵀ) = A.val := by
  have em : ∀ g h, e (g * h) = e g * e h := fun g h =>
    ι.injective (by rw [map_mul, he, he, he, integralCyclotomicChar_mul, map_mul])
  have e1 : e 1 = 1 := ι.injective (by rw [map_one, he, integralCyclotomicChar_one, map_one])
  have ei : ∀ g, e g * e g⁻¹ = 1 := fun g => by rw [← em, mul_inv_cancel, e1]
  have rm : ∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h := fun g hg h hh => by
    apply generalLinearGroup_map_injective₂ ι
    have e1 := hρ _ ((Gal L).mul_mem hg hh)
    simp only [push] at e1
    rw [e1, hR.ovr.1 g hg h hh, map_mul, ← hρ g hg, ← hρ h hh]; rfl
  have r1 : ρ 1 = 1 := by
    have := rm 1 (Gal L).one_mem 1 (Gal L).one_mem
    rw [one_mul] at this; simpa using this
  have ri : ∀ g ∈ Gal L, (ρ g).val * (ρ g⁻¹).val = 1 := fun g hg => by
    rw [← Units.val_mul, ← rm _ hg _ ((Gal L).inv_mem hg), mul_inv_cancel, r1]; rfl
  have sp : Submodule.span k ((fun g => (ρ g).val) '' Gal L) = ⊤ :=
    span_desc hR.odd.pos ι _ hR.ovr.1 (hR.irr.mono inf_le_left) fun g hg => by
      have := hρ g hg; rw [← this]; rfl
  let r₂ : G → Matrix (Fin a) (Fin a) k := fun h => e h⁻¹ ^ (a - 1) • (ρ h⁻¹).valᵀ
  let r₁ : G → Matrix (Fin a) (Fin a) k := fun h => (ρ (s * h * s⁻¹)).val
  obtain ⟨X, hX⟩ := brauer_nesbitt_carayol_of_span (H := Gal L) r₂ r₁ (by simp [r₂, e1, r1]) (by simp [r₁, r1])
    (fun g hg h hh => by
      simp only [r₂]
      rw [mul_inv_rev, em, rm _ ((Gal L).inv_mem hh) _ ((Gal L).inv_mem hg), Units.val_mul,
        Matrix.transpose_mul, smul_mul_smul, mul_pow, mul_comm (e h⁻¹ ^ (a - 1))])
    (fun g hg h hh => by
      simp only [r₁]
      rw [← Units.val_mul, ← rm _ (cm_conj hR.cm hs hg) _ (cm_conj hR.cm hs hh)]
      congr 2; group)
    (by
      refine eq_top_iff.2 ?_
      have h1 : (⊤ : Submodule k (Matrix (Fin a) (Fin a) k)) =
          Submodule.map (Matrix.transposeLinearEquiv (Fin a) (Fin a) k k : _ →ₗ[k] _)
            (Submodule.span k ((fun g => (ρ g).val) '' Gal L)) := by
        rw [sp, Submodule.map_top, LinearEquiv.range]
      rw [h1, ← Submodule.span_image, Submodule.span_le]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have : (ρ t).valᵀ = (e t ^ (a - 1))⁻¹ • r₂ t⁻¹ := by
        simp only [r₂, inv_inv]
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ fun h0 => by simpa [h0] using ei t), one_smul]
      show (ρ t).valᵀ ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t⁻¹, (Gal L).inv_mem ht, rfl⟩))
    (by
      refine eq_top_iff.2 ?_
      rw [← sp]
      refine Submodule.span_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨s⁻¹ * t * s, cm_conj' hR.cm hs ht, by simp only [r₁]; congr 2; group⟩)
    (fun h hh => by
      simp only [r₁, r₂]
      have hp := hR.pol s hs hsL h hh
      rw [← hρ _ (cm_conj hR.cm hs hh), ← hρ _ ((Gal L).inv_mem hh)] at hp
      have hp' : e h ^ (a - 1) * (ρ (s * h * s⁻¹)).val.trace = (ρ h⁻¹).val.trace := by
        apply ι.injective
        rw [map_mul, map_pow, he]
        convert hp using 2 <;> simp [push, Matrix.trace, map_sum]
      rw [Matrix.trace_smul, Matrix.trace_transpose, ← hp', smul_eq_mul, ← mul_assoc, ← mul_pow,
        mul_comm (e h⁻¹), ei, one_pow, one_mul])
  refine ⟨X, fun g hg => ?_⟩
  have := hX g hg
  simp only [r₁, r₂] at this
  rw [this]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.mul_assoc X⁻¹.val, Units.inv_mul, Matrix.one_mul, ← Matrix.transpose_mul, ri g hg,
    Matrix.transpose_one, Matrix.mul_one, smul_smul, ← mul_pow, ei, one_pow, one_smul]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}

noncomputable def kF (E : Cf l) (hE : FiniteDimensional ℚ_[l] E) : Subfield (kl l) :=
  { (rs E).range with
    inv_mem' := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, inv_zero]; exact (rs E).range.zero_mem
      haveI := (oEx l E hE).1
      let f : (rs E).range → (rs E).range := fun y => ⟨x * y, (rs E).range.mul_mem hx y.2⟩
      have hf : Function.Injective f := fun y z h =>
        Subtype.ext (mul_left_cancel₀ h0 (congrArg Subtype.val h))
      obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hf) ⟨1, (rs E).range.one_mem⟩
      have : x * y = 1 := congrArg Subtype.val hy
      rw [inv_eq_of_mul_eq_one_right this]; exact y.2 }

lemma mem_residue_field_iff_mem_range {hE : FiniteDimensional ℚ_[l] E} {x : kl l} : x ∈ kF E hE ↔ x ∈ (rs E).range := Iff.rfl

def conjugation₂ {k : Type} [Field k] (M : GL (Fin a) k) : Matrix (Fin a) (Fin a) k ≃ₗ[k] Matrix (Fin a) (Fin a) k where
  toFun X := M.val * X * M⁻¹.val
  invFun X := M⁻¹.val * X * M.val
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  left_inv X := by simp [Matrix.mul_assoc]
  right_inv X := by simp [Matrix.mul_assoc]
def negConjTranspose {k : Type} [Field k] (M : GL (Fin a) k) : Matrix (Fin a) (Fin a) k ≃ₗ[k] Matrix (Fin a) (Fin a) k where
  toFun X := -(M.val * Xᵀ * M⁻¹.val)
  invFun X := -(M⁻¹.val * X * M.val)ᵀ
  map_add' X Y := by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' c X := by simp
  left_inv X := by simp [Matrix.mul_assoc, Matrix.transpose_neg]
  right_inv X := by simp [Matrix.mul_assoc, Matrix.transpose_neg]

lemma sub_ext {S : Subfield (kl l)} {X Y : Matrix (Fin a) (Fin a) S}
    (h : X.map S.subtype = Y.map S.subtype) : X = Y := by
  ext i j; exact congrFun (congrFun h i) j

open Classical in
noncomputable def residualRepOverResidueField (hR : Res F L T E ρb) : Rep a (kF E hR.fd) := fun g =>
  if hg : g ∈ Gal L then
    ⟨Matrix.of fun i j => ⟨(ρb g).val i j, hR.ovr.2.2 g hg i j⟩,
     Matrix.of fun i j => ⟨(ρb g⁻¹).val i j, hR.ovr.2.2 _ ((Gal L).inv_mem hg) i j⟩,
     sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g).val * (ρb g⁻¹).val = 1
       rw [← Units.val_mul, ← hR.ovr.1 _ hg _ ((Gal L).inv_mem hg), mul_inv_cancel, hR.ovr.1.one]; rfl),
     sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g⁻¹).val * (ρb g).val = 1
       rw [← Units.val_mul, ← hR.ovr.1 _ ((Gal L).inv_mem hg) _ hg, inv_mul_cancel, hR.ovr.1.one]; rfl)⟩
  else 1

theorem nonempty (hR : Res F L T E ρb) : Nonempty (Ad E F L ρb) := by
  classical
  let K := kF E hR.fd
  let ρ : Rep a K := residualRepOverResidueField hR
  have hρ : ∀ g ∈ Gal L, push K.subtype ρ g = ρb g := fun g hg => by
    apply Units.ext
    simp only [push, ρ, residualRepOverResidueField, dif_pos hg]
    rfl
  let e : G → K := fun g => ⟨rs E (integralCyclotomicChar E g), RingHom.mem_range.2 ⟨_, rfl⟩⟩
  have he : ∀ g, K.subtype (e g) = rs E (integralCyclotomicChar E g) := fun g => rfl
  have hne : ∀ g, e g ≠ 0 := fun g h => by
    have h0 : rs E (integralCyclotomicChar E g) = 0 := congrArg Subtype.val h
    have h1 : rs E (integralCyclotomicChar E g) * rs E (integralCyclotomicChar E g⁻¹) = 1 := by
      rw [← map_mul, ← integralCyclotomicChar_mul, mul_inv_cancel, integralCyclotomicChar_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let A : G → GL (Fin a) K := fun s =>
    if h : s ∈ Gal F ∧ s ∉ Gal L then Classical.choose (exA hρ he hR h.1 h.2) else 1
  let ad : G → Matrix (Fin a) (Fin a) K ≃ₗ[K] Matrix (Fin a) (Fin a) K :=
    fun g => if g ∈ Gal L then conjugation₂ (ρ g) else negConjTranspose (A g)
  exact ⟨{
    k := K
    ι := K.subtype
    rng := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    ρ := ρ
    ρ_eq := hρ
    e := e
    e_eq := he
    ad := ad
    ad' := fun g => (ad g).trans (LinearEquiv.smulOfNeZero K _ (e g) (hne g))
    B := LinearMap.mk₂ K (fun X Y => (X * Y).trace)
      (fun X X' Y => by rw [Matrix.add_mul, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
      (fun X Y Y' => by rw [Matrix.mul_add, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])
    B_eq := fun _ _ => rfl
    inn := fun g hg X => by simp only [ad, if_pos hg]; rfl
    out := fun s hs hsL => by
      have hA : A s = Classical.choose (exA hρ he hR hs hsL) := dif_pos ⟨hs, hsL⟩
      refine ⟨A s, hA ▸ Classical.choose_spec (exA hρ he hR hs hsL), fun X => ?_⟩
      simp only [ad, if_neg hsL]; rfl
    tw := fun g _ X => rfl }⟩

end PolarisedDeformation.df3

namespace PolarisedDeformation.D
open df3 in
theorem adEx : AdEx := fun _ _ _ _ _ _ _ _ hR =>
  ⟨nonempty hR, fun D => ⟨setup D hR hR.odd.pos, fun _ hc hcc => rk_conj D hR hc hcc,
    fun hl => two_clause D hR hl, tw_clause D hR⟩⟩
end PolarisedDeformation.D
end
