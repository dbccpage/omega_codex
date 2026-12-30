import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HodgeTateWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation

def IntAt (P : Ideal Zb) (x : Qb) : Prop := ∃ a b : Zb, b ∉ P ∧ x * (b : Qb) = (a : Qb)
def UnitAt (P : Ideal Zb) (x : Qb) : Prop := x ≠ 0 ∧ IntAt P x ∧ IntAt P x⁻¹

structure IsConjDualFiniteOrderChar {A : Type} [CommRing A] (K : Fld) (η : G → Aˣ) : Prop where
  hom : IsHom (Gal K) η
  sm : Sm (Gal K) η
  cd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, η (s * g * s⁻¹) * η g = 1

structure ResOut {n : ℕ} (N : ℕ) (L : Fld) (D : Set (Ideal Zb)) (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (c : Qb) (Rp : Qb → Qb → Rep n (Ol p)) (Rl : Qb → Qb → Rep n (Ol l)) (ρb : Rep n (kl p))
    (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) : Prop where
  tr : TR Lp
  gal : GalOver (kp L) Lp
  mem : τ ∈ Lp
  splD : ∀ P ∈ D, loc (kp L) P ≤ Gal Lp
  splL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal Lp
  good : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P τ ∧ UnitAt P (τ ^ N - c)
  isoL : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw (red (Rl c 0)) η') (red (Rl c τ))
  isoP : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw ρb η) (red (Rp c τ))
  cdL : IsConjDualFiniteOrderChar (Lp ⊔ L) η'
  cdP : IsConjDualFiniteOrderChar (Lp ⊔ L) η
  trivL : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ D ∨ (l : Zb) ∈ P) → ∀ g ∈ loc (Lp ⊔ L) P, η' g = 1
  unrP : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), η g = 1

end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

def Cliff : Prop := ∀ (l n c : ℕ) [Fact l.Prime] (L M : Fld) (R₁ R₂ : Rep n (Ol l)), n.Prime → n ≠ 2 →
  GalOver (kp L) M → L ≤ M → (Gal M).relIndex (Gal L) = n →
  (∀ s ∈ Gal (kp L), ∀ g ∈ Gal L, s * g * s⁻¹ * g⁻¹ ∈ Gal M) → (∃ s ∈ Gal (kp L), s ∉ Gal L) →
  IsRep (Gal L) R₁ → IsRep (Gal L) R₂ → Irr (Gal L) (gen R₁) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R₂) →
  IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₁) → IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₂) →
  (∀ g ∈ Gal M, (gen R₁ g).val.charpoly = (gen R₂ g).val.charpoly) →
  ∀ g ∈ Gal L, (gen R₁ g).val.charpoly = (gen R₂ g).val.charpoly

def AutomorphicCongruenceSplitPlaces : Prop := ∀ n u : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (D U : Set (Ideal Zb)), Rg π → HasArithmeticProgressionWeights π u → C < l →
  (∃ P ∈ D, n < orderOf (GaloisComparison.qq K P : ZMod l)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ HasIwahoriFixedVector π P) →
  IsSplitPlaceSetAwayFromEll l K D → IsSplitPlaceSetAwayFromEll l K U → D.Nonempty → Disjoint D U → (∀ P ∈ D, IsSupercuspidalAt₂ π P) →
  (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc l)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → (l : Zb) ∉ P → Sph π P) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ HasCongruentHeckePolynomials ι π π₁ ∧ (∀ P ∈ D, IsUnramifiedTwistAt π₁ π P) ∧
    (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → HasIwahoriFixedVector π₁ P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → (l : Zb) ∉ P → Sph π₁ P

def W2' : Prop := ∀ (l n u u' : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (D : Set (Ideal Zb)), Rg π → HasArithmeticProgressionWeights π u → 0 < u' → IsSplitPlaceSetAwayFromEll l K D → D.Nonempty →
  (∀ P ∈ D, IsSupercuspidalAt₂ π P) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ n ≤ GaloisComparison.qq K P ∧ HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Sph π P) →
  ∃ π₃ : Cusp K (Fin n), IsUnitaryConjSelfDual π₃ ∧ HasArithmeticProgressionWeights π₃ u' ∧ HasCongruentHeckePolynomials ι π π₃ ∧ (∀ P ∈ D, IsUnramifiedTwistAt π₃ π P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → ((l : Zb) ∉ P → Sph π₃ P) ∧ ((l : Zb) ∈ P → ∃ X, IsUnlinkedPrincipalSeries π₃ P X)

def Dg' (l m : ℕ) (K : Fld) (D : Set (Ideal Zb)) : Prop :=
  IsSplitPlaceSetAwayFromEll l K D ∧ Two D ∅ ∧ ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD 4 * m]

def Htw' : Prop := ∀ (l n m k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (r : Rep n (Ol l)) D, n.Prime → m.Prime → m ≠ 2 → m ≤ n → (k = 1 ∨ k.Prime) → Odd k → k ≠ m → k ≠ n →
  (l ∣ m * k → False) → Dg' l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsTypedIwahoriForm π (m * k) l D ∅ → IsAttachedIntegerExponent π ι (hf n) r →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    IsCrystallineWeightsInInterval (n * (m * k)) K P r ∧ ((l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) → ImageBigOrPrimeToEll K (red r) →
      Irr (Gal K ⊓ Gal (cyc l)) (red r) → PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n (m * k)))

def HsG : Prop := ∀ (l m k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (πb : Cusp K (Fin m)) (ra rb : Rep m (Ol l)) (D : Set (Ideal Zb)), Pk m k → Dg' l m K D →
  (∀ P ∈ D, (k : Zb) ∉ P) → Fd K →
  IsRep (Gal K) ra → Pol (kp K) K (eps l) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P ra) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ PadicHodge.D.cris m l K P ra ∧ PadicHodge.D.dR m l K P ra (hodgeTateArithProgression l m 1)) →
  (∀ P ∈ D, ∃ e, TyG ι K P ra e) →
  IsTypedIwahoriForm πb (m * k) l D ∅ → IsAttachedIntegerExponent πb ι (hf m) rb → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → Iso (Gal K) (red ra) (red rb) →
  CyclotomicImageCondition (2 * (m * k)) K ra →
  ∃ (L : Fld) (_ : NumberField L) (A : Cusp L (Fin m)), FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧
    Rg A ∧ W0 A ∧ IsAttachedIntegerExponent A ι (hf m) ra ∧ (∀ P ∈ D, IsSupercuspidalAt₂ A P) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P

end T
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.BrauerNesbittSubgroup
open AutomorphicRepresentationsGL.GaloisRepresentationBasics

variable {E : Type} [Field E] {n : ℕ} {S N : Subgroup G} {R₁ R₂ : Rep n E}

lemma ss_toH_of_complements (h : IsHom S R₁) (c : IsCompletelyReducibleOn S R₁) : IsSemisimpleMatrixRep (toH h) := fun U hU =>
  (c U fun g hg => hU ⟨g, hg⟩).imp fun _ w => ⟨fun g => w.1 g g.2, w.2⟩

lemma bn [CharZero E] (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (c₁ : IsCompletelyReducibleOn S R₁) (c₂ : IsCompletelyReducibleOn S R₂)
    (e : ∀ g ∈ S, (R₁ g).val.trace = (R₂ g).val.trace) :
    ∃ X : GL (Fin n) E, ∀ g ∈ S, X.val * (R₁ g).val = (R₂ g).val * X.val := by
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ss_toH_of_complements h₁ c₁) (ss_toH_of_complements h₂ c₂) (funext fun g => e g g.2)
  exact ⟨X, fun g hg => hX ⟨g, hg⟩⟩

def Tw (N : Subgroup G) (R₁ R₂ : Rep n E) : Submodule E (Matrix (Fin n) (Fin n) E) where
  carrier := {X | ∀ m ∈ N, X * (R₁ m).val = (R₂ m).val * X}
  add_mem' {a b} ha hb m hm := by rw [add_mul, mul_add, ha m hm, hb m hm]
  zero_mem' m _ := by simp
  smul_mem' c a ha m hm := by rw [Matrix.smul_mul, Matrix.mul_smul, ha m hm]

def cj (R₁ R₂ : Rep n E) (t : G) : Module.End E (Matrix (Fin n) (Fin n) E) where
  toFun X := (R₂ t).val * X * ((R₁ t)⁻¹).val
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' c a := by simp

lemma tw_conj (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (hN : N ≤ S)
    (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {t : G} (ht : t ∈ S) {X} (hX : X ∈ Tw N R₁ R₂) :
    cj R₁ R₂ t X ∈ Tw N R₁ R₂ := by
  intro m hm
  have hu : t⁻¹ * m * t ∈ N := by simpa using nm _ (inv_mem ht) m hm
  have e₁ : R₁ m * R₁ t = R₁ t * R₁ (t⁻¹ * m * t) := by
    rw [← h₁ _ (hN hm) _ ht, ← h₁ _ ht _ (hN hu)]; congr 1; group
  have e₂ : R₂ m * R₂ t = R₂ t * R₂ (t⁻¹ * m * t) := by
    rw [← h₂ _ (hN hm) _ ht, ← h₂ _ ht _ (hN hu)]; congr 1; group
  have e₁' : (R₁ t)⁻¹ * R₁ m = R₁ (t⁻¹ * m * t) * (R₁ t)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e₁, mul_inv_cancel_right]
  have x := hX _ hu
  have a₁ : ((R₁ t)⁻¹).val * (R₁ m).val = (R₁ (t⁻¹ * m * t)).val * ((R₁ t)⁻¹).val := by
    simpa using congrArg Units.val e₁'
  have a₂ : (R₂ m).val * (R₂ t).val = (R₂ t).val * (R₂ (t⁻¹ * m * t)).val := by
    simpa using congrArg Units.val e₂
  show (R₂ t).val * X * ((R₁ t)⁻¹).val * _ = _ * ((R₂ t).val * X * ((R₁ t)⁻¹).val)
  rw [mul_assoc, mul_assoc, a₁, ← mul_assoc X, x]
  simp only [← mul_assoc]
  rw [a₂]

lemma ex_eig [IsAlgClosed E] (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (hN : N ≤ S)
    (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {t : G} (ht : t ∈ S) {X₀} (h0 : X₀ ∈ Tw N R₁ R₂)
    (x0 : X₀ ≠ 0) :
    ∃ (φ : Matrix (Fin n) (Fin n) E) (μ : E), φ ≠ 0 ∧ φ ∈ Tw N R₁ R₂ ∧
      (R₂ t).val * φ = μ • (φ * (R₁ t).val) := by
  let f : Module.End E (Tw N R₁ R₂) :=
    (cj R₁ R₂ t).restrict fun X hX => tw_conj h₁ h₂ hN nm ht hX
  have : Nontrivial (Tw N R₁ R₂) := ⟨⟨⟨X₀, h0⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨v.1, μ, fun e => hv.2 (Subtype.ext e), v.2, ?_⟩
  have e : (R₂ t).val * v.1 * ((R₁ t)⁻¹).val = μ • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have i : ((R₁ t)⁻¹).val * (R₁ t).val = 1 := by simp
  rw [← Matrix.smul_mul, ← e, mul_assoc _ _ (R₁ t).val, i, mul_one]

def IntertwinesUpToScalar₂ (R₁ R₂ : Rep n E) (φ : Matrix (Fin n) (Fin n) E) (h : G) (z : E) : Prop :=
  (R₂ h).val * φ = z • (φ * (R₁ h).val)

lemma IntertwinesUpToScalar₂.mul {φ} (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) {a b z w} (ha : a ∈ S) (hb : b ∈ S)
    (p : IntertwinesUpToScalar₂ R₁ R₂ φ a z) (q : IntertwinesUpToScalar₂ R₁ R₂ φ b w) : IntertwinesUpToScalar₂ R₁ R₂ φ (a * b) (z * w) := by
  unfold IntertwinesUpToScalar₂ at *
  rw [h₁ a ha b hb, h₂ a ha b hb, Units.val_mul, Units.val_mul, mul_assoc, q, Matrix.mul_smul, ← mul_assoc, p,
    Matrix.smul_mul, smul_smul, mul_assoc, mul_comm w z]

lemma IntertwinesUpToScalar₂.uniq {φ : Matrix (Fin n) (Fin n) E} (hφ : φ ≠ 0) {a z w} (p : IntertwinesUpToScalar₂ R₁ R₂ φ a z)
    (q : IntertwinesUpToScalar₂ R₁ R₂ φ a w) : z = w := by
  unfold IntertwinesUpToScalar₂ at *
  have e : (z - w) • (φ * (R₁ a).val) = 0 := by rw [sub_smul, ← p, ← q, sub_self]
  rcases smul_eq_zero.1 e with e | e
  · exact sub_eq_zero.1 e
  · refine absurd ?_ hφ
    have i : (R₁ a).val * ((R₁ a)⁻¹).val = 1 := by simp
    rw [← mul_one φ, ← i, ← mul_assoc, e, zero_mul]

lemma complemented_of_irr (irr : Irr S R₁) : IsCompletelyReducibleOn S R₁ := fun U hU => (irr U hU).elim
  (fun e => ⟨⊤, fun _ _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
  (fun e => ⟨⊥, fun g _ v hv => by
    rw [(Submodule.mem_bot E).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _, e ▸ isCompl_top_bot⟩)

lemma mat_eq_zero {φ : Matrix (Fin n) (Fin n) E} (h : ∀ v, φ *ᵥ v = 0) : φ = 0 :=
  Matrix.mulVec_injective (funext fun v => by rw [h v, Matrix.zero_mulVec])

lemma unit_of_P (h : Irr S R₁) {φ : Matrix (Fin n) (Fin n) E} (hφ : φ ≠ 0)
    (P : ∀ g ∈ S, ∃ z : E, z ≠ 0 ∧ IntertwinesUpToScalar₂ R₁ R₂ φ g z) : IsUnit φ := by
  have st : ∀ g ∈ S, ∀ v ∈ LinearMap.ker φ.mulVecLin, (R₁ g).val *ᵥ v ∈ LinearMap.ker φ.mulVecLin := by
    intro g hg v hv
    obtain ⟨z, z0, p⟩ := P g hg
    have hv' : φ *ᵥ v = 0 := by simpa using hv
    have e : φ * (R₁ g).val = z⁻¹ • ((R₂ g).val * φ) := by
      unfold IntertwinesUpToScalar₂ at p; rw [p, smul_smul, inv_mul_cancel₀ z0, one_smul]
    show φ *ᵥ ((R₁ g).val *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero, smul_zero]
  rcases h _ st with e | e
  · exact Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)
  · exact absurd (mat_eq_zero fun v => by
      have : v ∈ LinearMap.ker φ.mulVecLin := e ▸ Submodule.mem_top
      simpa using this) hφ

lemma tr_of_P {u : (Matrix (Fin n) (Fin n) E)ˣ} {g z} (p : IntertwinesUpToScalar₂ R₁ R₂ u.val g z) :
    (R₂ g).val.trace = z * (R₁ g).val.trace := by
  have e : (R₂ g).val = z • (u.val * (R₁ g).val * (u⁻¹).val) := by
    rw [← Matrix.smul_mul, ← show _ = z • _ from p, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem core [IsAlgClosed E] [CharZero E] (hn : n.Prime) (n2 : n ≠ 2) (h₁ : IsHom S R₁) (h₂ : IsHom S R₂)
    (hN : N ≤ S) (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) (idx : N.relIndex S = n) (irr : Irr S R₁)
    (c₂ : IsCompletelyReducibleOn S R₂) (eN : ∀ g ∈ N, (R₁ g).val.trace = (R₂ g).val.trace) (s : G)
    (hs : ∀ g ∈ S, s * g * s⁻¹ * g⁻¹ ∈ N) (a : G → E)
    (p₁ : ∀ g ∈ S, a g * (R₁ (s * g * s⁻¹)).val.trace = (R₁ g⁻¹).val.trace)
    (p₂ : ∀ g ∈ S, a g * (R₂ (s * g * s⁻¹)).val.trace = (R₂ g⁻¹).val.trace) :
    ∃ X : GL (Fin n) E, ∀ g ∈ S, X.val * (R₁ g).val = (R₂ g).val * X.val := by
  have c₁ : IsCompletelyReducibleOn S R₁ := complemented_of_irr irr
  have k₁ : IsHom N R₁ := fun a ha b hb => h₁ a (hN ha) b (hN hb)
  have k₂ : IsHom N R₂ := fun a ha b hb => h₂ a (hN ha) b (hN hb)
  obtain ⟨X, hX⟩ := bn k₁ k₂ (completelyReducible_of_normal h₁ hN nm c₁) (completelyReducible_of_normal h₂ hN nm c₂) eN
  have : (N.subgroupOf S).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    simpa using nm g g.2 u hu⟩
  have : Fact n.Prime := ⟨hn⟩
  have card : Nat.card (S ⧸ N.subgroupOf S) = n := idx
  have : Finite (S ⧸ N.subgroupOf S) := Nat.finite_of_card_ne_zero (card ▸ hn.ne_zero)
  have : Nontrivial (S ⧸ N.subgroupOf S) := Finite.one_lt_card_iff_nontrivial.1 (card ▸ hn.one_lt)
  obtain ⟨q, hq⟩ := exists_ne (1 : S ⧸ N.subgroupOf S)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨φ, μ, φ0, φN, φt⟩ := ex_eig h₁ h₂ hN nm t.2 (X₀ := X.val) (fun m hm => hX m hm)
    (have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩; X.ne_zero)
  have PN : ∀ m ∈ N, IntertwinesUpToScalar₂ R₁ R₂ φ m 1 := fun m hm => by
    rw [IntertwinesUpToScalar₂, one_smul]; exact (φN m hm).symm
  have Ppow : ∀ k : ℕ, IntertwinesUpToScalar₂ R₁ R₂ φ ((t : G) ^ k) (μ ^ k) := fun k => by
    induction k with
    | zero => simpa using PN 1 N.one_mem
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul h₁ h₂ (pow_mem t.2 k) t.2 φt
  have tn : (t : G) ^ n ∈ N := by
    have e : ((t : S ⧸ N.subgroupOf S)) ^ n = 1 := card ▸ pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at e
    simpa using e
  have μn : μ ^ n = 1 := (Ppow n).uniq φ0 (PN _ tn)
  have Pall : ∀ g ∈ S, ∃ z : E, z ^ n = 1 ∧ IntertwinesUpToScalar₂ R₁ R₂ φ g z := fun g hg => by
    obtain ⟨k, hk⟩ := mem_powers_of_prime_card card (g' := ((⟨g, hg⟩ : S) : S ⧸ N.subgroupOf S)) hq
    replace hk : (t : S ⧸ N.subgroupOf S) ^ k = ((⟨g, hg⟩ : S) : S ⧸ N.subgroupOf S) := hk
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
    have hm : ((t : G) ^ k)⁻¹ * g ∈ N := by simpa using hk
    refine ⟨μ ^ k, by rw [← pow_mul, mul_comm, pow_mul, μn, one_pow], ?_⟩
    have := (Ppow k).mul h₁ h₂ (pow_mem t.2 k) (hN hm) (PN _ hm)
    simpa using this
  have uφ : IsUnit φ := unit_of_P irr φ0 fun g hg => (Pall g hg).imp fun z p =>
    ⟨fun e => by
      have := p.1; rw [e, zero_pow hn.ne_zero] at this; exact zero_ne_one this, p.2⟩
  obtain ⟨u, rfl⟩ := uφ
  have key : ∀ g ∈ S, (R₁ g⁻¹).val.trace = (R₂ g⁻¹).val.trace := fun g hg => by
    obtain ⟨z, zn, p⟩ := Pall g hg
    obtain ⟨w, -, q⟩ := Pall g⁻¹ (inv_mem hg)
    have zw : z * w = 1 := by
      have := p.mul h₁ h₂ hg (inv_mem hg) q
      rw [mul_inv_cancel] at this
      exact this.uniq φ0 (PN 1 N.one_mem)
    have hm := hs g hg
    have e : s * g * s⁻¹ = s * g * s⁻¹ * g⁻¹ * g := by group
    have p' : IntertwinesUpToScalar₂ R₁ R₂ u.val (s * g * s⁻¹) z := by
      have := (PN _ hm).mul h₁ h₂ (hN hm) hg p
      rwa [← e, one_mul] at this
    have T₁ := tr_of_P p'
    have T₂ := tr_of_P q
    have A₁ := p₁ g hg
    have A₂ := p₂ g hg
    rw [T₁] at A₂
    rw [T₂] at A₂ ⊢
    have B : (z - w) * (R₁ g⁻¹).val.trace = 0 := by
      rw [sub_mul, ← A₂, ← A₁]; ring
    rcases mul_eq_zero.1 B with B | B
    · have zw' : z = w := sub_eq_zero.1 B
      obtain ⟨k, rfl⟩ := hn.odd_of_ne_two n2
      have z2 : z ^ 2 = 1 := by rw [sq]; nth_rw 2 [zw']; exact zw
      have z1 : z = 1 := by
        rw [pow_succ, pow_mul, z2, one_pow, one_mul] at zn; exact zn
      rw [← zw', z1, one_mul]
    · rw [B, mul_zero]
  exact bn h₁ h₂ c₁ c₂ fun g hg => by simpa using key g⁻¹ (inv_mem hg)

end DworkFamily.BrauerNesbittSubgroup
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

theorem cliff : Cliff := by
  intro l n c _ L M R₁ R₂ hn n2 gal hLM idx comm ⟨s, hs, hsL⟩ r₁ r₂ irr ss e₁ e₂ cp g hg
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  have hN : Gal M ≤ Gal L := Gal_anti hLM
  have hK : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  obtain ⟨X, hX⟩ := BrauerNesbittSubgroup.core (E := Ql l) hn n2 r₁.1.gen r₂.1.gen hN
    (fun g hg u hu => gal.2 g (hK hg) u hu) idx irr ss
    (fun g hg => by simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, cp g hg]) s (comm s hs)
    (fun g => eps l g ^ c) (fun g hg => e₁ s hs hsL g hg) (fun g hg => e₂ s hs hsL g hg)
  have e : (gen R₂ g).val = X.val * (gen R₁ g).val * (X.val)⁻¹ := by
    rw [hX g hg, ← Matrix.coe_units_inv, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.charpoly_units_conj]

end T
end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation PolarisedDeformation.mh1
namespace DivisionPlaceModulus

def AutomorphicTwistModulus : Prop := ∀ (l n m k a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (r : Rep n (Ol l)) D, n.Prime → m.Prime → m ≠ 2 → m ≤ n → (k = 1 ∨ k.Prime) → Odd k → k ≠ m → k ≠ n →
  a ≤ 2 → (a = 2 → n ≠ m) → (l ∣ m ^ a * k → a = 1) →
  (IsSplitPlaceSetAwayFromEll l K D ∧ Two D ∅ ∧ ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m]) →
  (∀ P ∈ D, (k : Zb) ∉ P) → IsTypedIwahoriForm π (m ^ a * k) l D ∅ → IsAttachedIntegerExponent π ι (hf n) r →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    IsCrystallineWeightsInInterval (n * (m ^ a * k)) K P r ∧ ((l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) → ImageBigOrPrimeToEll K (red r) →
      Irr (Gal K ⊓ Gal (cyc l)) (red r) →
      (l ∣ m ^ a * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) →
      PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n (m ^ a * k)))

theorem automorphicTwistModulus_of_hypotheses (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hL1 : L1) : AutomorphicTwistModulus := by
  intro l n m k a _ K _ ι π r D hn hm m2 mn hk ok km kn a2 an la dg kD fm att ss P hP hlP
  have rg := fm.rg
  obtain ⟨dv, two, hq⟩ := dg
  have on := rg.odd
  have n1 := rg.one
  have fdK := rg.fd
  have n0 : 0 < n := by omega
  have hU := rg.conjSelfDual₂.1
  have mo : Odd m := hm.odd_of_ne_two m2
  have oc : Odd (m ^ a * k) := mo.pow.mul ok
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, -, -, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have inv : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, ∀ g ∈ Gal (kp K),
      g • P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro P (h | ⟨h, h'⟩) g hg
    · exact .inl (dv.inv P h g hg)
    · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩
  obtain ⟨K₁, t1, f1, -, dj1, s1⟩ := enlarge hFl fdK fX gX' hS inv
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl f1.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := ⟨dv.max, fun P h => (s1 P (.inl h)).1, dv.ne, ⟨B₀, hB₀⟩, fun P h g hg =>
    dv.inv P h g (Gal_anti (maximalReal_mono le1) hg)⟩
  have lk1 : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, loc K P ≤ Gal K₁ := fun P h =>
    (s1 P h).2 ▸ loc_le
  have q1 : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h =>
    residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P (.inl h))
  obtain ⟨e', he'⟩ : ∃ e', e' = (n * (m ^ a * k) - 1) / 2 - (n - 1) / 2 := ⟨_, rfl⟩
  have hE : hf n + e' = hf (n * (m ^ a * k)) := by
    have : n ≤ n * (m ^ a * k) := Nat.le_mul_of_pos_right _ oc.pos
    have : (n - 1) / 2 + e' = (n * (m ^ a * k) - 1) / 2 := by omega
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : Fin (m ^ a * k) → ℤ, ∀ j, w j = e' + j - hf (m ^ a * k) := ⟨_, fun _ => rfl⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K₁ Q) r := fun Q => att.1.mono (loc_le.trans (Gal_anti le1))
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K₁ Q r r ⟨inferInstance, (tT Q h).1, (tT Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sL, -, -, -, rich, hD, -, hb⟩ := hFill l m k a e' false K₁
    (X ⊔ K₁) ι D ∅ T (fun _ => w) (fun _ _ j _ => w j) (fun _ _ j => θe (w j)) hm m2 hk ok km a2 la f1
    (fd_sup fX inferInstance) (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right)) dv1
    (fun Q h => by
      rw [q1 Q h]
      exact hq Q h)
    kD ⟨_, h0⟩ ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩ (by simp) rT hout
    (fun Q h => (s1 Q (.inr (tT Q h))).1) (fun _ => w_sym oc hw) (fun _ _ _ _ _ => rfl)
    (fun _ Q h j => ⟨(sim0 Q h _).1, (sim0 Q h _).2.1, (sim0 Q h _).2.2, fun _ _ => rfl⟩)
  obtain ⟨fil, imw, -⟩ := hb true
  have fL := har.fdL
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : Gal Mt ≤ Gal L := har.cap ▸ inf_le_left.trans (Gal_anti har.le)
  have tKL : FieldTower₃ K L := t1.trans tL
  have sK : ∀ Q : Ideal Zb, (Q ∈ D ∨ (Q.IsMaximal ∧ (l : Zb) ∈ Q)) → loc K Q ≤ Gal L := fun Q h =>
    (s1 Q h).2 ▸ sL Q (h.imp id fun x => ⟨x.1, x.2, rfl⟩)
  have scD : ∀ Q ∈ D, IsSupercuspidalAt₂ π Q := fun Q h => by
    obtain ⟨_, _, _, _, _, ty⟩ := fm.ty Q h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 fdK hU ty
  obtain ⟨πL, uL, bc⟩ := hBc n K L π P₀ n0 fdK tKL hU (scD _ h0) (sK P₀ (.inl h0))
  obtain ⟨-, uC, -, -, -, uA, uP⟩ := hUp n K L π πL fdK tKL hU uL bc
  have aL : IsAttachedIntegerExponent πL ι (hf n) r := ((hAt l n K ι π (hf n) r n0 hU att).1 L πL leL).1 bc
  have cmp : Cmp π ι r := (hG l n K ι π P₀ rg (dv.spl _ h0) (scD _ h0) (dv.ne _ h0)).1 r att ss
  have pw : (m ^ (a - 1) * k).Coprime n := by
    refine Nat.Coprime.mul_left ?_ ?_
    · rcases (by omega : a - 1 = 0 ∨ a = 2) with z | z
      · simp [z]
      · subst z
        simpa using (Nat.coprime_primes hm hn).2 (an rfl).symm
    · rcases hk with rfl | hk
      · simp
      · exact (Nat.coprime_primes hk hn).2 kn
  have pf : m ^ (a - 1) * k ≠ 0 := (mul_pos (pow_pos hm.pos _) ok.pos).ne'
  have mb : ∀ e, PrimeOrderBound n < e → m ^ min a 1 < e := fun e h => by
    have a1 : m ^ min a 1 ≤ m := by
      rcases Nat.eq_zero_or_pos a with rfl | z
      · rw [Nat.zero_min, pow_zero]; exact hm.pos
      · simp [show min a 1 = 1 by omega]
    have a2 : n ^ 2 < 23 ^ n ^ 2 := Nat.lt_pow_self (by norm_num)
    have a3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have a4 : 23 ^ n ^ 2 ≤ PrimeOrderBound n := le_max_right _ _
    omega
  have tyD : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType πL Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = n ∧ InT ι L Q r (charPowerOrbit n (GaloisComparison.qq L Q) ϑ) ∧ TyG ι L Q r e₀ ∧
      TyG ι Mt Q r e₀ := fun Q hQ => by
    obtain ⟨e, ϑ, ep, Je, el, ty⟩ := fm.ty Q hQ
    have mQ := dv.max Q hQ
    have lQ := dv.ne Q hQ
    obtain ⟨P', hP', -, far⟩ := two_far two mQ
    obtain ⟨tm, cp, od, pu⟩ := id ty
    have sQ := sK Q (.inl hQ)
    have qL : GaloisComparison.qq L Q = GaloisComparison.qq K Q := residueCard_eq_of_split₂ leL mQ sQ
    have iL := inertia_inf_gal_eq_of_decomposition_le leL sQ
    have inK : InT ι K Q r (charPowerOrbit n (GaloisComparison.qq K Q) ϑ) := ((hGt l n K ι π r Q P' rg att (dv.spl _ hP')
      (scD _ hP') (dv.ne _ hP') far ss mQ lQ).1 _ pu).1
    have inL : InT ι L Q r (charPowerOrbit n (GaloisComparison.qq L Q) ϑ) := by
      rw [qL]; unfold InT; rw [iL]; exact inK
    have tmL : Tm L Q e ϑ := by unfold Tm; rw [iL]; exact tm
    obtain ⟨qM, ix⟩ := hD Q hQ
    rw [inertia_inf_gal_eq_of_decomposition_le le1 (lk1 Q (.inl hQ))] at ix
    rw [q1 Q hQ] at qM
    have inertiaMem : Ine Q ⊓ Gal Mt ≤ Ine Q ⊓ Gal K := inf_le_inf_left _ (leM.trans (Gal_anti leL))
    have tmM : Tm Mt Q e ϑ := tameType_of_relIndex_lt tm ep inertiaMem (by rw [ix]; exact (pow_pos hm.pos _).ne')
      (by rw [ix]; exact mb e Je)
    have odL : orderOf (GaloisComparison.qq L Q : ZMod e) = n := by rw [qL]; exact od
    have odM : orderOf (GaloisComparison.qq Mt Q : ZMod e) = n := by
      rw [qM]; push_cast
      rw [orderOf_pow' _ pf, od, Nat.Coprime.gcd_eq_one pw.symm, Nat.div_one]
    have inM : InT ι Mt Q r (charPowerOrbit n (GaloisComparison.qq Mt Q) ϑ) := by
      rw [qM]; exact int_pow inK inertiaMem (fun g hg => tm.2.2.1 g (inertiaMem hg)) od pw n0
    exact ⟨e, ϑ, (Nat.prime_dvd_prime_iff_eq lp ep).not.2 (Ne.symm el),
      ((uP Q).2.2.2.2.2.2.2.1 e ϑ ty).1 tmL odL, tmM, odM, inL,
      ⟨ep, Je, el, mQ, lQ, ϑ, tmL, by rw [qL]; exact cp, odL, inL⟩,
      ⟨ep, Je, el, mQ, lQ, ϑ, tmM, by rw [qM]; exact cp.pow_right _, odM, inM⟩⟩
  have dvL : IsSplitPlaceSetAwayFromEll l L D := ⟨dv.max, fun Q h => spl_mono fdK.1 fL.1 leL (dv.spl Q h), dv.ne, ⟨B₀, hB₀⟩,
    fun Q h g hg => dv.inv Q h g (Gal_anti (maximalReal_mono leL) hg)⟩
  have h2e : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨t, rfl⟩ := on
    omega
  obtain ⟨B, w0, rgB, aB, cB, lB, box, div, kn'⟩ := core1 (e := (n - 1) / 2) hInd hLo hG hShp har fil on n1
    dvL two (uC rg.conjSelfDual₂) aL (polarisedExponent_of_le fdK.1 fL.1 leL cmp.1 h2e) hE
    (fun φ => by rw [(uA _).1 fm.ap φ]; exact tile_ap oc hw)
    (fun Q h h' => (uP Q).2.1 (fm.sph Q h h' (by simp)))
    (fun Q h h' => spl_mono f1.1 fL.1 le2 (s1 Q (.inr ⟨h, h'⟩)).1)
    fun Q h => by
      obtain ⟨e, ϑ, a, b, c, d, i, -, -⟩ := tyD Q h
      exact ⟨e, ϑ, a, b, c, d, i⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have tL' : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hlP⟩
  have tK : LocalLiftingRing.At l K P := ⟨inferInstance, hP, hlP⟩
  have rL : IsRep (loc L P) r := att.1.mono (loc_le.trans (Gal_anti leL))
  have rKP : IsRep (loc K P) r := att.1.mono loc_le
  have rW : IsRep (loc L P) (W true) := fil.rep.mono loc_le
  obtain ⟨-, cW, dW⟩ := fil.ell P hP hlP
  have sim := hSim l n _ L P r (W true) tL' rL rW
  obtain ⟨cT', M', dM, bM⟩ := box P hP hlP
  have crL : PadicHodge.D.cris n l L P r := (sim.2.2.1 cT').1 oc.pos cW
  obtain ⟨h, dh⟩ := Lw.ex n l L P r tL' rL crL
  have lKL : loc K P ≤ loc L P := (loc_eq leL (sK P (.inr ⟨hP, hlP⟩))).symm.le
  have res := Lw.res n l L K P r r tL' tK lKL rL rKP (.refl _ _)
  have rT : IsRep (loc L P) (tn r (W true)) := aB.1.mono loc_le
  have dT := sim.2.1 h _ dh dW
  have un := (Lw.uniq _ l L P _ M' _ tL' rT dM).1 dT
  refine ⟨⟨res.1 crL, h, -(w ⟨0, oc.pos⟩), res.2 h dh, fun j hj x hx => ?_⟩, fun hi i0 ir bg => ?_⟩
  · have b1 := bM j hj (x + w ⟨0, oc.pos⟩) (by
      rw [un j hj]
      exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem w (Finset.mem_univ_val _), rfl⟩⟩)
    have b2 : ((n * (m ^ a * k) - 1 : ℕ) : ℤ) ≤ (n * (m ^ a * k) : ℕ) := by exact_mod_cast Nat.sub_le _ _
    exact ⟨by linarith [b1.1], by linarith [b1.2]⟩
  · obtain ⟨e₀, ϑ, -, -, -, -, -, tg1, tg2⟩ := tyD P₀ h0
    have d2 : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
    have d3 : LinearlyDisjointFromGalois K Mt X := disj_trans dj1 (disj_mono dj3 le_sup_left)
    obtain ⟨imE, im1, -⟩ := up X L le_rfl leL d2
    obtain ⟨-, -, irM⟩ := up X Mt le_rfl (leL.trans (harrisFields_base_le_top har)) d3
    have big := ((hAdq l n _ L M Mt L₂ σ ι e' w D (θ true) (W true) (χ true) r P₀ e₀ hn
      (by rintro rfl; exact absurd on (by decide)) (fun h z hz => leL (hi h z hz)) inferInstance
      (att.1.mono (Gal_anti leL)) tg1 (im1 i0)).2 har fil imw dvL h0 tg2 (fun h => imE ▸ bg h)).1 (irM ir)
    obtain ⟨Q₀, hQ₀, g, hg, ns⟩ := rich
    have hgQ := dv.inv Q₀ hQ₀ g (Gal_anti (maximalReal_mono le1) hg)
    obtain ⟨-, dE⟩ := (hL1 l _ L ι B (tn r (W true)) D Q₀ (kn' big.1) hQ₀
      (two_same_of_not_same_smul two dv.max hQ₀ hgQ ns) big).1 div P hP hlP
    have un2 := (Lw.uniq _ l L P _ _ _ tL' rT dE).1 dT
    have nz : Finset.univ.val.map w ≠ 0 := fun z => by
      have c1 : Multiset.card (Finset.univ.val.map w) = m ^ a * k := by
        rw [Multiset.card_map]; exact Finset.card_fin _
      rw [z] at c1
      exact oc.pos.ne' (c1.symm.trans Multiset.card_zero)
    exact res.2 _ ((Lw.uniq n l L P r h _ tL' rL dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ nz (by
      rw [← un2 j hj]; exact (ht_tile on oc hw hE j).symm))

end DivisionPlaceModulus
end DworkFamily
end
end
