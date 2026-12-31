import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section
open Polynomial Matrix EllipticTateModule MoretBaillyTheory MoretBaillyTheory.TwistedCurveLemmas
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.NodalJointMonodromy

theorem core2 (grp : T.TwoTransvections) (l : ℕ) [Fact l.Prime] {A : Type} [AddCommGroup A]
    (α : (Fin 2 → ZMod l) →+ A) (hα : Function.Injective α)
    (mat : ∀ f : A →+ A, Function.Injective f → ∃ g : GL (Fin 2) (ZMod l), ∀ m, f (α m) = α (g.val *ᵥ m))
    (S : Set (A →+ A)) (h1 : ∃ φ ∈ S, ∀ P, φ P = P)
    (hm : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, ∀ P, χ P = φ (ψ P)) (hi : ∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, ψ (φ P) = P)
    (φ : A →+ A) (hφ : φ ∈ S) (hne : ∃ m, φ (α m) ≠ α m) (hun : ∀ m, φ (φ (α m) - α m) = φ (α m) - α m)
    (X : Set (A →+ A)) (iX : ∀ f ∈ X, Function.Injective f)
    (nX : ∀ f ∈ X, ∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, f (φ P) = ψ (f P))
    (irr : ∀ w : Fin 2 → ZMod l, w ≠ 0 → ∃ f ∈ X, ∀ c : ZMod l, f (α w) ≠ α (c • w))
    (g : Matrix (Fin 2) (Fin 2) (ZMod l)) (hg : g.det = 1) : ∃ φ ∈ S, ∀ m, α (g *ᵥ m) = φ (α m) := by
  let N : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := {M | ∃ φ ∈ S, ∀ m, α (M.val *ᵥ m) = φ (α m)}
      one_mem' := by
        obtain ⟨φ, h, e⟩ := h1
        exact ⟨φ, h, fun m => by simp [e]⟩
      mul_mem' := by
        rintro a b ⟨φ, h, e⟩ ⟨ψ, h', e'⟩
        obtain ⟨χ, hc, ec⟩ := hm φ h ψ h'
        exact ⟨χ, hc, fun m => by rw [ec, ← e', ← e, Units.val_mul, mulVec_mulVec]⟩
      inv_mem' := by
        rintro a ⟨φ, h, e⟩
        obtain ⟨ψ, h', e'⟩ := hi φ h
        refine ⟨ψ, h', fun m => ?_⟩
        rw [← e' (α _), ← e, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] }
  have inj : Function.Injective φ := by
    obtain ⟨ψ, -, e⟩ := hi φ hφ
    exact Function.LeftInverse.injective e
  obtain ⟨u, hu⟩ := mat φ inj
  have nrm : ∀ (f : A →+ A) (x : GL (Fin 2) (ZMod l)), (∀ m, f (α m) = α (x.val *ᵥ m)) →
      (∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, f (φ P) = ψ (f P)) → ∀ n ∈ N, x * n * x⁻¹ ∈ N := by
    rintro f x hx hn n ⟨φ, h, e⟩
    obtain ⟨ψ, h', e'⟩ := hn φ h
    refine ⟨ψ, h', fun m => ?_⟩
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← hx, e, e', hx, mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have key := grp l N u {x | ∃ f ∈ X, ∀ m, f (α m) = α (x.val *ᵥ m)} ⟨φ, hφ, fun m => (hu m).symm⟩ ?_ ?_ ?_ ?_
    (Matrix.GeneralLinearGroup.mkOfDetNeZero g (by rw [hg]; exact one_ne_zero)) hg
  · exact key
  · rintro rfl
    obtain ⟨m, h⟩ := hne
    exact h (by simpa using hu m)
  · apply Matrix.mulVec_injective
    funext m
    have := hun m
    rw [hu, ← map_sub, hu] at this
    have := hα this
    show _ *ᵥ m = (0 : Matrix (Fin 2) (Fin 2) (ZMod l)) *ᵥ m
    rw [← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this, sub_self, zero_mulVec]
  · rintro x ⟨f, hf, hx⟩
    exact nrm f x hx (nX f hf)
  · intro w hw
    obtain ⟨f, hf, hc⟩ := irr w hw
    obtain ⟨x, hx⟩ := mat f (iX f hf)
    exact ⟨x, ⟨f, hf, hx⟩, fun c e => hc c (by rw [hx, e])⟩

variable {K : Type} [Field K]
def TorsionFixingGeometricElements (E : WeierstrassCurve (AlgClosureRatFunc K)) (n : ℕ) (Q : Set (AlgClosureRatFunc K ≃+* AlgClosureRatFunc K)) : Set (Pt E →+ Pt E) :=
  {φ | (∃ h ∈ Q, Geo h ∧ ActsByScaledCoords φ h 1 1) ∧ ∀ P, n • P = 0 → φ P = P}

variable {E : WeierstrassCurve (AlgClosureRatFunc K)} {Q : Set (AlgClosureRatFunc K ≃+* AlgClosureRatFunc K)}
theorem sq_one (q1 : RingEquiv.refl _ ∈ Q) (n : ℕ) : ∃ φ ∈ TorsionFixingGeometricElements E n Q, ∀ P, φ P = P :=
  ⟨AddMonoidHom.id _, ⟨⟨RingEquiv.refl _, q1, fun _ => rfl, fun _ _ h => h, fun P => by simp⟩, fun _ _ => rfl⟩,
    fun _ => rfl⟩

theorem sq_comp (qm : ∀ h ∈ Q, ∀ h' ∈ Q, h'.trans h ∈ Q) {φ ψ : Pt E →+ Pt E} (a : ∃ h ∈ Q, Geo h ∧ ActsByScaledCoords φ h 1 1)
    (b : ∃ h ∈ Q, Geo h ∧ ActsByScaledCoords ψ h 1 1) : ∃ h ∈ Q, Geo h ∧ ActsByScaledCoords (φ.comp ψ) h 1 1 := by
  obtain ⟨h, q, g, s⟩ := a
  obtain ⟨h', q', g', s'⟩ := b
  refine ⟨h'.trans h, qm h q h' q', fun p => by rw [RingEquiv.trans_apply, g', g], s.1.comp s'.1, fun P => ?_⟩
  simp [s.2, s'.2]

theorem sq_mul (qm : ∀ h ∈ Q, ∀ h' ∈ Q, h'.trans h ∈ Q) (n : ℕ) :
    ∀ φ ∈ TorsionFixingGeometricElements E n Q, ∀ ψ ∈ TorsionFixingGeometricElements E n Q, ∃ χ ∈ TorsionFixingGeometricElements E n Q, ∀ P, χ P = φ (ψ P) :=
  fun φ a ψ b => ⟨_, ⟨sq_comp qm a.1 b.1, fun P h => by
    rw [AddMonoidHom.comp_apply, b.2 P h, a.2 P h]⟩, fun _ => rfl⟩

theorem sq_iter (q1 : RingEquiv.refl _ ∈ Q) (qm : ∀ h ∈ Q, ∀ h' ∈ Q, h'.trans h ∈ Q) {φ : Pt E →+ Pt E}
    (a : ∃ h ∈ Q, Geo h ∧ ActsByScaledCoords φ h 1 1) (n : ℕ) : ∃ ψ : Pt E →+ Pt E, (∃ h ∈ Q, Geo h ∧ ActsByScaledCoords ψ h 1 1) ∧ ∀ P, ψ P = φ^[n] P := by
  induction n with
  | zero => exact ⟨AddMonoidHom.id _, ⟨RingEquiv.refl _, q1, fun _ => rfl, fun _ _ h => h, fun P => by simp⟩, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨ψ, h, e⟩ := ih
    exact ⟨_, sq_comp qm a h, fun P => by rw [Function.iterate_succ_apply', ← e]; rfl⟩

theorem sq_inv (hp : EllipticTateModule.T.PointMapAdditive) (qi : ∀ h ∈ Q, h.symm ∈ Q)
    (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (n : ℕ) :
    ∀ φ ∈ TorsionFixingGeometricElements E n Q, ∃ ψ ∈ TorsionFixingGeometricElements E n Q, ∀ P, ψ (φ P) = P := by
  rintro φ ⟨⟨h, q, g, s⟩, t⟩
  have g' : Geo h.symm := fun p => by rw [RingEquiv.symm_apply_eq, g]
  obtain ⟨ψ, s', -⟩ := sc_one hp h.symm (hE _ g')
  have key : ∀ P, ψ (φ P) = P := fun P =>
    point_ext_of_coords (by simp [s.2, s'.2]) (by simp [s.2, s'.2]) (by rw [map_eq_zero_iff _ s'.1, map_eq_zero_iff _ s.1])
  exact ⟨ψ, ⟨⟨_, qi h q, g', s'⟩, fun P hP => by conv_lhs => rw [← t P hP]
                                                 exact key P⟩, key⟩

theorem sq_nrm (hp : EllipticTateModule.T.PointMapAdditive) (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (n : ℕ)
    [Finite {P : Pt E // n • P = 0}] (f : Pt E →+ Pt E) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (θ : K[X] ≃+* K[X])
    (hg : ∀ q, g (algebraMap K[X] (AlgClosureRatFunc K) q) = algebraMap K[X] (AlgClosureRatFunc K) (θ q)) (sf : ActsByScaledCoords f g 1 1)
    (hQ : ∀ h ∈ Q, (g.symm.trans h).trans g ∈ Q) :
    ∀ φ ∈ TorsionFixingGeometricElements E n Q, ∃ ψ ∈ TorsionFixingGeometricElements E n Q, ∀ P, f (φ P) = ψ (f P) := by
  rintro φ ⟨⟨h, q, G, s⟩, t⟩
  have g' : Geo ((g.symm.trans h).trans g) := fun p => by
    have : g.symm (algebraMap K[X] (AlgClosureRatFunc K) p) = algebraMap K[X] (AlgClosureRatFunc K) (θ.symm p) := by
      rw [RingEquiv.symm_apply_eq, hg, RingEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, this, G, hg, RingEquiv.apply_symm_apply]
  obtain ⟨ψ, s', -⟩ := sc_one hp _ (hE _ g')
  have key : ∀ P, f (φ P) = ψ (f P) := fun P => ActsByScaledCoords.ext sf.1 s.1 s'.1 sf.1 P
    (by rw [(s'.2 _).1, (sf.2 _).1, (sf.2 _).1, (s.2 _).1]; simp)
    (by rw [(s'.2 _).2, (sf.2 _).2, (sf.2 _).2, (s.2 _).2]; simp)
  refine ⟨ψ, ⟨⟨_, hQ h q, g', s'⟩, fun P hP => ?_⟩, key⟩
  obtain ⟨R, hR, rfl⟩ := surj n f sf.1 P hP
  rw [← key, t R hR]

theorem exists_nontrivial_unipotent_on_torsion [CharZero K] [IsAlgClosed K] (hp : EllipticTateModule.T.PointMapAdditive) (nod : T.NodalInertiaUnipotent) (inf : T.InertiaFieldUnramified₂) {a : K} (p : PlaceOverPoint₂ a)
    (q1 : RingEquiv.refl _ ∈ Q) (qm : ∀ h ∈ Q, ∀ h' ∈ Q, h'.trans h ∈ Q)
    (hQ : ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → h ∈ Q)
    (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (hΔ : E.Δ ≠ 0) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (q₂ q₄ q₆ : K[X]) (e₂ : E.a₂ = algebraMap K[X] (AlgClosureRatFunc K) q₂) (e₄ : E.a₄ = algebraMap K[X] (AlgClosureRatFunc K) q₄)
    (e₆ : E.a₆ = algebraMap K[X] (AlgClosureRatFunc K) q₆) (n₂ : q₂.eval a = 1) (n₄ : q₄.eval a = 0) (n₆ : q₆.eval a = 0)
    (d₆ : (derivative q₆).eval a ≠ 0) {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (o : l ≠ 2) (o' : l' ≠ 2)
    (ne : l ≠ l') (hc : Nat.card {P : Pt E // l • P = 0} = l ^ 2) :
    ∃ φ ∈ TorsionFixingGeometricElements E l' Q, (∃ P, l • P = 0 ∧ φ P ≠ P) ∧ ∀ P, l • P = 0 → φ (φ P - P) = φ P - P := by
  have v6 := v_eq p q₆ n₆ d₆
  have N := fun m (hm : Nat.Prime m) (om : m ≠ 2) => nod (AlgClosureRatFunc K) K _ p.O.valuation p.π E m p.rd hΔ h1 h3
    (by rw [e₆, v6]; exact v_lt p)
    (by rw [e₆, map_ne_zero_iff _ alg_inj]; rintro rfl; simp at d₆)
    (by rw [e₆, v6, e₂, ← map_one (algebraMap K[X] (AlgClosureRatFunc K)), ← map_sub]; exact v_le p _ (by simp [n₂]))
    (by rw [e₆, v6, e₄]; exact v_le p _ n₄) hm om
  obtain ⟨P, hP, vx, vy, hn⟩ := (N l hl o).2 hc
  rw [e₆, v6] at hn
  obtain ⟨I1, I2⟩ := inf K a p
  have : ∃ h, Geo h ∧ (∀ z, h z ∈ p.O ↔ z ∈ p.O) ∧ ¬ (h (xc P) = xc P ∧ h (yc P) = yc P) := by
    by_contra hc
    push Not at hc
    exact hn ⟨I2 _ vx fun h a b => (hc h a b).1, I2 _ vy fun h a b => (hc h a b).2⟩
  obtain ⟨h, G, O, mv⟩ := this
  obtain ⟨φ, s, e⟩ := sc_one hp h (hE h G)
  have U : ∀ m, Nat.Prime m → m ≠ 2 → ∀ R, m • R = 0 → φ (φ R - R) = φ R - R := fun m hm om R hR => by
    rw [e, e]
    exact (N m hm om).1 h (hE h G) (fun z => (I1 h G O z).1)
      (fun z hz => (I1 h G O z).2 ((p.O.valuation_le_one_iff _).1 hz)) R hR
  obtain ⟨ψ, hψ, eψ⟩ := sq_iter (φ := φ) q1 qm ⟨h, hQ h G O, G, s⟩ l'
  have tor : ∀ m : ℕ, ∀ R, m • R = 0 → m • (φ R - R) = 0 := fun m R hR => by
    rw [nsmul_sub, ← map_nsmul, hR, map_zero, sub_zero]
  refine ⟨ψ, ⟨hψ, fun R hR => ?_⟩, ⟨P, hP, fun hh => mv ?_⟩, fun R hR => ?_⟩
  · rw [eψ, iter φ R (U l' hl' o' R hR), tor l' R hR, add_zero]
  · rw [eψ, iter φ P (U l hl o P hP), add_eq_left] at hh
    have := sub_eq_zero.1 (cop hl hl' ne _ (tor l P hP) hh)
    have c := s.2 P
    rwa [this, one_mul, one_mul, eq_comm, @eq_comm _ (yc P)] at c
  · have u := U l hl o R hR
    rw [eψ R, iter φ R u, add_sub_cancel_left, map_nsmul, eψ, Function.iterate_fixed u]
end ModularityOverCMFields.NodalJointMonodromy
end
end
section
open scoped Matrix Pointwise Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory
open PolarisedDeformation (kp Spl)
noncomputable section
namespace ModularityOverCMFields
def MoretBaillyTwistedModularCM : Prop := ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]) e'
  (ρ' : Rep 2 ℤ_[l']) (r : Rep 2 (ZMod l')) (S : Finset (Ideal Zb)) (A : Ideal Zb → WeierstrassCurve Qb), IsCMNumberField₃ F → IsEllipticCurveOver F W →
  5 < l → 5 < l' → l ≠ l' → Tate F W e ρ → Full F ρ → Tate F W e' ρ' → Full F ρ' → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = um l' (ez l' g)) →
  (∀ P ∈ S, P.IsMaximal ∧ Spl F P ∧ (∀ s ∈ Gal (kp F), ∃ P' ∈ S, Same F P' (s • P) ∧ A P' = A P) ∧ (A P = W ∨ A P = E₁) ∧
    (∃ a, GoodAt F (A P) P a) ∧ (A P = W ∨ AutomorphyLiftingStatement.loc F P ≤ Gal (tf F W l) ⊓ Gal (tf F (A P) l)) ∧
    TorIso F (AutomorphyLiftingStatement.loc F P) (A P) r ∧ Cen (AutomorphyLiftingStatement.loc F P) r) →
  ∃ (F₁ : Fld) (A' : WeierstrassCurve Qb), kp F ≤ F₁ ∧ TR F₁ ∧ IsEllipticCurveOver (F ⊔ F₁) A' ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, AutomorphyLiftingStatement.loc F (g • P) ≤ Gal F₁ ∧ ∃ a, GoodAt (F ⊔ F₁) A' (g • P) a) ∧
    TorIso (F ⊔ F₁) (Gal (F ⊔ F₁)) A' (md ρ) ∧ TorIso (F ⊔ F₁) (Gal (F ⊔ F₁)) A' r
namespace Y
def Ind (g : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb) (σ : G) : Prop :=
  ∀ q : Qb[X], g (algebraMap Qb[X] (AlgClosureRatFunc Qb) q) = algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (σ : Qb →+* Qb))
structure IsCMExtension (F₀ F : Fld) : Prop where
  tr : TR F₀
  qd : IsQuadraticExtensionFld F₀ F
  cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal F
def Cnj (F₀ F : Fld) (c : F →+* F) : Prop := ∀ s ∈ Gal F₀, s ∉ Gal F → ∀ x : F, s (x : Qb) = (c x : Qb)
section
variable {F : Fld} {T : Type} (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T)
def HasOpenKernel₂ : Prop := ∃ Z : Finset (AlgClosureRatFunc Qb), ∀ g : ArithmeticGaloisGroup F Qb, (∀ z ∈ Z, g.1 z = z) → act g = 1
def IsUnramifiedOver₂ (a : Qb) : Prop := ∀ (p : PlaceOverPoint₂ a) (h : ArithmeticGaloisGroup F Qb), DecOn p h.1 Set.univ id → act h = 1
def HasFixedPointOverPlace {a : Qb} (p : PlaceOverPoint₂ a) (H : Set G) (O : Set T) : Prop :=
  ∃ x ∈ O, ∀ σ ∈ H, ∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 Set.univ σ → act g x = x
def TrO (F₀ : Fld) (O : Set T) : Prop := ∀ x ∈ O, ∀ y ∈ O, ∃ h : ArithmeticGaloisGroup F Qb, Geo h.1 ∧ act h x = y ∧
  ∀ g ∈ ArithmeticGaloisGroup F₀ Qb, g ∉ ArithmeticGaloisGroup F Qb → ∀ h' : ArithmeticGaloisGroup F Qb, h'.1 = g * h.1 * g⁻¹ → ∀ z ∈ O, act h' z = z
def StO {a : Qb} (p : PlaceOverPoint₂ a) (O : Set T) : Prop :=
  ∀ (g : ArithmeticGaloisGroup F Qb) (σ : Qb ≃ₐ[ℚ] Qb), DecOn p g.1 Set.univ σ → ∀ x ∈ O, act g x ∈ O
end
def MoretBaillyWeilRestriction : Prop := ∀ (F₀ F : Fld) (S : Finset (Ideal Zb)), IsCMExtension F₀ F → (∀ P ∈ S, P.IsMaximal ∧ AutomorphyLiftingStatement.loc F₀ P ≤ Gal F) →
  (∀ P ∈ S, ∀ P' ∈ S, Same F₀ P P' → P = P') →
  ∀ (T : Type) [Finite T] (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) (O : Set T) (d : F₀[X]) (τ₀ : F₀)
    (p₀ : PlaceOverPoint₂ (algebraMap F₀ Qb τ₀)), O.Nonempty → HasOpenKernel₂ act → TrO act F₀ O → StO act p₀ O →
  d.eval τ₀ ≠ 0 → IsUnramifiedOver₂ act (algebraMap F₀ Qb τ₀) →
  ∀ (τ m : Ideal Zb → F₀), (∀ P ∈ S, m P ≠ 0 ∧ d.eval (τ P) ≠ 0 ∧ IsUnramifiedOver₂ act (algebraMap F₀ Qb (τ P)) ∧
    ((τ P = τ₀ ∧ ∀ s ∈ Gal F₀, HasFixedPointOverPlace act p₀ (AutomorphyLiftingStatement.loc F (s • P)) O) ∨
      ∀ (p : PlaceOverPoint₂ (algebraMap F₀ Qb (τ P))), ∀ s ∈ Gal F₀, HasFixedPointOverPlace act p (AutomorphyLiftingStatement.loc F (s • P)) O)) →
  ∃ (N : Fld) (a : Qb) (p : PlaceOverPoint₂ a) (x : T), x ∈ O ∧ GalOver F₀ N ∧ TR N ∧ a ∈ N ∧ aeval a d ≠ 0 ∧
    (∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 N id → act g x = x) ∧
    ∀ P ∈ S, ∀ g ∈ Gal F₀, AutomorphyLiftingStatement.loc F₀ (g • P) ≤ Gal N ∧
      ∀ O', IsValuationRingOf O' P → O'.valuation (g a - (τ P : Qb)) < O'.valuation (m P : Qb)
def MoretBaillyWeilRestrictionReduction : Prop := MoretBaillyTotallyReal → MoretBaillyTheory.T.PlacesDetectIntegrality → MoretBaillyTheory.T.DecompositionGroupsLarge → MoretBaillyWeilRestriction
structure Nod {F : Type} [Field F] (W : WeierstrassCurve F[X]) (δ : F) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  n₂ : W.a₂.eval δ = 1
  n₄ : W.a₄.eval δ = 0
  n₆ : W.a₆.eval δ = 0
  d₆ : (derivative W.a₆).eval δ ≠ 0
def Irb (F : Fld) (E : WeierstrassCurve Qb) {l : ℕ} (β : (Fin 2 → ZMod l) →+ Pt E) : Prop :=
  ∀ w : Fin 2 → ZMod l, w ≠ 0 → ∃ σ ∈ Gal F, ∃ M, Eqv E β 1 σ M ∧ ∀ c : ZMod l, M *ᵥ w ≠ c • w
def JointMonodromyAtNode : Prop := ∀ (F : Fld) (W W' : WeierstrassCurve F[X]) (δ : F) (l l' n : ℕ), l.Prime → l'.Prime → l ≠ 2 → l' ≠ 2 →
  l ≠ l' → n ≠ 0 → Nod W δ → (spc Qb W' (algebraMap F Qb δ)).Δ ≠ 0 → (spc Qb W 2).Δ ≠ 0 →
  ∀ β, IsTorsionBasis₂ (spc Qb W 2) l β → Irb F _ β → ∀ α, IsTorsionBasis₂ (MoretBaillyTheory.gen Qb W) l α →
  ∀ g : Matrix (Fin 2) (Fin 2) (ZMod l), g.det = 1 → ∃ h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb, Geo h ∧ Eqv _ α 1 h g ∧
    (∀ P : Pt (MoretBaillyTheory.gen Qb W), l' • P = 0 → pm _ _ h P = P) ∧ ∀ P : Pt (MoretBaillyTheory.gen Qb W'), n • P = 0 → pm _ _ h P = P
structure Cov {F : Fld} (W : WeierstrassCurve F[X]) (l : Fin 2 → ℕ) (r : ∀ i, Rep 2 (ZMod (l i))) {T : Type}
    (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) (val : T → ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (MoretBaillyTheory.gen Qb W)) : Prop where
  bas : ∀ x i, IsTorsionBasis₂ _ _ (val x i)
  inj : Function.Injective val
  sl : ∀ x (u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))), (∀ i, (u i).det = 1) → ∃ y, ∀ i m, val y i m = val x i (u i *ᵥ m)
  tw : ∀ (g : ArithmeticGaloisGroup F Qb) (σ : G), σ ∈ Gal F → Ind g.1 σ → ∀ x i m,
    val (act g x) i ((r i σ).val *ᵥ m) = pm _ _ g.1 (val x i m)
def SLo {F : Fld} {W : WeierstrassCurve F[X]} {l : Fin 2 → ℕ} {T : Type}
    (val : T → ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (MoretBaillyTheory.gen Qb W)) (x₀ : T) : Set T :=
  {x | ∃ u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (u i).det = 1) ∧ ∀ i m, val x i m = val x₀ i (u i *ᵥ m)}
structure TwoOddPrimesLevelData (F : Fld) (l : Fin 2 → ℕ) (r : ∀ i, Rep 2 (ZMod (l i))) : Prop where
  fd : FiniteDimensional ℚ F
  pr : ∀ i, (l i).Prime ∧ l i ≠ 2
  ne : l 0 ≠ l 1
  fz : ∀ i, IsOpenKernelHom (Gal F) (r i)
def TorsionCoverExists : Prop := ∀ (F : Fld) (W : WeierstrassCurve F[X]) (l : Fin 2 → ℕ) (r : ∀ i, Rep 2 (ZMod (l i))), TwoOddPrimesLevelData F l r →
  (spc Qb W 2).Δ ≠ 0 → ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Qb W 2), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
  (∀ i, ∀ σ ∈ Gal F, ∀ M, Eqv _ (β i) 1 σ M → M.det = (r i σ).val.det) →
  ∃ (T : Type) (_ : Finite T) (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) (val : _) (x₀ : T) (p : PlaceOverPoint₂ (2 : Qb)),
    Cov W l r act val ∧ StO act p (SLo val x₀) ∧
    ∀ H : Set G, H ⊆ Gal F → (∀ i, SEq _ (β i) H (r i)) → HasFixedPointOverPlace act p H (SLo val x₀)
def TorsionCoverLocalProperties : Prop := ∀ (F : Fld) (W : WeierstrassCurve F[X]) (l : Fin 2 → ℕ) (r : ∀ i, Rep 2 (ZMod (l i))) (T : Type)
  [Finite T] (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) val, TwoOddPrimesLevelData F l r → Cov W l r act val → HasOpenKernel₂ act ∧
  ∀ a : Qb, (spc Qb W a).Δ ≠ 0 → IsUnramifiedOver₂ act a ∧ ∀ p : PlaceOverPoint₂ a,
    (∀ (H : Set G) (x₀ : T), (∀ σ ∈ H, σ ∈ Gal F ∧ σ a = a) →
      (∀ i γ, IsTorsionBasis₂ (spc Qb W a) (l i) γ → SEq _ γ H (r i)) → HasFixedPointOverPlace act p H (SLo val x₀)) ∧
    ∀ (N : Fld) (x : T), a ∈ N → (∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 N id → act g x = x) →
      ∀ i, ∃ α, IsTorsionBasis₂ (spc Qb W a) (l i) α ∧ ∀ σ ∈ Gal (F ⊔ N), Eqv _ α 1 σ (r i σ).val
def ComponentTransitivity : Prop := JointMonodromyAtNode → ∀ (F₀ F : Fld) (c : F →+* F) (W : WeierstrassCurve F[X]) (δ : F) (l : Fin 2 → ℕ)
  (r : ∀ i, Rep 2 (ZMod (l i))) (T : Type) (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) val (x₀ : T), IsCMExtension F₀ F → Cnj F₀ F c →
  TwoOddPrimesLevelData F l r → Cov W l r act val → Nod W δ → (spc Qb (W.map (mapRingHom c)) (algebraMap F Qb δ)).Δ ≠ 0 →
  (spc Qb W 2).Δ ≠ 0 → (∀ i, ∃ β, IsTorsionBasis₂ (spc Qb W 2) (l i) β ∧ Irb F _ β) → TrO act F₀ (SLo val x₀)
def CurveFamilyExistence : Prop := ∀ (F₀ F : Fld) (E E₁ : WeierstrassCurve Qb), IsCMExtension F₀ F → IsEllipticCurveOver F E → IsEllipticCurveOver F E₁ → E.a₁ = 0 → E.a₃ = 0 →
  E₁.a₁ = 0 → E₁.a₃ = 0 → ∃ (c : F →+* F) (W : WeierstrassCurve F[X]) (δ : F) (d : F₀[X]), Cnj F₀ F c ∧ Nod W δ ∧
    spc Qb W 2 = E ∧ spc Qb W 3 = E₁ ∧ (spc Qb (W.map (mapRingHom c)) (algebraMap F Qb δ)).Δ ≠ 0 ∧
    d.eval 2 ≠ 0 ∧ d.eval 3 ≠ 0 ∧ ∀ a : Qb, aeval a d ≠ 0 → (spc Qb W a).Δ ≠ 0
def GoodReductionIsOpen : Prop := ∀ (F : Fld) (W : WeierstrassCurve F[X]) (τ : Qb) (Q : Ideal Zb), τ ∈ F → Q.IsMaximal →
  (∃ b, GoodAt F (spc Qb W τ) Q b) → ∃ m : ℕ, m ≠ 0 ∧ ∀ (F' : Fld) (a : Qb) (g : G), F ≤ F' → g ∈ Gal F →
    (∀ O, IsValuationRingOf O Q → O.valuation (g⁻¹ a - τ) < O.valuation (m : Qb)) → ∃ b, GoodAt F' (spc Qb W a) (g • Q) b
def YQc : Prop := ∀ (F₀ F : Fld) (l : Fin 2 → ℕ) (r : ∀ i, Rep 2 (ZMod (l i))) (E E₁ : WeierstrassCurve Qb)
  (β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt E) (S : Finset (Ideal Zb)), IsCMExtension F₀ F → TwoOddPrimesLevelData F l r → IsEllipticCurveOver F E → IsEllipticCurveOver F E₁ →
  E.a₁ = 0 → E.a₃ = 0 → E₁.a₁ = 0 → E₁.a₃ = 0 → (∀ i, IsTorsionBasis₂ E (l i) (β i) ∧ Irb F E (β i)) →
  (∀ i, ∀ σ ∈ Gal F, ∀ M, Eqv E (β i) 1 σ M → M.det = (r i σ).val.det) →
  (∀ P ∈ S, ∀ P' ∈ S, Same F₀ P P' → P = P') → (∀ P ∈ S, P.IsMaximal ∧ AutomorphyLiftingStatement.loc F₀ P ≤ Gal F ∧
    ((∀ s ∈ Gal F₀, (∃ a, GoodAt F E (s • P) a) ∧ ∀ i, SEq E (β i) (AutomorphyLiftingStatement.loc F (s • P)) (r i)) ∨
     ∀ s ∈ Gal F₀, (∃ a, GoodAt F E₁ (s • P) a) ∧ ∀ i γ, IsTorsionBasis₂ E₁ (l i) γ → SEq E₁ γ (AutomorphyLiftingStatement.loc F (s • P)) (r i))) →
  ∃ (N : Fld) (A' : WeierstrassCurve Qb), F₀ ≤ N ∧ TR N ∧ IsEllipticCurveOver (F ⊔ N) A' ∧
    (∀ P ∈ S, ∀ g ∈ Gal F₀, AutomorphyLiftingStatement.loc F₀ (g • P) ≤ Gal N ∧ ∃ a, GoodAt (F ⊔ N) A' (g • P) a) ∧
    ∀ i, ∃ α, IsTorsionBasis₂ A' (l i) α ∧ ∀ σ ∈ Gal (F ⊔ N), Eqv A' α 1 σ (r i σ).val
def YQcOf : Prop := MoretBaillyWeilRestriction → JointMonodromyAtNode → ComponentTransitivity → TorsionCoverExists → TorsionCoverLocalProperties → CurveFamilyExistence → GoodReductionIsOpen → YQc
def TwistedModularCMReduction : Prop := YQc → MoretBaillyTwistedModularCM
end Y
end ModularityOverCMFields
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.SpecializationCosets

theorem vlt (O : ValuationSubring Qb) (σ : Qb ≃+* Qb) {x y : Qb} (hy : y ≠ 0) :
    (O.comap (σ : Qb →+* Qb)).valuation x < (O.comap (σ : Qb →+* Qb)).valuation y ↔
      O.valuation (σ x) < O.valuation (σ y) := by
  have key : ∀ (A : ValuationSubring Qb) (x y : Qb), y ≠ 0 →
      (A.valuation x < A.valuation y ↔ A.valuation (x * y⁻¹) < 1) := by
    intro A x y hy
    rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).2 hy), one_mul]
  rw [key _ _ _ hy, key _ _ _ ((map_ne_zero σ).2 hy), MoretBaillyTheory.AbsoluteGaloisTransfer.cm_lt, map_mul, map_inv₀]

theorem cond {O : ValuationSubring Qb} {P : Ideal Zb} {s g : G} {a τ : Qb} {M : ℕ} (hO : IsValuationRingOf O (s • P))
    (hτ : s τ = τ) (hM : M ≠ 0)
    (h : ∀ O', IsValuationRingOf O' P → O'.valuation ((s⁻¹ * g) a - τ) < O'.valuation (M : Qb)) :
    O.valuation (g a - τ) < O.valuation (M : Qb) := by
  have c := MoretBaillyTheory.AbsoluteGaloisTransfer.centre_comap_smul hO s⁻¹
  rw [inv_smul_smul] at c
  have := h _ c
  rw [vlt O _ (by exact_mod_cast hM)] at this
  have e : ∀ x, MoretBaillyTheory.AbsoluteGaloisTransfer.ti s⁻¹ x = s x := fun x => by simp [MoretBaillyTheory.AbsoluteGaloisTransfer.ti]
  rw [e, e, map_natCast, map_sub, hτ, AlgEquiv.mul_apply] at this
  simpa using this

theorem valuation_natCast_mul_le (O : ValuationSubring Qb) (m₁ m₂ : ℕ) :
    O.valuation ((m₁ * m₂ : ℕ) : Qb) ≤ O.valuation (m₁ : Qb) := by
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O m₂))

theorem vmul' (O : ValuationSubring Qb) (m₁ m₂ : ℕ) :
    O.valuation ((m₁ * m₂ : ℕ) : Qb) ≤ O.valuation (m₂ : Qb) := by
  rw [mul_comm m₁ m₂]; exact valuation_natCast_mul_le O m₂ m₁

end ModularityOverCMFields.SpecializationCosets
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.SpecializationCosets

theorem pick {F₀ F : Fld} (W : WeierstrassCurve F[X]) (goodReductionIsOpen_holds : ModularityOverCMFields.Y.GoodReductionIsOpen) {τ : Qb} (hτF : τ ∈ F)
    (hτ : ∀ g ∈ Gal F₀, g τ = τ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hgood : ∀ s ∈ Gal F₀, ∃ b, GoodAt F (spc Qb W τ) (s • P) b) {s : G} (hs : s ∈ Gal F₀)
    (hco : ∀ g ∈ Gal F₀, g ∈ Gal F ∨ g * s⁻¹ ∈ Gal F) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ (F' : Fld) (a : Qb), F ≤ F' →
      (∀ h ∈ Gal F₀, ∀ O, IsValuationRingOf O P → O.valuation (h a - τ) < O.valuation (M : Qb)) →
      ∀ g ∈ Gal F₀, ∃ b, GoodAt F' (spc Qb W a) (g • P) b := by
  obtain ⟨m₁, h1, k1⟩ := goodReductionIsOpen_holds F W τ P hτF hP (by simpa using hgood 1 (one_mem _))
  obtain ⟨m₂, h2, k2⟩ := goodReductionIsOpen_holds F W τ (s • P) hτF (WeilDeligneTheory.smul_max hP s) (hgood s hs)
  refine ⟨m₁ * m₂, mul_ne_zero h1 h2, fun F' a hF' hv g hg => ?_⟩
  rcases hco g hg with hgF | hgF
  · exact k1 F' a g hF' hgF fun O hO => lt_of_lt_of_le (hv g⁻¹ (inv_mem hg) O hO) (valuation_natCast_mul_le O m₁ m₂)
  · have := k2 F' a (g * s⁻¹) hF' hgF fun O hO => lt_of_lt_of_le
      (cond hO (hτ s hs) (mul_ne_zero h1 h2) fun O' hO' => hv _
        (mul_mem (inv_mem hs) (inv_mem (mul_mem hg (inv_mem hs)))) O' hO') (vmul' O m₁ m₂)
    rwa [smul_smul, inv_mul_cancel_right] at this

theorem eval2_mem_sup {F N : Fld} {a : Qb} (ha : a ∈ N) (q : F[X]) : eval₂ (algebraMap F Qb) a q ∈ F ⊔ N := by
  induction q using Polynomial.induction_on with
  | C c => rw [eval₂_C]; exact (le_sup_left : F ≤ F ⊔ N) c.2
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c _ =>
    rw [eval₂_mul, eval₂_C, eval₂_X_pow]
    exact mul_mem ((le_sup_left : F ≤ F ⊔ N) c.2) (pow_mem ((le_sup_right : N ≤ F ⊔ N) ha) _)

theorem ovr_sup_spc {F N : Fld} (W : WeierstrassCurve F[X]) {a : Qb} (hF : FiniteDimensional ℚ F)
    (hN : FiniteDimensional ℚ N) (ha : a ∈ N) (hΔ : (spc Qb W a).Δ ≠ 0) : IsEllipticCurveOver (F ⊔ N) (spc Qb W a) :=
  ⟨inferInstance, eval2_mem_sup ha _, eval2_mem_sup ha _, eval2_mem_sup ha _, eval2_mem_sup ha _, eval2_mem_sup ha _, hΔ⟩

theorem coset {F₀ F : Fld} (hq : IsQuadraticExtensionFld F₀ F) : ∃ s ∈ Gal F₀, ∀ g ∈ Gal F₀, g ∈ Gal F ∨ g * s⁻¹ ∈ Gal F := by
  obtain ⟨s, hs, hsF⟩ := hq.ne
  refine ⟨s, hs, fun g hg => or_iff_not_imp_left.2 fun hgF => hq.two g hg s⁻¹ (inv_mem hs) hgF
    fun h => hsF (by simpa using inv_mem h)⟩

end ModularityOverCMFields.SpecializationCosets
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.Y

theorem yQcOf_holds : YQcOf := by
  intro mbw mon2 trn cov1 cov2 fam goodReductionIsOpen_holds
  intro F₀ F l r E E₁ β S hCM hLv hOE hOE1 a1 a3 b1 b3 hB hdet hSame hS
  obtain ⟨c, W, δ, d, hCnj, hNod, hW2, hW3, hcΔ, hd2, hd3, hdΔ⟩ := fam F₀ F E E₁ hCM hOE hOE1 a1 a3 b1 b3
  subst hW2 hW3
  obtain ⟨T, hT, act, val, x₀, p, hCov, hStO, hFix⟩ := cov1 F W l r hLv hOE.ne β (fun i => (hB i).1) hdet
  obtain ⟨hOpn, hloc⟩ := cov2 F W l r T act val hLv hCov
  have hTr := trn mon2 F₀ F c W δ l r T act val x₀ hCM hCnj hLv hCov hNod hcΔ hOE.ne fun i => ⟨β i, hB i⟩
  have e2 : algebraMap F₀ Qb 2 = 2 := map_ofNat _ 2
  have e3 : algebraMap F₀ Qb 3 = 3 := map_ofNat _ 3
  have u2 := (hloc 2 hOE.ne).1
  have u3 := (hloc 3 hOE1.ne).1
  obtain ⟨Cp, hCp⟩ : ∃ Cp : Ideal Zb → Prop, ∀ P, Cp P ↔ ∀ s ∈ Gal F₀,
      (∃ a, GoodAt F (spc Qb W 2) (s • P) a) ∧ ∀ i, SEq (spc Qb W 2) (β i) (AutomorphyLiftingStatement.loc F (s • P)) (r i) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨τ, hτ2, hτ3⟩ : ∃ τ : Ideal Zb → F₀, (∀ P, Cp P → τ P = 2) ∧ (∀ P, ¬ Cp P → τ P = 3) :=
    ⟨fun P => if Cp P then 2 else 3, fun P h => if_pos h, fun P h => if_neg h⟩
  obtain ⟨s₀, hs₀, hco⟩ := SpecializationCosets.coset hCM.qd
  have hpick : ∀ P ∈ S, ∃ M : ℕ, M ≠ 0 ∧ ∀ (F' : Fld) (a : Qb), F ≤ F' →
      (∀ h ∈ Gal F₀, ∀ O, IsValuationRingOf O P → O.valuation (h a - algebraMap F₀ Qb (τ P)) < O.valuation (M : Qb)) →
      ∀ g ∈ Gal F₀, ∃ b, GoodAt F' (spc Qb W a) (g • P) b := by
    intro P hP
    obtain ⟨hmax, -, halt⟩ := hS P hP
    by_cases h : Cp P
    · rw [hτ2 P h, e2]
      exact SpecializationCosets.pick W goodReductionIsOpen_holds (by simp) (fun g _ => map_ofNat g 2) hmax
        (fun s hs => ((hCp P).1 h s hs).1) hs₀ hco
    · rw [hτ3 P h, e3]
      exact SpecializationCosets.pick W goodReductionIsOpen_holds (by simp) (fun g _ => map_ofNat g 3) hmax
        (fun s hs => ((halt.resolve_left fun k => h ((hCp P).2 k)) s hs).1) hs₀ hco
  choose! Mf hMf0 hMf using hpick
  have hP4 : ∀ P ∈ S, ((Mf P : ℕ) : F₀) ≠ 0 ∧ d.eval (τ P) ≠ 0 ∧ IsUnramifiedOver₂ act (algebraMap F₀ Qb (τ P)) ∧
      ((τ P = 2 ∧ ∀ s ∈ Gal F₀, HasFixedPointOverPlace act p (AutomorphyLiftingStatement.loc F (s • P)) (SLo val x₀)) ∨
        ∀ (p' : PlaceOverPoint₂ (algebraMap F₀ Qb (τ P))), ∀ s ∈ Gal F₀, HasFixedPointOverPlace act p' (AutomorphyLiftingStatement.loc F (s • P)) (SLo val x₀)) := by
    intro P hP
    refine ⟨Nat.cast_ne_zero.2 (hMf0 P hP), ?_⟩
    by_cases h : Cp P
    · rw [hτ2 P h]
      refine ⟨hd2, e2 ▸ u2, Or.inl ⟨rfl, fun s hs => hFix _ (fun z hz => (Subgroup.mem_inf.1 hz).2)
        ((hCp P).1 h s hs).2⟩⟩
    · rw [hτ3 P h]
      refine ⟨hd3, e3 ▸ u3, Or.inr ?_⟩
      rw [e3]
      intro p' s hs
      exact ((hloc 3 hOE1.ne).2 p').1 _ x₀ (fun σ hσ => ⟨(Subgroup.mem_inf.1 hσ).2, map_ofNat σ 3⟩)
        (((hS P hP).2.2.resolve_left fun k => h ((hCp P).2 k)) s hs).2
  have mbw' := mbw F₀ F S hCM (fun P hP => ⟨(hS P hP).1, (hS P hP).2.1⟩) hSame T act (SLo val x₀) d 2
  rw [e2] at mbw'
  obtain ⟨N, a, pa, x, -, hGO, hTRN, haN, had, hfix, hloc'⟩ := mbw' p
    ⟨x₀, fun _ => 1, fun _ => Matrix.det_one, fun i m => by simp⟩ hOpn hTr hStO hd2 u2 τ
    (fun P => ((Mf P : ℕ) : F₀)) hP4
  refine ⟨N, spc Qb W a, hGO.1, hTRN, SpecializationCosets.ovr_sup_spc W hLv.fd hTRN.1 haN (hdΔ a had),
    fun P hP g hg => ⟨(hloc' P hP g hg).1, hMf P hP (F ⊔ N) a le_sup_left (fun h hh O hO => ?_) g hg⟩,
    ((hloc a (hdΔ a had)).2 pa).2 N x haN hfix⟩
  have em : (((Mf P : ℕ) : F₀) : Qb) = (Mf P : Qb) := map_natCast (algebraMap F₀ Qb) (Mf P)
  have := (hloc' P hP h hh).2 O hO
  rw [em] at this
  exact this

end ModularityOverCMFields.Y

end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory
open scoped Classical
noncomputable section
namespace ModularityOverCMFields
namespace FamilyInterpolation
open MoretBaillyTheory.AbsoluteGaloisTransfer (exists_desc)

theorem interp {K : Type} [Field K] (v r : Fin 4 → K) (hv : Function.Injective v) :
    ∃ p : K[X], ∀ i, p.eval (v i) = r i :=
  ⟨Lagrange.interpolate Finset.univ v r, fun i =>
    Lagrange.eval_interpolate_at_node r hv.injOn (Finset.mem_univ i)⟩

theorem interp' {K : Type} [Field K] (v r : Fin 4 → K) (hv : Function.Injective v) (k : Fin 4) :
    ∃ p : K[X], (∀ i, p.eval (v i) = r i) ∧ (derivative p).eval (v k) ≠ 0 := by
  obtain ⟨p, hp⟩ := interp v r hv
  have hQ : ∀ i, (Lagrange.nodal Finset.univ v).eval (v i) = 0 := fun i =>
    Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hQ' : (derivative (Lagrange.nodal Finset.univ v)).eval (v k) ≠ 0 := by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k)]
    refine Lagrange.eval_nodal_not_at_node fun i hi e => ?_
    exact (Finset.mem_erase.1 hi).1 (hv e).symm
  by_cases h : (derivative p).eval (v k) = 0
  · refine ⟨p + Lagrange.nodal Finset.univ v, fun i => ?_, ?_⟩
    · rw [eval_add, hp, hQ, add_zero]
    · rw [derivative_add, eval_add, h, zero_add]
      exact hQ'
  · exact ⟨p, hp, h⟩

theorem fam_alg {K : Type} [Field K] (n : Fin 4 → K) (hn : Function.Injective n)
    (E E₁ : WeierstrassCurve K) (e1 : E.a₁ = 0) (e3 : E.a₃ = 0) (f1 : E₁.a₁ = 0) (f3 : E₁.a₃ = 0) :
    ∃ W : WeierstrassCurve K[X], Y.Nod W (n 2) ∧ W.map (evalRingHom (n 0)) = E ∧
      W.map (evalRingHom (n 1)) = E₁ ∧ W.map (evalRingHom (n 3)) = E := by
  obtain ⟨p₂, h₂⟩ := interp n ![E.a₂, E₁.a₂, 1, E.a₂] hn
  obtain ⟨p₄, h₄⟩ := interp n ![E.a₄, E₁.a₄, 0, E.a₄] hn
  obtain ⟨p₆, h₆, d₆⟩ := interp' n ![E.a₆, E₁.a₆, 0, E.a₆] hn 2
  refine ⟨⟨0, p₂, 0, p₄, p₆⟩, ⟨rfl, rfl, h₂ 2, h₄ 2, h₆ 2, d₆⟩, ?_, ?_, ?_⟩
  · ext
    · simpa using e1.symm
    · exact h₂ 0
    · simpa using e3.symm
    · exact h₄ 0
    · exact h₆ 0
  · ext
    · simpa using f1.symm
    · exact h₂ 1
    · simpa using f3.symm
    · exact h₄ 1
    · exact h₆ 1
  · ext
    · simpa using e1.symm
    · exact h₂ 3
    · simpa using e3.symm
    · exact h₄ 3
    · exact h₆ 3

theorem mem_of_fix {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  exact fun g hg => h g hg

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (h hx)

theorem conj_mem {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) {x : Qb}
    (hx : x ∈ F) : s x ∈ F := by
  refine mem_of_fix fun g hg => ?_
  have u : s⁻¹ * g ∉ Gal F := fun e => hn (by
    have := (Gal F).mul_mem e ((Gal F).inv_mem hg)
    simpa using (Gal F).inv_mem this)
  have k := q.two (s⁻¹ * g) ((Gal F₀).mul_mem ((Gal F₀).inv_mem hs) (gal_le q.le hg)) s hs u hn
  have e : s⁻¹ (g (s x)) = x := CharactersWithLocalConditions.mem_Gal.1 k x hx
  calc g (s x) = s (s⁻¹ (g (s x))) := (AlgEquiv.apply_symm_apply s _).symm
    _ = s x := by rw [e]

def cj {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) : F →+* F where
  toFun x := ⟨s x, conj_mem q hs hn x.2⟩
  map_one' := Subtype.ext (map_one s)
  map_zero' := Subtype.ext (map_zero s)
  map_mul' x y := Subtype.ext (map_mul s x.1 y.1)
  map_add' x y := Subtype.ext (map_add s x.1 y.1)

theorem coe_quadraticConj {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) (x : F) :
    (cj q hs hn x : Qb) = s x := rfl

theorem cnj_cj {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) :
    Y.Cnj F₀ F (cj q hs hn) := by
  intro s' h0 hn' x
  have u : s⁻¹ ∉ Gal F := fun e => hn (by simpa using (Gal F).inv_mem e)
  have e : s⁻¹ (s' x) = x := CharactersWithLocalConditions.mem_Gal.1 (q.two s⁻¹ ((Gal F₀).inv_mem hs) s' h0 u hn') x x.2
  rw [coe_quadraticConj]
  calc s' (x : Qb) = s (s⁻¹ (s' x)) := (AlgEquiv.apply_symm_apply s _).symm
    _ = s x := by rw [e]

theorem quadraticConj_quadraticConj {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) (x : F) :
    cj q hs hn (cj q hs hn x) = x :=
  Subtype.ext (CharactersWithLocalConditions.mem_Gal.1 (q.two s hs s hs hn hn) x x.2)

theorem exists_quadraticConj_ne {F₀ F : Fld} (q : IsQuadraticExtensionFld F₀ F) {s : G} (hs : s ∈ Gal F₀) (hn : s ∉ Gal F) :
    ∃ x : F, cj q hs hn x ≠ x := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hn (CharactersWithLocalConditions.mem_Gal.2 fun x hx => congrArg Subtype.val (h ⟨x, hx⟩))

theorem fix_mem {F₀ F : Fld} {c : F →+* F} (hc : Y.Cnj F₀ F c) {y : F} (h : c y = y) : (y : Qb) ∈ F₀ := by
  refine mem_of_fix fun g hg => ?_
  by_cases e : g ∈ Gal F
  · exact CharactersWithLocalConditions.mem_Gal.1 e y y.2
  · rw [hc g hg e y, h]

theorem map_eval_map_eq_spc {F : Fld} (W : WeierstrassCurve F[X]) (t : F) :
    (W.map (evalRingHom t)).map (algebraMap F Qb) = spc Qb W (algebraMap F Qb t) := by
  rw [WeierstrassCurve.map_map, spc]
  congr 1
  refine RingHom.ext fun p => ?_
  show algebraMap F Qb (p.eval t) = eval₂ (algebraMap F Qb) (algebraMap F Qb t) p
  rw [eval₂_at_apply]

theorem spc_discriminant {F : Fld} (W : WeierstrassCurve F[X]) (t : F) :
    (spc Qb W (algebraMap F Qb t)).Δ = algebraMap F Qb (W.Δ.eval t) := by
  rw [← map_eval_map_eq_spc, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
  rfl

theorem eval_conj {F : Type} [Field F] (c : F →+* F) (p : F[X]) (t : F) :
    (p.map c).eval (c t) = c (p.eval t) := by
  rw [eval_map, eval₂_at_apply]

end FamilyInterpolation
namespace Y
open FamilyInterpolation MoretBaillyTheory.AbsoluteGaloisTransfer

theorem fam : CurveFamilyExistence := by
  intro F₀ F E E₁ h hE hE₁ e1 e3 f1 f3
  obtain ⟨s, hs, hn⟩ := h.qd.ne
  obtain ⟨E', rfl⟩ := exists_desc hE
  obtain ⟨E₁', rfl⟩ := exists_desc hE₁
  have inj : Function.Injective (algebraMap F Qb) := (algebraMap F Qb).injective
  have z1 : E'.a₁ = 0 := inj (by simpa using e1)
  have z3 : E'.a₃ = 0 := inj (by simpa using e3)
  have y1 : E₁'.a₁ = 0 := inj (by simpa using f1)
  have y3 : E₁'.a₃ = 0 := inj (by simpa using f3)
  have dE : E'.Δ ≠ 0 := fun e => hE.ne (by rw [WeierstrassCurve.map_Δ, e, map_zero])
  have dE₁ : E₁'.Δ ≠ 0 := fun e => hE₁.ne (by rw [WeierstrassCurve.map_Δ, e, map_zero])
  set c := cj h.qd hs hn with hcdef
  have hc : Cnj F₀ F c := cnj_cj h.qd hs hn
  have hcc : ∀ x, c (c x) = x := quadraticConj_quadraticConj h.qd hs hn
  obtain ⟨x, hx⟩ : ∃ x : F, c x ≠ x := exists_quadraticConj_ne h.qd hs hn
  have c2 : c 2 = 2 := map_ofNat c 2
  have c3 : c 3 = 3 := map_ofNat c 3
  have x2 : x ≠ 2 := fun e => hx (by rw [e, c2])
  have x3 : x ≠ 3 := fun e => hx (by rw [e, c3])
  have y2 : c x ≠ 2 := fun e => x2 (by rw [← hcc x, e, c2])
  have y3' : c x ≠ 3 := fun e => x3 (by rw [← hcc x, e, c3])
  have t23 : (2 : F) ≠ 3 := by norm_num
  have hinj : Function.Injective ![(2 : F), 3, x, c x] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd e (by simp [x2, x3, y2, y3', x2.symm, x3.symm, y2.symm, y3'.symm, hx, hx.symm])
  obtain ⟨W, hN, w2, w3, wc⟩ := fam_alg _ hinj E' E₁' z1 z3 y1 y3
  have v2 : W.Δ.eval 2 = E'.Δ := by
    have := congrArg WeierstrassCurve.Δ w2
    rw [WeierstrassCurve.map_Δ] at this
    exact this
  have v3 : W.Δ.eval 3 = E₁'.Δ := by
    have := congrArg WeierstrassCurve.Δ w3
    rw [WeierstrassCurve.map_Δ] at this
    exact this
  have vc : W.Δ.eval (c x) = E'.Δ := by
    have := congrArg WeierstrassCurve.Δ wc
    rw [WeierstrassCurve.map_Δ] at this
    exact this
  have cne : ∀ y : F, y ≠ 0 → c y ≠ 0 := fun y hy => (map_ne_zero c).2 hy
  set D : F[X] := W.Δ * W.Δ.map c with hD
  have hDc : D.map c = D := by
    have : (W.Δ.map c).map c = W.Δ := by
      rw [Polynomial.map_map, show c.comp c = RingHom.id F from RingHom.ext hcc, Polynomial.map_id]
    rw [hD, Polynomial.map_mul, this, mul_comm]
  let inc : F₀ →+* F := (IntermediateField.inclusion h.qd.le : F₀ →ₐ[ℚ] F)
  obtain ⟨d, hd⟩ : ∃ d : F₀[X], d.map inc = D := by
    have : D ∈ Polynomial.lifts inc := by
      refine (lifts_iff_coeff_lifts _).2 fun n => ?_
      have e : c (D.coeff n) = D.coeff n := by
        conv_rhs => rw [← hDc]
        rw [coeff_map]
      exact ⟨⟨_, fix_mem hc e⟩, rfl⟩
    exact (mem_lifts _).1 this
  have key : ∀ t : F₀, inc (d.eval t) = D.eval (inc t) := fun t => by
    rw [← hd, eval_map, eval₂_at_apply]
  have ev : ∀ t : F, c t = t → W.Δ.eval t ≠ 0 → D.eval t ≠ 0 := fun t ht h0 => by
    rw [hD, eval_mul]
    refine mul_ne_zero h0 ?_
    conv_lhs => rw [← ht]
    rw [eval_conj]
    exact cne _ h0
  refine ⟨c, W, x, d, hc, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w2]
    have := map_eval_map_eq_spc W 2
    rw [map_ofNat] at this
    exact this.symm
  · rw [← w3]
    have := map_eval_map_eq_spc W 3
    rw [map_ofNat] at this
    exact this.symm
  · rw [spc_discriminant]
    refine (_root_.map_ne_zero (algebraMap F Qb)).2 ?_
    rw [WeierstrassCurve.map_Δ, coe_mapRingHom]
    conv_lhs => rw [← hcc x]
    rw [eval_conj, vc]
    exact cne _ dE
  · intro e
    have := key 2
    rw [e, map_zero, map_ofNat] at this
    exact ev 2 c2 (v2 ▸ dE) this.symm
  · intro e
    have := key 3
    rw [e, map_zero, map_ofNat] at this
    exact ev 3 c3 (v3 ▸ dE₁) this.symm
  · intro a ha e
    apply ha
    have e' : eval₂ (algebraMap F Qb) a W.Δ = 0 := by
      rw [← e, spc, WeierstrassCurve.map_Δ]
      rfl
    have : aeval a d = eval₂ (algebraMap F Qb) a D := by
      rw [← hd, eval₂_map]
      rfl
    rw [this, hD, eval₂_mul, e', zero_mul]

end Y
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.GoodReductionOpenness

variable {O : ValuationSubring Qb}

theorem nat_le (n : ℕ) : O.valuation (n : Qb) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O n)

theorem den (hO : ∀ x : Zb, (x : Qb) ∈ O) (c : Qb) :
    ∃ n : ℕ, n ≠ 0 ∧ O.valuation (n : Qb) * O.valuation c ≤ 1 := by
  have ha : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hi⟩ := IsAlgebraic.exists_integral_multiple ha
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, ?_⟩
  have h1 : O.valuation ((y : Qb) * c) ≤ 1 := by
    refine (O.valuation_le_one_iff _).2 ?_
    have := hO (⟨y • c, hi⟩ : integralClosure ℤ Qb)
    change y • c ∈ O at this
    simpa [zsmul_eq_mul] using this
  rw [map_mul] at h1
  have h2 : O.valuation ((y.natAbs : ℕ) : Qb) = O.valuation (y : Qb) := by
    rcases Int.natAbs_eq y with h | h
    · conv_rhs => rw [h]
      simp
    · conv_rhs => rw [h]
      simp [Valuation.map_neg]
  rw [h2]; exact h1

theorem exists_nat_mul_eval_valuation_le_one (hO : ∀ x : Zb, (x : Qb) ∈ O) (q : Qb[X]) : ∃ n : ℕ, n ≠ 0 ∧
    ∀ e : Qb, O.valuation e ≤ 1 → O.valuation (n : Qb) * O.valuation (q.eval e) ≤ 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, h⟩ := hp
    obtain ⟨b, hb, k⟩ := hq
    refine ⟨a * b, mul_ne_zero ha hb, fun e he => ?_⟩
    rw [eval_add, Nat.cast_mul, map_mul]
    have h1 : O.valuation (a : Qb) * O.valuation (b : Qb) * O.valuation (p.eval e) ≤ 1 := by
      calc _ = O.valuation (b : Qb) * (O.valuation (a : Qb) * O.valuation (p.eval e)) := by
            rw [mul_comm (O.valuation (a : Qb)), mul_assoc]
        _ ≤ 1 := mul_le_one' (nat_le b) (h e he)
    have h2 : O.valuation (a : Qb) * O.valuation (b : Qb) * O.valuation (q.eval e) ≤ 1 := by
      calc _ = O.valuation (a : Qb) * (O.valuation (b : Qb) * O.valuation (q.eval e)) := mul_assoc _ _ _
        _ ≤ 1 := mul_le_one' (nat_le a) (k e he)
    rcases le_max_iff.1 (O.valuation.map_add (p.eval e) (q.eval e)) with h3 | h3
    · exact (mul_le_mul' le_rfl h3).trans h1
    · exact (mul_le_mul' le_rfl h3).trans h2
  | monomial k c =>
    obtain ⟨n, hn, h⟩ := den hO c
    refine ⟨n, hn, fun e he => ?_⟩
    rw [eval_monomial, map_mul, map_pow, ← mul_assoc]
    exact mul_le_one' h (pow_le_one' he k)

theorem close1 (hO : ∀ x : Zb, (x : Qb) ∈ O) (p : Qb[X]) (τ : Qb) : ∃ m : ℕ, m ≠ 0 ∧ ∀ x : Qb,
    O.valuation (x - τ) < O.valuation (m : Qb) → O.valuation (p.eval x - p.eval τ) < 1 := by
  obtain ⟨n, hn, h⟩ := exists_nat_mul_eval_valuation_le_one hO (taylor τ p).divX
  refine ⟨n, hn, fun x hx => ?_⟩
  have e : p.eval x - p.eval τ = (taylor τ p).divX.eval (x - τ) * (x - τ) := by
    have h1 := congrArg (eval (x - τ)) (divX_mul_X_add (taylor τ p))
    rw [eval_add, eval_mul, eval_X, eval_C, taylor_coeff_zero, taylor_eval, sub_add_cancel] at h1
    rw [← h1]; ring
  have hb := h (x - τ) (hx.le.trans (nat_le n))
  rw [e, map_mul]
  by_cases h0 : O.valuation ((taylor τ p).divX.eval (x - τ)) = 0
  · rw [h0, zero_mul]; exact zero_lt_one
  · refine lt_of_lt_of_le ?_ hb
    rw [mul_comm (O.valuation (n : Qb))]
    exact mul_lt_mul_of_pos_left hx (zero_lt_iff.2 h0)

theorem close_all (hO : ∀ x : Zb, (x : Qb) ∈ O) (ps : List Qb[X]) (τ : Qb) : ∃ m : ℕ, m ≠ 0 ∧
    ∀ x : Qb, O.valuation (x - τ) < O.valuation (m : Qb) → ∀ p ∈ ps,
      O.valuation (p.eval x - p.eval τ) < 1 := by
  induction ps with
  | nil => exact ⟨1, one_ne_zero, fun _ _ _ h => by simp at h⟩
  | cons p ps ih =>
    obtain ⟨a, ha, h⟩ := close1 hO p τ
    obtain ⟨b, hb, k⟩ := ih
    refine ⟨a * b, mul_ne_zero ha hb, fun x hx q hq => ?_⟩
    rw [Nat.cast_mul, map_mul] at hx
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h x (hx.trans_le (mul_le_of_le_one_right' (nat_le b)))
    · exact k x (hx.trans_le (mul_le_of_le_one_left' (nat_le a))) q hq

def fam {F : Fld} (W : WeierstrassCurve F[X]) (C : VariableChange Qb) : WeierstrassCurve Qb[X] :=
  (C.map (Polynomial.C : Qb →+* Qb[X])) • W.map (mapRingHom (algebraMap F Qb))

theorem fam_eval {F : Fld} (W : WeierstrassCurve F[X]) (C : VariableChange Qb) (x : Qb) :
    (fam W C).map (evalRingHom x) = C • spc Qb W x := by
  rw [fam, ← map_variableChange, VariableChange.map_map, WeierstrassCurve.map_map]
  have h1 : (evalRingHom x).comp (Polynomial.C : Qb →+* Qb[X]) = RingHom.id Qb := by
    ext y; simp
  have h2 : (evalRingHom x).comp (mapRingHom (algebraMap F Qb)) = eval₂RingHom (algebraMap F Qb) x := by
    ext y <;> simp
  rw [h1, h2, VariableChange.map_id, spc]

theorem spc_map_ti {F : Fld} (W : WeierstrassCurve F[X]) (g : G) (hg : g ∈ Gal F) (a : Qb) :
    (spc Qb W a).map (AbsoluteGaloisTransfer.ti g : Qb →+* Qb) = spc Qb W ((g⁻¹ : G) a) := by
  rw [spc, spc, WeierstrassCurve.map_map]
  congr 1
  ext y
  · have : (g⁻¹ : G) ∈ Gal F := inv_mem hg
    simpa [AbsoluteGaloisTransfer.ti] using AbsoluteGaloisTransfer.mem_Gal.1 this _ y.2
  · simp [AbsoluteGaloisTransfer.ti]

end ModularityOverCMFields.GoodReductionOpenness
namespace ModularityOverCMFields.Y

theorem goodReductionIsOpen_holds : GoodReductionIsOpen := by
  rintro F W τ Q - - ⟨b, O, C, W', hO, hC, hG, -⟩
  have hZ : ∀ x : Zb, (x : Qb) ∈ O := fun x => (hO x).1
  let A := GoodReductionOpenness.fam W C
  obtain ⟨m, hm, h⟩ := GoodReductionOpenness.close_all hZ [A.a₁, A.a₂, A.a₃, A.a₄, A.a₆, A.Δ] τ
  refine ⟨m, hm, fun F' a g hF hg hv => ?_⟩
  have hgi : ∀ x ∈ F, AbsoluteGaloisTransfer.ti g x = x := AbsoluteGaloisTransfer.mem_Gal.1 (inv_mem hg)
  have hfix : C.map (AbsoluteGaloisTransfer.ti g : Qb →+* Qb) = C := by
    ext
    · exact hgi _ hC.1
    · exact hgi _ hC.2.1
    · exact hgi _ hC.2.2.1
    · exact hgi _ hC.2.2.2
  have hc := h ((g⁻¹ : G) a) (hv O hO)
  have e := GoodReductionOpenness.fam_eval W C ((g⁻¹ : G) a)
  have e₀ := GoodReductionOpenness.fam_eval W C τ
  have hi : IsIntegralUnitDiscriminant O.valuation (C • spc Qb W ((g⁻¹ : G) a)) := by
    rw [← e]
    rw [← e₀] at hG
    refine AbsoluteGaloisTransfer.int_close _ hG.int ?_ ?_ ?_ ?_ ?_ ?_
    · exact hc _ (by simp [A])
    · exact hc _ (by simp [A])
    · exact hc _ (by simp [A])
    · exact hc _ (by simp [A])
    · exact hc _ (by simp [A])
    · rw [map_Δ, map_Δ]; exact hc _ (by simp [A])
  refine AbsoluteGaloisTransfer.good_of hO g C _ ⟨hF hC.1, hF hC.2.1, hF hC.2.2.1, hF hC.2.2.2⟩ hfix ?_
  rw [GoodReductionOpenness.spc_map_ti W g hg]
  exact hi

end ModularityOverCMFields.Y
end
end
section
open scoped Matrix Pointwise Classical
open Polynomial Matrix CharactersWithLocalConditions EllipticTateModule MoretBaillyTheory MoretBaillyTheory.TwistedCurveLemmas
noncomputable section
namespace ModularityOverCMFields.NodalJointMonodromy
section
variable {K : Type} [Field K]
def TorsionFixingAutomorphisms (E' : WeierstrassCurve (AlgClosureRatFunc K)) (n : ℕ) : Set (AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) :=
  {h | ∀ P : Pt E', n • P = 0 → h (xc P) = xc P ∧ h (yc P) = yc P}

variable {E' : WeierstrassCurve (AlgClosureRatFunc K)} {n : ℕ}
theorem refl_mem_torsionFixingAutomorphisms : RingEquiv.refl _ ∈ TorsionFixingAutomorphisms E' n := fun _ _ => ⟨rfl, rfl⟩

theorem trans_mem_torsionFixingAutomorphisms : ∀ h ∈ TorsionFixingAutomorphisms E' n, ∀ h' ∈ TorsionFixingAutomorphisms E' n, h'.trans h ∈ TorsionFixingAutomorphisms E' n := fun h a h' b P hP => by
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, (b P hP).1, (b P hP).2]
  exact a P hP

theorem symm_mem_torsionFixingAutomorphisms : ∀ h ∈ TorsionFixingAutomorphisms E' n, h.symm ∈ TorsionFixingAutomorphisms E' n := fun h a P hP =>
  ⟨(RingEquiv.symm_apply_eq _).2 (a P hP).1.symm, (RingEquiv.symm_apply_eq _).2 (a P hP).2.symm⟩

theorem conj_mem_torsionFixingAutomorphisms (hp : EllipticTateModule.T.PointMapAdditive) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (e : E'.map (g.symm : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E') :
    ∀ h ∈ TorsionFixingAutomorphisms E' n, (g.symm.trans h).trans g ∈ TorsionFixingAutomorphisms E' n := fun h a P hP => by
  obtain ⟨f, s, -⟩ := sc_one hp g.symm e
  have b := a (f P) (by rw [← map_nsmul, hP, map_zero])
  rw [(s.2 P).1, (s.2 P).2, one_mul, one_mul] at b
  simp only [RingEquiv.trans_apply]
  rw [b.1, b.2]
  simp

theorem mem_torsionFixingAutomorphisms_of_inertia {a : K} (hp : EllipticTateModule.T.PointMapAdditive) (p : PlaceOverPoint₂ a)
    (I : ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → ∀ z, p.O.valuation (h z) = p.O.valuation z ∧
      (z ∈ p.O → p.π (h z) = p.π z)) {E₀ : WeierstrassCurve K} (r : Pt E' →+ Pt E₀)
    (hr : ∀ P, n • P = 0 → xc P ∈ p.O ∧ yc P ∈ p.O ∧ xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P) ∧ (r P = 0 → P = 0))
    (h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (G : Geo h) (O : ∀ z, h z ∈ p.O ↔ z ∈ p.O) (e : E'.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E') :
    h ∈ TorsionFixingAutomorphisms E' n := fun P hP => by
  obtain ⟨f, s, -⟩ := sc_one hp h e
  obtain ⟨a1, a2, a3, a4, a5⟩ := hr P hP
  have tf : n • f P = 0 := by rw [← map_nsmul, hP, map_zero]
  obtain ⟨-, -, b3, b4, b5⟩ := hr _ tf
  have e1 : r (f P) = r P := point_ext_of_coords
    (by rw [b3, a3, (s.2 P).1, one_mul, (I h G O _).2 a1]) (by rw [b4, a4, (s.2 P).2, one_mul, (I h G O _).2 a2])
    ⟨fun z => by rw [(map_eq_zero_iff f s.1).1 (b5 z), map_zero],
      fun z => by rw [a5 z, map_zero, map_zero]⟩
  have d : f P = P := sub_eq_zero.1 ((hr _ (by rw [nsmul_sub, tf, hP, sub_zero])).2.2.2.2
    (by rw [map_sub, e1, sub_self]))
  have c := s.2 P
  rw [d, one_mul, one_mul] at c
  exact ⟨c.1.symm, c.2.symm⟩

theorem red_dec {a : K} (p : PlaceOverPoint₂ a) {E : WeierstrassCurve (AlgClosureRatFunc K)} {E₀ : WeierstrassCurve K} (r : Pt E →+ Pt E₀)
    (hr : ∀ P, n • P = 0 → xc P ∈ p.O ∧ yc P ∈ p.O ∧ xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P) ∧ (r P = 0 → P = 0))
    (σ : K ≃+* K) (f : Pt E →+ Pt E) (f' : Pt E₀ →+ Pt E₀) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (sf : ActsByScaledCoords f g 1 1) (sf' : ActsByScaledCoords f' σ 1 1)
    (c : ∀ z ∈ p.O, p.π (g z) = σ (p.π z)) (P : Pt E) (hP : n • P = 0) : r (f P) = f' (r P) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hr P hP
  obtain ⟨-, -, b3, b4, b5⟩ := hr _ (by rw [← map_nsmul, hP, map_zero] : n • f P = 0)
  refine point_ext_of_coords ?_ ?_ ⟨fun z => ?_, fun z => ?_⟩
  · rw [b3, (sf.2 P).1, one_mul, c _ a1, (sf'.2 _).1, a3, one_mul]
  · rw [b4, (sf.2 P).2, one_mul, c _ a2, (sf'.2 _).2, a4, one_mul]
  · rw [(map_eq_zero_iff f sf.1).1 (b5 z), map_zero, map_zero]
  · rw [a5 ((map_eq_zero_iff f' sf'.1).1 z), map_zero, map_zero]
end

theorem fix_F {F : Fld} {σ : G} (h : σ ∈ Gal F) (x : F) : σ (x : Qb) = x := h x

theorem spc_two_map_eq_self {F : Fld} (W : WeierstrassCurve F[X]) {σ : G} (h : σ ∈ Gal F) :
    (MoretBaillyTheory.spc Qb W 2).map (σ.toRingEquiv : Qb →+* Qb) = MoretBaillyTheory.spc Qb W 2 := by
  have k : ∀ q : F[X], σ (eval₂ (algebraMap F Qb) 2 q) = eval₂ (algebraMap F Qb) 2 q := fun q => by
    have := hom_eval₂ q (algebraMap F Qb) (σ.toRingEquiv : Qb →+* Qb) 2
    have e : (σ.toRingEquiv : Qb →+* Qb).comp (algebraMap F Qb) = algebraMap F Qb := RingHom.ext fun x => fix_F h x
    rw [e, map_ofNat] at this
    exact this
  ext <;> exact k _

theorem jointMonodromyAtNode_of (pm : EllipticTateModule.T.PointMapAdditive) (n1 : EllipticTateModule.T.N1) (nod : MoretBaillyTheory.T.NodalInertiaUnipotent) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (inf : MoretBaillyTheory.T.InertiaFieldUnramified₂)
    (grp : MoretBaillyTheory.T.TwoTransvections) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) : Y.JointMonodromyAtNode := by
  intro F W W' δ l l' n hl hl' o o' ne n0 w hΔ' hΔ2 β hβ hB α hα g hg
  haveI : CharZero (AlgClosureRatFunc Qb) := charZero_of_injective_algebraMap (alg_inj (K := Qb))
  haveI := Fact.mk hl
  obtain ⟨pδ⟩ := (placeExtension_holds Qb).1 (algebraMap F Qb δ)
  obtain ⟨p₂⟩ := (placeExtension_holds Qb).1 2
  obtain ⟨hΔ, r, hr, rb⟩ := torsionBasisReduction_of.2 F Qb W 2 p₂ hΔ2
  obtain ⟨-, r', hr', -⟩ := torsionBasisReduction_of.2 F Qb W' (algebraMap F Qb δ) pδ hΔ'
  have hE : ∀ h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb, Geo h → (MoretBaillyTheory.gen Qb W).map (h : AlgClosureRatFunc Qb →+* AlgClosureRatFunc Qb) = MoretBaillyTheory.gen Qb W :=
    fun h G => gen_map h fun q => G _
  have hE' : ∀ h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb, Geo h → (MoretBaillyTheory.gen Qb W').map (h : AlgClosureRatFunc Qb →+* AlgClosureRatFunc Qb) = MoretBaillyTheory.gen Qb W' :=
    fun h G => gen_map h fun q => G _
  have tl : ∀ m, l • α m = 0 := fun m => by
    rw [← map_nsmul, ← map_zero α]; congr 1; funext i; simp
  have ev : ∀ q : F[X], (q.map (algebraMap F Qb)).eval (algebraMap F Qb δ) = algebraMap F Qb (q.eval δ) := fun q => by
    rw [eval_map, eval₂_at_apply]
  obtain ⟨φ, hφ, ⟨P, hP, mv⟩, un⟩ := exists_nontrivial_unipotent_on_torsion pm nod inf pδ (Q := TorsionFixingAutomorphisms (MoretBaillyTheory.gen Qb W') n) refl_mem_torsionFixingAutomorphisms trans_mem_torsionFixingAutomorphisms
    (fun h G O => mem_torsionFixingAutomorphisms_of_inertia pm pδ (inf Qb _ pδ).1 r' (fun P hP => hr' n P n0 hP) h G O (hE' h G)) hE hΔ
    (by simp [MoretBaillyTheory.gen, w.a₁]) (by simp [MoretBaillyTheory.gen, w.a₃])
    (W.a₂.map (algebraMap F Qb)) (W.a₄.map (algebraMap F Qb)) (W.a₆.map (algebraMap F Qb)) rfl rfl rfl
    (by rw [ev, w.n₂, map_one]) (by rw [ev, w.n₄, map_zero]) (by rw [ev, w.n₆, map_zero])
    (by rw [derivative_map, ev]; exact (_root_.map_ne_zero _).2 w.d₆) hl hl' o o' ne
    ((n1 _ _ l hΔ hl.ne_zero).2.2 (Nat.cast_ne_zero.2 hl.ne_zero))
  haveI := (n1 _ _ l' hΔ hl'.ne_zero).2.1
  let D : G → (Pt (MoretBaillyTheory.gen Qb W) →+ Pt (MoretBaillyTheory.gen Qb W)) → (AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb) → Prop := fun σ f g =>
    ActsByScaledCoords f g 1 1 ∧ (∀ q, g (algebraMap Qb[X] (AlgClosureRatFunc Qb) q) = algebraMap Qb[X] (AlgClosureRatFunc Qb) (mapEquiv σ.toRingEquiv q)) ∧
    (∀ z ∈ p₂.O, p₂.π (g z) = σ (p₂.π z)) ∧ ∀ q : F[X], g (algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (algebraMap F Qb))) =
      algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (algebraMap F Qb))
  have dat : ∀ σ ∈ Gal F, ∃ f g, D σ f g := fun σ hσ => by
    obtain ⟨g₁, a₁, -, c₁⟩ := dec Qb 2 p₂ σ.toRingEquiv (mapEquiv σ.toRingEquiv) fun q => by
      have := eval₂_at_apply (p := q) (σ.toRingEquiv : Qb →+* Qb) 2
      rw [map_ofNat, ← eval_map] at this
      exact this
    have fx : ∀ q : F[X], g₁ (algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (algebraMap F Qb))) =
        algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (algebraMap F Qb)) := fun q => by
      rw [a₁]; congr 1
      show (q.map _).map _ = _
      rw [Polynomial.map_map]; congr 1
      exact RingHom.ext fun x => fix_F hσ x
    obtain ⟨f₁, s₁, -⟩ := sc_one pm (W := MoretBaillyTheory.gen Qb W) g₁ (gen_map g₁ fx)
    exact ⟨f₁, g₁, s₁, a₁, c₁, fx⟩
  obtain ⟨ψ, ⟨⟨h, hq, G, s⟩, t⟩, e⟩ := core2 grp l α hα.1
    (fun f hf => (((torsionBasisReduction_of.1 _ _ l hl hΔ).2.2 α hα).2.2 f hf).exists) (TorsionFixingGeometricElements (MoretBaillyTheory.gen Qb W) l' (TorsionFixingAutomorphisms (MoretBaillyTheory.gen Qb W') n))
    (sq_one refl_mem_torsionFixingAutomorphisms _) (sq_mul trans_mem_torsionFixingAutomorphisms _) (sq_inv pm symm_mem_torsionFixingAutomorphisms hE _) φ hφ
    (by obtain ⟨m, rfl⟩ := hα.2 P hP; exact ⟨m, mv⟩) (fun m => un _ (tl m))
    {f | ∃ σ ∈ Gal F, ∃ g, D σ f g} (fun f ⟨_, _, _, d⟩ => d.1.1)
    (fun f ⟨σ, _, g, d⟩ => sq_nrm pm hE _ f g (mapEquiv σ.toRingEquiv) d.2.1 d.1 fun h hh =>
      conj_mem_torsionFixingAutomorphisms pm g (gen_map g.symm fun q => (RingEquiv.symm_apply_eq _).2 (d.2.2.2 q).symm) h hh)
    (fun v hv => by
      obtain ⟨u, hu⟩ := ((torsionBasisReduction_of.1 Qb (MoretBaillyTheory.spc Qb W 2) l hl hΔ2).2.2 β hβ).1 (r.comp α) ((rb l hl).1 α hα)
      have hv' : u.val *ᵥ v ≠ 0 := fun z => hv (by
        have : (u⁻¹).val *ᵥ (u.val *ᵥ v) = 0 := by rw [z, mulVec_zero]
        rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this)
      obtain ⟨σ, hσ, M, hM, hc⟩ := hB _ hv'
      obtain ⟨f, g₁, d⟩ := dat σ hσ
      obtain ⟨f', s', e'⟩ := sc_one pm (W := MoretBaillyTheory.spc Qb W 2) σ.toRingEquiv (spc_two_map_eq_self W hσ)
      refine ⟨f, ⟨σ, hσ, g₁, d⟩, fun c z => hc c (hβ.1 ?_)⟩
      have k := red_dec p₂ r (fun P hP => hr l P hl.ne_zero hP) σ.toRingEquiv f f' g₁ d.1 s' d.2.2.1 (α v) (tl v)
      have m := hM (u.val *ᵥ v)
      rw [one_mulVec, one_mulVec] at m
      have e2 : EllipticTateModule.pm _ _ (⇑σ) (β (u.val *ᵥ v)) = f' (β (u.val *ᵥ v)) := (e' _).symm
      rw [m, e2, ← show r (α v) = β (u.val *ᵥ v) from hu v, ← k, z]
      rw [show r (α (c • v)) = β (u.val *ᵥ (c • v)) from hu _, mulVec_smul]) g hg
  obtain ⟨f, sf, ef⟩ := sc_one pm h (hE h G)
  obtain ⟨f', sf', ef'⟩ := sc_one pm h (hE' h G)
  refine ⟨h, G, fun m => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · rw [one_mulVec, one_mulVec, e, ← ef, s.uniq sf]
  · rw [← ef, ← s.uniq sf, t P hP]
  · rw [← ef']
    exact point_ext_of_coords (by rw [(sf'.2 P).1, one_mul, (hq P hP).1]) (by rw [(sf'.2 P).2, one_mul, (hq P hP).2])
      (map_eq_zero_iff _ sf'.1)
end ModularityOverCMFields.NodalJointMonodromy
end
end
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TorsionCoverOpenness
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.Y

section pts
variable {K : Type} [Field K] {V : WeierstrassCurve K}

lemma pointMap_eq_self (f : K → K) (P : Pt V) (hx : f (xc P) = xc P) (hy : f (yc P) = yc P) : pm V V f P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change f x = x at hx
    change f y = y at hy
    simp only [pm, hx, hy, dif_pos h]

lemma pointMap_comp₃ (hpm : EllipticTateModule.T.PointMapAdditive) {f f' : K → K} (hf : Ok V f) (hf' : Ok V f') (P : Pt V) :
    pm V V (f ∘ f') P = pm V V f (pm V V f' P) := by
  have h3 : Ok V (f ∘ f') := by
    obtain ⟨s, rfl, hs⟩ := hf
    obtain ⟨s', rfl, hs'⟩ := hf'
    refine ⟨s.comp s', rfl, ?_⟩
    rw [← WeierstrassCurve.map_map, ← hs']
    exact hs
  obtain ⟨φ₃, i₃, h₃⟩ := exists_injective_addMonoidHom_of_ok hpm h3
  obtain ⟨φ₁, i₁, h₁⟩ := exists_injective_addMonoidHom_of_ok hpm hf
  obtain ⟨φ₂, i₂, h₂⟩ := exists_injective_addMonoidHom_of_ok hpm hf'
  rw [← (h₃ P).1, ← (h₂ P).1, ← (h₁ _).1]
  apply pt_ext
  · rw [map_eq_zero_iff _ i₃, map_eq_zero_iff _ i₁, map_eq_zero_iff _ i₂]
  · rw [(h₃ P).2.1, (h₁ _).2.1, (h₂ P).2.1]
    rfl
  · rw [(h₃ P).2.2, (h₁ _).2.2, (h₂ P).2.2]
    rfl
end pts

lemma gl_surj {n : ℕ} (u : GL (Fin 2) (ZMod n)) (m : Fin 2 → ZMod n) : u.val *ᵥ ((u⁻¹).val *ᵥ m) = m := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

lemma hom_unit {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

lemma charZero_functionField_closure : CharZero (AlgClosureRatFunc Qb) := by
  have : CharZero (FractionRing Qb[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective Qb[X] (FractionRing Qb[X]))
  exact charZero_of_injective_algebraMap (algebraMap (FractionRing Qb[X]) (AlgClosureRatFunc Qb)).injective

variable {F : Fld}
instance acl : IsAlgClosure F Qb := isAlgClosure_algebraicNumbers F

def constantFieldAction (g : ArithmeticGaloisGroup F Qb) : G := RestrictScalarsRat₃ (ind g)

lemma auxElement_mem (g : ArithmeticGaloisGroup F Qb) : constantFieldAction g ∈ Gal F := restrictScalarsRat_mem_gal _

lemma constantFieldAction_mul (a b : ArithmeticGaloisGroup F Qb) : constantFieldAction (a * b) = constantFieldAction a * constantFieldAction b := by
  rw [constantFieldAction, map_mul, restrictScalarsRat_mul]
  rfl

lemma constantFieldAction_one : constantFieldAction (1 : ArithmeticGaloisGroup F Qb) = 1 := by
  rw [constantFieldAction, map_one, restrictScalarsAut_one]

lemma induces_constantFieldAction (g : ArithmeticGaloisGroup F Qb) : Ind g.1 (constantFieldAction g) := fun q => by
  rw [ar_apply_polynomial]
  rfl

lemma constantFieldAction_eq_of_induces {g : ArithmeticGaloisGroup F Qb} {σ : G} (h : Ind g.1 σ) : constantFieldAction g = σ := by
  ext c
  exact ind_eq_of g σ (fun c => by simpa [constantHom_apply₂] using h (C c)) c

variable (W : WeierstrassCurve F[X]) {l : Fin 2 → ℕ} (r : ∀ i, Rep 2 (ZMod (l i)))

lemma generic_ok_of_arithmeticAut (g : ArithmeticGaloisGroup F Qb) : Ok (gen Qb W) g.1 := isRingHomFixingCurve_generic W (ind g) g.1 (ar_apply_polynomial g)

lemma tw_uniq {K : Type} [Field K] {V : WeierstrassCurve K} {u : ∀ i, GL (Fin 2) (ZMod (l i))} {f : K → K}
    {α α' α'' : Tp V l} (h' : Tw (fun i => (u i).val) f α α') (h'' : Tw (fun i => (u i).val) f α α'') : α' = α'' :=
  Subtype.ext (funext fun i => AddMonoidHom.ext fun n => by
    have a := h' i ((u i)⁻¹.val *ᵥ n)
    have b := h'' i ((u i)⁻¹.val *ᵥ n)
    rw [gl_surj] at a b
    rw [a, b])

section act
variable (hpm : EllipticTateModule.T.PointMapAdditive) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) (hl : ∀ i, (l i).Prime) (hΔ : (gen Qb W).Δ ≠ 0)

include hpm torsionBasisReduction_of hl hΔ in
lemma ex_tw (g : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) :
    ∃ α', Tw (fun i => (r i (constantFieldAction g)).val) g.1 α α' :=
  have := charZero_functionField_closure
  exists_tw hpm torsionBasisReduction_of hl hΔ (generic_ok_of_arithmeticAut W g) (fun i => r i (constantFieldAction g)) α

def twF (g : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) : Tp (gen Qb W) l := (ex_tw W r hpm torsionBasisReduction_of hl hΔ g α).choose

lemma twistedMap_spec (g : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) :
    Tw (fun i => (r i (constantFieldAction g)).val) g.1 α (twF W r hpm torsionBasisReduction_of hl hΔ g α) := (ex_tw W r hpm torsionBasisReduction_of hl hΔ g α).choose_spec

lemma twistedMap_one (hr : ∀ i, IsHom (Gal F) (r i)) (α : Tp (gen Qb W) l) : twF W r hpm torsionBasisReduction_of hl hΔ 1 α = α := by
  refine tw_uniq (twistedMap_spec W r hpm torsionBasisReduction_of hl hΔ 1 α) fun i m => ?_
  show α.1 i ((r i (constantFieldAction 1)).val *ᵥ m) = _
  rw [constantFieldAction_one, hom_unit (hr i), Units.val_one, one_mulVec]
  exact (pointMap_eq_self _ _ rfl rfl).symm

lemma twistedMap_mul (hr : ∀ i, IsHom (Gal F) (r i)) (a b : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) :
    twF W r hpm torsionBasisReduction_of hl hΔ (a * b) α = twF W r hpm torsionBasisReduction_of hl hΔ a (twF W r hpm torsionBasisReduction_of hl hΔ b α) := by
  refine tw_uniq (twistedMap_spec W r hpm torsionBasisReduction_of hl hΔ (a * b) α) fun i m => ?_
  show (twF W r hpm torsionBasisReduction_of hl hΔ a (twF W r hpm torsionBasisReduction_of hl hΔ b α)).1 i ((r i (constantFieldAction (a * b))).val *ᵥ m) = _
  rw [constantFieldAction_mul, hr i _ (auxElement_mem a) _ (auxElement_mem b), Units.val_mul, ← mulVec_mulVec]
  refine (twistedMap_spec W r hpm torsionBasisReduction_of hl hΔ a _ i _).trans ?_
  rw [twistedMap_spec W r hpm torsionBasisReduction_of hl hΔ b α i m]
  exact (pointMap_comp₃ hpm (generic_ok_of_arithmeticAut W a) (generic_ok_of_arithmeticAut W b) _).symm

def twistedAction₂ (hr : ∀ i, IsHom (Gal F) (r i)) : ArithmeticGaloisGroup F Qb →* Equiv.Perm (Tp (gen Qb W) l) :=
  MonoidHom.toHomPerm
    { toFun := fun g => twF W r hpm torsionBasisReduction_of hl hΔ g
      map_one' := funext (twistedMap_one W r hpm torsionBasisReduction_of hl hΔ hr)
      map_mul' := fun a b => funext (twistedMap_mul W r hpm torsionBasisReduction_of hl hΔ hr a b) }

lemma twistedAction_apply (hr : ∀ i, IsHom (Gal F) (r i)) (g : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) :
    twistedAction₂ W r hpm torsionBasisReduction_of hl hΔ hr g α = twF W r hpm torsionBasisReduction_of hl hΔ g α := rfl

theorem cov_act (hr : ∀ i, IsHom (Gal F) (r i)) :
    Cov W l r (twistedAction₂ W r hpm torsionBasisReduction_of hl hΔ hr) Subtype.val where
  bas x i := x.2 i
  inj := Subtype.val_injective
  sl x u hu := by
    have := charZero_functionField_closure
    obtain ⟨y, h⟩ := exists_torsionBases_mulVec_det_one torsionBasisReduction_of hl hΔ x u hu
    exact ⟨y, h⟩
  tw g σ _ hI x i m := by
    have h := twistedMap_spec W r hpm torsionBasisReduction_of hl hΔ g x i m
    rw [constantFieldAction_eq_of_induces hI] at h
    exact h
end act

structure TupleReductionAtPlace {a : Qb} (p : PlaceOverPoint₂ a) (r₀ : Pt (gen Qb W) →+ Pt (spc Qb W a))
    (R : Tp (gen Qb W) l → Tp (spc Qb W a) l) : Prop where
  bij : Function.Bijective R
  hr : ∀ α i m, (R α).1 i m = r₀ (α.1 i m)
  he : ∀ (g : AlgClosureRatFunc Qb → AlgClosureRatFunc Qb) (σ : Qb → Qb), Ok (gen Qb W) g → Ok (spc Qb W a) σ →
    (∀ z ∈ p.O, p.π (g z) = σ (p.π z)) → ∀ (n : ℕ) P, n ≠ 0 → n • P = 0 → r₀ (pm _ _ g P) = pm _ _ σ (r₀ P)

lemma ex_red [∀ i, NeZero (l i)] (hpm : EllipticTateModule.T.PointMapAdditive) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) (hl : ∀ i, (l i).Prime) {a : Qb} (p : PlaceOverPoint₂ a)
    (ha : (spc Qb W a).Δ ≠ 0) : ∃ r₀ R, TupleReductionAtPlace (l := l) W p r₀ R := by
  obtain ⟨r₀, R, h1, h2, -, h4⟩ := exists_R W hpm torsionBasisReduction_of hl p ha
  exact ⟨r₀, R, h1, h2, h4⟩

lemma dec_s {a : Qb} (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F Qb) {σ : Qb → Qb} (hg : DecOn p g.1 Set.univ σ) :
    ∃ s : Qb ≃ₐ[F] Qb, ⇑s = σ ∧ s a = a ∧ (∀ z ∈ p.O, p.π (g.1 z) = s (p.π z)) ∧ Ind g.1 (RestrictScalarsRat₃ s) := by
  obtain ⟨s, hs, ha, key⟩ := dec_of_pres p g hg.1
  have e : ⇑s = σ := funext fun c => cH_injective _ _ (by
    rw [constantHom_apply₂, constantHom_apply₂, ← hs.2 c trivial, hg.2 c trivial])
  refine ⟨s, e, ha, key, fun q => ?_⟩
  have : ind g = s := AlgEquiv.ext (ind_eq_of g s (fun c => hs.2 c trivial))
  rw [ar_apply_polynomial, this]
  rfl

section cov
variable {W r} {T : Type} {act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T}
  {val : T → ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (gen Qb W)}

def pointToTuple (hc : Cov W l r act val) (x : T) : Tp (gen Qb W) l := ⟨val x, hc.bas x⟩

lemma act_eq [∀ i, NeZero (l i)] (hc : Cov W l r act val) {a : Qb} {p : PlaceOverPoint₂ a} {r₀ : Pt (gen Qb W) →+ Pt (spc Qb W a)}
    {R : Tp (gen Qb W) l → Tp (spc Qb W a) l} (hh : TupleReductionAtPlace W p r₀ R) (g : ArithmeticGaloisGroup F Qb) (s : Qb ≃ₐ[F] Qb) (hsa : s a = a)
    (key : ∀ z ∈ p.O, p.π (g.1 z) = s (p.π z)) (hI : Ind g.1 (RestrictScalarsRat₃ s)) (x y : T)
    (h : ∀ i m, r₀ (val y i ((r i (RestrictScalarsRat₃ s)).val *ᵥ m)) = pm _ _ s (r₀ (val x i m))) : act g x = y := by
  apply hc.inj
  have e : R (pointToTuple hc (act g x)) = R (pointToTuple hc y) := by
    refine Subtype.ext (funext fun i => AddMonoidHom.ext fun n => ?_)
    obtain ⟨m, rfl⟩ : ∃ m, (r i (RestrictScalarsRat₃ s)).val *ᵥ m = n := ⟨_, gl_surj _ n⟩
    rw [hh.hr, hh.hr]
    show r₀ (val (act g x) i (_ *ᵥ _)) = r₀ (val y i _)
    rw [hc.tw g (RestrictScalarsRat₃ s) (restrictScalarsRat_mem_gal s) hI x i, h i,
      hh.he _ _ (generic_ok_of_arithmeticAut W g) (ok_spc_of_fixed W s hsa) key (l i) _ (NeZero.ne _) (tors _ _)]
  exact congrArg Subtype.val (hh.bij.1 e)
end cov
end ModularityOverCMFields.TorsionCoverOpenness
end
end
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TorsionCoverOpenness
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.Y

variable {F : Fld} {W : WeierstrassCurve F[X]} {l : Fin 2 → ℕ} {r : ∀ i, Rep 2 (ZMod (l i))} {T : Type}
  {act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T} {val : T → ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (gen Qb W)}

section red
variable [∀ i, NeZero (l i)] {a : Qb} {p : PlaceOverPoint₂ a} {r₀ : Pt (gen Qb W) →+ Pt (spc Qb W a)}
  {R : Tp (gen Qb W) l → Tp (spc Qb W a) l}

theorem unr_of (hL : TwoOddPrimesLevelData F l r) (hc : Cov W l r act val) (hh : TupleReductionAtPlace W p r₀ R) (h : ArithmeticGaloisGroup F Qb)
    (hd : DecOn p h.1 Set.univ id) : act h = 1 := by
  obtain ⟨s, e, hsa, key, hI⟩ := dec_s p h hd
  have e1 : RestrictScalarsRat₃ s = 1 := by
    ext c
    exact congrFun e c
  refine Equiv.ext fun x => act_eq hc hh h s hsa key hI x x fun i m => ?_
  rw [e1, hom_unit (hL.fz i).1, Units.val_one, one_mulVec, e]
  exact (pointMap_eq_self _ _ rfl rfl).symm

theorem fix_of (hc : Cov W l r act val) (hh : TupleReductionAtPlace W p r₀ R) (H : Set G) (x₀ : T)
    (hS : ∀ i, SEq _ ((R (pointToTuple hc x₀)).1 i) H (r i)) : HasFixedPointOverPlace act p H (SLo val x₀) := by
  choose u hu1 hu2 using hS
  obtain ⟨y, hy⟩ := hc.sl x₀ u hu1
  refine ⟨y, ⟨u, hu1, hy⟩, fun σ hσ g hg => ?_⟩
  obtain ⟨s, e, hsa, key, hI⟩ := dec_s p g hg
  have e1 : RestrictScalarsRat₃ s = σ := by
    ext c
    exact congrFun e c
  refine act_eq hc hh g s hsa key hI y y fun i m => ?_
  have := hu2 i σ hσ m
  rw [hh.hr, hh.hr] at this
  rw [hy, hy, e1, e]
  exact this

theorem last_of (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (hc : Cov W l r act val) (hh : TupleReductionAtPlace W p r₀ R) {N : Fld} {x : T} (haN : a ∈ N)
    (hx : ∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 N id → act g x = x) (i : Fin 2) :
    ∃ α, IsTorsionBasis₂ (spc Qb W a) (l i) α ∧ ∀ σ ∈ Gal (F ⊔ N), Eqv _ α 1 σ (r i σ).val := by
  refine ⟨(R (pointToTuple hc x)).1 i, (R (pointToTuple hc x)).2 i, fun σ hσ m => ?_⟩
  have hF : σ ∈ Gal F := AbsoluteGaloisTransfer.mem_Gal.2 fun z hz => AbsoluteGaloisTransfer.mem_Gal.1 hσ z ((le_sup_left : F ≤ F ⊔ N) hz)
  have hN : ∀ z ∈ N, σ z = z := fun z hz => AbsoluteGaloisTransfer.mem_Gal.1 hσ z ((le_sup_right : N ≤ F ⊔ N) hz)
  obtain ⟨g, hg⟩ := dec_exists p dec (lft σ hF) (hN a haN)
  obtain ⟨s, e, hsa, key, hI⟩ := dec_s p g hg
  have e1 : RestrictScalarsRat₃ s = σ := by
    ext c
    exact congrFun e c
  have h1 := hc.tw g (RestrictScalarsRat₃ s) (restrictScalarsRat_mem_gal s) hI x i m
  rw [hx g ⟨hg.1, fun c hc' => (hg.2 c trivial).trans (by rw [liftAlgEquiv_apply₂, hN c hc']; rfl)⟩] at h1
  rw [one_mulVec, one_mulVec, hh.hr, hh.hr]
  show r₀ (val x i _) = pm _ _ σ (r₀ (val x i m))
  rw [← e1, h1]
  exact hh.he _ _ (generic_ok_of_arithmeticAut W g) (ok_spc_of_fixed W s hsa) key (l i) _ (NeZero.ne _) (tors _ _)

lemma ex_gen (N : Fld) (hN : FiniteDimensional ℚ N) : ∃ S : Finset Qb, ∀ σ : G, (∀ z ∈ S, σ z = z) → σ ∈ Gal N := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℚ N).FG)
  refine ⟨S.image Subtype.val, fun σ hσ => AbsoluteGaloisTransfer.mem_Gal.2 fun z hz => ?_⟩
  have e : Set.EqOn (σ.toLinearMap ∘ₗ N.val.toLinearMap) N.val.toLinearMap (S : Set N) :=
    fun w hw => hσ _ (Finset.mem_image_of_mem _ hw)
  exact LinearMap.eqOn_span e (x := ⟨z, hz⟩) (by rw [hS]; trivial)

theorem open_action_of_cover [Finite T] (hL : TwoOddPrimesLevelData F l r) (hc : Cov W l r act val) : HasOpenKernel₂ act := by
  choose N hfd hN using fun i => (hL.fz i).2
  choose S hS using fun i => ex_gen (N i) (hfd i)
  let f₁ : T × (Σ i, (Fin 2 → ZMod (l i))) → AlgClosureRatFunc Qb := fun j => xc (val j.1 j.2.1 j.2.2)
  let f₂ : T × (Σ i, (Fin 2 → ZMod (l i))) → AlgClosureRatFunc Qb := fun j => yc (val j.1 j.2.1 j.2.2)
  have hZ : (Set.range f₁ ∪ Set.range f₂ ∪ ⋃ i, (cH Qb) '' (S i : Set Qb)).Finite :=
    ((Set.finite_range f₁).union (Set.finite_range f₂)).union
      (Set.finite_iUnion fun i => (S i).finite_toSet.image _)
  refine ⟨hZ.toFinset, fun g hg => ?_⟩
  have hg' := fun z hz => hg z (hZ.mem_toFinset.2 hz)
  have hs : ∀ i, r i (constantFieldAction g) = 1 := fun i => hN i _ ⟨auxElement_mem g, hS i _ fun z hz => cH_injective _ _ (by
    rw [show constantFieldAction g z = ind g z from rfl, ← ind_spec]
    exact hg' _ (Or.inr (Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩)))⟩
  refine Equiv.ext fun x => hc.inj (funext fun i => AddMonoidHom.ext fun m => ?_)
  have h := hc.tw g (constantFieldAction g) (auxElement_mem g) (induces_constantFieldAction g) x i m
  rw [hs i, Units.val_one, one_mulVec] at h
  exact h.trans (pointMap_eq_self _ _ (hg' _ (Or.inl (Or.inl ⟨(x, ⟨i, m⟩), rfl⟩))) (hg' _ (Or.inl (Or.inr ⟨(x, ⟨i, m⟩), rfl⟩))))
end red

theorem st_of (hc : Cov W l r act val) (x₀ : T) (g : ArithmeticGaloisGroup F Qb) (σ : G) (hσ : σ ∈ Gal F) (hI : Ind g.1 σ)
    (v : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hv1 : ∀ i, (v i).det = 1)
    (hv : ∀ i m, val (act g x₀) i m = val x₀ i (v i *ᵥ m)) : ∀ x ∈ SLo val x₀, act g x ∈ SLo val x₀ := by
  rintro x ⟨u, hu1, hu⟩
  refine ⟨fun i => v i * (r i σ).val * u i * (r i σ)⁻¹.val, fun i => ?_, fun i n => ?_⟩
  · have : (r i σ).val.det * (r i σ)⁻¹.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    rw [det_mul, det_mul, det_mul, hv1, hu1, one_mul, mul_one, this]
  · obtain ⟨m, rfl⟩ : ∃ m, (r i σ).val *ᵥ m = n := ⟨_, gl_surj _ n⟩
    have hBA : (r i σ)⁻¹.val * (r i σ).val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hc.tw g σ hσ hI x i m, hu, ← hc.tw g σ hσ hI x₀ i, hv]
    simp only [mulVec_mulVec, Matrix.mul_assoc, hBA, Matrix.mul_one]
end ModularityOverCMFields.TorsionCoverOpenness
end
end
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TorsionCoverTransitivity
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre ModularityOverCMFields.Y ModularityOverCMFields.TorsionCoverOpenness

def FixesTorsionCoordinates {K : Type} [Field K] (V : WeierstrassCurve K) (n : ℕ) (h : K ≃+* K) : Prop :=
  ∀ P : Pt V, n • P = 0 → h (xc P) = xc P ∧ h (yc P) = yc P

lemma fixesTorsion_of_pointMap_eq {K : Type} [Field K] {V : WeierstrassCurve K} {n : ℕ} {h : K ≃+* K} (hh : Ok V h)
    (k : ∀ P : Pt V, n • P = 0 → pm _ _ h P = P) : FixesTorsionCoordinates V n h := by
  intro P hP
  obtain ⟨s, e, hs⟩ := hh
  have := MoretBaillyTheory.TwistedCurveLemmas.xc_yc_pm s hs P
  rw [e, k P hP] at this
  exact ⟨this.1.symm, this.2.symm⟩

lemma fixesTorsion_conj {K : Type} [Field K] {V V' : WeierstrassCurve K} {n : ℕ} {e h h' : K ≃+* K}
    (hV : V' = V.map (e.symm : K →+* K)) (k : FixesTorsionCoordinates V' n h) (hh : ∀ z, h' z = e (h (e.symm z))) : FixesTorsionCoordinates V n h' := by
  intro P hP
  obtain ⟨-, add, -⟩ := (pointMap_additivity_holds K K V).1 (e.symm : K →+* K) V' hV
  have hQ : n • pm V V' (e.symm : K →+* K) P = 0 := by
    have := map_nsmul (AddMonoidHom.mk' (pm V V' (e.symm : K →+* K)) add) n P
    rw [hP, map_zero] at this
    exact this.symm
  obtain ⟨a, b⟩ := k _ hQ
  obtain ⟨c1, c2⟩ := MoretBaillyTheory.TwistedCurveLemmas.xc_yc_pm (e.symm : K →+* K) hV P
  rw [c1] at a
  rw [c2] at b
  have a' : h (e.symm (xc P)) = e.symm (xc P) := a
  have b' : h (e.symm (yc P)) = e.symm (yc P) := b
  rw [hh, hh, a', b', e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨rfl, rfl⟩

lemma ind_one {h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb} (hh : Geo h) : Ind h 1 := fun q => by
  have : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
  rw [hh, this, Polynomial.map_id]

lemma mem_arithmetic_of_geometric {F : Fld} {h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb} (hh : Geo h) : h ∈ ArithmeticGaloisGroup F Qb := fun _ => hh _

lemma tor_n {l : Fin 2 → ℕ} {A : Type} [AddCommGroup A] (i : Fin 2) {P : A} (t : l i • P = 0) :
    (l 0 * l 1) • P = 0 := by
  have d : l i ∣ l 0 * l 1 := by
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := d
  rw [hk, mul_nsmul, t, smul_zero]

section
variable {F : Fld} {W W' : WeierstrassCurve F[X]} {δ : F} {l : Fin 2 → ℕ} {r : ∀ i, Rep 2 (ZMod (l i))} {T : Type}
  {act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T} {val : T → ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (gen Qb W)}

lemma tw1 (hL : TwoOddPrimesLevelData F l r) (hc : Cov W l r act val) (g : ArithmeticGaloisGroup F Qb) (hI : Ind g.1 1) (x : T) (i : Fin 2)
    (m : Fin 2 → ZMod (l i)) : val (act g x) i m = pm _ _ g.1 (val x i m) := by
  have := hc.tw g 1 (one_mem _) hI x i m
  rwa [hom_unit (hL.fz i).1, Units.val_one, one_mulVec] at this

lemma step (mon : JointMonodromyAtNode) (hL : TwoOddPrimesLevelData F l r) (hc : Cov W l r act val) (hN : Nod W δ)
    (h1 : (spc Qb W' (algebraMap F Qb δ)).Δ ≠ 0) (h2 : (spc Qb W 2).Δ ≠ 0)
    (hb : ∀ i, ∃ β, IsTorsionBasis₂ (spc Qb W 2) (l i) β ∧ Irb F _ β) (i j : Fin 2) (hij : l i ≠ l j)
    (hk : ∀ k, k = i ∨ k = j) {x z : T} (u : Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hu : u.det = 1)
    (e1 : ∀ m, val z i m = val x i (u *ᵥ m)) (e2 : ∀ m, val z j m = val x j m) :
    ∃ h : ArithmeticGaloisGroup F Qb, Geo h.1 ∧ act h x = z ∧ FixesTorsionCoordinates (gen Qb W') (l 0 * l 1) h.1 := by
  obtain ⟨β, hβ, hI⟩ := hb i
  obtain ⟨h, hh, k1, k2, k3⟩ := mon F W W' δ (l i) (l j) (l 0 * l 1) (hL.pr i).1 (hL.pr j).1 (hL.pr i).2 (hL.pr j).2
    hij (mul_ne_zero (hL.pr 0).1.ne_zero (hL.pr 1).1.ne_zero) hN h1 h2 β hβ hI (val x i) (hc.bas x i) u hu
  refine ⟨⟨h, mem_arithmetic_of_geometric hh⟩, hh, ?_, fixesTorsion_of_pointMap_eq (ok_gen_of_geo W' hh) k3⟩
  apply hc.inj
  funext k
  refine AddMonoidHom.ext fun m => ?_
  rw [tw1 hL hc _ (ind_one hh)]
  rcases hk k with rfl | rfl
  · have := k1 m
    rw [one_mulVec, one_mulVec] at this
    rw [e1, this]
  · rw [e2, k2 _ (tors _ _)]

lemma orbit (mon : JointMonodromyAtNode) (hL : TwoOddPrimesLevelData F l r) (hc : Cov W l r act val) (hN : Nod W δ)
    (h1 : (spc Qb W' (algebraMap F Qb δ)).Δ ≠ 0) (h2 : (spc Qb W 2).Δ ≠ 0)
    (hb : ∀ i, ∃ β, IsTorsionBasis₂ (spc Qb W 2) (l i) β ∧ Irb F _ β) {x y : T}
    (u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hu : ∀ i, (u i).det = 1)
    (e : ∀ i m, val y i m = val x i (u i *ᵥ m)) :
    ∃ h : ArithmeticGaloisGroup F Qb, Geo h.1 ∧ act h x = y ∧ FixesTorsionCoordinates (gen Qb W') (l 0 * l 1) h.1 := by
  obtain ⟨z, hz⟩ := hc.sl x (fun i => if i = 0 then u i else 1) (fun i => by
    split_ifs
    · exact hu i
    · exact det_one)
  have z0 : ∀ m, val z 0 m = val x 0 (u 0 *ᵥ m) := fun m => by simpa using hz 0 m
  have z1 : ∀ m, val z 1 m = val x 1 m := fun m => by simpa using hz 1 m
  obtain ⟨h, hh, a, f⟩ := step (W' := W') mon hL hc hN h1 h2 hb 0 1 hL.ne (by decide) (u 0) (hu 0) z0 z1
  obtain ⟨h', hh', a', f'⟩ := step (W' := W') mon hL hc hN h1 h2 hb 1 0 hL.ne.symm (by decide) (x := z) (z := y)
    (u 1) (hu 1) (fun m => by rw [e, z1]) (fun m => by rw [e, z0])
  refine ⟨h' * h, fun q => ?_, ?_, fun P hP => ?_⟩
  · change h'.1 (h.1 _) = _
    rw [hh, hh']
  · rw [map_mul, Equiv.Perm.mul_apply, a, a']
  · obtain ⟨p1, p2⟩ := f P hP
    obtain ⟨q1, q2⟩ := f' P hP
    exact ⟨(congrArg h'.1 p1).trans q1, (congrArg h'.1 p2).trans q2⟩
end

lemma generic_map_conj_eq {F₀ F : Fld} {c : F →+* F} (hc : Cnj F₀ F c) (W : WeierstrassCurve F[X]) {e : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb} {σ : G}
    (hσ : σ ∈ Gal F₀) (hn : σ ∉ Gal F) (hI : Ind e σ) :
    gen Qb (W.map (mapRingHom c)) = (gen Qb W).map (e : AlgClosureRatFunc Qb →+* AlgClosureRatFunc Qb) := by
  rw [MoretBaillyTheory.gen, MoretBaillyTheory.gen, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  change algebraMap Qb[X] (AlgClosureRatFunc Qb) ((q.map c).map (algebraMap F Qb)) =
    e (algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map (algebraMap F Qb)))
  rw [hI, Polynomial.map_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun x => (hc σ hσ hn x).symm

lemma exists_induces_symm_not_mem_gal {F₀ F : Fld} {g : RingAut (AlgClosureRatFunc Qb)} (hg : g ∈ ArithmeticGaloisGroup F₀ Qb) (hn : g ∉ ArithmeticGaloisGroup F Qb) :
    ∃ σ ∈ Gal F₀, σ ∉ Gal F ∧ Ind (RingEquiv.symm g) σ := by
  refine ⟨constantFieldAction ⟨g⁻¹, inv_mem hg⟩, auxElement_mem _, fun hm => hn ?_, induces_constantFieldAction ⟨g⁻¹, inv_mem hg⟩⟩
  have hm' := (IntermediateField.mem_fixingSubgroup_iff F _).1 hm
  refine (inv_mem_iff (H := ArithmeticGaloisGroup F Qb)).1 fun p => ?_
  refine (induces_constantFieldAction ⟨g⁻¹, inv_mem hg⟩ (p.map (algebraMap F Qb))).trans ?_
  rw [Polynomial.map_map]
  congr 2
  exact RingHom.ext fun x => hm' x x.2

theorem torsion_cover_transitive : ComponentTransitivity := by
  intro mon F₀ F c W δ l r T act val x₀ _ hC hL hc hN h1 h2 hb x hx y hy
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb', eb⟩ := hy
  have ua : ∀ i, IsUnit (a i).det := fun i => by rw [ha]; exact isUnit_one
  obtain ⟨h, hh, hxy, hf⟩ := orbit (W' := W.map (mapRingHom c)) mon hL hc hN h1 h2 hb (x := x) (y := y)
    (fun i => (a i)⁻¹ * b i) (fun i => by rw [det_mul, det_nonsing_inv, ha, hb', Ring.inverse_one, one_mul])
    (fun i m => by rw [eb, ea, mulVec_mulVec, ← mul_assoc, mul_nonsing_inv _ (ua i), one_mul])
  refine ⟨h, hh, hxy, fun g hg hn h' e z _ => ?_⟩
  obtain ⟨σ, s1, s2, s3⟩ := exists_induces_symm_not_mem_gal hg hn
  have ev : ∀ w, h'.1 w = g (h.1 (RingEquiv.symm g w)) := fun w => by rw [e]; rfl
  have fx : FixesTorsionCoordinates (gen Qb W) (l 0 * l 1) h'.1 := fixesTorsion_conj (generic_map_conj_eq hC W s1 s2 s3) hf ev
  have geo : Geo h'.1 := fun q => by
    rw [ev, s3, hh, ← s3, RingEquiv.apply_symm_apply]
  apply hc.inj
  funext i
  refine AddMonoidHom.ext fun m => ?_
  rw [tw1 hL hc h' (ind_one geo)]
  obtain ⟨p, q⟩ := fx _ (tor_n i (tors (val z i) m))
  exact pointMap_eq_self _ _ p q
end ModularityOverCMFields.TorsionCoverTransitivity
namespace ModularityOverCMFields.Y
theorem componentTransitivity_holds : ComponentTransitivity := ModularityOverCMFields.TorsionCoverTransitivity.torsion_cover_transitive
end ModularityOverCMFields.Y
end
end
