import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardReduction

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def Adm {k k' : Type} [Field k] [Field k'] {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) : Prop :=
  (∃ τ : k → k', Semi (X := X) (Y := Z) τ a) ∧ Transcendental k' (a (algebraMap (RatFunc k) X.F RatFunc.X))

def ClassStatement : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k),
  (∀ x : J X, ∃ D : Dv k X.F, Rep x D) ∧ (∀ D : Dv k X.F, deg D = 0 ↔ ∃ x : J X, Rep x D) ∧
  (∀ f : X.F, f ≠ 0 → ∃ D : Dv k X.F, IsDiv X f D) ∧
  (∀ (x y : J X) (D E : Dv k X.F), Rep x D → Rep y E → Rep (x + y) (D + E) ∧ Rep (-x) (-D) ∧
    (x = y ↔ ∃ f : X.F, IsDiv X f (D - E))) ∧
  ∀ (x : J X) (D : Dv k X.F) (n : ℤ), Rep x D → Rep (n • x) (n • D)
def PullbackProperties : Prop := ∀ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (X : Cv k) (Z : Cv k')
    (a : X.F →+* Z.F), Adm a → IsPull a (pull a) ∧ (∀ E : Dv k X.F, ∃! D : Dv k' Z.F, Pull a E D) ∧
  (∀ (f : X.F) (E : Dv k X.F) (D : Dv k' Z.F), IsDiv X f E → Pull a E D → IsDiv Z (a f) D) ∧
  ∀ (k'' : Type) [Field k''] [IsAlgClosed k''] (U : Cv k'') (b : Z.F →+* U.F), Adm b →
    Adm (b.comp a) ∧ pull (b.comp a) = (pull b).comp (pull a)
def ActionOnCurveDatum : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k), aJ (1 : RingAut X.F) = AddMonoidHom.id (J X) ∧
  ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
    Adm (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ∧
    ∀ (τ' : k ≃+* k) (σ' : RingAut X.F), Semi (X := X) (Y := X) τ' σ' → aJ (σ * σ') = (aJ σ).comp (aJ σ')
def DivisorNormProperties : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X Z : Cv k) (a : X.F →ₐ[k] Z.F),
  Adm a.toRingHom ∧ IsPush a.toRingHom (push a.toRingHom) ∧ (∀ D : Dv k Z.F, ∃ E : Dv k X.F, Push a.toRingHom D E) ∧
  (∀ x : J X, push a.toRingHom (pull a.toRingHom x) = Module.finrank a.fieldRange Z.F • x) ∧
  (∀ (U : Cv k) (b : Z.F →ₐ[k] U.F), push (b.comp a).toRingHom = (push a.toRingHom).comp (push b.toRingHom)) ∧
  (∀ (X' Z' : Cv k) (a' : X'.F →ₐ[k] Z'.F) (τ : k ≃+* k) (σ : X.F ≃+* X'.F) (σ' : Z.F ≃+* Z'.F),
    Semi (X := X) (Y := X') τ σ → (∀ f : X.F, σ' (a f) = a' (σ f)) →
    (pull σ.toRingHom).comp (push a.toRingHom) = (push a'.toRingHom).comp (pull σ'.toRingHom)) ∧
  ∀ (H : Type) [Group H] [Fintype H] (s : H →* RingAut Z.F), Function.Injective s →
    (∀ z : Z.F, (∀ h : H, s h z = z) ↔ z ∈ Set.range a) →
    (pull a.toRingHom).comp (push a.toRingHom) = ∑ h : H, aJ (s h)
def AutAndFrobeniusAreCorrespondences : Prop := (∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k) (σ : RingAut X.F),
    Semi (X := X) (Y := X) id σ → Cor X X (aJ σ) (aJ σ⁻¹)) ∧
  ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (n : ℕ) (σ : RingAut X.F),
    Semi (X := X) (Y := X) (fun c : Fb p => c ^ p ^ n) σ → Cor X X (aJ σ) (p ^ n • aJ σ⁻¹)
def RationalTateModuleProperties : Prop := Dim → Pos → ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) [Fact l.Prime] (X : Cv k) (g : ℕ),
  (l : k) ≠ 0 → IsRiemannGenus k X.F g → FiniteDimensional ℚ_[l] (RationalTateModule l (J X)) ∧ Module.finrank ℚ_[l] (RationalTateModule l (J X)) = 2 * g ∧
  (∃ b : Module.Basis (Fin (2 * g)) ℚ_[l] (RationalTateModule l (J X)), ∀ u : RationalTateModule l (J X), u ∈ IntegralTateLattice l (J X) ↔ ∀ i : Fin (2 * g), ‖b.repr u i‖ ≤ 1) ∧
  (∀ (m : ℕ), ∀ x ∈ Tor X (l ^ m), ∃ u ∈ IntegralTateLattice l (J X), u.at ((l : ℚ_[l]) ^ m)⁻¹ = x) ∧
  ∀ (Y : Cv k) (φ : J X →+ J Y) (ψ : J Y →+ J X), Cor X Y φ ψ → RationalTateModuleMap l φ = 0 → φ = 0
def CurveModelFixingElements : Prop := ∀ (k : Type) [Field k] [NumberField k] (X : Cv (Kb k)),
  (∀ T : Finset X.F, ∃ (Γ : Subgroup (AbsGaloisGroup₂ k)) (ρ : Γ →* RingAut X.F), Model k Γ X ρ ∧ ∀ γ : Γ, ∀ t ∈ T, ρ γ t = t) ∧
  ∀ (Γ : Subgroup (AbsGaloisGroup₂ k)) (ρ : Γ →* RingAut X.F), Model k Γ X ρ →
    (∀ x : J X, IsOpen {γ : Γ | aJ (ρ γ) x = x}) ∧
    ∀ (Y : Cv (Kb k)) (ρ' : Γ →* RingAut Y.F) (φ : J X →+ J Y) (ψ : J Y →+ J X), Model k Γ Y ρ' → Cor X Y φ ψ →
      ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ γ ∈ U, φ.comp (aJ (ρ γ)) = (aJ (ρ' γ)).comp φ
def ConjugateCorrespondence : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (X Y X' Y' : Cv k) (σ : X.F ≃+* X'.F)
    (σ' : Y.F ≃+* Y'.F) (φ : J X →+ J Y) (ψ : J Y →+ J X), Semi (X := X) (Y := X') τ σ → Semi (X := Y) (Y := Y') τ σ' →
  Cor X Y φ ψ → Cor X' Y' ((pull σ'.toRingHom).comp (φ.comp (pull σ.symm.toRingHom)))
    ((pull σ.toRingHom).comp (ψ.comp (pull σ'.symm.toRingHom)))
def RegularityStatement : Prop := ∀ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (X : Cv k) (Y : Cv k')
    (R : RankOneReductionValuation X Y) (τ : k ≃+* k) (σ : RingAut X.F), R.Reg → Semi (X := X) (Y := X) τ σ →
  (∀ c : k, algebraMap k X.F (τ c) ∈ R.O ↔ algebraMap k X.F c ∈ R.O) →
  σ (algebraMap (RatFunc k) X.F RatFunc.X) = algebraMap (RatFunc k) X.F RatFunc.X →
  ∃! σ' : RingAut Y.F, R.Eqv σ σ'
def ConstantExtensionToComplexPadic : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime] [Algebra K ℂ_[q]]
    (j : K →+* Qb q) (G : Type) [Group G] (X : Cv K) (Y : Cv (Fb q)) (R : RankOneReductionValuation X Y) (a : G →* RingAut X.F),
  (∀ c : K, algebraMap K ℂ_[q] c = algebraMap (Qb q) ℂ_[q] (j c)) → R.Good → R.Reg → R.Nrm j →
  (∀ (s : G) (c : RatFunc K), a s (algebraMap (RatFunc K) X.F c) = algebraMap (RatFunc K) X.F c) →
  ∃ (XC : Cv ℂ_[q]) (ι : X.F →+* XC.F) (aC : G →* RingAut XC.F) (RC : RankOneReductionValuation XC Y) (ab : G →* RingAut Y.F),
    IsConstExt K ℂ_[q] ι ∧
    (∀ (s : G) (c : RatFunc ℂ_[q]), aC s (algebraMap (RatFunc ℂ_[q]) XC.F c) = algebraMap (RatFunc ℂ_[q]) XC.F c) ∧
    (∀ (s : G) (f : X.F), aC s (ι f) = ι (a s f)) ∧ RC.Good ∧ RC.Reg ∧
    (∀ c : ℂ_[q], algebraMap ℂ_[q] XC.F c ∈ RC.O ↔ ‖c‖ ≤ 1) ∧ R.ReductionLiesOver RC ι (RingHom.id Y.F) ∧
    ∀ s : G, R.Eqv (a s) (ab s) ∧ RC.Eqv (aC s) (ab s)

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
