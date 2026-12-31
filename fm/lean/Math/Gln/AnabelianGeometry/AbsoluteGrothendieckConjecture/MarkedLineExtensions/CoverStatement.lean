import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ConfigurationProductFibres AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms
open scoped IntermediateField
noncomputable section

def Unif_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) (Ω : Type) [Field Ω] [Algebra K Ω]
    [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω)
    (N : Subgroup E) [N.Normal] (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N) (M : ℕ+), Eps ε → Mark pr x → Function.Injective y →
    L0d pr x K y ι N π → KilledByCharacters pr N M → Nrm pr.ker N M x → ∃ h : ZMod M, IsUnit h ∧ Line pr ε x K y M h
def T2_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) (Ω : Type) [Field Ω] [Algebra K Ω]
    [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω)
    (N : Subgroup E) [N.Normal] (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N) (M : ℕ+), 1 ≤ m → Eps ε → Mark pr x → Function.Injective y →
    L0d pr x K y ι N π → KilledByCharacters pr N M → Nrm pr.ker N M x → Frm pr ε x K ι N π M → Line pr ε x K y M 1

variable (p : ℕ) [Fact p.Prime]

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ι : Kb k →+* Qb p) {F1 : Type} [Group F1] [TopologicalSpace F1] {G1 : Subgroup (padicAbsGaloisGroup p)}
  (ρ1 : G1 →* MulAut F1) {Mf : Type} [Field Mf] [Algebra (Qb p) Mf] (π1 : GaM Mf →* F1)
  (κ : Gam pr p ι →* MulAut F1) (ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1))
def IsInducingFieldAction : Prop :=
  (∀ e : Gam pr p ι, ∃ (ψ : Mf ≃+* Mf) (Ψ : AlgebraicClosure Mf ≃+* AlgebraicClosure Mf),
    Semi p (prG pr p ι e) ψ ∧ Ind π1 π1 ψ Ψ (κ e)) ∧
  (∀ (e : Gam pr p ι) (ψ : Mf ≃+* Mf) (Ψ : AlgebraicClosure Mf ≃+* AlgebraicClosure Mf),
    Semi p (prG pr p ι e) ψ → Ind π1 π1 ψ Ψ (κ e) → ∀ z : KernelFixedField₃ π1, ((ac e z : KernelFixedField₃ π1) : AlgebraicClosure Mf) = Ψ z) ∧
  ∀ z : KernelFixedField₃ π1, ∃ (N : Subgroup F1) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set F1) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ (e : Gam pr p ι) (τ : G1) (u : F1), u ∈ N → prG pr p ι e ∈ U → prG pr p ι e = τ →
      (∀ y : F1, κ e y = u * ρ1 τ y * u⁻¹) → ac e z = z
end

def Inj_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → T.Full → ∀ w ∈ WeightOneHomomorphisms A ⊤, T.IsFormOfHomomorphism ⊤ w 0 → ∀ v : X.F, w v = 0
def Kap_Cut : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (M : ℕ+) (F1 : Type) [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] (q : Uab pr M →* F1)
    (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (s : G1 →* E) (g n' : ℕ) (α β : Fin g → F1)
    (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E),
    Mark pr x → (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Cov pr x p ι M q ρ1 s y1 cb tb → ProP p F1 → MarkSys p α β y1 →
    (Uab pr M).Normal ∧ IsOpen {u : pr.ker | (u : E) ∈ Uab pr M} ∧ (CoverQuotientKernel pr M q).Normal ∧ KilledByCharacters pr (CoverQuotientKernel pr M q) M ∧
    (∀ (a : ℕ) (M' : ℕ+), (M' : ℕ) = p ^ a → KilledByCharacters pr (CoverQuotientKernel pr M q) M') ∧
    (∀ (c : Fin (m + 3)), ∀ f ∈ pr.ker, f ∈ Subgroup.normalizer ((ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q : Subgroup E) : Set E) →
      f ∈ ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q) ∧
    Function.Surjective (prG pr p ι) ∧ IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) ∧ 3 ≤ n' ∧
    ∃ κ : Gam pr p ι →* MulAut F1, Kap pr p ι M q κ ∧
      ∀ e : Gam pr p ι, Continuous (κ e) ∧ PreservesCuspClasses y1 y1 (κ e) ∧ IsOpenOuterEquivariant p (prG pr p ι e) ρ1 ρ1 (κ e)
def Quo_Cut : Prop := ∀ (Mf : Type) [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf]
    [Algebra (Qb p) Mf] [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] (Γ : Type) [Group Γ] (pg : Γ →* padicAbsGaloisGroup p)
    (am : Γ →* RingAut Mf) (m n' : ℕ) (b : Fin n' → Place (Qb p) Mf) (cb : Fin n' → Fin (m + 3)),
    Function.Surjective pg → (∀ e : Γ, Semi p (pg e) (am e : Mf ≃+* Mf)) → Finite (pg.ker.map am) →
    Function.Injective b → Function.Surjective cb →
    (∀ (e : Γ) (i : Fin n'), ∃ j : Fin n', cb j = cb i ∧ ∀ z : Mf, z ∈ (b i).1 ↔ am e z ∈ (b j).1) →
    (∀ i j : Fin n', cb i = cb j → ∃ e ∈ pg.ker, ∀ z : Mf, z ∈ (b i).1 ↔ am e z ∈ (b j).1) →
    2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) Mf + n' ≤ Nat.card (pg.ker.map am) * (m + 1) + 2 →
    ∃ (t : Mf) (y : Fin (m + 2) → ℚ_[p]), Function.Injective y ∧ Transcendental (Qb p) t ∧
      FiniteDimensional (Qb p)⟮t⟯ Mf ∧ (∀ e : Γ, am e t = t) ∧
      (∀ z : Mf, (∀ e ∈ pg.ker, am e z = z) → z ∈ (Qb p)⟮t⟯) ∧
      (∀ (V : Place (Qb p) Mf) (c : Fin (m + 2)),
        t - algebraMap (Qb p) Mf (algebraMap ℚ_[p] (Qb p) (y c)) ∈ V.1.nonunits ↔
          ∃ i : Fin n', cb i = c.castSucc ∧ V = b i) ∧
      (∀ V : Place (Qb p) Mf, t ∉ V.1 ↔ ∃ i : Fin n', cb i = Fin.last (m + 2) ∧ V = b i) ∧
      ∀ V : Place (Qb p) Mf, (∀ i : Fin n', V ≠ b i) → ∀ e ∈ pg.ker, (∀ z : Mf, z ∈ V.1 ↔ am e z ∈ V.1) → am e = 1
def Tw_Cut : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (M : ℕ+) (F1 : Type) [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] (q : Uab pr M →* F1)
    (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (s : G1 →* E) (g n' : ℕ) (α β : Fin g → F1)
    (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E)
    (Mf : Type) [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf]
    [Algebra (Qb p) Mf] [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] (b : Fin n' → Place (Qb p) Mf)
    (S : Finset (Place (Qb p) Mf)) (π1 : GaM Mf →* F1) (a : G1 →* RingAut Mf) (ε1 : ℕ → Qb p)
    (κ : Gam pr p ι →* MulAut F1) (ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)),
    Mark pr x → (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Cov pr x p ι M q ρ1 s y1 cb tb → ProP p F1 → MarkSys p α β y1 →
    2 * g + n' ≤ (Uab pr M).relIndex pr.ker * (m + 1) + 2 → IsCurveW p ρ1 y1 g Mf b S π1 a ε1 →
    Kap pr p ι M q κ → IsInducingFieldAction p pr ι ρ1 π1 κ ac →
    ∃ (t : Mf) (y : Fin (m + 2) → ℚ_[p]), IsGaloisFieldOverLine pr x p ι (CoverQuotientKernel pr M q) ac (algebraMap Mf (KernelFixedField₃ π1) t) y
def LineGroupFromField : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (N : Subgroup E) [N.Normal]
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Gam pr p ι →* RingAut KK) (t : KK) (y : Fin (m + 2) → ℚ_[p]),
    Mark pr x → N ≤ pr.ker →
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Function.Surjective (prG pr p ι) → IsGaloisFieldOverLine pr x p ι N ac t y →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : Algebra (RatFunc ℚ_[p]) Ω)
      (_ : IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω) (_ : IsAlgClosure (RatFunc ℚ_[p]) Ω) (ι' : Kb k →+* Ω)
      (π : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E ⧸ N), L0d pr x ℚ_[p] y ι' N π ∧
      ∀ (ε : ℕ+ → Kb k) (M : ℕ+), KilledByCharacters pr N M → HasRegularEigenforms pr ε x p ι ac t M → Frm pr ε x ℚ_[p] ι' N π M
def T1_Cut : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (M : ℕ+) (F1 : Type) [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] (q : Uab pr M →* F1)
    (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (s : G1 →* E) (g n' : ℕ) (α β : Fin g → F1)
    (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E)
    (Mf : Type) [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf]
    [Algebra (Qb p) Mf] [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] (b : Fin n' → Place (Qb p) Mf)
    (S : Finset (Place (Qb p) Mf)) (π1 : GaM Mf →* F1) (a : G1 →* RingAut Mf) (ε1 : ℕ → Qb p)
    (κ : Gam pr p ι →* MulAut F1) (ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1))
    (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut F1) (c0 : Fin n') (t : Mf) (y : Fin (m + 2) → ℚ_[p]),
    Mark pr x → (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Cov pr x p ι M q ρ1 s y1 cb tb → MarkedGaloisHypotheses p H0 F1 ρ α β y1 → OnlyWeightsZeroOne p ρ → Ext p ρ1 ρ y1 → HasHodgeTateHomology ρ1 →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y1 c0) → NoStableNoncuspidalProcyclic p ρ1 y1 → IsCurveW p ρ1 y1 g Mf b S π1 a ε1 →
    Kap pr p ι M q κ → IsInducingFieldAction p pr ι ρ1 π1 κ ac → IsGaloisFieldOverLine pr x p ι (CoverQuotientKernel pr M q) ac (algebraMap Mf (KernelFixedField₃ π1) t) y →
    CharactersOccurInWeightOne pr ε x p ι M q ρ1 y1 → HasRegularEigenforms pr ε x p ι ac (algebraMap Mf (KernelFixedField₃ π1) t) M
def CoverToLineLocal : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)), 1 ≤ m → Eps ε → Mark pr x →
    IsLocalAbelianCoverAtPlace pr ε x v p → ∃ y : Fin (m + 2) → ℚ_[p], Good pr ε x v ℚ_[p] Padic.mulValuation y

omit [Fact p.Prime] in
def CoverToLineGlobal : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k))),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    (∃ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d) ∧
    ∀ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsLocalAbelianCoverAtPlace pr ε x v p) →
    ∃ z : Fin (m + 2) → k, z 0 = 0 ∧ z 1 = 1 ∧ Function.Injective z ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = z j - z i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]], IsLocalAbelianCoverAtPlace pr ε x v p →
        ∃ y : Fin (m + 2) → ℚ_[p], Good pr ε x v ℚ_[p] Padic.mulValuation y ∧
          ((∀ i j : Fin (m + 2), i < j → v.valuation k (z j - z i) = 1) →
            ∀ j : Fin (m + 2), Padic.mulValuation (uu y 0 j - algebraMap k ℚ_[p] (z j)) < 1)

end
end AbsoluteGrothendieck.LocalLinesDensityOne
