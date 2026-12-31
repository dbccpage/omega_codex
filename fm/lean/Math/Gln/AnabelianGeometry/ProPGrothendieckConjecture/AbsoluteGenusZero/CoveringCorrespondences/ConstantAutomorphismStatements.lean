import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CompleteCurveSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
section
variable (p : ℕ) [Fact p.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F]
def ConstantPreservingAutomorphisms : Subgroup (RingAut F × RingAut Ω) where
  carrier := {a | ∀ c, a.1 (algebraMap Ω F c) = algebraMap Ω F (a.2 c)}
  one_mem' _ := rfl
  mul_mem' {a b} h k c := (congrArg a.1 (k c)).trans (h _)
  inv_mem' {a} h c := a.1.injective (by rw [h]; simp)
def NearIdentityFilter₃ : Filter (ConstantPreservingAutomorphisms Ω F) := (⨅ z, principal {u | u.1.1 z = z}) ⊓ principal {u | u.1.2 = 1}
abbrev PadicGermSpace : Type := Germ (NearIdentityFilter₃ Ω F) ℚ_[p]
variable {Ω F}
theorem tendsto_conj_nhds_constantPreserving (a : ConstantPreservingAutomorphisms Ω F) : Tendsto (fun u => a⁻¹ * u * a) (NearIdentityFilter₃ Ω F) (NearIdentityFilter₃ Ω F) := by
  refine tendsto_inf.2 ⟨tendsto_iInf.2 fun z => tendsto_principal.2 (mem_inf_of_left (mem_iInf_of_mem (a.1.1 z) fun u h => ?_)), tendsto_principal.2 (mem_inf_of_right fun u h => ?_)⟩
  · exact (congrArg a.1.1.symm h).trans (a.1.1.symm_apply_apply z)
  · exact show a.1.2⁻¹ * u.1.2 * a.1.2 = 1 by rw [show u.1.2 = 1 from h]; simp
def ac (a : ConstantPreservingAutomorphisms Ω F) : End ℚ_[p] (PadicGermSpace p Ω F) where
  toFun x := x.compTendsto _ (tendsto_conj_nhds_constantPreserving a)
  map_add' x y := x.inductionOn₂ y fun _ _ => rfl
  map_smul' _ x := x.inductionOn fun _ => rfl
def RationalSpanOfAutomorphismsOver (g : Ω → Ω) : Submodule (⊥ : Subfield ℚ_[p]) (End ℚ_[p] (PadicGermSpace p Ω F)) := Submodule.span _ (ac p '' {a | a.1.2 = g})
abbrev PadicH1OfSubfield (C : IntermediateField Ω F) := H1 p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))
variable {p}
def Gof {C : IntermediateField Ω F} (l : Ge C → ℚ_[p]) (x : PadicGermSpace p Ω F) : Prop := ∃ f : ConstantPreservingAutomorphisms Ω F → ℚ_[p], x = f ∧ ∀ u (v : Ge C), (∀ z, u.1.1 z = v.1 z) → f u = l v
variable (p) in
def GermSpanOfClasses (C : IntermediateField Ω F) : Submodule ℚ_[p] (PadicGermSpace p Ω F) := Submodule.span _ {x | ∃ l : PadicH1OfSubfield p C, Gof l.1 x}
def CarriesFunctionTo {R : Type} {C C' : IntermediateField Ω F} (a : F → F) (l : Ge C → R) (l' : Ge C' → R) : Prop := ∀ u v, (∀ z, v.1 (a z) = a (u.1 z)) → l' v = l u
def IsRegularDifferential (u g : F) : Prop := ∀ V, IsPlaceTrivialOnConstants Ω V → (∀ c, V.valuation (u - algebraMap Ω F c) < 1 → V.valuation (g * (u - algebraMap Ω F c)) < 1) ∧ (u ∉ V → V.valuation (g * u) < 1)
end
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (k : IntermediateField ℚ_[p] (Qb p)) (u : F)
abbrev GaloisGroupOverLine := F ≃ₐ[k⟮u⟯] F
variable {k u} (y : F) (π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p) (d : GaloisGroupOverLine k u) (m : ℕ)
def IsCyclicCoveringOfLine : Prop := p ≠ 2 ∧ FiniteDimensional ℚ_[p] k ∧ Cv (Qb p)⟮u, y⟯ ∅ ∧ (∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) ∧ π d = 1 ∧ y ≠ 0 ∧ y ^ p ^ (m + 1) ∈ k⟮u⟯ ∧
  ∃ ζ : k, IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ d y = algebraMap k F ζ * y
def InertiaSetOfConstants : Set (GaloisGroupOverLine k u) := {γ | ∀ c, ‖c‖ ≤ 1 → ‖π γ c - c‖ < 1}
def HasArtinSchreierDisc (N : ℕ) : Prop := ∃ x w : F, (Qb p)⟮x⟯ = (Qb p)⟮u⟯ ∧ w ∈ (Qb p)⟮u, y⟯ ∧ (∃ c : Qb p, ‖c‖ < 1 ∧ (d ^ p ^ m) w = 1 + w + c • w) ∧
  (∀ U : ValuationSubring F, (∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (x - algebraMap _ F c) = 1)) → (∃ a : ℕ, (d ^ a) w ∈ U) ∧ (w ∈ U → U.valuation (w ^ p - w - x ^ 2) < 1)) ∧
  ∃ γ : Fin N → InertiaSetOfConstants π, ∀ i j, i ≠ j → ∃ σ ∈ InertiaSetOfConstants π, ∃ a : Fin N → ℕ, ¬ a i ≡ a j [MOD p ^ (m + 1)] ∧ ∀ s δ, δ = d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹) → δ x = x ∧ δ w = w
variable {y} {V : Type} [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]) (g : GaloisGroupOverLine k u →* End ℚ_[p] V)
def IsNewPartAction : Prop := Function.Injective ι ∧ (∀ (γ : GaloisGroupOverLine k u) l, CarriesFunctionTo γ (ι l) (ι (g γ l))) ∧ ∀ l, l ∈ ι.range ↔ ∃ l₀ l₁ : PadicH1OfSubfield p (Qb p)⟮u, y⟯, CarriesFunctionTo ⇑(d ^ p ^ m) l₀.1 l₁.1 ∧ l = l₁.1 - l₀.1
def IsIrreducibleAction₂ : Prop := ∀ W : Submodule ℚ_[p] V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤
def Ce (U : Subgroup (GaloisGroupOverLine k u)) : Subalgebra ℚ_[p] (End ℚ_[p] V) := Subalgebra.centralizer _ (g '' insert d U)
variable {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ}
def CommutesWithFiniteFixingPairs (R : Set (ConstantPreservingAutomorphisms (Qb p) F)) (ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω') : Prop := ∃ (J : Finset F) (J' : Finset Ω'), ∀ s ∈ R, ∀ s' : ConstantPreservingAutomorphisms (Qb p) Ω', s.1.2 = s'.1.2 → (∀ z ∈ J, s.1.1 z = z) → (∀ z ∈ J', s'.1.1 z = z) →
  ∀ v v' : V, CarriesFunctionTo s.1.1 (ι v) (ι v') → ∀ i, ψ v' i = ac p s' (ψ v i)
def InertiaActsByCorrespondences (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω')) : Prop := Ψ ≠ ⊥ ∧ (∃ X, Cv X ∅ ∧ ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ GermSpanOfClasses p X) ∧ (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ CommutesWithFiniteFixingPairs ι {s | ∀ c ∈ k, s.1.2 c = c} ψ) ∧
  ∀ X, Cv X ∅ → ∀ γ ∈ InertiaSetOfConstants π, ∃ A : Fin r → Fin r → RationalSpanOfAutomorphismsOver p (π γ), (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, (A i j).1 (ψ v j)) ∧ ∀ x ∈ GermSpanOfClasses p X, ∀ j, (fun i => (A i j).1 x) ∈ ⨆ ψ ∈ Ψ, ψ.range
def ExistsAlgebraicMap : Prop := ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω')), InertiaActsByCorrespondences π d ι g Ψ → ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ CommutesWithFiniteFixingPairs ι Set.univ ψ
variable (y) in
def WeightOneMaps : Set (Ge (Qb p)⟮u, y⟯ → ℂ_[p]) := {w | w ∈ PadicComplexHoms p (MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p : Set (Ge (Qb p)⟮u, y⟯)) ∧ ∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, CarriesFunctionTo γ (fun v => chi p (π γ) * π γ • w v) w}
variable (y) in
def DeckEigenspaceIsLine : Prop := ∃ θ : Qb p, IsPrimitiveRoot θ (p ^ (m + 1)) ∧ ∃ w ≠ 0, ∀ w', w' ∈ WeightOneMaps y π ∧ CarriesFunctionTo d w' (θ • w') ↔ ∃ c : Qb p, w' = c • w
end
def ForAllCoveringRepresentations (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (k : IntermediateField ℚ_[p] (Qb p)) (u y : F), (GaloisGroupOverLine k u →* padicAbsGaloisGroup p) → GaloisGroupOverLine k u → ℕ →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V], (V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]) → (GaloisGroupOverLine k u →* End ℚ_[p] V) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (k : IntermediateField ℚ_[p] (Qb p)) (u y : F) π d m (V : Type) [AddCommGroup V] [Module ℚ_[p] V] ι g, IsCyclicCoveringOfLine y π d m → IsNewPartAction d m ι g → T p F k u y π d m V ι g
def ArtinSchreierDiscRankConsequence : Prop := ForAllCoveringRepresentations fun p _ _ _ _ k u y π d m V _ _ ι g => ∀ N, finrank ℚ_[p] V ≤ N * (p ^ m * (p - 1)) → HasArtinSchreierDisc y π d m N → finrank ℚ_[p] V = N * (p ^ m * (p - 1)) ∧ IsIrreducibleAction₂ g ∧
  (∀ U : OpenNormalSubgroup (GaloisGroupOverLine k u), IsField (Ce d g U.toSubgroup) → Ce d g U.toSubgroup ≤ Algebra.adjoin ℚ_[p] {g d}) ∧ ExistsAlgebraicMap π d ι g
def ForAllCurveSubfields (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], IntermediateField (Qb p) F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (C : IntermediateField (Qb p) F), Cv C ∅ → T p F C
def GermsNatural : Prop := ForAllCurveSubfields fun p _ F _ _ C => (ac p (1 : ConstantPreservingAutomorphisms (Qb p) F) = 1 ∧ ∀ a b : ConstantPreservingAutomorphisms (Qb p) F, ac p (a * b) = ac p a * ac p b) ∧ (∃ e : PadicH1OfSubfield p C ≃ₗ[ℚ_[p]] GermSpanOfClasses p C, ∀ l x, Gof l.1 x ↔ x = e l) ∧
  ∀ C' (a : ConstantPreservingAutomorphisms (Qb p) F), Cv C' ∅ → (∀ z ∈ C, a.1.1 z ∈ C') → ∀ (l : PadicH1OfSubfield p C) x, Gof l.1 x → (∃ l' : PadicH1OfSubfield p C', CarriesFunctionTo a.1.1 l.1 l'.1) ∧ (∀ l' : PadicH1OfSubfield p C', CarriesFunctionTo a.1.1 l.1 l'.1 ↔ Gof l'.1 (ac p a x)) ∧ ((∀ z ∈ C, a.1.1 z = z) → ac p a x = x)
def AveragingOperatorExists : Prop := ForAllCurveSubfields fun p _ _ _ _ C => ∀ X, Cv X ∅ → ∃ A ∈ RationalSpanOfAutomorphismsOver p id, (∀ x ∈ GermSpanOfClasses p X, A x ∈ GermSpanOfClasses p C) ∧ ∀ x ∈ GermSpanOfClasses p C, A x = x
def CurveAutomorphismExtensionFacts : Prop := ForAllCurveSubfields fun p _ F _ _ C => (∀ J : Finset F, ∃ J' : Finset C, ∀ b : RingAut F, (∀ z ∈ J', b z = z) → ∃ v : Ge C, ∀ z ∈ J, v.1 (b z) = z) ∧ (∀ J : Finset F, Cv (C ⊔ adjoin (Qb p) J) ∅) ∧
  ∀ (b : RingAut F) (g : Qb p → Qb p), (∀ z, b z ∈ C ↔ z ∈ C) → (∀ c, b (algebraMap _ F c) = algebraMap _ F (g c)) → ∃ a : ConstantPreservingAutomorphisms (Qb p) F, a.1.1 = b ∧ a.1.2 = g
def V0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (k : IntermediateField ℚ_[p] (Qb p)) (u y : F), (∃ π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p, ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) ∧
  ∀ π (d : GaloisGroupOverLine k u) m, IsCyclicCoveringOfLine y π d m → (∀ σ : padicAbsGaloisGroup p, (∀ c ∈ k, σ c = c) → ∃ γ, π γ = σ ∧ γ y = y) ∧ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[p] V) (ι : V →ₗ[ℚ_[p]] _) (g : _), IsNewPartAction (y := y) d m ι g
def V1 : Prop := ForAllCoveringRepresentations fun p _ _ _ _ _ u y _ d m V _ _ ι g => FiniteDimensional ℚ_[p] V ∧ aeval (g d) (cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ (∀ γ, Commute (g γ) (g d)) ∧ ∀ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ (m + 1)) →
  ∀ (H : Submodule ℂ_[p] (Ge (Qb p)⟮u, y⟯ → ℂ_[p])) (P : V → _ → _), (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p (MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p : Set (Ge (Qb p)⟮u, y⟯)) ∧ CarriesFunctionTo d l (θ • l)) →
    (∀ v x, P v x = ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) → H = Submodule.span _ (Set.range P) ∧ finrank ℚ_[p] V = finrank ℂ_[p] H * (p ^ m * (p - 1))
def KummerCoveringRankBound : Prop := ForAllCoveringRepresentations fun p _ F _ _ _ u y _ _ m V _ _ _ _ => ∀ (N : ℕ) (c : Fin (N + 1) → Qb p) (e : Fin (N + 1) → ℤ), y ^ p ^ (m + 1) = ∏ t, (u - algebraMap _ F (c t)) ^ e t → finrank ℚ_[p] V ≤ N * (p ^ m * (p - 1))
def TA : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (c : Fin (N + 2) ↪ Qb p) (e : Fin (N + 2) → ℤ) (z : Fin (N + 1) ↪ Qb p), e ≠ 0 → (∀ j, z j ∉ Set.range c ∧ ∑ i, e i / (z j - c i) = 0) → ∀ᶠ m in atTop,
  ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (k : IntermediateField ℚ_[p] (Qb p)) (u y : F) π (d : GaloisGroupOverLine k u), IsCyclicCoveringOfLine y π d m → (∀ i, c i ∈ k) → y ^ p ^ (m + 1) = ∏ t, (u - algebraMap _ F (c t)) ^ e t →
    (∀ i j, (∃ s ∈ InertiaSetOfConstants π, π s (z i) = z j) ∧ (i ≠ j → ∃ s ∈ InertiaSetOfConstants π, (∀ t, π s (z t) = z t) ∧ ∃ w, w ^ p ^ (m + 1) = ∏ t, ((z i - c t) / (z j - c t)) ^ e t ∧ π s (w ^ (N + 1)) ≠ w ^ (N + 1))) → HasArtinSchreierDisc y π d m (N + 1)
def WeightOneMapsAreForms : Prop := ForAllCoveringRepresentations fun p _ F _ _ _ u y π _ _ V _ _ _ _ => 3 ≤ finrank ℚ_[p] V → ∃ ω : _ → F, Set.BijOn ω (WeightOneMaps y π) {f | f ∈ (Qb p)⟮u, y⟯ ∧ IsRegularDifferential (Ω := Qb p) u f} ∧ ∀ w ∈ WeightOneMaps y π,
  (∀ c : Qb p, c • w ∈ WeightOneMaps y π ∧ ω (c • w) = c • ω w) ∧ ∀ a, π a = 1 → ∃ w' ∈ WeightOneMaps y π, CarriesFunctionTo a w w' ∧ ω w' = a (ω w)
def OneFormForTwoPoles : Prop := ForAllCoveringRepresentations fun p _ F _ _ _ u y _ d m _ _ _ _ _ => ∀ (N : ℕ) (c : Fin (N + 1) ↪ Qb p) (e : Option (Fin (N + 1)) → ℤ), ∑ i, e i = 0 → (∀ i, e i ≠ 0 ∧ |e i| < p ^ (m + 1)) → {i | e i < 0}.ncard = 2 →
  y ^ p ^ (m + 1) = ∏ t, (u - algebraMap _ F (c t)) ^ e (some t) → ∃ f ≠ 0, ∀ f', (f' ∈ (Qb p)⟮u, y⟯ ∧ IsRegularDifferential (Ω := Qb p) u f') ∧ d (f' * y) = f' * y ↔ ∃ c : Qb p, f' = c • f
def CommutantIsField : Prop := ForAllCoveringRepresentations fun _ _ _ _ _ k u y π d m _ _ _ _ g => IsIrreducibleAction₂ g → DeckEigenspaceIsLine y π d m → ∀ U : OpenNormalSubgroup (GaloisGroupOverLine k u), IsField (Ce d g U.toSubgroup)
def ForAllCoveringActions (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (k : IntermediateField ℚ_[p] (Qb p)) (u : F) (Y : Fin 1 → IntermediateField (Qb p) F) (_ : End ℂ_[p] (CurveHomProduct p Y)) (_ : ℂ_[p])
    (H : Type) [AddCommGroup H] [Module ℂ_[p] H], (H →ₗ[ℂ_[p]] CurveHomProduct p Y) → (GaloisGroupOverLine k u → Qb p → Qb p) → (GaloisGroupOverLine k u →* End ℂ_[p] H) → Prop → Prop) : Prop := ForAllCoveringRepresentations fun p _ F _ _ k u y π d m _ _ _ ι g => ∀ (Y : Fin 1 → IntermediateField (Qb p) F) θ (τ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p Y))
  (H : Type) [AddCommGroup H] [Module ℂ_[p] H] (j : H →ₗ[ℂ_[p]] CurveHomProduct p Y) (η : GaloisGroupOverLine k u →* End ℂ_[p] H), Function.Injective j → j.range = (τ d).eigenspace θ → Y 0 = (Qb p)⟮u, y⟯ → IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) → IsIrreducibleAction₂ g →
    (∀ U : OpenNormalSubgroup (GaloisGroupOverLine k u), Ce d g U.toSubgroup ≤ Algebra.adjoin ℚ_[p] {g d}) → T p F k u Y (τ d) θ H j (fun γ => π γ) η (ExistsAlgebraicMap π d ι g)
def J0 : Prop := ForAllCoveringActions fun p _ _ _ _ k u _ _ _ _ _ _ _ _ η _ => Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧ ∀ A, (∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, Commute A (η γ)) → ∃ x : ℂ_[p], A = x • 1
def J1 : Prop := ForAllCoveringActions fun p _ F _ _ _ _ Y _ θ _ _ _ j π η ag => ag → ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
  ∃ T ∈ Submodule.span ℂ_[p] B, Function.Injective T ∧ ∃ (J : Finset (Y 0)) (J' : ∀ i, Finset (C i)), ∀ g (s : Fin 1 → RingAut F) ρ s' ρ', IsCurvePermutingAction Y g 1 s ρ → IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J' i, s' i z = z) →
    ∀ l l', j l' = ρ (j l) → T l' = ρ' (T l)
def J2 : Prop := ForAllCoveringActions fun p _ _ _ _ _ _ Y z θ _ _ _ j π η ag => ag → ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
  ∀ g s ρ σ s' ρ' M, IsCurvePermutingAction Y g 1 s ρ → Commute ρ z → IsCurvePermutingAction C g σ s' ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) → ∃ x : ℂ_[p], ∀ l, ρ (j l) = x • j (M l)
def OfN : Prop := (GermsNatural → AveragingOperatorExists) ∧ (GermsNatural → V0) ∧ (CompleteCurveMapsFreeValues → V1) ∧ (V1 → KummerCoveringRankBound) ∧ (CompleteCurveMapsFreeValues → V0 → WeightOneMapsAreForms) ∧ (CompleteCurveMapsFreeValues → V1 → CommutantIsField) ∧ (CompleteCurveMapsFreeValues → V1 → J0) ∧ (CompleteCurveMapsFreeValues → GermsNatural → AveragingOperatorExists → CurveAutomorphismExtensionFacts → V1 → J0 → J1) ∧ (CompleteCurveMapsFreeValues → J0 → J1 → J2)
def LL : Prop := ArtinSchreierDiscRankConsequence → ∀ (p : ℕ) [Fact p.Prime], WildCyclicCoverRigidity p
end ProPGrothendieck.AbsoluteGenusZero.N
