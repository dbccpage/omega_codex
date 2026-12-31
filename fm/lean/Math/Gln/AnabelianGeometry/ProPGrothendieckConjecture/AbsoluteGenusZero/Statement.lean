import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open NumberField ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable (p : ℕ) [Fact p.Prime]
def H1 {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Submodule ℚ_[p] (G → ℚ_[p]) :=
  Submodule.span ℚ_[p] {l | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0}
section
variable {p} {K Ω G : Type} [Field K] [Field Ω] [Algebra K Ω] [Group G] [TopologicalSpace G] (S : Set G) (R : (Ω ≃ₐ[K] Ω) → (G → G) → Prop)
variable (p)
def IsCompleteCurveQuotient : Prop := ∃ (k : IntermediateField K Ω) (Ω' : Type) (_ : Field Ω') (_ : Algebra k Ω') (_ : IsAlgClosed Ω') (M : IntermediateField k Ω') (θ : Ω →ₐ[k] Ω')
  (T : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) →ₗ[ℚ_[p]] H1 p S), FiniteDimensional K k ∧ Cv M ∅ ∧ Function.Surjective T ∧
    ∀ (s : Ω' ≃ₐ[M] Ω') g c, (∀ y, θ (g y) = s (θ y)) → R g c → ∀ l l' : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), (∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → l'.1 u = l.1 v) → (T l').1 = (T l).1 ∘ c
def HasRationalFrobeniusTraces : Prop := ∃ N : ℕ, N ≠ 0 ∧ ∀ (w : Ideal (𝓞 Ω)) (q : ℕ) g c (A : Module.End ℚ_[p] (H1 p S)), w.IsMaximal → (N : 𝓞 Ω) ∉ w → 1 < q → (∀ x, g • x - x ^ q ∈ w) → R g c →
  (∀ l, (A l).1 = l.1 ∘ c) → ∃ t : ℚ, A.trace ℚ_[p] _ = t
end
def PadicComplexHoms {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Set (G → ℂ_[p]) := {l | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0}
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} (C : Fin r → IntermediateField Ω Ω')
abbrev CurveHomProduct := ∀ i, Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))
def CurveCorrespondenceOperators : Set (Module.End ℂ_[p] (CurveHomProduct p C)) := {B | ∃ (i j : Fin r) (a : Ω' ≃ₐ[Ω] Ω') (N : OpenNormalSubgroup (Ge (C j))) (f : N → Ge (C i)), (∀ u z, (f u).1 (a z) = a (u.1.1 z)) ∧
  ∀ l, (∀ k ≠ j, B l k = 0) ∧ ∀ u : N, (B l j).1 u = ∑ᶠ t : Ge (C j) ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u))}
variable {p}
def IsCurvePermutingAction (g : Ω → Ω) (σ : Equiv.Perm (Fin r)) (a : Fin r → RingAut Ω') (ρ : Module.End ℂ_[p] (CurveHomProduct p C)) : Prop := ∀ i, (∀ c, a i (algebraMap Ω Ω' c) = algebraMap Ω Ω' (g c)) ∧
  (∀ z, a i z ∈ C (σ i) ↔ z ∈ C i) ∧ ∀ l (u : Ge (C i)) (v : Ge (C (σ i))), (∀ z, v.1 (a i z) = a i (u.1 z)) → (ρ l (σ i)).1 v = (l i).1 u
variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] (π : Γ → Ω → Ω) (η : Γ →* Module.End ℂ_[p] H) (Z : Subfield ℂ_[p])
def IsCurveMotiveRealization (ε : Module.End ℂ_[p] (CurveHomProduct p C)) (B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C)) : Prop := ∃ (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut Ω') (ρ : Γ → Module.End ℂ_[p] (CurveHomProduct p C)),
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧ (∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e) ∧ Commute ε (ρ e) ∧
    ∀ T ∈ B, T ∘ₗ η e = ρ e ∘ₗ T) ∧ ε ∈ Submodule.span Z (CurveCorrespondenceOperators p C) ∧ ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = ⨆ T ∈ B, T.range
def IsCutOutOfCurves : Prop := ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (ε : _) (B : _), IsCurveMotiveRealization C π η Z ε B
end
open IntermediateField in
def WildCyclicCoverRigidity : Prop := p ≠ 2 → ∀ (N : ℕ) (c : Fin (N + 1) ↪ PadicAlgCl p) (e : Option (Fin (N + 1)) → ℤ) (z : Fin N ↪ PadicAlgCl p), ∑ i, e i = 0 → (∀ i, e i ≠ 0) → {i | e i < 0}.ncard = 2 →
  (∃ i, ¬ (p : ℤ) ∣ e i) → (∀ j, z j ∉ Set.range c ∧ ∑ i, e (some i) / (z j - c i) = 0) →
  (∀ i j, i ≠ j → ¬ IsOfFinOrder (∏ t, ((z i - c t) / (z j - c t)) ^ e (some t))) → ∀ᶠ m in Filter.atTop,
  ∀ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (I : Set (PadicAlgCl p ≃ₐ[k] PadicAlgCl p)) (ζ : k) (θ : ℂ_[p]), FiniteDimensional ℚ_[p] k → (∀ i, c i ∈ k) → IsPrimitiveRoot ζ (p ^ m) →
    IsPrimitiveRoot θ (p ^ m) → I = {s | ∀ x, ‖x‖ ≤ 1 → ‖s x - x‖ < 1} → (∀ i j, (∃ s ∈ I, s (z i) = z j) ∧ (i ≠ j → ∃ s ∈ I, (∀ t, s (z t) = z t) ∧
      ∃ w, w ^ p ^ m = ∏ t, ((z i - c t) / (z j - c t)) ^ e (some t) ∧ s (w ^ N) ≠ w ^ N)) →
  ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u y : F) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (d : F ≃ₐ[k⟮u⟯] F) (π : (F ≃ₐ[k⟮u⟯] F) → _ → _)
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (η : (F ≃ₐ[k⟮u⟯] F) →* Module.End ℂ_[p] ((τ d).eigenspace θ)), Y 0 = (PadicAlgCl p)⟮u, y⟯ → Cv (Y 0) ∅ →
    y ^ p ^ m = ∏ t, (u - algebraMap _ F (c t)) ^ e (some t) → π d = id → d y = algebraMap k F ζ * y →
    (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l) → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧
    ∀ (Ω' : Type) [Field Ω'] [Algebra (PadicAlgCl p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (PadicAlgCl p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
      ∀ g s ρ σ s' ρ' (M : Module.End ℂ_[p] ((τ d).eigenspace θ)), IsCurvePermutingAction Y g 1 s ρ → Commute ρ (τ d) → IsCurvePermutingAction C g σ s' ρ' → Commute ε ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) →
        ∃ x : ℂ_[p], ∀ l, ρ l.1 = x • (M l).1
def AA (T : Prop → Prop → Prop → Prop → Prop) : Prop := ∀ (n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P]
  [Group E] [TopologicalSpace E] [Pf E] (M : Mx (cy p K Ω) 0 (n + 3) P E) (𝓘 : Set (Set P)), p ≠ 2 → 𝓘 = insert {1} {H | ∃ i q, H = Set.range fun t => q * M.S.c i t * q⁻¹} →
  T (∀ O : OpenSubgroup P, (∃ U : OpenSubgroup E, IsCompleteCurveQuotient p {x : O | x.1 ∈ ⋃₀ 𝓘} fun g c => ∃ e ∈ U, M.π e = g ∧ ∀ x, M.j (c x) = e * M.j x * e⁻¹) ∧
      HasRationalFrobeniusTraces p {x : O | x.1 ∈ ⋃₀ 𝓘} fun g c => ∃ e, M.π e = g ∧ ∀ x, M.j (c x) = e * M.j x * e⁻¹)
    (∃ (L κ : Type) (_ : Field L) (_ : Algebra ℚ_[p] L) (_ : Field κ) (_ : Algebra L κ) (ι : Ω →+* κ), FiniteDimensional ℚ_[p] L ∧ IsAlgClosure L κ ∧
      (∀ a : K, ι (algebraMap K Ω a) ∈ (algebraMap L κ).range) ∧
      IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ ≃ₐ[L] κ) c => ∃ e, (∀ y, ι (M.π e y) = σ (ι y)) ∧ ∀ x, M.j (c x) = e * M.j x * e⁻¹)
    (IsHyperbolicCurveArithmeticGroup p {p} 𝓘 M.j.toMonoidHom M.π.toMonoidHom)
    (∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H), IsLocallyConstant ψ →
      (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, M.j y = e * M.j x * e⁻¹ ∧ ψ y = ψ x) →
      (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
      (∀ (e : Γ) (l : H) (x y : ψ.ker), M.j y.1 = e.1 * M.j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ →
      IsCutOutOfCurves (fun e : Γ => M.π e) η (Subfield.closure (Set.range ψ)))
def Z0 : Prop := AA p fun _ v c m => m → v → c
def MotivesOfAbelianLayers : Prop := AA p fun a _ _ m => a → m
def Z1 : Prop := AA p fun a v c _ => a → v → c
def GenusZeroConditionsNecessary : Prop := AA p fun a v c m => c → a ∧ v ∧ m
def Z2 : Prop := AA p fun a _ c _ => a → c
def CurveGroupsExist : Prop := p ≠ 2 → ¬ AA p fun _ _ c _ => ¬ c
theorem z1_of (h : Z0 p) (k : MotivesOfAbelianLayers p) : Z1 p := by
  intro n K Ω P E _ _ _ _ _ _ _ _ _ _ _ M I a b x
  exact h n K Ω P E M I a b (k n K Ω P E M I a b x)
def F1 : Prop := ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (M : IntermediateField k Ω) (St : Submodule ℚ_[p] (H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M))) → Prop),
  Cv M ∅ → (∀ W, St W ↔ ∀ (s : Ω ≃ₐ[M] Ω), ∀ l ∈ W, ∀ l' : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), (∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → l'.1 u = l.1 v) → l' ∈ W) → ∀ W, St W → ∃ W', St W' ∧ IsCompl W W'
def F2 : Prop := ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (M : IntermediateField k Ω) (A : Module.End ℚ_[p] (H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)))), Cv M ∅ →
  (∀ (s : Ω ≃ₐ[M] Ω) (l l' : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M))), (∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → l'.1 u = l.1 v) → ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → (A l').1 u = (A l).1 v) →
  A ∈ Submodule.span ℚ_[p] {B | ∃ (a : Ω ≃ₐ[algebraicClosure k Ω] Ω) (N : OpenNormalSubgroup (Ge M)) (f : N → Ge M), (∀ u z, (f u).1 (a z) = a (u.1.1 z)) ∧
    ∀ l (u : N), (B l).1 u = ∑ᶠ t : Ge M ⧸ N.toSubgroup, l.1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u))}
end ProPGrothendieck.AbsoluteGenusZero
