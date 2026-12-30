import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.SeparatingElement.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.SeparatingElement.Restriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {U O K : Type} [Group U] [Group O] [Group K]
variable (p) in
def cyM (r : K →* MulAut U) : MonoidAlgebra ℂ_[p] K →ₐ[ℂ_[p]] cyE p U := MonoidAlgebra.lift _ _ K ⟨⟨fun k => precompositionPair p (r k⁻¹), by rw [inv_one, map_one]; rfl⟩, fun a b => show precompositionPair p (r (a * b)⁻¹) = _ by rw [mul_inv_rev, map_mul]; rfl⟩
theorem lift_of_eq_precompositionPair_inv (r : K →* MulAut U) (k : K) : cyM p r (MonoidAlgebra.of _ _ k) = precompositionPair p (r k⁻¹) := MonoidAlgebra.lift_of _ _
theorem mem_cyA_range_iff_exists_cyM (r : K →* MulAut U) {a} : a ∈ cyA p (Set.range fun k => ⇑(r k)) ↔ ∃ x, cyM p r x = a := by
  refine ⟨fun m => (span_le (p := LinearMap.range (cyM p r).toLinearMap)).2 ?_ m, ?_⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, (lift_of_eq_precompositionPair_inv r k⁻¹).trans (by rw [inv_inv])⟩
  rintro ⟨x, rfl⟩
  induction x using MonoidAlgebra.induction_on with
  | of k => exact subset_span ⟨_, ⟨k⁻¹, rfl⟩, (lift_of_eq_precompositionPair_inv r k).symm⟩
  | add a b u v => rw [map_add]; exact add_mem u v
  | smul c a u => rw [map_smul]; exact smul_mem _ c u
variable [TopologicalSpace U]
theorem isCharacterFixingMonoid_range {r : K →* MulAut U} (h : ∀ k, Continuous (r k) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (r k y) = ψ y) : isCharacterFixingMonoid p (Set.range fun k => ⇑(r k)) :=
  ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩; exact ⟨by rintro _ ⟨k', rfl⟩; exact ⟨k * k', by simp⟩, (h k).1, map_mul _, (h k).2⟩⟩
theorem exists_element_killing_restricted_cocycles {N} (r : K →* MulAut U) (r' : K →* MulAut O) (j : O → U) (hj : ∀ k y, j (r' k y) = r k (j y)) (e : N = Set.range fun k => ⇑(r k)) (hN : isCharacterFixingMonoid p N) (fd : ∀ φ : Pt p U, Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ))
    {ι κ : Type} [Finite ι] [Finite κ] (ω : ι → ContinuousCharacterPoint p U) (φ : κ → ContinuousCharacterPoint p U) (h : ∀ i k, OnlyTrivialCommonConstituent N (ω i).1 (φ k).1 ∧ ∀ S' S, IsSimpleStep₃ N (ω i).1 S' S → ¬ yk N (ω i).1 S ≤ S') :
    ∃ a ∈ cyA p (Set.range fun k => ⇑(r' k)), (∀ k, ∀ c ∈ ContinuousTwistedCocycles (φ k).1, a.1 (c ∘ j) = 0) ∧ ∀ i, ∀ c ∈ ContinuousTwistedCocycles (ω i).1, ∃ b ∈ TwistedCoboundaries (ω i).1, b ∘ j = a.1 (c ∘ j) - c ∘ j := by
  subst e
  let R := MonoidAlgebra ℂ_[p] K
  let _ : Module R (U → ℂ_[p]) := Module.compHom _ ((AlgHom.fst ℂ_[p] _ _).comp (cyM p r)).toRingHom
  have sm : ∀ (x : R) (c : U → ℂ_[p]), x • c = (cyM p r x).1 c := fun _ _ => rfl
  have : IsScalarTower ℂ_[p] R (U → ℂ_[p]) := ⟨fun c x v => by rw [sm, sm, map_smul]; rfl⟩
  have of : ∀ k (c : U → ℂ_[p]), MonoidAlgebra.of ℂ_[p] K k⁻¹ • c = c ∘ r k := fun k c => by rw [sm, lift_of_eq_precompositionPair_inv, inv_inv]; rfl
  let L (W : Submodule ℂ_[p] (U → ℂ_[p])) (s : ∀ k ∈ Set.range fun k => ⇑(r k), ∀ c ∈ W, c ∘ k ∈ W) : Submodule R (U → ℂ_[p]) := ⟨W.toAddSubmonoid, fun x _ m => fst_apply_mem_of_precomposition_stable ((mem_cyA_range_iff_exists_cyM r).2 ⟨x, rfl⟩) s m⟩
  let Z (ψ : ContinuousCharacterPoint p U) := L (ContinuousTwistedCocycles ψ.1) (cocycle_comp_mem_cocycles hN ψ.2)
  let B (ψ : ContinuousCharacterPoint p U) := L (TwistedCoboundaries ψ.1) fun k m c n => by rwa [comp_eq_self_of_mem_bc ((hN.2 k m).2.2.2 _ ψ.2) n]
  have bz : ∀ ψ, B ψ ≤ Z ψ := fun ψ => coboundaries_le_cocycles₂ ψ.2
  have cn : ∀ ψ S' S, B ψ ≤ S' → S' ⋖ S → S ≤ Z ψ → IsSimpleStep₃ (Set.range fun k => ⇑(r k)) ψ.1 (S'.restrictScalars _) (S.restrictScalars _) := fun ψ S' S u v w =>
    have st : ∀ S : Submodule R (U → ℂ_[p]), ∀ k ∈ Set.range fun k => ⇑(r k), ∀ c ∈ S, c ∘ k ∈ S := by rintro S _ ⟨k, rfl⟩ c m; exact of k c ▸ smul_mem _ _ m
    ⟨⟨u, v.le.trans w, st _⟩, ⟨u.trans v.le, w, st _⟩, (restrictScalarsEmbedding ℂ_[p] R _).strictMono v.lt, fun T t a b =>
      (v.eq_or_eq (c := L T t.2.2) a.le b).elim (fun o => absurd (congrArg (restrictScalars ℂ_[p]) o).symm a.ne) (congrArg (restrictScalars ℂ_[p]))⟩
  obtain ⟨x, x1, x2⟩ := exists_common_separating_scalar (S' := B ∘ ω) (S := Z ∘ ω) (U' := fun _ => ⊥) (U := Z ∘ φ) Set.finite_univ fun i _ => by
    obtain ⟨x, x1, x2⟩ := exists_common_separating_scalar (S' := fun _ => ⊥) (S := Z ∘ φ) (U' := fun _ : Unit => B (ω i)) (U := fun _ => Z (ω i)) Set.finite_univ fun k _ => by
      obtain ⟨x, x1, x2⟩ := exists_separating_scalar_of_ann_ne (C := ℂ_[p]) (Z := Z (ω i)) (Z' := B (φ k)) (fd _) (have := fd (φ k).1; finiteDimensional_of_le (coboundaries_le_cocycles₂ (φ k).2)) (bz _) bot_le fun S' S T' T u v w _ _ c q =>
        (h i k).2 _ _ (cn _ _ _ u v w) (sup_le u (span_le.2 (by
          rintro _ ⟨_, ⟨g, rfl⟩, d, m, rfl⟩
          have := (q ▸ fun d m => by rw [sub_smul, of, one_smul, comp_eq_self_of_mem_bc ((hN.2 _ ⟨g, rfl⟩).2.2.2 _ (φ k).2) (c m), sub_self]; exact zero_mem _ : cyI S' S (MonoidAlgebra.of ℂ_[p] K g⁻¹ - 1)) d m
          rwa [sub_smul, of, one_smul] at this)))
      obtain ⟨y, y1, y2⟩ := exists_separating_scalar_of_ann_ne (C := ℂ_[p]) (Z := Z (ω i)) (Z' := Z (φ k)) (fd _) (fd _) (bz _) (bz _) fun S' S T' T u v w a b c q =>
        (h i k).2 _ _ (cn _ _ _ u v w) ((h i k).1 _ _ _ _ (cn _ _ _ u v w) (cn _ _ _ a b c) (Set.ext fun f => and_congr_right fun m => by
          obtain ⟨x, e⟩ := (mem_cyA_range_iff_exists_cyM r).1 (mem_precompositionPairSpan_iff.2 ⟨f, m, rfl⟩)
          simp only [← (linearCombination_precompositionPair_apply f).1, ← e]
          exact (congrFun q x).to_iff))
      exact ⟨x * y, fun c m => mul_smul x y c ▸ x1 _ (y1 c m), fun _ => subquotient_ann_one_sub_mul x2 y2⟩
    exact ⟨1 - x, x2 (), fun k => by simpa using x1 k trivial⟩
  have c : ∀ (x : R) c, (cyM p r' x).1 (c ∘ j) = (x • c) ∘ j := fun x c => by
    induction x using MonoidAlgebra.induction_on with
    | of k => rw [sm, lift_of_eq_precompositionPair_inv, lift_of_eq_precompositionPair_inv]; exact funext fun y => congrArg c (hj _ y)
    | add a b u v => rw [map_add, add_smul, Prod.fst_add, LinearMap.add_apply, u, v]; rfl
    | smul t a u => rw [map_smul, smul_assoc, Prod.smul_fst, LinearMap.smul_apply, u]; rfl
  refine ⟨_, (mem_cyA_range_iff_exists_cyM r').2 ⟨1 - x, rfl⟩, fun k d m => by rw [c, show (1 - x) • d = 0 from x2 k d m]; rfl, fun i d m => ⟨_, neg_mem (x1 i trivial d m), ?_⟩⟩
  rw [c, sub_smul, one_smul]
  ext; simp
end
section
variable {A : Type} [CommRing A] {h : ℕ}
def cyB (i j : Fin h ⊕ Fin h) : A := if i = j then 1 else 0
theorem mu_eq_sum_mul_mu_basis (ξ w : Fin h ⊕ Fin h → A) : mu ξ w = ∑ i, w i * mu ξ (cyB i) := by
  simp [mu, cyB, mul_comm, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]
theorem map_mu_cyB {B : Type} [CommRing B] (e : A →+* B) (ξ : Fin h ⊕ Fin h → A) (i) : e (mu ξ (cyB i)) = mu (e ∘ ξ) (cyB i) ∧ ∀ j, e (cyB i j) = cyB i j := by
  cases i <;> simp [mu, cyB, apply_ite e]
variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
theorem exists_mu_basis_ne_zero (u : IsUniversalCharacterBasis x χ) {ψ : Pt p U} (c : Continuous ψ) (n : ψ ≠ 1) : ∃ i, mu (ψ ∘ x - 1) (cyB i) ≠ 0 := not_forall.1 fun o => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ u (ψ.eqLocus 1) (isClosed_eq c continuous_const) fun i => by
  have := o i.swap
  show ψ (x i) = 1
  cases i <;> simpa [mu, cyB, sub_eq_zero, eq_comm (a := (1 : ℂ_[p]))] using this))
end
def sectionsSpanOffHypersurface {p : ℕ} [Fact p.Prime] {U A P I : Type} [Group U] [TopologicalSpace U] [CommRing A] [Fintype I] (x : I → U) (e : P → A →+* ℂ_[p]) (ψ : P → Pt p U) (μ : A) (s : I → U → A) : Prop :=
  ∀ Ψ, (e Ψ μ ≠ 0 → ψ Ψ ≠ 1) ∧ (∀ i, e Ψ ∘ s i ∈ ContinuousTwistedCocycles (ψ Ψ)) ∧ ∀ c ∈ ContinuousTwistedCocycles (ψ Ψ), e Ψ μ • c = ∑ i, c (x i) • e Ψ ∘ s i
theorem exists_sections_span_off_hypersurface : ForAllCharacterFamilies fun p _ U V _ _ _ _ _ x _ => ∀ (j : U →* V) (ψ : ContinuousCharacterPoint p V → Pt p U), Continuous j → (∀ Ψ, ψ Ψ = Ψ.1.comp j) → (∀ y, ∃ α : _ → Br p V, ∀ Ψ, ∀ c ∈ ContinuousTwistedCocycles (ψ Ψ), c y = ∑ i, vl Ψ (α i) * c (x i)) ∧
    ∀ Ψ₀, ψ Ψ₀ ≠ 1 → ∃ μ s, vl Ψ₀ μ ≠ 0 ∧ sectionsSpanOffHypersurface x vl ψ μ s := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U h x χ V _ _ _ u fv j ψ cj e
  obtain ⟨k1, k2, k3⟩ := sectionsFoxVectorsFibres_holds p Q g a b G p2 hQ h3 h4 h5 U h x χ V u fv ((uc p V).comp j) ⟨j, 1, cj, one_mem_finiteOrderCharacters₂, fun _ _ => (mul_one _).symm⟩
  have ev : ∀ Ψ, (vl Ψ).toMonoidHom.comp ((uc p V).comp j) = ψ Ψ := fun Ψ => (MonoidHom.ext fun _ => rfl).trans (e Ψ).symm
  generalize (uc p V).comp j = θ at k1 k2 k3 ev
  simp only [ev] at k2 k3
  refine ⟨fun y => (k2 y).imp fun _ o => o.2, fun Ψ₀ n => ?_⟩
  obtain ⟨i, n⟩ := exists_mu_basis_ne_zero (ub_of_uv hQ u) (by rw [e]; exact Ψ₀.2.comp cj) n
  have v : ∀ (Ψ : ContinuousCharacterPoint p V) i, vl Ψ (mu (θ ∘ x - 1) (cyB i)) = mu (ψ Ψ ∘ x - 1) (cyB i) := fun Ψ i => by
    rw [(map_mu_cyB _ _ i).1, ← ev]
    exact congrArg (mu · _) (funext fun l => by simp)
  generalize θ ∘ x - 1 = ξ at k1 v
  choose s m hs using fun l => (k1 (mu ξ (cyB i) • cyB l - mu ξ (cyB l) • cyB i)).1 (by rw [mu_eq_sum_mul_mu_basis]; simp [cyB, sub_mul, mul_comm])
  have m' : ∀ Ψ l, vl Ψ ∘ s l ∈ ContinuousTwistedCocycles (ψ Ψ) := fun Ψ l => (k3 Ψ _ rfl).1 _ (m l)
  refine ⟨mu ξ (cyB i), s, by rwa [v], fun Ψ => ⟨fun o q => o (by rw [v, q]; simp [mu]), m' Ψ, fun c o => sub_eq_zero.1 (cocycle_eq_zero_of_comp_eq_zero (ub_of_uv hQ u) _
    (sub_mem (smul_mem _ _ o) (sum_mem fun l _ => smul_mem _ _ (m' Ψ l))) (funext fun l => ?_))⟩⟩
  have := ((k3 Ψ _ rfl).2.2 _).2 ⟨c, o, rfl⟩
  rw [mu_eq_sum_mul_mu_basis] at this
  replace this : ∑ i, c (x i) * vl Ψ (mu ξ (cyB i)) = 0 := by simp only [v]; exact this
  simp only [Function.comp, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, show ∀ l l', s l (x l') = _ from fun l => congrFun (hs l), smul_eq_mul, map_sub, map_mul, (map_mu_cyB _ ξ _).2, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul, this]
  simp [cyB, mul_comm]
theorem exists_Pr_bilinear_sections : ForAllCharacterFamilies fun p _ U V _ _ _ _ _ x _ => ∀ (j j' : U →* V) (ψ χ : ContinuousCharacterPoint p V → Pt p U), Continuous j → Continuous j' → (∀ Ψ, ψ Ψ = Ψ.1.comp j) → (∀ Ψ, χ Ψ = Ψ.1.comp j') → ∀ Ψ₀, ψ Ψ₀ * χ Ψ₀ ≠ 1 →
    ∃ (μ : Br p V) (γ : U → _ → _ → Br p V), vl Ψ₀ μ ≠ 0 ∧ ∀ Ψ, ∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ ContinuousTwistedCocycles (χ Ψ), IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) v (vl Ψ μ • c) fun y => ∑ i, ∑ l, vl Ψ (γ y i l) * v (x i) * c (x l) := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U h x χ V _ _ _ u fv j j' ψ χ cj cj' e e' Ψ₀ n
  obtain rfl := funext e
  obtain rfl := funext e'
  obtain ⟨κ, k1, k2⟩ := primitivesFromValuesAndPairing_holds p Q g a b G p2 hQ h3 h4 h5 U h x _ V u fv ((uc p V).comp j) ((uc p V).comp j') ⟨j, 1, cj, one_mem_finiteOrderCharacters₂, fun _ _ => (mul_one _).symm⟩ ⟨j', 1, cj', one_mem_finiteOrderCharacters₂, fun _ _ => (mul_one _).symm⟩
  choose α β k1 using k1
  obtain ⟨i, n⟩ := exists_mu_basis_ne_zero (ub_of_uv hQ u) ((Ψ₀.2.comp cj).mul (Ψ₀.2.comp cj')) n
  have v : ∀ Ψ : ContinuousCharacterPoint p V, vl Ψ (mu (⇑((uc p V).comp j * (uc p V).comp j') ∘ x - 1) (cyB i)) = mu (⇑(Ψ.1.comp j * Ψ.1.comp j') ∘ x - 1) (cyB i) := fun Ψ => (map_mu_cyB _ _ i).1
  generalize mu (⇑((uc p V).comp j * (uc p V).comp j') ∘ x - 1) (cyB i) = μ at v
  refine ⟨μ, fun y s t => α y i * κ s t + μ * β y s t, v Ψ₀ ▸ n, fun Ψ w o c o' => ?_⟩
  obtain ⟨f, q, e⟩ := ((k2 Ψ (Ψ.1.comp j) (Ψ.1.comp j') rfl rfl).1 w o _ (smul_mem _ (vl Ψ μ) o') ((∑ s, ∑ t, vl Ψ (κ s t) * w (x s) * c (x t)) • cyB i)).2 (by
    rw [mu_eq_sum_mul_mu_basis, Finset.sum_eq_single i (fun l _ o => by simp [cyB, o.symm]) (by simp), ← v]
    simp only [cyB, Pi.smul_apply, smul_eq_mul, if_true, mul_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  convert q using 2 with y
  rw [k1 y Ψ _ _ _ _ f rfl rfl o (smul_mem _ _ o') q, Finset.sum_eq_single (f := fun l => _ * f (x l)) i (fun l _ o => by simp [show f (x l) = _ from congrFun e l, cyB, o.symm]) (by simp), show f (x i) = _ from congrFun e i]
  simp only [cyB, Pi.smul_apply, smul_eq_mul, if_true, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib, map_add, map_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
section
variable {p : ℕ} [Fact p.Prime] {O : Type}
def cy1 (f : O → ℂ_[p]) (y : O) : cyE p O →ₗ[ℂ_[p]] ℂ_[p] := .proj y ∘ₗ LinearMap.applyₗ f ∘ₗ .fst _ _ _
def cy2 (f : O × O → ℂ_[p]) (y : O × O) : cyE p O →ₗ[ℂ_[p]] ℂ_[p] := .proj y ∘ₗ LinearMap.applyₗ f ∘ₗ .snd _ _ _
variable [Group O] [TopologicalSpace O] {A P I L K : Type} [CommRing A] [Fintype I] [Fintype L] {x : I → O} {e : P → A →+* ℂ_[p]} {ψ χ : P → Pt p O} {μ μ₁ μ₂ μ₃ : A} {s s₁ s₂ s₃ : I → O → A} {N : Set (O → O)} {Ψ : P}
theorem map_cocycle_mem_of_sections (g : sectionsSpanOffHypersurface x e ψ μ s) (n : e Ψ μ ≠ 0) {F : Type} [AddCommGroup F] [Module ℂ_[p] F] (f : (O → ℂ_[p]) →ₗ[ℂ_[p]] F) (D : Submodule ℂ_[p] F) (h : ∀ i, f (e Ψ ∘ s i) ∈ D) : ∀ c ∈ ContinuousTwistedCocycles (ψ Ψ), f c ∈ D := fun c m => by
  rw [← smul_mem_iff _ n, ← map_smul, (g Ψ).2.2 c m, map_sum]
  exact sum_mem fun i _ => map_smul f _ _ ▸ smul_mem _ _ (h i)
variable (ix : ∀ φ : Pt p O, ∀ c ∈ ContinuousTwistedCocycles φ, c ∘ x = 0 → c = 0) (hN : isCharacterFixingMonoid p N) (cψ : ∀ Ψ, Continuous (ψ Ψ)) (cχ : ∀ Ψ, Continuous (χ Ψ)) (g1 : sectionsSpanOffHypersurface x e ψ μ₁ s₁) (g2 : sectionsSpanOffHypersurface x e χ μ₂ s₂) (g3 : sectionsSpanOffHypersurface x e (ψ * χ) μ₃ s₃)
include ix
omit [Fintype I] in
theorem mem_coboundaries_of_minors_eq_zero {ω : Pt p O} (c : Continuous ω) (n : ω ≠ 1) {f} (m : f ∈ ContinuousTwistedCocycles ω) (h : ∀ i l, (ω (x l) - 1) * f (x i) - (ω (x i) - 1) * f (x l) = 0) : f ∈ TwistedCoboundaries ω := by
  obtain ⟨l, o⟩ := Function.ne_iff.1 fun o => n (DFunLike.ext' (sub_eq_zero.1 (ix ω _ (coboundaries_le_cocycles₂ c (sub_one_mem_coboundaries₂ ω)) o)))
  have o : ω (x l) - 1 ≠ 0 := o
  refine mem_bc_iff_smul.2 ⟨f (x l) / (ω (x l) - 1), sub_eq_zero.1 (ix ω _ (sub_mem (smul_mem _ _ (coboundaries_le_cocycles₂ c (sub_one_mem_coboundaries₂ ω))) m) (funext fun i => ?_))⟩
  show f (x l) / (ω (x l) - 1) * (ω (x i) - 1) - f (x i) = 0
  field_simp
  linear_combination -h i l
include hN cψ cχ g1 g2
theorem killsCocyclePairs_of_sections (n1 : e Ψ μ₁ ≠ 0) (n2 : e Ψ μ₂ ≠ 0) {a} (m : a ∈ cyA p N) (h : ∀ t : I × I × I × I, a.2 (cyT (e Ψ ∘ s₁ t.1) (e Ψ ∘ s₂ t.2.1)) (x t.2.2.1, x t.2.2.2) = 0) : killsCocyclePairs (ψ Ψ) (χ Ψ) a := by
  have k : ∀ i l, a.2 (cyT (e Ψ ∘ s₁ i) (e Ψ ∘ s₂ l)) = 0 := fun i l => funext fun z => by
    have u : ∀ i', a.2 (cyT (e Ψ ∘ s₁ i) (e Ψ ∘ s₂ l)) (x i', z.2) = 0 := fun i' =>
      congrFun (ix _ _ (snd_tensor_slice_mem_of_precomposition_stable m (cocycle_comp_mem_cocycles hN (cχ Ψ)) ((g2 Ψ).2.1 l) (e Ψ ∘ s₁ i) (x i')).2 (funext fun l' => h (i, l, i', l'))) z.2
    exact congrFun (ix _ _ (snd_tensor_slice_mem_of_precomposition_stable m (cocycle_comp_mem_cocycles hN (cψ Ψ)) ((g1 Ψ).2.1 i) (e Ψ ∘ s₂ l) z.2).1 (funext u)) z.1
  intro v o c o'
  have := map_cocycle_mem_of_sections g1 n1 (a.2 ∘ₗ cyT.flip c) ⊥ (fun i => by simpa using map_cocycle_mem_of_sections g2 n2 (a.2 ∘ₗ cyT (e Ψ ∘ s₁ i)) ⊥ (fun l => by simpa using k i l) c o') v o
  simpa using this
variable [IsDomain A] [IsNoetherianRing A] {r : K → O → O} (hr : N = Set.range r)
include g3 hr
theorem hasSeparatingElement_off_hypersurface {Ψ₀} (i0 : Function.Injective (e Ψ₀)) (ξ : I → A) (hξ : ∀ Ψ i, e Ψ (ξ i) = (ψ Ψ * χ Ψ) (x i) - 1) (h : hasSeparatingElement N (ψ Ψ₀) (χ Ψ₀)) :
    ∃ d ≠ 0, ∀ Ψ, e Ψ d ≠ 0 → e Ψ μ₁ ≠ 0 → e Ψ μ₂ ≠ 0 → e Ψ μ₃ ≠ 0 → hasSeparatingElement N (ψ Ψ) (χ Ψ) := by
  let R (k : O → O) : (I × I × I) ⊕ I × I × I × I → A := Sum.elim (fun t => ξ t.2.2 * s₃ t.1 (k (x t.2.1)) - ξ t.2.1 * s₃ t.1 (k (x t.2.2))) fun t => s₁ t.1 (k (x t.2.2.1)) * s₂ t.2.1 (k (x t.2.2.2))
  let l (Ψ) : cyE p O →ₗ[ℂ_[p]] (I × I × I) ⊕ I × I × I × I → ℂ_[p] := .pi (Sum.elim (fun t => e Ψ (ξ t.2.2) • cy1 (e Ψ ∘ s₃ t.1) (x t.2.1) - e Ψ (ξ t.2.1) • cy1 (e Ψ ∘ s₃ t.1) (x t.2.2))
    fun t => cy2 (cyT (e Ψ ∘ s₁ t.1) (e Ψ ∘ s₂ t.2.1)) (x t.2.2.1, x t.2.2.2))
  have l1 : ∀ Ψ a t, l Ψ a (.inl t) = e Ψ (ξ t.2.2) * a.1 (e Ψ ∘ s₃ t.1) (x t.2.1) - e Ψ (ξ t.2.1) * a.1 (e Ψ ∘ s₃ t.1) (x t.2.2) := fun _ _ _ => rfl
  have l2 : ∀ Ψ a t, l Ψ a (.inr t) = a.2 (cyT (e Ψ ∘ s₁ t.1) (e Ψ ∘ s₂ t.2.1)) (x t.2.2.1, x t.2.2.2) := fun _ _ _ => rfl
  have r1 : ∀ Ψ k t, e Ψ (R k (.inl t)) = e Ψ (ξ t.2.2) * e Ψ (s₃ t.1 (k (x t.2.1))) - e Ψ (ξ t.2.1) * e Ψ (s₃ t.1 (k (x t.2.2))) := fun _ _ _ => by rw [← map_mul, ← map_mul, ← map_sub]; rfl
  have r2 : ∀ Ψ k t, e Ψ (R k (.inr t)) = e Ψ (s₁ t.1 (k (x t.2.2.1))) * e Ψ (s₂ t.2.1 (k (x t.2.2.2))) := fun _ _ _ => map_mul _ _ _
  clear_value l R
  have k : ∀ Ψ, vs (e Ψ) (span A (Set.range (R ∘ r))) = (cyA p N).map (l Ψ) := fun Ψ => by
    rw [valueSpan_span_range_eq_map (precompositionPair p ∘ r) _ _ (l Ψ) fun k => funext (by
      rintro (t | t)
      exacts [(l1 _ _ _).trans (r1 Ψ (r k) t).symm, (l2 _ _ _).trans (r2 Ψ (r k) t).symm]), Set.range_comp, hr, cyA]
  have q : ∀ Ψ a t, l Ψ a (.inl t) = e Ψ (R id (.inl t)) ↔ ((ψ Ψ * χ Ψ) (x t.2.2) - 1) * (a.1 (e Ψ ∘ s₃ t.1) - e Ψ ∘ s₃ t.1) (x t.2.1) - ((ψ Ψ * χ Ψ) (x t.2.1) - 1) * (a.1 (e Ψ ∘ s₃ t.1) - e Ψ ∘ s₃ t.1) (x t.2.2) = 0 := fun Ψ a t => by
    rw [← sub_eq_zero, ← hξ, ← hξ, l1, r1]
    refine Eq.congr_left ?_
    simp only [Pi.sub_apply, Function.comp_apply, id]
    ring
  obtain ⟨a, m, a3, ak⟩ := h
  obtain ⟨d, d0, h⟩ := comp_mem_valueSpan_off_hypersurface i0 (span A (Set.range (R ∘ r))) (τ := Sum.elim (R id ∘ .inl) 0) ((k Ψ₀).ge ⟨a, m, funext (by
    rintro (t | t)
    · obtain ⟨u, hu⟩ := mem_bc_iff_smul.1 (a3 _ ((g3 Ψ₀).2.1 t.1))
      exact (q _ a t).2 (by rw [← hu]; simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring)
    · rw [l2, ak _ ((g1 Ψ₀).2.1 _) _ ((g2 Ψ₀).2.1 _)]
      exact (map_zero _).symm)⟩)
  refine ⟨d, d0, fun Ψ n n1 n2 n3 => ?_⟩
  obtain ⟨a, m, o⟩ := (k Ψ).le (h _ n)
  have c3 : Continuous (ψ Ψ * χ Ψ :) := (cψ Ψ).mul (cχ Ψ)
  refine ⟨a, m, fun c w => ?_, killsCocyclePairs_of_sections ix hN cψ cχ g1 g2 n1 n2 m fun t => (l2 Ψ a t).symm.trans ((congrFun o (.inr t)).trans (map_zero _))⟩
  have := map_cocycle_mem_of_sections g3 n3 (a.1 - 1) (TwistedCoboundaries (ψ Ψ * χ Ψ)) (fun i => by
    simpa using mem_coboundaries_of_minors_eq_zero ix c3 ((g3 Ψ).1 n3) (sub_mem (fst_apply_mem_of_precomposition_stable m (cocycle_comp_mem_cocycles hN c3) ((g3 Ψ).2.1 i)) ((g3 Ψ).2.1 i)) fun s t => (q Ψ a (i, s, t)).1 (congrFun o (.inl (i, s, t)))) c w
  simpa using this
theorem exists_spanning_family_of_steps (α : O → I → A) (hα : ∀ y Ψ, ∀ c ∈ ContinuousTwistedCocycles (ψ Ψ * χ Ψ), c y = ∑ i, e Ψ (α y i) * c (x i)) (γ : O → I → I → A)
    (hγ : ∀ Ψ, ∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ ContinuousTwistedCocycles (χ Ψ), IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) v (e Ψ μ • c) fun y => ∑ i, ∑ l, e Ψ (γ y i l) * v (x i) * c (x l)) (v : L → O → A) (hv : ∀ Ψ a, e Ψ ∘ v a ∈ ContinuousTwistedCocycles (ψ Ψ)) :
    ∃ d ≠ 0, ∃ (n : ℕ) (σ : Fin n × L → I → O → A), ∀ Ψ, e Ψ d ≠ 0 → e Ψ μ ≠ 0 → e Ψ μ₁ ≠ 0 → e Ψ μ₂ ≠ 0 → e Ψ μ₃ ≠ 0 → ∀ t : Fin n × L → End ℂ_[p] (O → ℂ_[p]), (∀ i c, t i c = ∑ a, c (x a) • e Ψ ∘ σ i a) →
      (∀ i, t i ∈ DirectionSteps N (ψ Ψ) (χ Ψ) (e Ψ ∘ v i.2)) ∧ ∀ a, killsPairsAndProductCocycles N (ψ Ψ) (χ Ψ) a → ∀ η : L → ℂ_[p], ∃ T ∈ span ℂ_[p] (Set.range t), ∀ c ∈ ContinuousTwistedCocycles (χ Ψ), ∀ s, IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) (∑ a, η a • e Ψ ∘ v a) c s → a.1 s = T c := by
  let S (a : L) (b : I) (y : O) : A := ∑ i, ∑ l, γ y i l * v a (x i) * s₂ b (x l)
  let R (k : K) : ((I × I) ⊕ I × I × I × I) ⊕ L × I × I → A := Sum.elim (Sum.elim (fun t => s₃ t.1 (r k (x t.2))) fun t => s₁ t.1 (r k (x t.2.2.1)) * s₂ t.2.1 (r k (x t.2.2.2))) fun t => S t.1 t.2.1 (r k (x t.2.2))
  obtain ⟨d, d0, n, g, h⟩ := exists_spanning_family_of_comp_eq_zero (C := ℂ_[p]) (precompositionPair p ∘ r) R .inl
  refine ⟨d, d0, n, fun i a y => ∑ l, α y l * g i.1 (.inr (i.2, a, l)), fun Ψ o n0 n1 n2 n3 t ht => ?_⟩
  obtain ⟨h1, h2⟩ := h (e Ψ) (.pi (Sum.elim (Sum.elim (fun t => cy1 (e Ψ ∘ s₃ t.1) (x t.2)) fun t => cy2 (cyT (e Ψ ∘ s₁ t.1) (e Ψ ∘ s₂ t.2.1)) (x t.2.2.1, x t.2.2.2)) fun t => cy1 (e Ψ ∘ S t.1 t.2.1) (x t.2.2))) o
    fun k => funext (by rintro ((t | t) | t); exacts [rfl, (map_mul _ _ _).symm, rfl])
  rw [Set.range_comp, ← hr] at h1 h2
  have c3 := (cψ Ψ).mul (cχ Ψ)
  have pS : ∀ a b, IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) (e Ψ ∘ v a) (e Ψ μ • e Ψ ∘ s₂ b) (e Ψ ∘ S a b) := fun a b => by
    convert hγ Ψ _ (hv Ψ a) _ ((g2 Ψ).2.1 b) using 1
    exact funext fun y => by simp [S]
  have pP : ∀ a, ∀ c ∈ ContinuousTwistedCocycles (χ Ψ), IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) (e Ψ ∘ v a) c ((e Ψ μ * e Ψ μ₂)⁻¹ • ∑ b, c (x b) • e Ψ ∘ S a b) := fun a c m => Pr_iff_continuous_and_cyL_eq.2
    ⟨smul_mem _ _ (sum_mem fun b _ => smul_mem _ _ (Pr_iff_continuous_and_cyL_eq.1 (pS a b)).1), by
      rw [map_smul, inv_smul_eq_iff₀ (mul_ne_zero n0 n2), mul_smul, ← map_smul (twistedProductBilinear _ _) _ c, (g2 Ψ).2.2 c m]
      simp only [map_sum, map_smul, (Pr_iff_continuous_and_cyL_eq.1 (pS a _)).2, Finset.smul_sum, smul_comm (e Ψ μ)]⟩
  have val : ∀ a, killsPairsAndProductCocycles N (ψ Ψ) (χ Ψ) a → ∀ b l y, a.1 (e Ψ ∘ S b l) y = ∑ i, e Ψ (α y i) * a.1 (e Ψ ∘ S b l) (x i) := fun a m b l y =>
    hα y Ψ _ (apply_mem_cocycles_of_Pr hN (cψ Ψ) (cχ Ψ) m.1 (pS b l) (m.2.2 _ (hv Ψ b) _ (smul_mem _ _ ((g2 Ψ).2.1 l))))
  have uq : ∀ a, killsPairsAndProductCocycles N (ψ Ψ) (χ Ψ) a → ∀ {w c s s'}, IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) w c s → IsCupProductPrimitive₂ (ψ Ψ) (χ Ψ) w c s' → a.1 s = a.1 s' := fun a m _ _ _ _ q q' => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m.2.1 _ (sub_mem_cocycles_of_isCupProductPrimitive q q')))
  refine ⟨fun i => ?_, fun a m η => ?_⟩
  · obtain ⟨a, m, z, q⟩ := h1 i.1
    have m : killsPairsAndProductCocycles N (ψ Ψ) (χ Ψ) a := ⟨m, map_cocycle_mem_of_sections g3 n3 a.1 ⊥ fun i => ix _ _ (fst_apply_mem_of_precomposition_stable m (cocycle_comp_mem_cocycles hN c3) ((g3 Ψ).2.1 i)) (funext fun l => congrFun z (.inl (i, l))), killsCocyclePairs_of_sections ix hN cψ cχ g1 g2 n1 n2 m fun t => congrFun z (.inr t)⟩
    refine mem_directionSteps_iff.2 ⟨(e Ψ μ * e Ψ μ₂) • a, ⟨smul_mem _ _ m.1, fun c o => by simp [m.2.1 c o], fun w o c o' => by simp [m.2.2 w o c o']⟩, fun c o s w => ?_⟩
    rw [Prod.smul_fst, LinearMap.smul_apply, uq a m w (pP _ c o), map_smul, smul_inv_smul₀ (mul_ne_zero n0 n2), ht, map_sum]
    refine Finset.sum_congr rfl fun b _ => (congrArg _ (funext fun y => ?_)).trans (map_smul _ _ _).symm
    rw [val a m, Function.comp, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_mul _ _ _).trans (congrArg _ (congrFun q (.inr (i.2, b, l))).symm)
  · obtain ⟨θ, q⟩ := h2 a m.1 (funext (by
      rintro (t | t)
      exacts [congrFun (m.2.1 _ ((g3 Ψ).2.1 _)) _, congrFun (m.2.2 _ ((g1 Ψ).2.1 _) _ ((g2 Ψ).2.1 _)) _]))
    refine ⟨∑ b, η b • (e Ψ μ * e Ψ μ₂)⁻¹ • ∑ i, θ i • t (i, b), sum_mem fun b _ => smul_mem _ _ (smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))), fun c o s w => ?_⟩
    rw [uq a m w (s' := ∑ b, η b • _) (Pr_iff_continuous_and_cyL_eq.2 ⟨sum_mem fun b _ => smul_mem _ _ (Pr_iff_continuous_and_cyL_eq.1 (pP b c o)).1, by
      rw [map_sum, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, (Pr_iff_continuous_and_cyL_eq.1 (pP b c o)).2, map_smul]; rfl⟩), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, ht, Finset.smul_sum (r := θ _)]
    rw [Finset.sum_comm]
    congr 3 with l y
    have : ∀ i, a.1 (e Ψ ∘ S b l) (x i) = ∑ u, θ u * e Ψ (g u (.inr (b, l, i))) := fun i => (congrFun q (.inr (b, l, i))).symm.trans (Finset.sum_apply ..)
    simp only [Pi.smul_apply, val a m b l y, this, Finset.sum_apply, Function.comp, map_sum, map_mul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
end ProPGrothendieck.VirtuallySolubleAction
