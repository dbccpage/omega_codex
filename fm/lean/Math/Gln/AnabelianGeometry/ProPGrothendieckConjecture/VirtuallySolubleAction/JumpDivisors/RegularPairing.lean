import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.LayerBlocks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem mu_comp_eq_elim_dotProduct {A B : Type} [CommRing A] [CommRing B] (e : A →+* B) {g : ℕ} (Y : Fin g ⊕ Fin g → A) (Z) : SurfaceGroupOuterActions.mu (e ∘ Y) Z = (e ∘ Sum.elim (fun i => -Y (.inr i)) fun i => Y (.inl i)) ⬝ᵥ Z := by
  simp [SurfaceGroupOuterActions.mu, dotProduct, Finset.sum_sub_distrib, neg_add_eq_sub]
section
variable {p : ℕ} [Fact p.Prime] {V J : Type} [Group V] [TopologicalSpace V] [Fintype J] {ψ χ : Pt p V} {N N' : Set (V → V)} {x : J → V} {Y : Fa p V} {A A' C C' C₀ D : Submodule ℂ_[p] (V → ℂ_[p])}
def bilinearFormOfMatrix (M : J → J → ℂ_[p]) : (J → ℂ_[p]) →ₗ[ℂ_[p]] (J → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := toBilin' (of M)
theorem jB_apply₂ (M : J → J → ℂ_[p]) (u w) : bilinearFormOfMatrix M u w = ∑ i, ∑ j, u i * M i j * w j := toBilin'_apply _ _ _
variable (x) in
def jP : Prop := ∃ κ : J → J → Pt p (V × V) → ℂ_[p], (∀ i j, κ i j ∈ BoundedCharacterFunctions p _) ∧ ∀ ψ χ : Pt p V, Continuous ψ → Continuous χ → (ψ * χ ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ b, IsCupProductPrimitive₂ ψ χ v c b) ∧
  (ψ * χ = 1 → pq χ (ContinuousTwistedCocycles ψ) = TwistedCoboundaries χ ∧ pq χ (TwistedCoboundaries ψ) = ContinuousTwistedCocycles χ ∧ ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, (∃ b, IsCupProductPrimitive₂ ψ χ v c b) ↔ bilinearFormOfMatrix (fun i j => κ i j (ψ.coprod χ)) (v ∘ x) (c ∘ x) = 0)
def inverseValuedCharacter (ψ : Pt p V) : Pt p V := invMonoidHom.comp ψ
omit [TopologicalSpace V] in
theorem mul_eq_one_iff_eq_jI : ψ * χ = 1 ↔ χ = inverseValuedCharacter ψ := ⟨fun e => MonoidHom.ext fun y => eq_inv_of_mul_eq_one_right (DFunLike.congr_fun e y), fun e => e ▸ MonoidHom.ext fun y => mul_inv_cancel₀ ((Group.isUnit y).map ψ).ne_zero⟩
theorem continuous_jI (c : Continuous ψ) : Continuous (inverseValuedCharacter ψ) := c.inv₀ fun y => ((Group.isUnit y).map ψ).ne_zero
theorem jM_jI [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) : jM (inverseValuedCharacter : Pt p V → _) := have := f.1; jM_of_twisted_pullback f (·⁻¹) one_mem_ch continuous_inv fun Ψ y => by simp [inverseValuedCharacter]
theorem sq_mono_of_subset_of_le (h : HasInvariantPrimitives N ψ χ A C₀ C D) (n : N' ⊆ N) (a : A' ≤ A) (c : C' ≤ C) : HasInvariantPrimitives N' ψ χ A' C₀ C' D :=
  h.imp fun _ h v m d o => (h v (a m) d (c o)).imp_right (.imp_right (.imp_right fun i k l => i k (n l)))
theorem exists_ne_zero_and_jC [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (f2 : HasFreeFiniteRankHomology p (V × V)) (s1 : sat Y = Y) (s2 : ∀ ω : Pt p V, Continuous ω → IsStableCocycleSubmodule N ω (Y ω) ∧ IsStableCocycleSubmodule N ω (TwistedCoboundaries ω)) {Ψ₀ : Pt p (V × V)} (n0 : Ψ₀.comp (.inl _ _) * Ψ₀.comp (.inr _ _) ≠ 1)
    {n : ℕ} {σ : Fin n → J → J → Pt p (V × V) → V → ℂ_[p]} {φ} (b : φ ∈ BoundedCharacterFunctions p (V × V)) (n1 : φ Ψ₀ ≠ 0) (b' : ∀ j a b y, (σ j a b · y) ∈ BoundedCharacterFunctions p _) (h : ∀ ψ χ : Pt p V, Continuous ψ → Continuous χ → φ (ψ.coprod χ) ≠ 0 →
      ∀ A C D, IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → C ≤ Y χ → IsStableCocycleSubmodule N (ψ * χ) D → (HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D ↔ ∀ j, ∀ v ∈ A, ∀ c ∈ C, ∑ a, ∑ b, (v (x a) * c (x b)) • σ j a b (ψ.coprod χ) ∈ D)) : ∃ φ I, φ Ψ₀ ≠ 0 ∧ splittingsReadOnRegularForms x N Y φ I := by
  have := f.1
  have m2 := jM_comp_of_continuous f2 (.inr V V) (by fun_prop : Continuous fun y : V => ((1 : V), y))
  obtain ⟨o, i⟩ := DFunLike.ne_iff.1 n0
  let μ (j a b y) (Ψ : Pt p (V × V)) := σ j a b Ψ y * (Ψ (o, o) - 1) - σ j a b Ψ o * (Ψ (y, y) - 1)
  refine ⟨fun Ψ => φ Ψ * (Ψ (o, o) - 1), {Φ | ∃ j y, ∃ s : Pt p V → V → ℂ_[p], (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ (∀ χ, s χ ∈ Y χ) ∧ Φ = fun a Ψ => ∑ b, μ j a b y Ψ * s (Ψ.comp (.inr _ _)) (x b)},
    mul_ne_zero n1 (sub_ne_zero.2 (by simpa [← map_mul] using i)), mul_mem_boundedFunctions b (eval_sub_one_mem_bf _), ?_, fun ψ χ c d u => ?_⟩
  · rintro _ ⟨j, y, s, u, -, rfl⟩ a
    exact mem_boundedFunctions_congr (sum_mem fun b (_ : b ∈ Finset.univ) => mul_mem_boundedFunctions (sub_mem (mul_mem_boundedFunctions (b' j a b y) (eval_sub_one_mem_bf (o, o))) (mul_mem_boundedFunctions (b' j a b o) (eval_sub_one_mem_bf (y, y)))) (m2.1 _ (u (x b)))) fun _ _ => by rw [Finset.sum_apply]; rfl
  obtain ⟨u, w⟩ := mul_ne_zero_iff.1 u
  change (ψ * χ) o - 1 ≠ 0 at w
  refine ⟨fun e => w (by simp [e]), fun A r => ?_⟩
  have e (j) (v c : V → ℂ_[p]) : ∑ a, ∑ b, (v (x a) * c (x b)) • σ j a b (ψ.coprod χ) ∈ TwistedCoboundaries (ψ * χ) ↔ ∀ y, (fun b => ∑ a, μ j a b y (ψ.coprod χ) * v (x a)) ⬝ᵥ (c ∘ x) = 0 := by
    generalize hd : ∑ a, ∑ b, (v (x a) * c (x b)) • σ j a b (ψ.coprod χ) = d
    have (y : V) : (fun b => ∑ a, μ j a b y (ψ.coprod χ) * v (x a)) ⬝ᵥ (c ∘ x) = d y * ((ψ * χ) o - 1) - d o * ((ψ * χ) y - 1) := by
      simp only [← hd, dotProduct, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib, μ, Pi.smul_apply, smul_eq_mul, MonoidHom.coprod_apply, MonoidHom.mul_apply, Function.comp]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, mem_bc_iff_smul]
    generalize ψ * χ = θ at w
    refine ⟨?_, fun k => ⟨d o / (θ o - 1), funext fun y => ?_⟩⟩
    · rintro ⟨t, rfl⟩ y
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      ring
    · rw [eq_div_of_mul_eq w (sub_eq_zero.1 (k y)), mul_div_right_comm]; rfl
  have e' (j y) (v c : V → ℂ_[p]) : (fun a => ∑ b, μ j a b y (ψ.coprod χ) * c (x b)) ⬝ᵥ (v ∘ x) = (fun b => ∑ a, μ j a b y (ψ.coprod χ) * v (x a)) ⬝ᵥ (c ∘ x) := by
    simp only [dotProduct, Finset.sum_mul, Function.comp]
    rw [Finset.sum_comm]
    simp only [mul_right_comm]
  rw [sq_top_iff_sq_coboundaries, h ψ χ c d u A _ _ r (s2 χ d).1 le_rfl (s2 _ (c.mul d)).2]
  simp only [e]
  constructor
  · rintro k _ ⟨j, y, s, -, t, rfl⟩ v m
    simp only [MonoidHom.coprod_comp_inr]
    exact (e' ..).trans (k j v m _ (t χ) y)
  · refine fun k j v m c t y => dotProduct_comp_eq_zero_of_sections s1 _ (fun s a b => (e' ..).symm.trans ?_) t
    simpa only [MonoidHom.coprod_comp_inr] using k _ ⟨j, y, s, a, b, rfl⟩ v m
theorem regularPairing_of_jP [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (f2 : HasFreeFiniteRankHomology p (V × V)) (kp : jP (p := p) x) (c : Continuous ψ) (n : ψ ≠ 1) (sw : ∀ (ψ χ ω : Pt p V) A C D, Continuous ψ → Continuous χ → χ ≠ 1 → ω ≠ 1 → ψ * χ * ω = 1 →
      IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D → (ψ ≠ 1 → HasInvariantPrimitives N χ ψ C (TwistedCoboundaries ψ) A D) ∧ HasInvariantPrimitives N ψ ω A (TwistedCoboundaries ω) (pq ω D) (pq (ψ * ω) C))
    (s : ∀ ω : Pt p V, Continuous ω → IsStableCocycleSubmodule N ω (Y ω) ∧ IsStableCocycleSubmodule N ω (pp Y ω) ∧ IsStableCocycleSubmodule N ω (ContinuousTwistedCocycles ω) ∧ IsStableCocycleSubmodule N ω (TwistedCoboundaries ω)) (t : HoldsOffThinSet fun ψ => ∀ χ, χ * ψ = 1 → pp Y ψ = pq ψ (Y χ))
    (g : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (Y χ) (Y (ψ * χ))) :
    ∃ ω χ, IsGenericPointOf Set.univ (ω.coprod χ) ∧ HasInvariantPrimitives N ω χ (pp Y ω) (Y χ) (Y χ) ⊤ := by
  have := f.1
  obtain ⟨-, ⟨_, -⟩, k, -⟩ := boundedRingNoetherianFactorial_holds p _ f2
  obtain ⟨Ξ, k⟩ := k ⊥ Ideal.isPrime_bot
  replace k := Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 k)
  have g1 {Ξ} (k : IsGenericPointOf Set.univ Ξ) := gp_map_of_jM (jM_comp_of_continuous f2 (.inl V V) (by fun_prop : Continuous fun y : V => (y, (1 : V)))) k (Set.mem_univ _) fun χ _ d => ⟨χ.coprod 1, trivial, continuous_coprod_character d continuous_const, MonoidHom.coprod_comp_inl _ _⟩
  have g2 := gp_map_of_jM (jM_comp_of_continuous f2 (.inr V V) (by fun_prop : Continuous fun y : V => ((1 : V), y))) k (Set.mem_univ _) fun χ _ d => ⟨MonoidHom.coprod 1 χ, trivial, continuous_coprod_character continuous_const d, MonoidHom.coprod_comp_inr _ _⟩
  have g3 := gp_map_of_jM (jM_of_twisted_pullback f2 (τ := fun Ξ => (inverseValuedCharacter (Ξ.comp (.inl V V) * Ξ.comp (.inr V V))).coprod (Ξ.comp (.inr V V))) (fun y => (y.1, y.1)⁻¹ * (1, y.2)) one_mem_ch (by fun_prop) fun Ξ y => by
    rw [map_mul, map_inv, show (y.1, y.1) = (y.1, 1) * (1, y.1) by simp, map_mul]; exact (mul_one _).symm) k (Set.mem_univ _) fun Θ _ d => by
      have d1 : Continuous (Θ.comp (.inl V V)) := d.comp (by fun_prop : Continuous fun y : V => (y, (1 : V)))
      have d2 : Continuous (Θ.comp (.inr V V)) := d.comp (by fun_prop : Continuous fun y : V => ((1 : V), y))
      refine ⟨_, trivial, continuous_coprod_character (continuous_jI (ψ := _ * _) (d1.mul d2)) d2, ?_⟩
      rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, ← mul_eq_one_iff_eq_jI.1 (by rw [mul_assoc, mul_comm, mul_comm (Θ.comp _)]; exact mul_eq_one_iff_eq_jI.2 rfl), MonoidHom.coprod_unique]
  have g4 := g1 g3
  replace g1 := g1 k
  replace g := g3.2.2 _ g _ _ rfl rfl
  rw [← Ξ.1.coprod_unique] at k
  simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at g g4
  generalize Ξ.1.comp (.inl V V) = ω, Ξ.1.comp (.inr V V) = χ at *
  have e := mul_eq_one_iff_eq_jI.2 (rfl : inverseValuedCharacter (ω * χ) = _)
  generalize inverseValuedCharacter (ω * χ) = θ at *
  have n1 {a} (k : IsGenericPointOf Set.univ a) := ne_one_of_gp k trivial c n
  have a1 := (sw θ χ ω _ _ _ g4.2.1 g2.2.1 (n1 g2) (n1 g1) (e ▸ by ac_rfl) (s _ g4.2.1).2.2.1 (s _ g2.2.1).1 (s (θ * χ) (g4.2.1.mul g2.2.1)).1 g).1 (n1 g4)
  rw [mul_comm θ] at a1
  have a2 := (sw χ θ ω _ _ _ g2.2.1 g4.2.1 (n1 g4) (n1 g1) (e ▸ by ac_rfl) (s _ g2.2.1).1 (s _ g4.2.1).2.2.1 (s (χ * θ) (g2.2.1.mul g4.2.1)).1 a1).2
  obtain ⟨κ, -, kp⟩ := kp
  rw [← g1.2.2 _ t _ (e ▸ by ac_rfl), ((kp θ (χ * ω) g4.2.1 (g2.2.1.mul g1.2.1)).2 (e ▸ by ac_rfl)).1] at a2
  have a3 := (sw χ ω θ _ _ _ g2.2.1 g1.2.1 (n1 g1) (n1 g4) (e ▸ by ac_rfl) (s _ g2.2.1).1 (s _ g1.2.1).2.1 (s (χ * ω) (g2.2.1.mul g1.2.1)).2.2.2 a2).1 (n1 g2)
  exact ⟨ω, χ, k, sq_top_iff_sq_coboundaries.2 (mul_comm χ ω ▸ a3)⟩
theorem comp_mem_cocycles_of_invariant (k : V →* V) (c : Continuous k) (e : ∀ y, ψ (k y) = ψ y) {v} (m : v ∈ ContinuousTwistedCocycles ψ) : v ∘ k ∈ ContinuousTwistedCocycles ψ := mem_cocycles_iff.2 ⟨(mem_cocycles_iff.1 m).1.comp c, fun a b => by simp only [Function.comp, map_mul, (mem_cocycles_iff.1 m).2, e]⟩
theorem sq_comap_funLeft (k k' : V →* V) (c : Continuous k) (l : ∀ y, k' (k y) = y) (r : ∀ y, k (k' y) = y) (e : ∀ y, ψ (k y) = ψ y) (n : ∀ g ∈ N, k ∘ g ∘ k' ∈ N) : (IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N ψ (A.comap (LinearMap.funLeft _ _ k'))) ∧
    ((∀ y, χ (k y) = χ y) → (∀ d ∈ C, d ∘ k' ∈ C) → HasInvariantPrimitives N ψ χ A C C ⊤ → HasInvariantPrimitives N ψ χ (A.comap (LinearMap.funLeft _ _ k')) C C ⊤) := by
  have i {θ : Pt p V} (e : ∀ y, θ (k y) = θ y) (y) : θ (k' y) = θ y := by rw [← e, r]
  have u (v : V → ℂ_[p]) (g : V → V) : (v ∘ k') ∘ k ∘ g ∘ k' = (v ∘ g) ∘ k' := funext fun y => congrArg v (l _)
  refine ⟨fun s => ⟨fun v m => s.1 (show v ∘ k' ∈ _ by rwa [comp_eq_self_of_mem_bc (i e) m]), fun v m => ?_, fun g o v m => show (v ∘ g) ∘ k' ∈ A from u v g ▸ s.2.2 _ (n g o) _ m⟩, ?_⟩
  · simpa only [show LinearMap.funLeft ℂ_[p] _ k' v ∘ k = v from funext fun y => congrArg v (l y)] using comp_mem_cocycles_of_invariant k c e (s.2.1 m)
  rintro e' sc ⟨S, h⟩
  have b {d d'} (m : d ∈ TwistedCoboundaries (ψ * χ)) (o : ∀ y, d' y = d (k y)) : d' ∈ TwistedCoboundaries (ψ * χ) := by rwa [show d' = d ∘ k from funext o, comp_eq_self_of_mem_bc (fun y => by rw [MonoidHom.mul_apply, e, e']; rfl) m]
  refine ⟨(S.compl₁₂ (LinearMap.funLeft _ _ k') (LinearMap.funLeft _ _ k')).compr₂ (LinearMap.funLeft _ _ k), fun v m d o => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := h (v ∘ k') m _ (sc d o)
  refine ⟨⟨a1.comp c, fun y z => ?_⟩, fun q n => b (a3 (by rw [q]; exact comp_eq_self_of_mem_bc (i e) (sub_one_mem_coboundaries₂ ψ)) n) fun y => ?_, fun q => b (a4 (by rw [q]; exact comp_eq_self_of_mem_bc (i e') (sub_one_mem_coboundaries₂ χ))) fun y => ?_, fun g q => ⟨trivial, ?_⟩⟩
  · have := a2 (k y) (k z)
    simp only [← map_mul k, e, e', Function.comp, l] at this
    exact this
  · simp only [Pi.add_apply, Function.comp, l]; rfl
  · simp only [Pi.sub_apply, Pi.mul_apply, Function.comp, l, e']; rfl
  · have := (a5 _ (n g q)).2
    rw [if_pos (sc d o), u, u] at this
    rw [if_pos o]
    refine b this fun y => ?_
    simp only [Pi.sub_apply, Function.comp, l]; rfl
end
theorem layer_fv_and_not_gp_and_exists_uv : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ (∀ S, ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsPrimeDivisorOfDisc S → ¬ IsGenericPointOf S ψ) ∧ ∃ (h : ℕ) (x : _ → U) (θ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x θ ∧ jX (p := p) x ∧ jP (p := p) x := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨f, f2, -⟩ := kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o
  obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨-, z1, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U h x θ U u f (uc p U) ⟨id, 1, continuous_id, one_mem_ch, fun _ _ => (mul_one _).symm⟩
  have e (Ψ : ContinuousCharacterPoint p U) : Ψ.1 = (vl Ψ).toMonoidHom.comp (uc p U) := MonoidHom.ext fun _ => rfl
  have X : jX (p := p) x := ⟨fun y => (z1 y).imp fun α k Ψ c m => k.2 Ψ c (e Ψ ▸ m), _, fun Ψ w => by
    rw [← mu_comp_eq_elim_dotProduct (vl Ψ) (uc p U ∘ x - 1), ← (z2 Ψ _ (e Ψ)).2.2 w, show vl Ψ ∘ (uc p U ∘ x - 1) = Ψ.1 ∘ x - 1 from funext fun i => by rw [Function.comp, Pi.sub_apply, map_sub, Pi.one_apply, map_one]; rfl]⟩
  have n1 {ψ : Pt p U} (c : Continuous ψ) (n : ψ ≠ 1) : ∃ i, ψ (x i) - 1 ≠ 0 := by
    by_contra! k
    refine n (MonoidHom.ext fun y => sub_eq_zero.1 ((X.1 y).elim fun α l => (l ⟨ψ, c⟩ _ (coboundaries_le_cocycles_of_continuous c (sub_one_mem_coboundaries₂ ψ))).trans ?_))
    rw [show (⇑ψ - 1) ∘ x = 0 from funext k, dotProduct_zero]
  refine ⟨f, f2, fun S ψ t d q => ?_, h, x, θ, u, X, ?_⟩
  · have := f.1
    have t' : inverseValuedCharacter ψ ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp t (·⁻¹)
    have m := jM_of_twisted_pullback f (τ := (· * inverseValuedCharacter ψ)) id t' continuous_id fun _ _ => rfl
    let η : U →* Br p U := ⟨⟨fun y => bq (m.1 _ (character_apply_mem_boundedFunctions y)), boundedFunctionRing_ext fun Ψ => (Ψ.1 * inverseValuedCharacter ψ).map_one⟩, fun u v => boundedFunctionRing_ext fun Ψ => (Ψ.1 * inverseValuedCharacter ψ).map_mul u v⟩
    have r := characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G h1 h2 h3 h4 h5 U h x θ U u f η id (.id _) _ t' continuous_id continuous_id (fun _ => rfl) fun _ _ => rfl
    obtain ⟨-, -, k1, -, k2, -⟩ := boundedRingNoetherianFactorial_holds p _ f
    obtain ⟨F, k2, rfl⟩ := (k2 S).1 d
    obtain ⟨Ψ, k1⟩ := k1 _ ((Ideal.span_singleton_prime k2.ne_zero).2 k2)
    have v (i) : F ∣ (η ∘ x - 1) i := Ideal.mem_span_singleton.1 (k1 ▸ by_contra fun n => ne_zero_of_gp q (m.1 _ (eval_sub_one_mem_bf (x i))) ⟨Ψ, show F ∈ RingHom.ker (vl Ψ) from k1 ▸ Ideal.mem_span_singleton_self F, rfl⟩ Ψ.2 n
      (by rw [Function.comp, mul_eq_one_iff_eq_jI.2 rfl]; exact sub_self _))
    obtain ⟨χ, -, c, n⟩ := exists_point_of_holdsOffThinSubset d.2.2.1
    obtain ⟨i, -⟩ := n1 (m.2 χ c) fun k => n (by rw [(mul_eq_one_iff_eq_jI.1 ((mul_comm _ χ).trans k)).trans (mul_eq_one_iff_eq_jI.1 ((mul_comm _ ψ).trans (mul_eq_one_iff_eq_jI.2 rfl))).symm]; exact q.1)
    generalize η ∘ x - 1 = ξ at r v
    obtain ⟨s, e1⟩ := v i
    obtain ⟨t, e2⟩ := v i.swap
    have := r {i} i.swap (by cases i <;> simp) s (by rw [Set.image_singleton, Ideal.mem_span_singleton, e1, e2]; exact ⟨t, by ring⟩)
    rw [Set.image_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨w, e3⟩ := this
    have := r ∅ i (by simp) (F * w - 1) (by rw [show (F * w - 1) * ξ i = 0 by linear_combination -e1 - F * e3]; exact zero_mem _)
    exact k2.not_isUnit (.of_mul_eq_one w (by simpa [sub_eq_zero] using this))
  obtain ⟨κ, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U h x θ (U × U) u f2 ((uc p _).comp (.inl U U)) ((uc p _).comp (.inr U U)) ⟨(·, 1), 1, by fun_prop, one_mem_ch, fun _ _ => (mul_one _).symm⟩
    ⟨(1, ·), 1, by fun_prop, one_mem_ch, fun _ _ => (mul_one _).symm⟩
  choose φ m w using fun i j => exists_boundedFunction_eq_value (κ i j)
  refine ⟨φ, m, fun ψ χ c d => ?_⟩
  obtain ⟨k1, k2⟩ := k ⟨_, continuous_coprod_character c d⟩ ψ χ (MonoidHom.coprod_comp_inl ψ χ).symm (MonoidHom.coprod_comp_inr ψ χ).symm
  refine ⟨fun n v i s j => ?_, fun n => ⟨(k2 n).1, (k2 n).2, fun v i s j => ?_⟩⟩
  · obtain ⟨l, n⟩ := n1 (ψ := ψ * χ) (c.mul d) n
    have (t : ℂ_[p]) : ∃ w, SurfaceGroupOuterActions.mu ((ψ * χ) ∘ x - 1) w = t := by
      change ((ψ * χ) ∘ x - 1 : _ → ℂ_[p]) l ≠ 0 at n
      generalize ((ψ * χ) ∘ x - 1 : _ → ℂ_[p]) = ξ at n
      cases l with
      | inl l => exact ⟨Pi.single (.inr l) (t / ξ (.inl l)), by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ n]⟩
      | inr l => exact ⟨Pi.single (.inl l) (-t / ξ (.inr l)), by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ n]⟩
    exact (this _).elim fun w o => ((k1 v i s j w).2 o).imp fun _ => And.left
  have z (u) : SurfaceGroupOuterActions.mu ((ψ * χ) ∘ x - 1) u = 0 := by simp [n, SurfaceGroupOuterActions.mu]
  simp only [z, ← w, eq_comm (a := (0 : ℂ_[p])), mul_comm (φ _ _ _)] at k1
  rw [jB_apply₂]
  exact ⟨fun ⟨b, o⟩ => (k1 v i s j _).1 ⟨b, o, rfl⟩, fun o => ((k1 v i s j 0).2 o).imp fun _ => And.left⟩
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G K K' : Subgroup (MulAut Q)} {U O : Subgroup Q} {Y : Fa p U} {ψ : Pt p U}
omit [TopologicalSpace Q] in
theorem dr_le_dr_of_le_of_ge (h : K' ≤ K) {d d' : ℕ} (l : d ≤ d') : dr K' d' ≤ dr K d := (Subgroup.map_mono (derivedSeries_antitone _ l)).trans (by
  clear l
  change dr K' d ≤ _
  induction d with
  | zero => rwa [dr_zero, dr_zero]
  | succ d i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i)
theorem le_rr_of_jrS (c : IsOpenCharacteristicSubgroup O) (m : ∀ W ≤ O, IsOpenCharacteristicSubgroup W → HomologyTrivialStabilizer p G W ≤ HomologyTrivialStabilizer p G O) {d A} (h : jrS (rs (dr (HomologyTrivialStabilizer p G O) d) U) Y ψ A) : A ≤ LargestSplitPart G Y ψ := le_sSup ⟨O, d, c, fun W l e o w =>
  have s : rs (dr (HomologyTrivialStabilizer p G W) e) U ⊆ rs (dr (HomologyTrivialStabilizer p G O) d) U := fun _ ⟨k, a, b⟩ => ⟨k, dr_le_dr_of_le_of_ge (m W l w) o a, b⟩
  ⟨⟨h.1.1, h.1.2.1, fun k a => h.1.2.2 k (s a)⟩, holdsOffThinSubset_mono h.2 fun _ _ _ a χ b => sq_mono_of_subset_of_le (a χ b) s le_rfl le_rfl⟩⟩
theorem rr_le_cocycles : LargestSplitPart G Y ψ ≤ ContinuousTwistedCocycles ψ := sSup_le fun _ ⟨O, d, c, h⟩ => (h O le_rfl d le_rfl c).1.2.1
theorem ev_rr_le_upperBounds (c : IsOpenCharacteristicSubgroup O) [Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ)] : HoldsForDeepGroups p G U fun N => ∀ B ∈ upperBounds {A | jrS N Y ψ A}, LargestSplitPart G Y ψ ≤ B := by
  have := Submodule.finiteDimensional_of_le (rr_le_cocycles (G := G) (Y := Y) (ψ := ψ))
  obtain ⟨T, a, b⟩ := (CompleteLattice.isCompactElement_iff_exists_le_sSup_of_le_sSup _ _).1 ((Submodule.fg_iff_compact _).1 (Module.Finite.iff_fg.1 this)) _ le_rfl
  refine ev_mono₃ (R := fun N => ∀ A ∈ T, jrS N Y ψ A) ?_ fun N k B m => b.trans (Finset.sup_le fun A o => m (k A o))
  clear b
  induction T using Finset.induction with
  | empty => exact ⟨O, 0, c, by simp⟩
  | insert A T _ i => exact ev_mono₃ (ev_and₂ (R := fun N => jrS N Y ψ A) (a (Finset.mem_insert_self A T)) (i fun B o => a (by simp [show B ∈ T from o]))) fun N k => by simpa using k
theorem rs_id_comp_mem_and_st {r : K →* MulAut U} (e : rs K U = Set.range fun k => ⇑(r k)) (h : ∀ k, Continuous (r k) ∧ (∀ y, (r k y).1 = k.1 y) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (r k y) = ψ y) :
    id ∈ rs K U ∧ (∀ k ∈ rs K U, ∀ l ∈ rs K U, k ∘ l ∈ rs K U) ∧ ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule (rs K U) ψ (ContinuousTwistedCocycles ψ) ∧ IsStableCocycleSubmodule (rs K U) ψ (TwistedCoboundaries ψ) := by
  rw [e]
  refine ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact ⟨k * l, by simp⟩, fun ψ c => ⟨⟨coboundaries_le_cocycles_of_continuous c, le_rfl, ?_⟩, le_rfl, coboundaries_le_cocycles_of_continuous c, ?_⟩⟩ <;> rintro _ ⟨k, rfl⟩ v m
  · exact comp_mem_cocycles_of_invariant (r k).toMonoidHom (h k).1 ((h k).2.2 ψ c) m
  · rwa [comp_eq_self_of_mem_bc ((h k).2.2 ψ c) m]
end
end ProPGrothendieck.VirtuallySolubleAction
