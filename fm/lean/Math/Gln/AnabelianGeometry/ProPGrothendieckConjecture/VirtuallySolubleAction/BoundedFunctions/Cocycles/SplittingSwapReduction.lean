import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
theorem splittingSymmetries_of_deepGroupProperties (kp : PrimitivesFromValuesAndPairing) (ke : DeepGroupProperties) : SplittingSymmetries := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm U₀ cj cr U le o N hN ψ χ ω A C D cψ cχ n n' e sA sC sD h
  classical
  have hN' : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ Function.Surjective k ∧ ∀ φ : Pt p U, Continuous φ → ∀ y, φ (k y) = φ y := by
    obtain ⟨O, l, c⟩ : ∃ O ≤ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O := by
      obtain ⟨_, _, _, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 ⊤ isOpen_univ
      exact exists_le_cr_of_ub (ub_of_uv h2 u) o
    obtain ⟨r, e, hr⟩ := ((ke p Q g a b G h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o).2 O l c).2.2 _ le_rfl
    intro k m
    obtain ⟨k, rfl⟩ := e.le (hN m)
    exact ⟨(hr k).1, map_mul (r k), (r k).surjective, (hr k).2.2⟩
  refine ⟨splitting_swap (fun k m y => ⟨(hN' k m).2.2.2 ψ cψ y, (hN' k m).2.2.2 χ cχ y⟩) sA sC h, ?_⟩
  replace e : ∀ y, ψ y * χ y * ω y = 1 := DFunLike.congr_fun e
  have cω : Continuous ω := ((cψ.mul cχ).inv₀ fun y => left_ne_zero_of_mul_eq_one (e y)).congr fun y => inv_eq_of_mul_eq_one_right (e y)
  obtain ⟨d, x, θ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  have ub := ub_of_uv h2 u
  have := ub.1
  obtain ⟨J, -, k⟩ := kp p Q g a b G h1 h2 h3 h4 h5 U d x θ (U × U) u (kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o).2.1 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  replace k := (k ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).1
  obtain ⟨ob, -, o2, o3, o4⟩ := twoCocycle_split_of_obstruction_eq_zero ub.2.2.1 u.2.1 (ψ := ψ * ω) (cψ.mul cω) fun w m => ((k 0 (zero_mem _) 0 (zero_mem _) w).2 (m.trans (by simp))).imp fun c s => ⟨mem_continuousTwistedCocycles_iff₂.2 ⟨s.1.1, by simpa using s.1.2⟩, s.2⟩
  refine splitting_orthogonal hN' cψ cχ n' e (fun φ _ => .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles φ).subtype) ((injective_iff_map_eq_zero _).2 fun c z => ?_)) (fun v s c t => ?_) cω ob o2 o3 o4 sA sC sD h
  · obtain ⟨c1, c2⟩ := mem_continuousTwistedCocycles_iff₂.1 c.2
    exact Subtype.ext (funext (mem_closed_subgroup_of_generators_mem₄ ub ⟨⟨⟨{y | c.1 y = 0}, fun (s : _ = _) (t : _ = _) => show _ = _ by simp [c2, s, t]⟩, twistedCocycle_one c2⟩, fun (s : _ = _) => show _ = _ by simp [twistedCocycle_inv c2, s]⟩ (isClosed_eq c1 continuous_const) (congrFun z)))
  obtain ⟨i, hi⟩ : ∃ i, ψ (x i) * ω (x i) - 1 ≠ 0 := not_forall.1 fun z => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub χ.ker (isClosed_eq cχ continuous_const) fun i => by
    show χ _ = 1
    linear_combination e (x i) - χ (x i) * z i))
  obtain ⟨w, hw⟩ : ∃ w, SurfaceGroupOuterActions.mu ((ψ * ω) ∘ x - 1) w = 1 := by
    obtain i | i := i
    · exact ⟨Pi.single (.inr i) (ψ (x (.inl i)) * ω (x (.inl i)) - 1)⁻¹, by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, hi]⟩
    · exact ⟨Pi.single (.inl i) (-(ψ (x (.inr i)) * ω (x (.inr i)) - 1)⁻¹), by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, hi]⟩
  have sm : ∀ t : ℂ_[p], SurfaceGroupOuterActions.mu ((ψ * ω) ∘ x - 1) (t • w) = t := fun t => by
    refine .trans ?_ (mul_one t)
    rw [← hw, SurfaceGroupOuterActions.mu, SurfaceGroupOuterActions.mu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exact ((k v s c t _).2 (sm _)).imp fun _ => And.left
end ProPGrothendieck.VirtuallySolubleAction
