import Gln.AlgebraicGeometry.BlowUps.Defs

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace BlowUps

theorem gen_res {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens} [Nonempty U] [Nonempty V] (h : U ≤ V) (s : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map (homOfLE h).op s) = X.germToFunctionField V s :=
  X.presheaf.germ_res_apply _ _ _ s

theorem gen_ext {X : Scheme.{u}} [IsIntegral X] (J : X.IdealSheafData) (U V : X.affineOpens) [hU : Nonempty U.1]
    [hV : Nonempty V.1] (f : Γ(X, U.1)) (hf : X.basicOpen f = U.1 ⊓ V.1) {j : Γ(X, V.1)} (hj : j ∈ J.ideal V) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∃ s ∈ J.ideal U,
      X.germToFunctionField U.1 s = X.germToFunctionField V.1 j * X.germToFunctionField U.1 f ^ d := by
  have hle : X.basicOpen f ≤ V.1 := hf.le.trans inf_le_right
  have : Nonempty (X.basicOpen f) := by
    obtain ⟨p, hp⟩ := nonempty_preirreducible_inter U.1.2 V.1.2 ⟨_, hU.some.2⟩ ⟨_, hV.some.2⟩
    exact ⟨⟨p, hf.ge hp⟩⟩
  have h1 : X.presheaf.map (homOfLE hle).op j ∈ J.ideal (X.affineBasicOpen f) :=
    J.ideal_le_comap_ideal (U := X.affineBasicOpen f) hle hj
  rw [← J.map_ideal_basicOpen U f] at h1
  have := U.2.isLocalization_basicOpen f
  obtain ⟨⟨s, _, m, rfl⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(X, X.basicOpen f)).1 h1
  have h2 := congrArg (X.germToFunctionField (X.basicOpen f)) e
  rw [map_mul, gen_res hle] at h2
  have h3 : X.germToFunctionField V.1 j * X.germToFunctionField U.1 (f ^ m) = X.germToFunctionField U.1 s := by
    rw [← gen_res (X.basicOpen_le f) (f ^ m), ← gen_res (X.basicOpen_le f) s]
    exact h2
  refine ⟨m, fun d hd => ⟨s * f ^ (d - m), Ideal.mul_mem_right _ _ s.2, ?_⟩⟩
  rw [map_mul, ← h3, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' hd, map_pow]

theorem gen : IdealGeneratorsOnCharts.{u} := by
  intro k _ X _ _ g τ _ x W t h J
  have hS : ∀ a, ∃ S : Finset Γ(X, (W a).1), Ideal.span S = J.ideal (W a) := fun a =>
    haveI := IsLocallyNoetherian.component_noetherian (W a)
    IsNoetherian.noetherian (J.ideal (W a))
  choose S hS using hS
  let τ' := {a // Nonempty (W a).1}
  have : ∀ a : τ', Nonempty (W a.1).1 := fun a => a.2
  choose m hm using fun z : τ' × (Σ a : τ', S a.1) => gen_ext J (W z.1.1) (W z.2.1.1) (t _ _) (h.inter _ _)
    (hS _ ▸ Ideal.subset_span z.2.2.2 : z.2.2.1 ∈ _)
  obtain ⟨d, hd⟩ := (Set.finite_range m).bddAbove
  refine ⟨Σ a : τ', S a.1, inferInstance, d, fun l => X.germToFunctionField (W l.1.1).1 l.2.1 * x l.1.1 ^ d,
    fun c hc => ?_⟩
  choose s hs e using fun l => hm (⟨c, hc⟩, l) d (hd ⟨_, rfl⟩)
  have key : ∀ l, X.germToFunctionField (W c).1 (s l) * x c ^ d =
      X.germToFunctionField (W l.1.1).1 l.2.1 * x l.1.1 ^ d := fun l => by
    rw [e l, mul_assoc, ← mul_pow, (h.ratio c).2]
  refine ⟨s, key, le_antisymm (Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hs l)) ?_⟩
  rw [← hS]
  exact Ideal.span_mono fun j hj => ⟨⟨⟨c, hc⟩, j, hj⟩, X.germToFunctionField_injective _
    (mul_right_cancel₀ (pow_ne_zero d (h.ratio c).1) (key _))⟩

end BlowUps
