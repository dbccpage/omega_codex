import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Difference
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Lattice
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Characters Filter

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {N : Subgroup Φ.group}

theorem exists_act_pow_ne (hg : 2 ≤ g) (hN : IsOpenIn N Φ.kernel) :
    ∃ x ∈ N, ∀ j ≠ 0, ∃ s : DualModule Φ, act (x ^ j) s ≠ s := by
  let i : Fin g ⊕ Fin g := .inl ⟨0, by omega⟩
  obtain ⟨e, he⟩ := isBasis_generator Φ
  obtain ⟨m, hm⟩ := IsProP.exists_pow_mem p hN.isOpen (generator Φ i)
  refine ⟨_, hm, fun j hj => ?_⟩
  have h := exists_translation_ne Φ hg (x := Layer.mk _ ((generator Φ i ^ p ^ m) ^ j)) fun h => by
    simpa [he, hj, (Fact.out : p.Prime).ne_zero] using congrArg (fun x => (e x).toAdd i) h
  rwa [translation_mk] at h

open Polynomial in
theorem pow_apply_eq_self {H : Type} [AddCommGroup H] [Module (ZMod p) H] (hp : 3 ≤ p)
    {f : Module.End (ZMod p) H} {v : H} (h : ((f - 1) ^ 3 : Module.End (ZMod p) H) v = 0) :
    (f ^ p) v = v := by
  have e : (f - 1) ^ p = f ^ p - 1 := by
    simpa using congrArg (aeval f) (sub_pow_char (p := p) (X : (ZMod p)[X]) 1)
  simpa [e, sub_eq_zero] using Module.End.pow_map_zero_of_le hp h

theorem eventually_isEmpty_latticeCocycle (h : Setting ρ Φ) :
    ∀ᶠ s : DualModule Φ in cofinite, ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
      ∀ k b, ∃ S, ∀ L η, IsDeep Φ S L η → IsEmpty (LatticeCocycle N s η k b) := by
  filter_upwards [translationStep h (derived Φ.kernel 1) (.refl _), eventually_cofinite_ne 0]
    with s hs hs₀ N _ hN k b
  let O : OpenSubgroup Φ.group := ⟨_, isOpen_centralizerModulo hN⟩
  obtain ⟨S, hS⟩ := (hs O).2 (b + b)
  obtain ⟨O₁, hO₁⟩ := exists_openNormal_johnson_eq_zero (S.finite_toSet.insert s)
  obtain ⟨O₂, hO₂⟩ := exists_openNormal_act_eq ((S.finite_toSet.insert s).union
    ((S.finite_toSet.sep fun t => LinearIndependent (ZMod p) ![s, t]).biUnion fun t ht =>
      (kernelStep h (O ⊓ O₁.toOpenSubgroup)).2 s t ht.2))
  obtain ⟨x, ⟨hxN, hxO, hxQ⟩, hx⟩ := exists_act_pow_ne h.two_le (hN.inf (.of_isOpen O₂.isOpen _))
  obtain ⟨s₁, hs₁⟩ := hx (p ^ k * p) (by simp [(Fact.out : p.Prime).ne_zero])
  refine ⟨{s₁}, fun L η hη => ⟨fun X => hs₁ ?_⟩⟩
  have hxS (j : ℕ) (t) (ht : t ∈ S) : act (x ^ j) t = t :=
    hO₂ _ (O₂.toSubgroup.pow_mem hxO j) t (.inl (.inr ht))
  obtain ⟨hX, hy⟩ := X.coordinate_mem_and_exists_difference hS hxN hxS
  choose y hy using hy k le_rfl
  obtain ⟨κ, -, hκ⟩ := X.exists_johnson_difference (N.pow_mem hxN _)
    (fun ℓ => hxS _ _ (hX ℓ)) le_rfl hy
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, LinearIndependent (ZMod p) ![s, X.coordinate ℓ] := by
    obtain ⟨ℓ, hℓ, hne⟩ := X.exists_ne
    refine ⟨⟨ℓ, hℓ⟩, (LinearIndependent.pair_iff' hs₀).2 fun a e => ?_⟩
    obtain ⟨u, hu⟩ := hne a
    exact hu (DFunLike.congr_fun e u).symm
  have hQ := Φ.kernel.inv_mem (Φ.kernel.pow_mem hxQ (p ^ k))
  have hfix := hO₂ _ (O₂.toSubgroup.inv_mem (O₂.toSubgroup.pow_mem hxO (p ^ k)))
  refine mem_fixedSpace.1 (hη.mem_fixedSpace_of_mem (Finset.mem_singleton_self _)) _ ?_
  rw [← L.inv_mem_iff, pow_mul, ← inv_pow]
  generalize (x ^ p ^ k)⁻¹ = x' at hQ hfix hκ ⊢
  refine hη.mem_iff.2 ⟨Φ.kernel.pow_mem hQ _, ?_⟩
  rw [map_pow]
  refine pow_apply_eq_self (by have := h.genus; have := h.prime; omega) ?_
  rw [pow_three]
  refine sub_eq_zero.2 (hfix (act x' (act x' η - η) - (act x' η - η)) (.inr ?_))
  refine Set.mem_biUnion (x := X.coordinate ℓ) ⟨hX ℓ, hℓ⟩ ⟨act x' (κ ℓ) - κ ℓ, fun c hc => ?_⟩
  obtain ⟨ℓ₁, ℓ₂, e, h₁⟩ := hκ c ⟨hc.1, hc.2.1⟩ ℓ
  rw [h₁ fun ℓ => hO₁ c hc.2.2 hc.1 s (.inl rfl) _ (.inr (hX ℓ)), Nat.sub_self, pow_zero, one_smul,
    map_zero, zero_add, johnson_swap hc.1 (X.coordinate ℓ), add_neg_eq_iff_eq_add] at e
  have e' := congrArg (act x') e
  rw [map_add, ← johnson_act hc.1 hQ, ← johnson_act hc.1 hQ, hfix s (.inl (.inl rfl)),
    hfix _ (.inl (.inr (hX ℓ))), hfix _ (.inl (.inr (hX ℓ₂)))] at e'
  rw [map_sub, e, e', add_sub_add_left_eq_sub, ← map_sub]

theorem thinStep {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (h : Setting ρ Φ)
    (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1))) : ThinStep V₀ := by
  have hF := eventually_cofinite.1
    ((eventually_isEmpty_latticeCocycle h).and (finite_setOf_ker_le hV).eventually_cofinite_notMem)
  refine ⟨hF.toFinset, fun ψ hψ => ?_⟩
  obtain ⟨h₁, h₂⟩ := not_not.1 (hF.mem_toFinset.not.1 (reduction_notMem hψ))
  filter_upwards [eventually_latticeCocycle (ψ := ψ) hV (by simpa using h₂)] with _ hD D b
  obtain ⟨k, b', hb⟩ := hD D b
  obtain ⟨S, hS⟩ := h₁ D.level D.isOpenIn k b'
  refine ⟨S, fun L σ hσ Z hZ hZb => by_contra fun hne => ?_⟩
  obtain ⟨η, hη, ⟨X⟩⟩ := hb S L σ hσ Z hZ hZb hne
  exact (hS L η hη).false X

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
