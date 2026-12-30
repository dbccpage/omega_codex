import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.CharacterExtension

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem exists_isHom_eq_prime_mul {G : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p G l)
    (h0 : ∀ x ∈ G, PadicInt.toZMod (l x) = 0) :
    ∃ l1, IsHom p G l1 ∧ ∀ x ∈ G, l x = (p : ℤ_[p]) * l1 x := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hex : ∀ x, ∃ w, x ∈ G → l x = (p : ℤ_[p]) * w := by
    intro x
    by_cases hx : x ∈ G
    · have h1 : l x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h0 x hx
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose l1 hl1 using hex
  refine ⟨l1, ⟨?_, fun x hx y hy => ?_⟩, hl1⟩
  · have hc : Continuous fun z : ℤ_[p] => (p : ℤ_[p]) * z := continuous_const.mul continuous_id
    have hi : Function.Injective fun z : ℤ_[p] => (p : ℤ_[p]) * z := fun a b h =>
      mul_left_cancel₀ hp0 h
    rw [(hc.isClosedEmbedding hi).isInducing.continuousOn_iff]
    exact hl.1.congr fun x hx => (hl1 x hx).symm
  · apply mul_left_cancel₀ hp0
    rw [← hl1 _ (G.mul_mem hx hy), hl.2 x hx y hy, hl1 x hx, hl1 y hy, mul_add]

variable {G U : Subgroup F} [Fintype (locallyConstantHomsZMod p G)] (M : locallyConstantHomsZMod p G → F → ℤ_[p])

theorem exists_norm_sub_sum_character_lifts_le (hGU : G ≤ U) (hM : ∀ χ, IsHom p U (M χ))
    (hMχ : ∀ (χ : locallyConstantHomsZMod p G) (x : G), PadicInt.toZMod (M χ x) = (χ : G → ZMod p) x) (n : ℕ) :
    ∀ l, IsHom p G l → ∃ a : locallyConstantHomsZMod p G → ℤ_[p], ∀ x ∈ G,
      ‖l x - ∑ χ, a χ * M χ x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  classical
  induction n with
  | zero =>
    intro l _
    exact ⟨0, fun x _ => by rw [pow_zero]; exact PadicInt.norm_le_one _⟩
  | succ n ih =>
    intro l hl
    let χ0 : locallyConstantHomsZMod p G := ⟨fun x : G => PadicInt.toZMod (l x),
      (isLocallyConstant_toZMod₂ p).comp_continuous hl.1.domRestrict, fun x y => by
        show PadicInt.toZMod (l ((x * y : G) : F)) = PadicInt.toZMod (l x) + PadicInt.toZMod (l y)
        rw [Subgroup.coe_mul, hl.2 _ x.2 _ y.2, map_add]⟩
    have hd : IsHom p G fun x => l x - M χ0 x :=
      ⟨hl.1.sub ((hM χ0).1.mono hGU), fun x hx y hy => by
        show l (x * y) - M χ0 (x * y) = l x - M χ0 x + (l y - M χ0 y)
        rw [hl.2 x hx y hy, (hM χ0).2 x (hGU hx) y (hGU hy)]; ring⟩
    obtain ⟨l1, hl1, hl1e⟩ := exists_isHom_eq_prime_mul p hd fun x hx => by
      rw [map_sub, hMχ χ0 ⟨x, hx⟩, sub_self]
    obtain ⟨a', ha'⟩ := ih l1 hl1
    refine ⟨fun χ => (if χ = χ0 then 1 else 0) + (p : ℤ_[p]) * a' χ, fun x hx => ?_⟩
    have e1 : ∑ χ, ((if χ = χ0 then 1 else 0) + (p : ℤ_[p]) * a' χ) * M χ x =
        M χ0 x + (p : ℤ_[p]) * ∑ χ, a' χ * M χ x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have e2 : l x - (M χ0 x + (p : ℤ_[p]) * ∑ χ, a' χ * M χ x) =
        (p : ℤ_[p]) * (l1 x - ∑ χ, a' χ * M χ x) := by
      have := hl1e x hx
      linear_combination this
    rw [e1, e2, norm_mul, PadicInt.norm_p, pow_succ']
    exact mul_le_mul_of_nonneg_left (ha' x hx) (by positivity)

theorem exists_eq_sum_character_lifts (hGU : G ≤ U) (hM : ∀ χ, IsHom p U (M χ))
    (hMχ : ∀ (χ : locallyConstantHomsZMod p G) (x : G), PadicInt.toZMod (M χ x) = (χ : G → ZMod p) x)
    (l : F → ℤ_[p]) (hl : IsHom p G l) :
    ∃ a : locallyConstantHomsZMod p G → ℤ_[p], ∀ x ∈ G, l x = ∑ χ, a χ * M χ x := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let K : ℕ → Set (locallyConstantHomsZMod p G → ℤ_[p]) := fun n =>
    {a | ∀ x ∈ G, ‖l x - ∑ χ, a χ * M χ x‖ ≤ ((p : ℝ)⁻¹) ^ n}
  have hcl : ∀ n, IsClosed (K n) := by
    intro n
    simp only [K, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact (continuous_const.sub (continuous_finsetSum _ fun χ _ =>
      (continuous_apply χ).mul continuous_const)).norm
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n a ha x hx => (ha x hx).trans (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ n)))
    (fun n => exists_norm_sub_sum_character_lifts_le p M hGU hM hMχ n l hl) (hcl 0).isCompact hcl
  refine ⟨a, fun x hx => ?_⟩
  have h0 : ‖l x - ∑ χ, a χ * M χ x‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      fun n => Set.mem_iInter.1 ha n x hx
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
end

theorem homExtendsToOpenSubgroup_holds : HomExtendsToOpenSubgroup p := by
  intro F _ _ _ _ _ _ hP hS G U0 _ hU0 hle hfd
  have hfin : Finite (locallyConstantHomsZMod p G) := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite (locallyConstantHomsZMod p G)
  obtain ⟨U, hU, hGU, hUU0, hext⟩ := exists_open_extension_characters_modP p G U0 hU0 hle
  obtain ⟨g, a, b, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS U hU
  have hlift : ∀ χ : locallyConstantHomsZMod p G, ∃ M, IsHom p U M ∧
      ∀ x : G, PadicInt.toZMod (M x) = (χ : G → ZMod p) x := by
    intro χ
    obtain ⟨l', hl', hl'e⟩ := hext χ χ.2
    obtain ⟨M, hM, hMe⟩ := exists_padicHom_lift_of_homP p hSU hl'
    exact ⟨M, hM, fun x => by rw [hMe _ (hGU x.2), hl'e]⟩
  choose M hM hMχ using hlift
  refine ⟨U, hU, hGU, hUU0, fun l hl => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_sum_character_lifts p M hGU hM hMχ l hl
  refine ⟨fun z => ∑ χ, c χ * M χ z, ⟨continuousOn_finsetSum _ fun χ _ =>
    continuousOn_const.mul (hM χ).1, fun x hx y hy => ?_⟩, fun x hx => (hc x hx).symm⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun χ _ => by rw [(hM χ).2 x hx y hy, mul_add]

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
