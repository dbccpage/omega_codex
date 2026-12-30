import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.BoundedIndexSubgroups

namespace PadicSections
namespace B

theorem finite_cocycles_mod_subgroup {F Γ : Type} [Group F] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] (I : Set Γ)
    (hHer : ∀ B : ℕ, ∃ W0 : Subgroup Γ, W0.Normal ∧ IsOpen (W0 : Set Γ) ∧ I ⊆ W0 ∧
      ∀ W : Subgroup Γ, IsOpen (W : Set Γ) → W.index ≤ B → I ⊆ W → W0 ≤ W)
    (α : Γ →* MulAut F) (c : ℕ → Γ → F) (hc : ∀ i, IsCocycle α (c i))
    (hUnr : ∀ σ ∈ I, α σ = 1 ∧ ∀ i, c i σ = 1)
    (V : Subgroup F) [Finite (F ⧸ V)] (hst : ∀ g, ∀ f ∈ V, α g f ∈ V)
    (hop : IsOpen {γ : Γ | ∀ f, f⁻¹ * α γ f ∈ V} ∧ ∀ i, IsOpen {γ : Γ | c i γ ∈ V}) :
    {t : Γ → F ⧸ V | ∃ i, t = fun g => (c i g : F ⧸ V)}.Finite := by
  obtain ⟨W0, -, hW0o, -, hW0⟩ := hHer (Nat.card ((F ⧸ V) × (F ⧸ V → F ⧸ V)))
  have hle : ∀ i, W0 ≤ CocycleTrivialModSubgroup α (c i) (hc i) V := by
    intro i
    apply hW0
    · have e : (CocycleTrivialModSubgroup α (c i) (hc i) V : Set Γ) =
          {γ : Γ | c i γ ∈ V} ∩ {γ : Γ | ∀ f, f⁻¹ * α γ f ∈ V} := rfl
      rw [e]; exact (hop.2 i).inter hop.1
    · exact index_cocycleTrivialModSubgroup_le α (c i) (hc i) V hst
    · intro σ hσ
      obtain ⟨h1, h2⟩ := hUnr σ hσ
      refine ⟨by rw [h2 i]; exact V.one_mem, fun f => ?_⟩
      simp [dev, h1]
  have : Finite (Γ ⧸ W0) := Subgroup.quotient_finite_of_isOpen W0 hW0o
  have hfr : (Set.range (fun T : Γ ⧸ W0 → F ⧸ V => fun g : Γ => T (QuotientGroup.mk g))).Finite :=
    Set.finite_range _
  refine hfr.subset ?_
  rintro t ⟨i, rfl⟩
  refine ⟨fun q => (c i q.out : F ⧸ V), ?_⟩
  funext g
  have hw : ((g : Γ ⧸ W0).out)⁻¹ * g ∈ W0 := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  set o := (g : Γ ⧸ W0).out
  have hK := (hle i hw).1
  have e : g = o * (o⁻¹ * g) := by group
  have key : c i g = c i o * α o (c i (o⁻¹ * g)) := by
    conv_lhs => rw [e]
    exact hc i _ _
  rw [QuotientGroup.eq]
  show (c i o)⁻¹ * c i g ∈ V
  rw [key, inv_mul_cancel_left]
  exact hst _ _ hK

theorem exists_le_not_mem_index_le {G : Type} [Group G] (H : Subgroup G)
    (hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) (N : ℕ) (hN : 0 < N) (hpow : ∀ a : G, a ^ N ∈ H)
    (hfin : H.index ≠ 0) (γ : G) (hγ : γ ∉ H) :
    ∃ H₁ : Subgroup G, H ≤ H₁ ∧ γ ∉ H₁ ∧ H₁.index ≤ N := by
  have hn : H.Normal := ⟨fun n hn g => by
    have e : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
    rw [e]; exact H.mul_mem (hcomm g n) hn⟩
  let _ : CommGroup (G ⧸ H) :=
    { (inferInstance : Group (G ⧸ H)) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with
        | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have e : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
        rw [e]; exact hcomm _ _ }
  have : Finite (G ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp hfin
  have ha : Additive.ofMul (γ : G ⧸ H) ≠ 0 := by
    intro h
    apply hγ
    have h' : (γ : G ⧸ H) = 1 := by simpa using congrArg Additive.toMul h
    exact (QuotientGroup.eq_one_iff γ).mp h'
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr ha
  let θ : G →* ℂ := ψ.toMonoidHom.comp
    ((MulEquiv.multiplicativeAdditive (G ⧸ H)).symm.toMonoidHom.comp (QuotientGroup.mk' H))
  have hθ : ∀ d, θ d = ψ (Additive.ofMul (d : G ⧸ H)) := fun d => rfl
  let θu : G →* ℂˣ := θ.toHomUnits
  have hθu : ∀ d, θu d = 1 ↔ θ d = 1 := fun d => by
    rw [← Units.val_eq_one]; rfl
  refine ⟨θu.ker, fun d hd => ?_, fun h => hψ ?_, ?_⟩
  · rw [MonoidHom.mem_ker, hθu, hθ, (QuotientGroup.eq_one_iff d).mpr hd]
    exact AddChar.map_zero_eq_one ψ
  · rw [MonoidHom.mem_ker, hθu, hθ] at h; exact h
  · rw [Subgroup.index_ker]
    have : NeZero N := ⟨hN.ne'⟩
    have : Finite (((rootsOfUnity N ℂ : Subgroup ℂˣ) : Set ℂˣ)) :=
      (inferInstance : Finite (rootsOfUnity N ℂ))
    have hsub : Set.range θu ⊆ ((rootsOfUnity N ℂ : Subgroup ℂˣ) : Set ℂˣ) := by
      rintro _ ⟨d, rfl⟩
      rw [SetLike.mem_coe, mem_rootsOfUnity, ← map_pow, ← MonoidHom.mem_ker, MonoidHom.mem_ker,
        hθu, hθ, (QuotientGroup.eq_one_iff _).mpr (hpow d)]
      exact AddChar.map_zero_eq_one ψ
    calc Nat.card (Set.range θu) ≤ Nat.card (((rootsOfUnity N ℂ : Subgroup ℂˣ) : Set ℂˣ)) :=
          Nat.card_mono (Set.toFinite _) hsub
      _ = Nat.card (rootsOfUnity N ℂ) := rfl
      _ ≤ N := card_rootsOfUnity ℂ N

end B
end PadicSections
