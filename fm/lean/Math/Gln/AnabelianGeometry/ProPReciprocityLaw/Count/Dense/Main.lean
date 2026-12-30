import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Blocks
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Remez
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Vertices

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open Filter Matrix Family

theorem Dense.isDenseOn (hT : TateFacts) {l g a r n : ℕ} [Fact l.Prime] {κ : ℂ ≃+* ℂ_[l]} {Ω : Mat g ℂ}
    {A : Mat a ℂ} {M : Monodromy l Ω n} {τ : ℂ ≃+* ℂ} {U V : Type} [Finite U] [DecidableEq U] [Finite V]
    {R : U → Summand Ω r} {i : U → Fin (n + 1)} {W : V → Summand A r} {e : V → U}
    {ψ : Matrix (Fin (g + g)) (Fin (a + a)) ℤ} (hl : l ≠ 2) (hr : 2 ≤ r) (hA : IsVarietyOver ∅ A)
    (he : e.Injective) (hconst : M.IsConstantOn τ A ψ) (hW : AreIndependent κ τ W fun v => i (e v))
    (hblock : ∀ v (γ : Mat (g + g) ℤ_[l]) (δ : Mat (a + a) ℤ_[l]),
      γ * ψ.map (Int.cast : ℤ → ℤ_[l]) = ψ.map (Int.cast : ℤ → ℤ_[l]) * δ →
        (R (e v)).block κ γ = (W v).block κ δ)
    (hmove : ∀ u ∉ Set.range e, ∀ T : Module.End ℂ_[l] (Mat r ℂ_[l]), (∀ X, (T X).trace = 0) →
      ∃ Θ : ℕ, ∀ᶠ j in M.filter, IsCombination (fun u γ => (R u).block κ (γ (i u)).val) (M.group j)
        (Set.range e)ᶜ u T (M.scale j ^ Θ)) : M.IsDenseOn κ R i := by
  have := uniformContinuousConstSMul l
  have := normSMulClass l
  have := Fintype.ofFinite U
  have hs : Tendsto (fun j => (M.scale j : ℝ)) M.filter atTop :=
    tendsto_natCast_atTop_atTop.comp M.tendsto_scale
  obtain ⟨Γ, hΓ, hmem⟩ : ∃ Γ, (∀ᶠ j in M.filter, M.group j ≤ Γ) ∧
      ∀ u, ∀ γ ∈ Γ, (γ (i u)).val ∈ congruent (R u) κ :=
    ⟨⨅ u, (congruent (R u) κ).units.comap (Pi.evalMonoidHom _ (i u)),
      (eventually_all.2 fun u => eventually_mem_congruent (R u) κ M (i u)).mono fun j h =>
        le_iInf fun u γ hγ => ⟨h u γ hγ, h u _ (inv_mem hγ)⟩,
      fun u γ h => (Subgroup.mem_iInf.1 h u).1⟩
  let ρ (u : U) : Γ →* Mat r ℂ_[l] := (blockHom (R u) κ).comp
    ⟨⟨fun γ => ⟨_, hmem u γ γ.2⟩, rfl⟩, fun _ _ => rfl⟩
  have hρ (u : U) : IsCongruence l (ρ u) := isCongruence_blockHom _ _ hl _
  have htop : tangent l ρ (fun j => (M.group j).subgroupOf Γ) hs = ⊤ := by
    choose N hN ht using fun v => exists_hom_congruent (W v) κ hT hl hA τ (i (e v))
    obtain ⟨H, hH, hsub⟩ := exists_subgroup_subset (inter_mem hconst (iInter_mem.2 hN))
    choose t ht using fun v => ht v H fun σ h => Set.mem_iInter.1 (hsub h).2 v
    have hπ (v : V) (σ : H) : shift τ (i (e v)) ((W v).rep κ) σ = blockHom (W v) κ (t v σ) :=
      congrArg ((W v).block κ) (ht v σ)
    refine tangent_eq_top hs hρ hr hH (fun v => ⟨_, isCongruence_blockHom _ _ hl (t v), hπ v⟩) hW.1 hW.2 he
      (fun σ hσ => (hsub hσ).1.imp fun Θ h => ?_) fun u hu =>
      single_mem_tangent hs hρ (J := (Set.range e)ᶜ) hu (fun T h => (hmove u hu T h).imp fun Θ h => ?_) hr
    · filter_upwards [h, hΓ] with j ⟨m, hm, hms, γ, hγ, h⟩ hj
      refine ⟨m, hm, mod_cast hms, ⟨γ, hj hγ⟩, hγ, fun v => (hblock v _ _ (h _)).trans ?_⟩
      rw [hπ v ⟨σ, hσ⟩, ht v ⟨σ, hσ⟩]
      exact (blockHom (W v) κ).map_pow _ m
    · filter_upwards [h, hΓ] with j ⟨k, c, γ, hγ, h⟩ hj
      exact ⟨k, c, fun x => ⟨γ x, hj (hγ x).1⟩, hγ, h⟩
  obtain ⟨Θ, hΘ⟩ := exists_norm_coeff_le hl hρ htop
  refine ⟨Θ, fun N m D hm hD => (hΘ N m hm).mono fun j hj Q hQ μ => ?_⟩
  obtain ⟨γ, h⟩ := hj ((M.powers m j).subgroupOf Γ)
    (fun γ h => Subgroup.mem_subgroupOf.2 (Subgroup.subset_closure ⟨γ, h, rfl⟩)) Q D hQ hD μ
  exact ⟨γ, h⟩

theorem denseOfConstant (h : TateFacts) : DenseOfConstant := by
  classical
  intro l _ κ g r n Ω M τ V _ R i hl hr hΩ hconst hR
  exact Dense.isDenseOn h hl hr hΩ Function.injective_id hconst hR
    (fun v γ δ e => congrArg _ (by simpa using e)) fun u hu => (hu ⟨u, rfl⟩).elim

theorem denseOfLarge (h : TateFacts) : DenseOfLarge := by
  classical
  intro l _ κ g a b r n d e Ω A B P M τ V _ W i R hl hr hA hconst hW ⟨I, hI, hlarge⟩
  have hblock (v : V) (γ : Mat (g + g) ℤ_[l]) (δ : Mat (a + a) ℤ_[l])
      (e : γ * P.inl.map (Int.cast : ℤ → ℤ_[l]) = P.inl.map (Int.cast : ℤ → ℤ_[l]) * δ) :
      (P.left (W v)).block κ γ = (W v).block κ δ := by
    rw [Summand.block_push, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← map_intCast_mul, P.fst_mul_inl]
    simp
  refine ⟨I, hI, Dense.isDenseOn h hl hr hA Sum.inl_injective hconst hW hblock ?_⟩
  rintro (v | u) hu T hT
  · exact (hu ⟨v, rfl⟩).elim
  refine (hlarge u u.2 T hT).imp fun Θ h => h.mono fun j ⟨t, c, γ, hγ, hsum⟩ =>
    ⟨t, c, γ, fun x => ⟨(hγ x).1, (hγ x).2.1, fun _ hv => ?_⟩, ?_⟩
  · obtain ⟨v, rfl⟩ := not_not.1 hv
    exact (hblock v _ 1 (by rw [(hγ x).2.2, Matrix.mul_one])).trans ((W v).block_one κ)
  · rintro (v | v) hv X hX
    · exact (hv ⟨v, rfl⟩).elim
    · simpa only [Sum.elim_inr, Summand.block_push, Sum.inr.injEq, Subtype.ext_iff] using hsum v v.2 X hX

end MainClauses.AnabelianReciprocity.ProP.Count
