import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.UniqueRepresentative

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open Topology Filter
noncomputable section
variable {l : ℕ} [Fact l.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem mem_normalisedAuts {e0 e1 : Multiplicative ℤ_[l] →* F} {lam : F → ℤ_[l]} {he0 : Continuous e0}
    {he1 : Continuous e1} {hl : IsHom l ⊤ lam} {q : ScalarAutGroup l F} :
    q ∈ normalisedAuts e0 e1 lam he0 he1 hl ↔ (q.1.1 (e0 (Multiplicative.ofAdd 1)) = e0 (Multiplicative.ofAdd (q.1.2 : ℤ_[l])) ∧
      ∃ g : F, lam g = 0 ∧ q.1.1 (e1 (Multiplicative.ofAdd 1)) = g * e1 (Multiplicative.ofAdd (q.1.2 : ℤ_[l])) * g⁻¹) :=
  Iff.rfl

theorem eventually_conj_mod_open_normal {G : Type} [Group G] [TopologicalSpace G] (ρ : G → MulAut F) (ρ₁ : G → ScalarAutGroup l F)
    (h3 : ∀ (σ₀ : G) (N : Subgroup F), N.Normal → IsOpen (N : Set F) →
      ∀ᶠ σ : G in 𝓝 σ₀, ∃ u : F, ∀ y : F, ρ σ y * (u * ρ σ₀ y * u⁻¹)⁻¹ ∈ N)
    (hin : ∀ σ, ∃ h : F, ∀ y : F, (ρ₁ σ).1.1 y = h * ρ σ y * h⁻¹) (σ₀ : G) (N : Subgroup F)
    (hN : N.Normal) (hNo : IsOpen (N : Set F)) :
    ∀ᶠ σ : G in 𝓝 σ₀, ∃ w : F, ∀ y : F, (ρ₁ σ).1.1 y * (w * (ρ₁ σ₀).1.1 y * w⁻¹)⁻¹ ∈ N := by
  obtain ⟨h₀, hh₀⟩ := hin σ₀
  filter_upwards [h3 σ₀ N hN hNo] with σ hσ
  obtain ⟨u, hu⟩ := hσ
  obtain ⟨h, hh⟩ := hin σ
  refine ⟨h * u * h₀⁻¹, fun y => ?_⟩
  have := hN.conj_mem _ (hu y) h
  rw [hh, hh₀]
  convert this using 1
  group

theorem eq_one_of_mem_all_open_normal {x : F} (hx : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → x ∈ N) : x = 1 := by
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
  exact hH (hx (H.toOpenSubgroup : Subgroup F) H.isNormal' H.toOpenSubgroup.isOpen') rfl

theorem continuous_normalised_basis_action {r : ℕ} {b : Fin (r + 2) → F} (hF : Fre l b)
    (e0 e1 : Multiplicative ℤ_[l] →* F) (he0 : Continuous e0) (he1 : Continuous e1)
    (h01 : e0 (Multiplicative.ofAdd 1) = b 0) (h11 : e1 (Multiplicative.ofAdd 1) = b 1)
    {lam : F → ℤ_[l]} (hl : IsHom l ⊤ lam) (hl0 : lam (b 0) = 1) (hl1 : lam (b 1) = 0)
    {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[l]ˣ) (hχ : Continuous χ)
    (ρ : G → MulAut F) (ρ₁ : G → ScalarAutGroup l F) (hρ : IsCuspScalingOuterAction l χ b ρ)
    (hρ₁ : ∀ σ, ρ₁ σ ∈ normalisedAuts e0 e1 lam he0 he1 hl ∧ (ρ₁ σ).1.2 = χ σ ∧
      ∃ h : F, ∀ y : F, (ρ₁ σ).1.1 y = h * ρ σ y * h⁻¹) :
    Continuous fun σ : G => fun c : Fin (r + 2) => (ρ₁ σ).1.1 (b c) := by
  choose Γ hΓ0 hΓ1 using fun σ => (mem_normalisedAuts.1 (hρ₁ σ).1).2
  have hval : Continuous fun σ => ((χ σ : ℤ_[l]ˣ) : ℤ_[l]) := Units.continuous_val.comp hχ
  have hsc : ∀ σ, ((ρ₁ σ).1.2 : ℤ_[l]) = χ σ := fun σ => by rw [(hρ₁ σ).2.1]
  rw [continuous_iff_continuousAt]
  intro σ₀
  apply tendsto_nhds_of_unique_mapClusterPt
  intro v hv
  obtain ⟨U, hU, hUv⟩ := mapClusterPt_iff_ultrafilter.1 hv
  obtain ⟨g, -, hg⟩ := isCompact_iff_ultrafilter_le_nhds.1 isCompact_univ (U.map Γ) (by simp)
  have hgt : Tendsto Γ U (𝓝 g) := hg
  have hσ : Tendsto (fun σ => σ) U (𝓝 σ₀) := hU
  have hv0 : v 0 = (ρ₁ σ₀).1.1 (b 0) := by
    have t1 : Tendsto (fun σ => (ρ₁ σ).1.1 (b 0)) U (𝓝 (v 0)) := ((continuous_apply 0).tendsto v).comp hUv
    have e : ∀ σ, (ρ₁ σ).1.1 (b 0) = e0 (Multiplicative.ofAdd ((χ σ : ℤ_[l]ˣ) : ℤ_[l])) := fun σ => by
      rw [← h01, (mem_normalisedAuts.1 (hρ₁ σ).1).1, hsc]
    have t2 : Tendsto (fun σ => (ρ₁ σ).1.1 (b 0)) U (𝓝 ((ρ₁ σ₀).1.1 (b 0))) := by
      simp only [e]
      exact ((he0.comp (continuous_ofAdd.comp hval)).tendsto σ₀).comp hσ
    exact tendsto_nhds_unique t1 t2
  have hv1 : v 1 = g * e1 (Multiplicative.ofAdd ((χ σ₀ : ℤ_[l]ˣ) : ℤ_[l])) * g⁻¹ := by
    have t1 : Tendsto (fun σ => (ρ₁ σ).1.1 (b 1)) U (𝓝 (v 1)) := ((continuous_apply 1).tendsto v).comp hUv
    have e : ∀ σ, (ρ₁ σ).1.1 (b 1) = Γ σ * e1 (Multiplicative.ofAdd ((χ σ : ℤ_[l]ˣ) : ℤ_[l])) * (Γ σ)⁻¹ :=
      fun σ => by rw [← h11, hΓ1 σ, hsc]
    have t2 : Tendsto (fun σ => (ρ₁ σ).1.1 (b 1)) U
        (𝓝 (g * e1 (Multiplicative.ofAdd ((χ σ₀ : ℤ_[l]ˣ) : ℤ_[l])) * g⁻¹)) := by
      simp only [e]
      exact (hgt.mul (((he1.comp (continuous_ofAdd.comp hval)).tendsto σ₀).comp hσ)).mul hgt.inv
    exact tendsto_nhds_unique t1 t2
  have hlg : lam g = 0 := by
    have t1 : Tendsto (fun σ => lam (Γ σ)) U (𝓝 (lam g)) := ((isHom_top_continuous hl).tendsto g).comp hgt
    have t2 : Tendsto (fun σ => lam (Γ σ)) U (𝓝 0) := by simp only [hΓ0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique t1 t2
  have hC : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      ∃ w : F, ∀ c, v c * (w * (ρ₁ σ₀).1.1 (b c) * w⁻¹)⁻¹ ∈ N := by
    intro N hN hNo
    have hS : IsOpen {x : Fin (r + 2) → F | ∀ c, v c * (x c)⁻¹ ∈ N} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun c => hNo.preimage (continuous_const.mul (continuous_apply c).inv)
    have hSv : ∀ᶠ σ in (U : Filter G), ∀ c, v c * ((ρ₁ σ).1.1 (b c))⁻¹ ∈ N :=
      hUv.eventually (hS.mem_nhds fun c => by rw [mul_inv_cancel]; exact N.one_mem)
    have hA : ∀ᶠ σ in (U : Filter G), ∃ w : F, ∀ y : F, (ρ₁ σ).1.1 y * (w * (ρ₁ σ₀).1.1 y * w⁻¹)⁻¹ ∈ N :=
      hU (eventually_conj_mod_open_normal ρ ρ₁ hρ.2.2.1 (fun σ => (hρ₁ σ).2.2) σ₀ N hN hNo)
    obtain ⟨σ, hσS, w, hw⟩ := (hSv.and hA).exists
    refine ⟨w, fun c => ?_⟩
    have e : v c * (w * (ρ₁ σ₀).1.1 (b c) * w⁻¹)⁻¹ = v c * ((ρ₁ σ).1.1 (b c))⁻¹ *
        ((ρ₁ σ).1.1 (b c) * (w * (ρ₁ σ₀).1.1 (b c) * w⁻¹)⁻¹) := by group
    rw [e]; exact N.mul_mem (hσS c) (hw (b c))
  let ι := {N : Subgroup F // N.Normal ∧ IsOpen (N : Set F)}
  let C : ι → Set F := fun N => {w | ∀ c, v c * (w * (ρ₁ σ₀).1.1 (b c) * w⁻¹)⁻¹ ∈ N.1}
  have hCcl : ∀ N : ι, IsClosed (C N) := fun N => by
    simp only [C, Set.setOf_forall]
    exact isClosed_iInter fun c => (Subgroup.isClosed_of_isOpen N.1 N.2.2).preimage
      (continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_id.inv).inv)
  have hne : Nonempty ι := ⟨⟨⊤, inferInstance, by rw [Subgroup.coe_top]; exact isOpen_univ⟩⟩
  have hdir : Directed (· ⊇ ·) C := fun N N' => by
    haveI := N.2.1
    haveI := N'.2.1
    refine ⟨⟨N.1 ⊓ N'.1, inferInstance, by rw [Subgroup.coe_inf]; exact N.2.2.inter N'.2.2⟩,
      fun w hw c => (Subgroup.mem_inf.1 (hw c)).1, fun w hw c => (Subgroup.mem_inf.1 (hw c)).2⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
    (fun N => hC N.1 N.2.1 N.2.2) (fun N => (hCcl N).isCompact) hCcl
  have hvc : ∀ c, v c = w * (ρ₁ σ₀).1.1 (b c) * w⁻¹ := fun c =>
    mul_inv_eq_one.1 (eq_one_of_mem_all_open_normal fun N hN hNo => Set.mem_iInter.1 hw ⟨N, hN, hNo⟩ c)
  have hsc0 := scalarAut_actsByScalarOnHoms (ρ₁ σ₀)
  rw [hsc σ₀] at hsc0
  have hw1 := inner_eq_one_of_normalised hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 (ρ₁ σ₀).1.1 (χ σ₀) hsc0 (Γ σ₀) g w
    (hΓ0 σ₀) hlg (by rw [← h11, hΓ1 σ₀, hsc]) (by rw [← hvc 0, hv0]) (by rw [← hvc 1, hv1])
  funext c
  rw [hvc c, hw1]; group

end
end AbsoluteGrothendieck.GenusZeroProLGluing
