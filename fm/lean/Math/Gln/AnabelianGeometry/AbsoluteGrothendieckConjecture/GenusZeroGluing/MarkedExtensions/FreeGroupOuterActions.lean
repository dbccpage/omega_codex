import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.Devissage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup

namespace AbsoluteGrothendieck.GenusZeroProLGluing
variable {F : Type} [Group F]

def co_Sim (β β' : MulAut F) : Prop := ∃ h : F, ∀ y : F, β y = h * β' y * h⁻¹

theorem co_refl (β : MulAut F) : co_Sim β β := ⟨1, fun y => by simp⟩
theorem co_symm {β β' : MulAut F} (h : co_Sim β β') : co_Sim β' β := by
  obtain ⟨h, e⟩ := h
  exact ⟨h⁻¹, fun y => by rw [e]; group⟩
theorem co_trans {β β' β'' : MulAut F} (h : co_Sim β β') (h' : co_Sim β' β'') : co_Sim β β'' := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  exact ⟨h * h', fun y => by rw [e, e']; group⟩
theorem co_mul {a a' b b' : MulAut F} (h : co_Sim a a') (h' : co_Sim b b') : co_Sim (a * b) (a' * b') := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  exact ⟨h * a' h', fun y => by
    rw [MulAut.mul_apply, MulAut.mul_apply, e, e', map_mul, map_mul, map_inv]; group⟩

variable (l : ℕ) [Fact l.Prime]

theorem freeGroupLocalToGlobal_of_filtration (hFil : ScalarAutFiltration l) (hBel : Bel_Cut l) : FreeGroupLocalToGlobal l := by
  intro G _ _ _ χ F _ _ _ _ _ _ r b ρ ρ' G' 𝒟 hχ hF hρ hρ' hcov hloc
  obtain ⟨J, I, φ, hJ, hφ⟩ := hFil F (r + 2) b hF
  obtain ⟨B, hB1, hB2, hB3⟩ := hBel F r b hF
  obtain ⟨hC1, hC2⟩ := co_core l G χ (ScalarAutGroup l F) (wS l F) J I φ hJ
  have uq : ∀ q ∈ B, ∀ q' ∈ B, wS l F q = wS l F q' → co_Sim q.1.1 q'.1.1 → q = q' := by
    rintro q hq q' hq' h1 ⟨h, e⟩
    refine mul_inv_eq_one.1 (hB2 _ (B.mul_mem hq (B.inv_mem hq')) ?_ ⟨h, fun y => ?_⟩)
    · show wS l F (q * q'⁻¹) = 1
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    · show q.1.1 (q'.1.1⁻¹ y) = _
      rw [e, MulAut.apply_inv_self]
  have lift : ∀ ρ : G → MulAut F, IsCuspScalingOuterAction l χ b ρ → ∃ ρ₁ : G →* ScalarAutGroup l F,
      (∀ σ : G, ρ₁ σ ∈ B ∧ wS l F (ρ₁ σ) = χ σ ∧ co_Sim (ρ₁ σ).1.1 (ρ σ)) ∧
      Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2 := by
    intro ρ hρ
    choose q h1 h2 h3 using fun σ : G => hB1 (ρ σ) (χ σ) (hρ.1 σ) (hρ.2.2.2 σ)
    have h2' : ∀ σ, wS l F (q σ) = χ σ := h2
    refine ⟨MonoidHom.mk' q fun σ τ => ?_, fun σ => ⟨h1 σ, h2 σ, h3 σ⟩,
      hB3 G χ ρ q hχ hρ fun σ => ⟨h1 σ, h2 σ, h3 σ⟩⟩
    refine uq _ (h1 _) _ (B.mul_mem (h1 σ) (h1 τ)) (by rw [map_mul, h2', h2', h2', map_mul]) ?_
    exact co_trans (h3 _) (co_symm (co_trans (co_mul (h3 σ) (h3 τ)) (hρ.2.1 σ τ)))
  obtain ⟨ρ₁, h₁, c₁⟩ := lift ρ hρ
  obtain ⟨ρ₂, h₂, c₂⟩ := lift ρ' hρ'
  have la : ∀ (D : Subgroup G) (a : MulAut F), A1 b a → Cnj D a ρ ρ' → ∃ q : ScalarAutGroup l F, wS l F q = 1 ∧
      co_Sim q.1.1 a ∧ ∀ σ ∈ D, ρ₁ σ * q = q * ρ₂ σ := by
    intro D a ha hc
    obtain ⟨q, hq, h1, h2⟩ := hB1 a 1 ha.1 fun c => by
      obtain ⟨g, hg⟩ := isConj_iff.1 (ha.2 c)
      obtain ⟨e, he, he1⟩ := AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l F (b c) hF.1
      exact ⟨g, e, he, he1, by rw [hg, Units.val_one, he1]⟩
    have h1' : wS l F q = 1 := h1
    refine ⟨q, h1, h2, fun σ hσ => uq _ (B.mul_mem (h₁ σ).1 hq) _ (B.mul_mem hq (h₂ σ).1) ?_ ?_⟩
    · rw [map_mul, map_mul, h1', (h₁ σ).2.1, (h₂ σ).2.1, mul_one, one_mul]
    · have h3 : co_Sim (ρ σ * a) (a * ρ' σ) := hc σ hσ
      exact co_trans (co_mul (h₁ σ).2.2 h2) (co_trans h3 (co_symm (co_mul h2 (h₂ σ).2.2)))
  intro D hD a ha hc
  obtain ⟨q, hq1, hq2, hq3⟩ := la D a ha hc
  constructor
  · have hE : ρ₁ = (MulAut.conj q).toMonoidHom.comp ρ₂ := by
      refine hC2 ρ₁ _ G' 𝒟 hχ (fun σ => (h₁ σ).2.1) (fun σ => ?_) (fun m i => hφ G _ (fun y => ?_) m i) hcov
        (fun D' hD' => ?_) ⟨D, hD, fun σ hσ => ?_⟩
      · show wS l F (q * ρ₂ σ * q⁻¹) = _
        rw [map_mul, map_mul, map_inv, hq1, (h₂ σ).2.1, one_mul, inv_one, mul_one]
      · have e : (fun s : G => (ρ₁ s * (((MulAut.conj q).toMonoidHom.comp ρ₂) s)⁻¹).1.1 y) =
            fun s : G => (ρ₁ s).1.1 (q.1.1 ((ρ₂ s⁻¹).1.1 (q.1.1⁻¹ y))) := by
          funext s
          rw [← map_inv]
          rfl
        rw [e]
        have c3 : Continuous fun s : G => (ρ₂ s⁻¹).1.1 (q.1.1⁻¹ y) :=
          c₂.comp (f := fun s : G => (s⁻¹, q.1.1⁻¹ y)) (continuous_inv.prodMk continuous_const)
        exact c₁.comp (f := fun s : G => (s, q.1.1 ((ρ₂ s⁻¹).1.1 (q.1.1⁻¹ y))))
          (continuous_id.prodMk (q.2.1.comp c3))
      · obtain ⟨a', ha', hc'⟩ := hloc D' hD'
        obtain ⟨q', h1, -, h3⟩ := la D' a' ha' hc'
        refine ⟨q' * q⁻¹, by rw [map_mul, map_inv, h1, hq1, mul_inv_cancel], fun σ hσ => ?_⟩
        show _ = q' * q⁻¹ * (q * ρ₂ σ * q⁻¹)
        rw [← mul_assoc, h3 σ hσ]; group
      · show _ = q * ρ₂ σ * q⁻¹
        rw [← hq3 σ hσ]; group
    intro σ _
    have e : ρ₁ σ * q = q * ρ₂ σ := by
      rw [hE]
      show q * ρ₂ σ * q⁻¹ * q = _
      group
    have e' : (ρ₁ σ).1.1 * q.1.1 = q.1.1 * (ρ₂ σ).1.1 := congrArg (fun s : ScalarAutGroup l F => s.1.1) e
    have h3 : co_Sim (ρ σ * a) (a * ρ' σ) :=
      co_trans (co_symm (co_mul (h₁ σ).2.2 hq2)) (e' ▸ co_mul hq2 (h₂ σ).2.2)
    exact h3
  · intro a' ha' hc'
    obtain ⟨q', h1, h2, h3⟩ := la D a' ha' hc'
    obtain ⟨s, hs, -, hsi⟩ := hcov.2.2 D hD
    have e : q' * q⁻¹ = 1 := hC1 (ρ₁ s) _ (by rw [(h₁ s).2.1]; exact hsi)
      (by rw [map_mul, map_inv, h1, hq1, mul_inv_cancel]) (by
        rw [← mul_assoc, h3 s hs]
        have := hq3 s hs
        calc q' * q⁻¹ * ρ₁ s = q' * q⁻¹ * (ρ₁ s * q) * q⁻¹ := by group
          _ = q' * ρ₂ s * q⁻¹ := by rw [this]; group)
    rw [mul_inv_eq_one.1 e] at h2
    exact co_trans (co_symm h2) hq2

theorem co_ne {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[l]ˣ} {G' : Subgroup G}
    {𝒟 : Set (Subgroup G)} (h : Cov l χ G' 𝒟) : ∃ D : Subgroup G, D ∈ 𝒟 := by
  obtain ⟨_, D, hD, -⟩ := closure_nonempty_iff.1 ⟨1, h.2.1 G'.one_mem⟩
  exact ⟨D, hD⟩

theorem co_n (hNG : FreeGroupLocalToGlobal l) (hFr : Fr_Cut l) : GenusZeroProLTheorem l := by
  intro G _ _ _ χ F _ _ _ _ _ _ n α β x ρ ρ' G' 𝒟 hχ hP hM hρ hρ' hcov hloc
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 + 1 := ⟨n - 3, by have := hM.2.1; omega⟩
  have res : ∀ ρ : G → MulAut F, IsCuspScalingOuterAction l χ x ρ → IsCuspScalingOuterAction l χ (fun i : Fin (r + 2) => x i.castSucc) ρ :=
    fun ρ h => ⟨h.1, h.2.1, h.2.2.1, fun σ c => h.2.2.2 σ _⟩
  have ra : ∀ a : MulAut F, A1 x a → A1 (fun i : Fin (r + 2) => x i.castSucc) a := fun a h => ⟨h.1, fun c => h.2 _⟩
  obtain ⟨D, hD⟩ := co_ne l hcov
  obtain ⟨a, ha, hc⟩ := hloc D hD
  obtain ⟨h1, h2⟩ := hNG G χ F r _ ρ ρ' G' 𝒟 hχ (hFr F (r + 2) α β x hP hM) (res ρ hρ) (res ρ' hρ') hcov
    (fun D hD => (hloc D hD).imp fun a h => ⟨ra a h.1, h.2⟩) D hD a (ra a ha) hc
  exact ⟨a, ha, h1, fun a' ha' hc' => h2 a' (ra a' ha') fun σ _ => hc' σ (Subgroup.mem_top σ)⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
