import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.PolynomialFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.DivisibleElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FreeGroupOuterActions

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
open AbsoluteGrothendieck.GenusZeroProLGluing
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def IsTameSubgroup (χ : G →* ℤ_[l]ˣ) (I : Subgroup G) : Prop := (∀ τ ∈ I, χ τ = 1) ∧ ∃ (φ : G) (q : ℕ), 2 ≤ q ∧
  (χ φ : ℤ_[l]) = q ∧ (∀ τ ∈ I, φ * τ * φ⁻¹ ∈ I) ∧
  ∀ c : G → ℤ_[l], IsHom l I c → ∀ τ ∈ I, c (φ * τ * φ⁻¹) = q * c τ

theorem exists_continuous_lift_outerAction (hsep : Sep_Cut l) {b : Fin 2 → F} (hF : Fre l b) {χ : G →* ℤ_[l]ˣ} (hχ : Continuous χ) :
    ∃ B : Subgroup (ScalarAutGroup l F), (∀ q ∈ B, ∀ q' ∈ B, wS l F q = wS l F q' → co_Sim q.1.1 q'.1.1 → q = q') ∧
      (∀ q ∈ B, wS l F q = 1 → q ∈ polyFixingSubgroup l F 2) ∧ ∀ ρ : G → MulAut F, IsCuspScalingOuterAction l χ b ρ → ∃ ρ₁ : G →* ScalarAutGroup l F,
      (∀ σ : G, ρ₁ σ ∈ B ∧ wS l F (ρ₁ σ) = χ σ ∧ co_Sim (ρ₁ σ).1.1 (ρ σ)) ∧
      Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2 := by
  obtain ⟨e0, he0, h01⟩ := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.proPPadicPowers_holds l F (b 0) hF.1
  obtain ⟨e1, he1, h11⟩ := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.proPPadicPowers_holds l F (b 1) hF.1
  obtain ⟨lam, hl, hlb⟩ := exists_isHom_basis_values hF (fun i => if i = 0 then 1 else 0)
  have hl0 : lam (b 0) = 1 := by rw [hlb]; simp
  have hl1 : lam (b 1) = 0 := by rw [hlb]; simp
  have uq : ∀ q ∈ normalisedAuts e0 e1 lam he0 he1 hl, ∀ q' ∈ normalisedAuts e0 e1 lam he0 he1 hl, wS l F q = wS l F q' →
      co_Sim q.1.1 q'.1.1 → q = q' := by
    rintro q hq q' hq' h1 ⟨h, e⟩
    refine mul_inv_eq_one.1 (B_uniq (r := 0) hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 _
      (Subgroup.mul_mem _ hq (Subgroup.inv_mem _ hq')) ?_ ⟨h, fun y => ?_⟩)
    · show wS l F (q * q'⁻¹) = 1
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    · show q.1.1 (q'.1.1⁻¹ y) = _
      rw [e, MulAut.apply_inv_self]
  refine ⟨normalisedAuts e0 e1 lam he0 he1 hl, uq, fun q hq hq2 => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨hq0, g, hg, hq1⟩ := hq
    have h2 : q.1.2 = 1 := hq2
    rw [h2, Units.val_one, h01] at hq0
    rw [h2, Units.val_one, h11] at hq1
    exact mem_filtration_two_of_normalised hsep hF hl hl0 hl1 q hq2 hq0 hg hq1
  · choose q h1 h2 h3 using fun σ : G =>
      exists_normalised_representative (r := 0) hF e0 e1 he0 he1 h01 h11 hl hl0 (ρ σ) (χ σ) (hρ.1 σ) (hρ.2.2.2 σ)
    have h2' : ∀ σ, wS l F (q σ) = χ σ := h2
    refine ⟨MonoidHom.mk' q fun σ τ => ?_, fun σ => ⟨h1 σ, h2 σ, h3 σ⟩, continuous_action_of_basis hF q
      (continuous_normalised_basis_action (r := 0) hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 χ hχ ρ q hρ fun σ => ⟨h1 σ, h2 σ, h3 σ⟩)⟩
    refine uq _ (h1 _) _ (Subgroup.mul_mem _ (h1 σ) (h1 τ)) (by rw [map_mul, h2', h2', h2', map_mul]) ?_
    exact co_trans (h3 _) (co_symm (co_trans (co_mul (h3 σ) (h3 τ)) (hρ.2.1 σ τ)))

theorem tameSubgroup_le_ker_of_filtration (hsep : Sep_Cut l) {b : Fin 2 → F} (hF : Fre l b) {χ : G →* ℤ_[l]ˣ} {ρ₁ : G →* ScalarAutGroup l F}
    (hw : ∀ σ : G, wS l F (ρ₁ σ) = χ σ) (h2 : ∀ σ : G, χ σ = 1 → ρ₁ σ ∈ polyFixingSubgroup l F 2)
    (hc : Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2) {I : Subgroup G} (hI : IsTameSubgroup χ I) : I ≤ ρ₁.ker := by
  have hJ := filtration_polyFiltrationGradedCoord hsep hF
  obtain ⟨h1, φ, q, hq, hφ, hn, ht⟩ := hI
  have key : ∀ m : ℕ, 2 ≤ m → ∀ τ ∈ I, ρ₁ τ ∈ polyFixingSubgroup l F m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact fun τ hτ => h2 τ (h1 τ hτ)
    | succ m hm ih =>
      intro τ hτ
      have hm1 : 1 ≤ m := by omega
      refine ((hJ.2.2.2 m hm1).1 _).2 ⟨ih τ hτ, fun i => ?_⟩
      have hH : IsHom l I fun σ => polyFiltrationGradedCoord m i (ρ₁ σ) :=
        ⟨((((pol_succ_iff_rightDiff.1 i.1.2).1.comp (hc.comp (f := fun s : G => (s, i.2))
          (continuous_id.prodMk continuous_const)))).sub continuous_const).continuousOn, fun x hx y hy => by
          simp only [map_mul]
          exact (hJ.2.2.2 m hm1).2.1 i _ (ih x hx) _ (ih y hy)⟩
      have e := ht _ hH τ hτ
      simp only [map_mul, map_inv] at e
      rw [(hJ.2.2.2 m hm1).2.2 i _ _ (ih τ hτ), hw, hφ] at e
      have hne : (q : ℤ_[l]) ^ m ≠ q := by
        have : q ^ 1 < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [pow_one] at this
        exact_mod_cast this.ne'
      by_contra h0
      exact hne (mul_right_cancel₀ h0 e)
  exact fun τ hτ => hJ.2.2.1 _ fun m hm => co_anti hJ hm (Nat.le_succ m) (key (m + 1) (by omega) τ hτ)

theorem outerAction_trivial_on_tameSubgroup (hsep : Sep_Cut l) {b : Fin 2 → F} (hF : Fre l b) {χ : G →* ℤ_[l]ˣ} (hχ : Continuous χ)
    {ρ : G → MulAut F} (hρ : IsCuspScalingOuterAction l χ b ρ) {I : Subgroup G} (hI : IsTameSubgroup χ I) {τ : G} (hτ : τ ∈ I) :
    co_Sim (ρ τ) 1 := by
  obtain ⟨B, -, h2, h3⟩ := exists_continuous_lift_outerAction hsep hF hχ
  obtain ⟨ρ₁, h₁, c₁⟩ := h3 ρ hρ
  have h := tameSubgroup_le_ker_of_filtration hsep hF (fun σ => (h₁ σ).2.1) (fun σ h => h2 _ (h₁ σ).1 ((h₁ σ).2.1.trans h)) c₁ hI hτ
  have h4 := (h₁ τ).2.2
  rw [MonoidHom.mem_ker.1 h] at h4
  exact co_symm h4

theorem outerAction_eq_of_eq_on_decomposition [CompactSpace G] [T2Space G] (hsep : Sep_Cut l) {b : Fin 2 → F} (hF : Fre l b) {χ : G →* ℤ_[l]ˣ}
    (hχ : Continuous χ) {ρ ρ' : G → MulAut F} (hρ : IsCuspScalingOuterAction l χ b ρ) (hρ' : IsCuspScalingOuterAction l χ b ρ') {D H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hw : ∀ t ∈ H, (l : ℤ_[l]) ∣ (χ t : ℤ_[l]) - 1)
    (hO : ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → (∀ I : Subgroup G, IsTameSubgroup χ I → I ≤ N) →
      (∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) → N ≤ V → ∃ a : ℕ, V.relIndex H = l ^ a) → D ⊔ N = ⊤)
    (hD : ∀ σ ∈ D, co_Sim (ρ σ) (ρ' σ)) (σ : G) : co_Sim (ρ σ) (ρ' σ) := by
  obtain ⟨B, uq, h2, h3⟩ := exists_continuous_lift_outerAction hsep hF hχ
  obtain ⟨ρ₁, h₁, c₁⟩ := h3 ρ hρ
  obtain ⟨ρ₂, h₂, c₂⟩ := h3 ρ' hρ'
  have cl : ∀ ρ₁ : G →* ScalarAutGroup l F, (∀ σ : G, wS l F (ρ₁ σ) = χ σ) →
      (Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2) → IsClosed (ρ₁.ker : Set G) := fun ρ₁ hw hc => by
    have e : (ρ₁.ker : Set G) = {σ | χ σ = 1} ∩ ⋂ y : F, {σ | (ρ₁ σ).1.1 y = y} := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun h => ⟨by show χ σ = 1; rw [← hw, h, map_one], fun y => by show _ = _; rw [h]; rfl⟩, fun h =>
        Subtype.ext (Prod.ext (MulEquiv.ext h.2) ((hw σ).trans h.1))⟩
    rw [e]
    exact (isClosed_eq hχ continuous_const).inter (isClosed_iInter fun y => isClosed_eq
      (hc.comp (f := fun s : G => (s, y)) (continuous_id.prodMk continuous_const)) continuous_const)
  have h := hO (ρ₁.ker ⊓ ρ₂.ker) inferInstance
    ((cl ρ₁ (fun σ => (h₁ σ).2.1) c₁).inter (cl ρ₂ (fun σ => (h₂ σ).2.1) c₂))
    (fun I hI => le_inf
      (tameSubgroup_le_ker_of_filtration hsep hF (fun σ => (h₁ σ).2.1) (fun σ h => h2 _ (h₁ σ).1 ((h₁ σ).2.1.trans h)) c₁ hI)
      (tameSubgroup_le_ker_of_filtration hsep hF (fun σ => (h₂ σ).2.1) (fun σ h => h2 _ (h₂ σ).1 ((h₂ σ).2.1.trans h)) c₂ hI))
    (relIndex_eq_prime_pow_of_ker_inf_ker_le (filtration_polyFiltrationGradedCoord hsep hF) ρ₁ ρ₂ hH (fun t ht => by rw [(h₁ t).2.1]; exact hw t ht)
      fun t ht => by rw [(h₂ t).2.1]; exact hw t ht)
  have hle : D ⊔ ρ₁.ker ⊓ ρ₂.ker ≤ ρ₁.eqLocus ρ₂ := sup_le
    (fun σ hσ => uq _ (h₁ σ).1 _ (h₂ σ).1 ((h₁ σ).2.1.trans (h₂ σ).2.1.symm)
      (co_trans (h₁ σ).2.2 (co_trans (hD σ hσ) (co_symm (h₂ σ).2.2))))
    fun σ hσ => (MonoidHom.mem_ker.1 hσ.1).trans (MonoidHom.mem_ker.1 hσ.2).symm
  have e : ρ₁ σ = ρ₂ σ := hle (h ▸ Subgroup.mem_top σ)
  exact co_trans (co_symm (h₁ σ).2.2) (e ▸ (h₂ σ).2.2)

end AbsoluteGrothendieck.ThricePuncturedLine
