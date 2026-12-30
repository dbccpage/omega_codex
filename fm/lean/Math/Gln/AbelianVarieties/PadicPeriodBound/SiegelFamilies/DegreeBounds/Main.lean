import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.BaseLift
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.Matrix

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace T
theorem allH_of {P : ∀ {q n g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] (Y : Amb q n g κ), (Fin n ⊕ Bool → Y.A) → ℕ → ℕ → Prop} (hD : DerRow)
    (hP : ∀ {q n g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] (Y : Amb q n g κ) γ m C C', C ≤ C' → P Y γ m C → P Y γ m C')
    (H : AllB fun {K₀ n g} Φ _ _ _ => ∀ M ≠ 0, ∀ (A : Subring (Tot Φ Φ.T → ℂ)) (X : Dat A n g Φ.ι) (a : Bool → A) O, Model Φ Φ.T (IntegersAwayFrom₂ K₀ M) id A X →
      (∀ w, (a true).1 w = Φ.a w.1.1 ∧ (a false).1 w = (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) → FilteredModelConditions M X a O → ∀ m, ∃ C, ∀ q [Fact q.Prime] (j : ℂ →+* ℂ_[q])
      (Λ : Type) [CommRing Λ] (ρ : X.L →+* Λ) (Y : Amb q n g Φ.ι) (π : A →+* Y.A) e k, C ≤ q → (∀ c ∈ K₀, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) →
      Pl M a O j ρ π e k → P Y (Sum.elim Y.X.y (π ∘ a)) m C) : AllH P := by
  intro K₀ n g Φ Z c l _ hS hF M M0 A X a hm hs ha m
  haveI := hS.fin
  obtain ⟨O, md⟩ := exists_filteredModel_of_model hF hm ((hD K₀ n g Φ Z c l hS hF _).2.1 A X hm) hs ha
  obtain ⟨C, hC⟩ := H K₀ n g Φ Z c l hS hF M M0 A X a O hm ha md m
  refine ⟨C + M + Φ.b + 1, fun q _ j Λ _ ρ Y π e hq hj hY hI => ?_⟩
  obtain ⟨k, k1, k2⟩ := ex_k hY.ok hj
  exact hP _ _ _ _ _ (by omega) (hC q j Λ ρ Y π e k (by omega) hj ⟨md, ⟨Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero M0) (by omega),
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hF.b_dvd.2.1) (by omega)⟩, hY, hI, k1, k2⟩)
theorem level_mono_degree {q n g : ℕ} [Fact q.Prime] {κ v : Type} {Y : Amb q n g κ} {γ : v → Y.A} {m D E s x} (h : Y.Lv γ m D s x) (e : D ≤ E) :
    Y.Lv γ m E s x := h.imp fun _ a => ⟨fun d => (a.1 d).trans e, a.2⟩
end T
open T

theorem newRow_of (hP : PreRow) (hH : MinimalPolynomialRootsAreSheets) (hD : DerRow) : NewRow := by
  refine allH_of hD (fun Y γ m C C' e h => h.imp fun F a => ⟨a.1, fun i => ⟨(a.2 i).1, fun v => level_mono_degree ((a.2 i).2.1 v) (Nat.mul_le_mul_right _ e),
    fun v => level_mono_degree ((a.2 i).2.2 v) (Nat.mul_le_mul_right _ e)⟩⟩) ?_
  intro K₀ n g Φ Z c l _ hS hF M M0 A X a O hm ha md m
  haveI := hS.fin
  obtain ⟨R, hR⟩ := md.mn hH hS hF (hP K₀ n g Φ Z c l hS hF).1
  obtain ⟨D, h1⟩ := sig (M := M) (a := a) (O := O) hF hR m
  obtain ⟨K, h2⟩ := exists_frobeniusLift_degree_le md.fx m
  refine ⟨D + K * D, fun q _ j Λ _ ρ Y π e k hq hj h => ?_⟩
  obtain ⟨σ, s1, s2, s3, s4⟩ := h1 q j Λ ρ Y π e k h (by omega)
  obtain ⟨F, f1, f2⟩ := h2 q Y π h.vr Λ ρ e h.hat (fun N => (h.I N).1) σ _ s1 s2 s3
  simp only [h.ge, h.vr.level_iff_mem_degreePart]
  refine ⟨F, f1, fun i => ⟨fun ν => ?_, fun t => ?_, fun t => Lev.up ((f2 i).2 t) ?_⟩⟩
  · rw [← s4, ← (f2 i).1, ← h.py]; rfl
  · exact CompletionMapConditions.sub (((f2 i).1 _).symm ▸ s3 t) (Set.empty_subset _) (Nat.mul_le_mul_right _ (by omega))
  · rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

theorem unvRow_of (hD : DerRow) : UnvRow := by
  refine allH_of hD (fun Y γ m C C' e h F D a b i => ⟨fun M c s t => level_mono_degree ((h F D a b i).1 M c s t) (Nat.mul_le_mul_right _ e),
    fun j t c s => level_mono_degree ((h F D a b i).2 j t c s) (Nat.mul_le_mul_right _ e)⟩) ?_
  intro K₀ n g Φ Z c l _ hS hF M M0 A X a O hm ha md m
  obtain ⟨C, h1⟩ := uniform_degree_bound_jacobian_shift md.fx m
  refine ⟨C, fun q _ j Λ _ ρ Y π e k hq hj h => ?_⟩
  simp only [h.ge, h.vr.level_iff_mem_degreePart]
  exact h1 q Y π h.vr hq

theorem starRow_of (hP : PreRow) (hH : MinimalPolynomialRootsAreSheets) (hD : DerRow) (hQ : SiegelFamiliesDef3) : StarRow := by
  refine allH_of hD (fun Y γ m C C' e h D => ⟨fun x a => level_mono_degree ((h D).1 x a) (by omega), fun i k x a => level_mono_degree ((h D).2.1 i k x a) (by omega),
    fun v a => ((h D).2.2 v a).imp fun _ b => b.imp fun _ b => ⟨fun k => level_mono_degree (b.1 k) (by omega), fun k => level_mono_degree (b.2 k) (by omega)⟩⟩) ?_
  intro K₀ n g Φ Z c l _ hS hF M M0 A X a O hm ha md m
  haveI := hS.fin
  letI : LinearOrder Φ.ι := LinearOrder.lift' _ (Fintype.equivFin Φ.ι).injective
  obtain ⟨R, hR⟩ := md.mn hH hS hF (hP K₀ n g Φ Z c l hS hF).1
  obtain ⟨⟨N, N0, hN⟩, -⟩ := hQ K₀ n g Φ Z c l hS hF K₀ le_rfl hS.fin
  obtain ⟨A', X', m'⟩ := (hD K₀ n g Φ Z c l hS hF K₀).1
  have hq := datumCohomologyCondition_of_model hm ((P.coh_iff m').1 (hN N N0 dvd_rfl A' X' m'))
  obtain ⟨C1, h1⟩ := star1 md.fx hq
  obtain ⟨C3, h3⟩ := star3 md.fx hq
  obtain ⟨C2, b, h2⟩ := md.fx.cs m
  refine ⟨C1 + C2 + C3, fun q _ j Λ _ ρ Y π e k hq hj h D => ?_⟩
  simp only [h.ge, h.vr.level_iff_mem_degreePart]
  exact ⟨fun x a => Lev.up (h1 q Y π h.vr (h.ker hR) (by omega) m D x a) (by omega), fun i k x a => Lev.up (CompletionMapConditions.der (h2.du i) _ a) (by omega),
    fun v a => (h3 q Y π h.vr (h.ker hR) (by omega) m D v a).imp fun _ b => b.imp fun _ b =>
      ⟨fun k => Lev.up (b.1 k) (by omega), fun k => Lev.up (b.2 k) (by omega)⟩⟩

theorem degRow_of (hX : ExRow) (hD : DerRow) (hN : NewRow) (hU : UnvRow) (hT : StarRow) : DegRow := by
  refine allH_of hD (fun Y γ m C C' e h => h.imp fun F a => a.imp fun T a => ⟨a.1, a.2.1, a.2.2.1,
    fun s t => level_mono_degree (a.2.2.2 s t) (Nat.mul_le_mul_right _ e)⟩) ?_
  intro K₀ n g Φ Z c l _ hS hF M M0 A X a O hm ha md m
  obtain ⟨C1, h1⟩ := hN K₀ n g Φ Z c l hS hF M M0 A X a hm md.fx.smo ha m
  obtain ⟨C2, h2⟩ := hU K₀ n g Φ Z c l hS hF M M0 A X a hm md.fx.smo ha m
  obtain ⟨C3, h3⟩ := hT K₀ n g Φ Z c l hS hF M M0 A X a hm md.fx.smo ha m
  obtain ⟨C4, b, h4⟩ := md.fx.cs m
  refine ⟨C2 * C1 + (C1 + C2 + C3 + C4 + C3), fun q _ j Λ _ ρ Y π e k hq hj h => ?_⟩
  obtain ⟨F, f1, f2⟩ := h1 q j Λ ρ Y π e (by omega) hj h.hat h.I
  replace h2 := h2 q j Λ ρ Y π e (by omega) hj h.hat h.I F _ f1 fun i => (f2 i).2
  replace h3 := h3 q j Λ ρ Y π e (by omega) hj h.hat h.I
  obtain ⟨T, f, h5⟩ := hX q n n g _ Y Y h.hat.ok h.hat.ok F f1
  simp only [h.ge, h.vr.level_iff_mem_degreePart] at h2 h3 ⊢
  refine ⟨F, T, f1, ⟨f1.1, f, h5.1⟩, fun i => (f2 i).1, fun s t => Lev.up (degm h.vr h4 h5 (fun D => (h3 D).1) (h3 _).2.2 h2 s t) ?_⟩
  have := Nat.le_mul_of_pos_right (C1 + C2 + C3 + C4 + C3) (Fact.out : q.Prime).pos
  rw [add_mul (C2 * C1), mul_add, ← mul_assoc]
  omega

end MumfordTateTateForms.LG.LevelRing
