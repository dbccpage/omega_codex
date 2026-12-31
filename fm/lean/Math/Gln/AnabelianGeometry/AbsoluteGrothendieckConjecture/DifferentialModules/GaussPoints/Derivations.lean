import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

namespace FaceGaussPointField
variable {Ψ : Type} [NontriviallyNormedField Ψ] [IsUltrametricDist Ψ] [CompleteSpace Ψ] [NormedAlgebra CC Ψ]
  {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) Ψ S ρ)

omit [CompleteSpace Ψ] in
theorem derivation_mem_L_and_norm_ev_le (D : Derivation CC (LeafSeriesFractionField m CC) (LeafSeriesFractionField m CC)) {μ : ℝ}
    (hD : ∀ f, Cv S ρ f → D (ik f) ∈ x.L ∧ ‖x.ev (D (ik f))‖ ≤ μ * ‖x.ev (ik f)‖) {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) :
    D y ∈ x.L ∧ ‖x.ev (D y)‖ ≤ μ * ‖x.ev y‖ := by
  obtain ⟨f, g, hf, hg, hg0, e⟩ := (x.mem y).1 hy
  have hne : x.ev (ik g) ≠ 0 := fun h0 => hg0 ((x.gaussPoint_ev_ik_eq_zero_iff hg).1 h0)
  have hG := x.ik_mem_L_of_Cv hg
  have hG0 : (ik g : LeafSeriesFractionField m CC) ≠ 0 := fun h => hne (by rw [h, x.gaussPoint_ev_zero])
  have e1 : D y = (D (ik f) - y * D (ik g)) * (ik g)⁻¹ := by
    rw [← e, D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have m1 := x.L.mul_mem hy (hD g hg).1
  have m2 := x.L.sub_mem (hD f hf).1 m1
  have m3 := x.inv_mem_L_of_ev_ne_zero hG hne
  have e2 : x.ev (ik f) = x.ev y * x.ev (ik g) := by rw [← e, x.ev_mul _ hy _ hG]
  refine ⟨e1 ▸ x.L.mul_mem m2 m3, ?_⟩
  rw [e1, x.ev_mul _ m2 _ m3, x.gaussPoint_ev_inv hG hne, x.gaussPoint_ev_sub (hD f hf).1 m1, x.ev_mul _ hy _ (hD g hg).1,
    norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 hne), sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (hD f hf).2.trans (le_of_eq ?_)
    rw [e2, norm_mul, mul_assoc]
  · rw [norm_neg, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hD g hg).2 (norm_nonneg _)).trans (le_of_eq ?_)
    ring

theorem exists_derivation_extension_gaussPoint (D : Derivation CC (LeafSeriesFractionField m CC) (LeafSeriesFractionField m CC)) {μ : ℝ} (hC : ∀ c, D (ik (MvPowerSeries.C c)) = 0)
    (hD : ∀ f, Cv S ρ f → D (ik f) ∈ x.L ∧ ‖x.ev (D (ik f))‖ ≤ μ * ‖x.ev (ik f)‖) :
    ∃ D' : Derivation CC Ψ Ψ, (∀ z, ‖D' z‖ ≤ μ * ‖z‖) ∧ ∀ y ∈ x.L, D y ∈ x.L ∧ D' (x.ev y) = x.ev (D y) := by
  let δ : x.L →+ Ψ := AddMonoidHom.mk' (fun y => x.ev (D y)) fun a b => by
    rw [Subring.coe_add, map_add, x.ev_add _ (x.derivation_mem_L_and_norm_ev_le D hD a.2).1 _ (x.derivation_mem_L_and_norm_ev_le D hD b.2).1]
  obtain ⟨d, hd, h1, h2⟩ := x.exists_continuous_extension_addHom δ fun y => (x.derivation_mem_L_and_norm_ev_le D hD y.2).2
  have h3 : ∀ y ∈ x.L, d (x.ev y) = x.ev (D y) := fun y hy => h1 ⟨y, hy⟩
  have hl : ∀ a b, d (a * b) = a * d b + b * d a := fun a b => by
    refine x.denseRange_gaussPoint_hom_range_val.induction_on₂ (p := fun a b => d (a * b) = a * d b + b * d a) ?_ (fun a b => ?_) a b
    · exact isClosed_eq (hd.comp continuous_mul)
        ((continuous_fst.mul (hd.comp continuous_snd)).add (continuous_snd.mul (hd.comp continuous_fst)))
    · obtain ⟨a, ⟨ya, ha⟩, rfl⟩ := a
      obtain ⟨b, ⟨yb, hb⟩, rfl⟩ := b
      have ma := (x.derivation_mem_L_and_norm_ev_le D hD ha).1
      have mb := (x.derivation_mem_L_and_norm_ev_le D hD hb).1
      change d (x.ev ya * x.ev yb) = x.ev ya * d (x.ev yb) + x.ev yb * d (x.ev ya)
      rw [← x.ev_mul _ ha _ hb, h3 _ (x.L.mul_mem ha hb), h3 _ ha, h3 _ hb, D.leibniz, smul_eq_mul, smul_eq_mul,
        x.ev_add _ (x.L.mul_mem ha mb) _ (x.L.mul_mem hb ma), x.ev_mul _ ha _ mb, x.ev_mul _ hb _ ma]
  have h0 : ∀ c : CC, d (algebraMap CC Ψ c) = 0 := fun c => by
    rw [← x.ev_C, h3 _ (x.ik_mem_L_of_Cv (Cv_C₂ S ρ c)), hC, x.gaussPoint_ev_zero]
  let l : Ψ →ₗ[CC] Ψ :=
    { toFun := d
      map_add' := map_add d
      map_smul' := fun c z => by
        rw [Algebra.smul_def, hl, h0, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
  exact ⟨Derivation.mk' l hl, h2, fun y hy => ⟨(x.derivation_mem_L_and_norm_ev_le D hD hy).1, h3 y hy⟩⟩

end FaceGaussPointField

end
end AbsoluteGrothendieck.DifferentialModuleFamily
