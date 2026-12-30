import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.GL2
import Gln.GaussianModel.LanglandsGroup.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close
open NumberField Filter MeasureTheory
open FormsOfAllRanks.Statement (Eigenform)

variable {E : Type} [Field E] [NumberField E] {n : ℕ}

namespace Spectrum
open GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum
open Grand.Cusp (IsForm exists_character mem_unitsOff)

theorem low_isForm (f : Eigenform n E) : IsForm f.S f.α f.φ := ⟨(Grand.Cusp.isCuspForm_iff.1 f.cusp).2, f.satake⟩

theorem exists_isCharacter (f : Eigenform 1 E) : ∃ α, LanglandsGroupTheory.Statement.IsCharacter α ∧ ∀ᶠ v in cofinite, α v = Statement.params f v := by
  have c := low_isForm f
  obtain ⟨ω, e⟩ := exists_character f.S f.α
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
  have value {z x} (h : f.φ (centre z * g) = x * f.φ g) : (ω z : ℂ) = x := mul_right_cancel₀ ne ((e _ c z g).symm.trans h)
  obtain ⟨χ, same⟩ : ∃ χ : Class E →ₜ* Circle, ∀ p u, χ (IdeleClassGroup.ofAdicCompletion _ _ p u) = ω (atFin p u) :=
    ⟨⟨QuotientGroup.lift _ ω.toMonoidHom (by rintro _ ⟨a, rfl⟩; exact Circle.ext (value (by rw [centre_diag, c.left]; simp))),
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ω.continuous⟩, fun _ _ => rfl⟩
  refine ⟨_, ⟨χ, rfl⟩, f.S.eventually_cofinite_notMem.mono fun v o => ?_⟩
  have satake (u : (v.adicCompletion E)ˣ) (h : Valued.v u.1 = WithZero.exp (-1 : ℤ)) : (χ (IdeleClassGroup.ofAdicCompletion _ _ v u) : ℂ) = f.α v 0 :=
    same v u ▸ value (by rw [apply_uniformiser (f.satake v o) h, Fin.prod_univ_one])
  obtain ⟨ϖ, u⟩ := exists_uniformiser v
  refine congrArg (fun z : ℂ => ({z} : Multiset ℂ)) (?_ : _ = f.α v 0)
  unfold SteinbergRankThree.Statement.charAt
  split_ifs with h
  exacts [(h.choose_spec ϖ u).symm.trans (satake ϖ u), (h ⟨_, satake⟩).elim]

theorem exists_principal {S α} {f : GA n E → ℂ} (c : IsForm S α f) (ne : f ≠ 0) :
    ∃ N ≠ 0, ∃ ψ, IsForm S α ψ ∧ ψ ≠ 0 ∧ ∀ k ∈ RamanujanBound.Cusp.Spectrum.principal n N E, ∀ g, ψ (g * k) = ψ g := by
  obtain ⟨F, rfl⟩ := c.1.exists_bounded
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨V, m, h⟩ := exists_nhds_smear ne
  obtain ⟨N, nz, sub⟩ := exists_principal_subset m
  refine ⟨N, nz, ?_⟩
  have units {k} (m : k ∈ RamanujanBound.Cusp.Spectrum.principal n N E) := mem_unitsOff (S := S).2 fun p _ => comp_mem m p
  have compact := isCompact_principal (n := n) (N := N) (E := E)
  generalize RamanujanBound.Cusp.Spectrum.principal n N E = H at *
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  have : BorelSpace H := Subtype.borelSpace _
  obtain ⟨μ, _⟩ : ∃ μ : Measure H, μ.IsHaarMeasure := ⟨.haar, inferInstance⟩
  refine ⟨_, c.integral (μ := μ) (integrable_const 1) measurable_subtype_coe (.of_forall fun x _ => units x.2), Function.ne_iff.2 ⟨g, ?_⟩, fun k m g => ?_⟩
  · simpa [smear_apply] using h μ measurable_subtype_coe (.of_forall fun x => sub x.2)
  · simpa only [mul_assoc, Subgroup.coe_mul] using integral_mul_left_eq_self (μ := μ) (fun x => 1 * F (g * x.1)) ⟨k, m⟩

open Automorphic.Existence in
open Automorphic hiding GA in
theorem exists_isCuspForm (f : Eigenform 2 E) : ∃ α, LanglandsGroupTheory.Statement.IsCuspForm α ∧ ∀ᶠ v in cofinite, α v = FormsAsCovers.Statement.params f v := by
  obtain ⟨M, nz, ψ, c, ne, level⟩ := exists_principal (low_isForm f) f.cusp.ne_zero
  obtain ⟨N, nz, d, bad⟩ : ∃ N ≠ 0, M ∣ N ∧ ∀ v : Place E, ¬v.asIdeal ∣ .span {(N : 𝓞 E)} → v ∉ f.S := by
    refine ⟨M * ∏ v ∈ f.S, v.asIdeal.absNorm, mul_ne_zero nz (Finset.prod_ne_zero_iff.2 fun v _ => (one_lt_pnorm v).ne_bot), dvd_mul_right .., fun v => mt fun m => ?_⟩
    exact Ideal.dvd_span_singleton.2 (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem _ m).mul_left M)) v.asIdeal.absNorm_mem)
  have h := Grand.Cusp.isCuspForm_iff.2 ⟨ne, c.1⟩
  obtain ⟨ω, central⟩ := Grand.Cusp.exists_character f.S f.α
  have bot : Ideal.span {(N : 𝓞 E)} ≠ ⊥ := by simpa
  have size (w : Place E) : absAt w (.span {(N : 𝓞 E)}) = ‖(N : w.adicCompletion E)‖ := by rw [absAt_span (by simpa)]; simp
  have diagonal (z : Idele E) : RankTwoForms.Statement.diagonalGL z z = centre z := Units.ext <| Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  refine ⟨_, ⟨{
    φ := ψ, ω, level := .span {(N : 𝓞 E)}, α := (f.α · 0), β := (f.α · 1), level_ne_bot := bot, ne_zero := h.1, continuous := h.2, bounded := h.3, left := h.4
    central := fun z => diagonal z ▸ central _ c z, right := fun g k m => ?_, cuspidal := cuspidal_two h
    hecke := fun w ϖ d => hecke_two (c.satake w (bad w d)), det := fun w ϖ d u => ?_ }, rfl⟩, .of_forall fun _ => rfl⟩
  · have m := mem_congruence.1 ((mem_congruence_iff bot).2 m)
    refine level k (principal_le d (RamanujanBound.Cusp.Spectrum.mem_principal.2 ⟨by simpa using! m.1, fun w => ?_⟩)) g
    rw [RamanujanBound.Cusp.Spectrum.Near, RamanujanBound.Cusp.Spectrum.Near, ← size w]; exact mem_localLevel.1 (m.2 w)
  · obtain ⟨g, ne⟩ : ∃ g, ψ g ≠ 0 := Function.ne_iff.1 h.1
    exact mul_right_cancel₀ ne (by rw [← central _ c, apply_uniformiser (c.satake w (bad w d)) u, Fin.prod_univ_two])

end Spectrum

open GaussianFoundations LanglandsGroupTheory in
theorem represents_low {L : Lin} [World L] [Integers.Large L] (h : Equipped L) (Θ : Integers.Theta L) {n}
    (low : n ≤ 2) (f : Eigenform n E) : LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := by
  interval_cases n
  · obtain ⟨Z, N, Λ, -⟩ := h.character (E := E) Θ ⟨1, rfl⟩
    exact ⟨Z, N, Λ, 0, 1, .of_forall fun _ _ _ => by simp [FormsAsCovers.Statement.params]⟩
  · obtain ⟨α, c, e⟩ := Spectrum.exists_isCharacter f
    exact (h.character Θ c).congr e
  · obtain ⟨α, c, e⟩ := Spectrum.exists_isCuspForm f
    exact (h.cuspForm Θ c).congr e

end FormsAsCovers.Close
