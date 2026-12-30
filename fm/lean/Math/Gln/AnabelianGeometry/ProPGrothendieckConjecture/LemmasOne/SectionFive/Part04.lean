import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Main

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac PicardTorsionBasis)
open scoped Classical
section
variable {k U Z Z' E E' : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z'] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
  (ι : U →ₗ[k] Z) (ι' : U →ₗ[k] Z') (η : E ≃ₗ[k] E') {A : Set (Z →ₗ[k] E)} {A' : Set (Z' →ₗ[k] E')} (h : ∀ y ∈ A, ∃ y' ∈ A', ∀ v, η (y (ι v)) = y' (ι' v))
include h
theorem exists_mem_closure_apply_eq {y} (m : y ∈ AddSubgroup.closure A) : ∃ y' ∈ AddSubgroup.closure A', ∀ v, η (y (ι v)) = y' (ι' v) := by
  induction m using AddSubgroup.closure_induction with
  | mem x m => exact (h x m).imp fun _ o => ⟨AddSubgroup.subset_closure o.1, o.2⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ p q => obtain ⟨⟨x', a, b⟩, y', c, d⟩ := And.intro p q; exact ⟨_, add_mem a c, by simp [b, d]⟩
  | neg x _ p => obtain ⟨x', a, b⟩ := p; exact ⟨_, neg_mem a, by simp [b]⟩
theorem exists_mem_closure_apply_eq_smul {j : U →ₗ[k] E} (m : ∃ N : ℤ, N ≠ 0 ∧ ∃ y ∈ AddSubgroup.closure A, N • j = y ∘ₗ ι) : ∃ N ≠ (0 : ℤ), ∃ j' ∈ AddSubgroup.closure A', ∀ v, j' (ι' v) = N • η (j v) := by
  obtain ⟨N, n, y, m, e⟩ := m
  obtain ⟨y', a, b⟩ := exists_mem_closure_apply_eq ι ι' η h m
  exact ⟨N, n, y', a, fun v => by rw [← b, ← map_zsmul]; exact congrArg η (LinearMap.congr_fun e v).symm⟩
end
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : Lw b a ε k} {Λ' : Lw b a ε k'} {M : GaussModel b F} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem saturation_sum {H I : Type} [AddCommGroup H] [Fintype I] {A : AddSubgroup H} {x : I → H} (h : ∀ i, PadicSections.G.LocalCurveModels.IsInSaturation A (x i)) : PadicSections.G.LocalCurveModels.IsInSaturation A (∑ i, x i) := by
  choose N n h using h
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => n i, ?_⟩
  rw [Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact zsmul_mem (h i) _
theorem not_nonconstant_of_pushPullFamily_empty (Φ : Fa Λ.E c.S (Fin 0)) (s : LatticesFilledFormDefinite Φ Λ.Y c.X) (u : ∀ i, PtL a (M.Fb i)) (i) : ¬ IsNonconstantPoint a (u i) := by
  choose J hJ using fun i => (existsUnique_Uc hG3 hY0 hU0 c.X Λ.E i (u i)).exists
  obtain ⟨N, n, e⟩ := s.2.2.2.1 (∑ i, J i) (sum_mem fun i _ => AddSubgroup.subset_closure ⟨i, _, hJ i⟩)
  rw [Set.range_eq_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot, ← Int.cast_smul_eq_zsmul ℚ_[l], smul_eq_zero_iff_right (Int.cast_ne_zero.2 n)] at e
  exact nz_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c u J hJ ((congrArg (· ∘ₗ c.ι) e).trans (LinearMap.zero_comp _)) i
section
variable {t h} (c' : AbsoluteGenusZero.N.Lc τ T Λ' {M with t := t, ff := h})
set_option maxHeartbeats 800000 in
theorem red_notMem_change_parameter (d : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 t ∉ w.2.1) (o : ∀ (w : M.SpecialFibrePlace) Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) :
    c.U ≤ c'.U ∧ ∃ η : Λ.E.toSv.Z ≃ₗ[ℚ_[l]] Λ'.E.toSv.Z, (∀ z n, tc (Λ'.E.γ (Λ'.E.toSv.at (η z) n)) = tc (Λ.E.γ (Λ.E.toSv.at z n))) ∧
      ∀ i u j j2, IsInducedByPoint c.X Λ.E i u j → IsInducedByPoint c'.X Λ'.E i u j2 → ∀ v z z', c.X.PicardSequenceMapsTo v z → c'.X.PicardSequenceMapsTo v z' → η (j z) = j2 z' := by
  have hd : ∀ s, ∃ s', M.V (c.X.w s).1 = GaussModel.V {M with t := t, ff := h} (c'.X.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (c.X.w s) ↔ GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q (c'.X.w s') := by
    intro s
    obtain ⟨s', e⟩ := (c'.X.pl.2.2.2.1 (c.X.w s)).mp (d _ ((c.X.pl.2.2.2.1 (c.X.w s)).mpr ⟨s, rfl⟩))
    exact ⟨s', by rw [e], fun Q => by rw [e]; exact (o _ Q).symm⟩
  obtain ⟨pf, η, e1, e2⟩ := hCH l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ'.f c'.r k' Λ'.ρ Λ'.R Λ'.P Λ'.E M {M with t := t, ff := h} τ c.S c'.S c.X c'.X hd
  exact ⟨curveAtLevel_subspace_mono c c' pf, η, e1, Uc_compatible_of_chart_change hG3 hY0 hU0 c.X Λ.E Λ'.E t h c'.X η e2⟩
variable (le : c.U ≤ c'.U) (η : Λ.E.toSv.Z ≃ₗ[ℚ_[l]] Λ'.E.toSv.Z) (e2 : ∀ i u j j2, IsInducedByPoint c.X Λ.E i u j → IsInducedByPoint c'.X Λ'.E i u j2 → ∀ v z z', c.X.PicardSequenceMapsTo v z → c'.X.PicardSequenceMapsTo v z' → η (j z) = j2 z')
include e2
theorem exists_multiple_mem_lattice_extension (j) (m : j ∈ c.lat) : ∃ N ≠ (0 : ℤ), ∃ j' ∈ InducedHomLattice c'.X Λ'.E, ∀ v, j' (c'.ι (Submodule.inclusion le v)) = N • η (j v) :=
  exists_mem_closure_apply_eq_smul c.ι (c'.ι ∘ₗ Submodule.inclusion le) η (A := {J | ∃ i u, IsInducedByPoint c.X Λ.E i u J}) (A' := {J | ∃ i u, IsInducedByPoint c'.X Λ'.E i u J}) (fun _ m => m.elim fun i m => m.elim fun u p => (existsUnique_Uc hG3 hY0 hU0 c'.X Λ'.E i u).exists.imp fun _ q =>
    ⟨⟨i, u, q⟩, fun v => e2 i u _ _ p q _ _ _ (c.ok.2.1 v) (compatible_comp_inclusion c'.X T le c'.ι c'.ok.2.1 v)⟩) ((q3_mem c j).1 m)
theorem exists_mem_lattice_restriction (j') (m : j' ∈ InducedHomLattice c'.X Λ'.E) : ∃ j ∈ c.lat, ∀ v, j' (c'.ι (Submodule.inclusion le v)) = η (j v) :=
  (exists_mem_closure_apply_eq (c'.ι ∘ₗ Submodule.inclusion le) c.ι η.symm (A := {J | ∃ i u, IsInducedByPoint c'.X Λ'.E i u J}) (A' := {J | ∃ i u, IsInducedByPoint c.X Λ.E i u J}) (fun _ m => m.elim fun i m => m.elim fun u q => (existsUnique_Uc hG3 hY0 hU0 c.X Λ.E i u).exists.imp fun _ p =>
    ⟨⟨i, u, p⟩, fun v => η.symm_apply_eq.2 (e2 i u _ _ p q _ _ _ (c.ok.2.1 v) (compatible_comp_inclusion c'.X T le c'.ι c'.ok.2.1 v)).symm⟩) m).elim fun y o =>
      ⟨y ∘ₗ c.ι, (q3_mem c _).2 ⟨1, one_ne_zero, y, o.1, one_smul _ _⟩, fun v => η.symm_apply_eq.1 (o.2 v)⟩
end
theorem eventually_pow_smul_eq_zero (x : Fin T.w → ℚ_[l]) : ∀ᶠ n : ℕ in Filter.atTop, T.b ((l : ℚ_[l]) ^ n • x) = 0 := by
  obtain ⟨m, h⟩ := exists_pow_smul_norm_le_one₂ x
  refine Filter.eventually_atTop.2 ⟨m, fun n o => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' o
  rw [pow_add, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, (T.ker _).2 h, smul_zero]
theorem exists_pow_smul_level_zero_eq_zero (v : c.U) : ∃ n : ℕ, l ^ n • c.S.at (c.ι v) 0 = 0 := by
  obtain ⟨n, h⟩ := (eventually_pow_smul_eq_zero (T := T) v.1).exists
  obtain ⟨h0, e⟩ := c.ok.2.1 v 0
  refine ⟨n, ?_⟩
  rw [e, ← map_nsmul]
  refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
  show l ^ n • T.b _ = 0
  rwa [← map_nsmul, pow_zero, inv_one, one_smul, ← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow]
end
end ProPGrothendieck.ProPGrothendieckLemmas
