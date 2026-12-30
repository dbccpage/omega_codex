import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceFromWeakTransfers
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.Main

noncomputable section
open NumberField Filter RamanujanSelberg Matrix
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

theorem _root_.UnramifiedPlaces.weil_compatible [RamH] (C : RationalParameterCorrespondence) {K : Type} [Field K] [NumberField K] (wi : WeakInduction ℚ K) (wb : WeakBaseChange ℚ K) (f : Form K) (x : ℝ) {α : Sys K}
    (s : ∀ᶠ v in cofinite, Sat v f.φ (α v)) (h : ∀ τ : K →+* ℂ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) :
    ∃ a, FiniteCoverTheory.Statement.IsWeil α a ∧ FiniteCoverTheory.Statement.IsCompatible α f.n a := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨ι, hι⟩ := UnramifiedPlaces.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (UnramifiedPlaces.labels hE hA E).some
  obtain ⟨a, ρ, w, e⟩ := cover (frame4 C hE hA Λ hι.choose_spec.1 hι.choose_spec.2) wi wb f x s h
  exact ⟨a, FiniteCoverTheory.Main.weil hE hA hι K (Λ K) _ a ρ α w e, FiniteCoverTheory.Main.compatible hE hA hι K (Λ K) _ a ρ α w e⟩

end GeneralLinearForms.UnderRamanujan
end

open NumberField Filter RamanujanSelberg Polynomial Matrix
namespace GeneralLinearForms.UnderRamanujan
open FiniteCoverTheory.Statement (polynomial)

theorem _root_.UnramifiedPlaces.existenceAt (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) (C : RationalParameterCorrespondence) (F : Type) [Field F] [NumberField F]
    (wi : SatakeSystemBackground.WeakInduction ℚ F) (wb : SatakeSystemBackground.WeakBaseChange ℚ F) : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F := by
  have : RamH := ⟨ram⟩
  intro f x s i ℓ _ σ
  obtain ⟨α, s⟩ := s.choice
  obtain ⟨a, ⟨_, -, weil⟩, E, P, _, hP, hr⟩ := UnramifiedPlaces.weil_compatible C wi wb f x s i
  obtain ⟨r, hr⟩ := hr ℓ (σ.symm.toRingHom.comp E.subtype)
  have H := s.and (weil.and (hP.and hr))
  have c : Continuous fun g => (r g).val := Units.continuous_val.comp r.continuous
  refine ⟨E, inferInstance, inferInstance, σ.symm.toRingHom.comp E.subtype, a, dual r.1, H.toFinset, P, ?_, fun v m 𝔓 _ o => ?_, fun v m n => ?_, fun v m e z hz => ?_, fun v m => ?_⟩
  · exact Units.continuous_iff.2 ⟨(c.comp continuous_inv).matrix_transpose, c.matrix_transpose⟩
  all_goals obtain ⟨s, weil, hP, hr⟩ := not_not.1 (mt (Set.Finite.mem_toFinset H).2 m)
  · refine ⟨fun g i => Units.ext ?_, fun g h => ?_⟩
    · have : r g = 1 := (hr 𝔓 inferInstance o g).1 i
      show (r g⁻¹).valᵀ = _
      rw [map_inv, this]; simp
    · show ((r g⁻¹⁻¹).valᵀ).charpoly = _
      rw [inv_inv, charpoly_transpose]; exact (hr 𝔓 inferInstance o g).2 h
  · refine (isIntegral_algHom_iff E.subtype.toIntAlgHom E.subtype.injective).1 ?_
    show IsIntegral ℤ (E.subtype _)
    rw [← coeff_map, hP]
    have : polynomial α a v ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      rw [(IsAlgClosed.splits (polynomial α a v)).eq_prod_roots_of_monic (FiniteCoverTheory.Join.monic_polynomial v)]
      refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨X - Polynomial.C ⟨z, (weil.2 z hz).1⟩, by simp⟩
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 this n
    exact hy ▸ y.2
  · obtain ⟨τ, hτ⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism e
    have : (P v).map e = (polynomial α a v).map τ.toRingHom := by
      rw [← hP, Polynomial.map_map]; congr 1; exact RingHom.ext fun y => (hτ y).symm
    rw [this, (IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [(weil.2 y hy).2 _ (FiniteCoverTheory.Join.mem_conjugates _ (weil.2 y hy).1), ← FiniteCoverTheory.Join.rpow_half]; simp
  · have : σ.toRingHom.comp (σ.symm.toRingHom.comp E.subtype) = E.subtype := RingHom.ext fun y => σ.apply_symm_apply _
    rw [this, hP, FiniteCoverTheory.Join.roots_polynomial, Multiset.map_map]
    convert s
    refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
    have e : (((Ideal.absNorm v.asIdeal : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) = FiniteCoverTheory.Join.scale a v := by
      have := FiniteCoverTheory.Join.rpow_half (Ideal.absNorm v.asIdeal) a
      simp only [Int.cast_natCast] at this
      rw [this, FiniteCoverTheory.Join.scale]; push_cast; rfl
    simp only [Function.comp, e, id]
    exact mul_div_cancel_left₀ _ FiniteCoverTheory.Join.scale_ne_zero

end GeneralLinearForms.UnderRamanujan
