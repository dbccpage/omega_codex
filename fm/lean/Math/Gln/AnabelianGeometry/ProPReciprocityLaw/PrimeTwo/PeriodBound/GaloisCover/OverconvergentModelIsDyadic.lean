import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.TaylorSeries
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.UnramifiedOrigin

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open MumfordTateTateForms.LG Two.Dyadic

namespace Cover

variable {K₀ K : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g}

theorem levelRing_mono_constants (le : K₀ ≤ K) : LevelRing Φ K₀ N ≤ LevelRing Φ K N :=
  Subring.closure_mono (Set.union_subset_union_left _ (regularFunctions_mono_field le))

theorem exists_ringEquiv {A : Type} [CommRing A] {R S : Subring A} {s : Set A} (gen : R = .closure s)
    (le : R ≤ S) {G : Subgroup (S ≃+* S)} (maps : ∀ σ : G, ∀ f ∈ s, ∀ hf, (σ.1 ⟨f, hf⟩).1 ∈ R) (σ : G) :
    ∃ σ₀ : R ≃+* R, ∀ f hf hf₀, (σ₀ ⟨f, hf₀⟩).1 = (σ.1 ⟨f, hf⟩).1 := by
  let j := Subring.inclusion le
  have stable (σ : G) : R ≤ (R.comap (S.subtype.comp σ.1.toRingHom)).map S.subtype :=
    gen.trans_le (Subring.closure_le.2 fun f m =>
      ⟨⟨f, le (gen.ge (Subring.subset_closure m))⟩, maps σ f m _, rfl⟩)
  let r (σ : G) := (S.subtype.comp (σ.1.toRingHom.comp j)).codRestrict R fun f =>
    Subring.mem_comap.1 ((mem_map_sub (j f)).1 (stable σ f.2) :)
  have inv σ : Function.LeftInverse (r σ⁻¹) (r σ) := fun f =>
    Subring.inclusion_injective le (σ.1.symm_apply_apply (j f))
  exact ⟨{ r σ with invFun := r σ⁻¹, left_inv := inv σ, right_inv := inv σ⁻¹ }, fun _ _ _ => rfl⟩

theorem exists_restriction (h : MumfordTateTateForms.LG.Std Φ K l) (hN : N ≠ 0) (σ : ovr Φ K N) : ∃ σ₀ : ovr Φ K₀ N,
    (∀ f hf hf₀, (σ₀.1 ⟨f, hf₀⟩).1 = (σ.1 ⟨f, hf⟩).1) ∧ (σ₀ = 1 → σ.1 = 1) := by
  obtain ⟨σ₀, e⟩ := exists_ringEquiv (R := LevelRing Φ K₀ N) rfl (levelRing_mono_constants h.le) (σ := σ) fun σ => by
    obtain ⟨U, e, law, root, -⟩ := levelRing_aut_symplectic_similitude_law h hN σ.1 σ.2
    rintro f (m | rfl | ⟨m, i, rfl⟩) hf
    · rw [σ.2 ⟨f, hf⟩ (regularFunctions_mono_field h.le m)]
      exact regularRing_le_levelRing Φ K₀ N m
    · exact Set.mem_of_eq_of_mem root (pow_mem (rootOfUnity_mem_levelRing Φ K₀ N) e)
    · exact Set.mem_of_eq_of_mem (law m i) (thetaJet_zero_mem_levelRing Φ K₀ N _ i)
  have fix {f} hf hf₀ : σ₀ ⟨f, hf₀⟩ = ⟨f, hf₀⟩ ↔ σ.1 ⟨f, hf⟩ = ⟨f, hf⟩ :=
    (Subtype.ext_iff (a2 := ⟨f, hf₀⟩)).trans
      ((Eq.congr_left (z := f) (e f hf hf₀)).trans (Subtype.ext_iff (a2 := ⟨f, hf⟩)).symm)
  refine ⟨⟨σ₀, fun ⟨f, hf⟩ m => (fix (levelRing_mono_constants h.le hf) hf).2 (σ.2 _ (regularFunctions_mono_field h.le m))⟩, e,
    fun one => ?_⟩
  obtain rfl : σ₀ = 1 := congrArg Subtype.val one
  exact levelRing_aut_eq_one_of_fixes_generators σ.1 σ.2 ((fix (rootOfUnity_mem_levelRing Φ K N) (rootOfUnity_mem_levelRing Φ K₀ N)).1 rfl) fun m i => (fix _ (thetaJet_zero_mem_levelRing Φ K₀ N m i)).1 rfl

theorem actsFreely [Fact l.Prime] {ι : ℂ ≃+* ℂ_[2]} {z : Fin n → ℂ} (o : IsOverconvergent Φ l)
    (u : IsUnramifiedOrigin ι Φ l z) (h : MumfordTateTateForms.LG.Std (invertTwo Φ) K l) (ν : ℕ) :
    ActsFreely Φ K (l ^ ν) := by
  intro σ hσ F _ φ two ha inert
  have h₀ : MumfordTateTateForms.LG.Std (invertTwo Φ) K₀ l := ⟨o.fam, le_rfl, o.finite⟩
  have := o.finite
  have := finite_levelRing_aut_over h₀ ν
  have := Fintype.ofFinite (ovr (invertTwo Φ) K₀ (l ^ ν))
  have := levelRing_countable (N := l ^ ν) h₀
  have : Algebra.IsAlgebraic ℤ (IntegersAwayFrom₂ K₀ Φ.b) := ⟨fun c => (isAlgebraic_algHom_iff
    (IntegersAwayFrom₂ K₀ Φ.b).subtype.toIntAlgHom Subtype.val_injective).1 (isAlgebraic_of_mem (mem_field_of_mem_localizedIntegers₂ c.2))⟩
  obtain ⟨σ₀, e, faithful⟩ := exists_restriction h (level_pow_ne_zero h ν) ⟨σ, hσ⟩
  obtain ⟨j, hj⟩ : ∃ j : (tower o.toIsModel h₀ ν).normalisation →+* cover Φ K (l ^ ν),
      ∀ f, (j f).1 = f.1.1 :=
    ⟨(Subring.subtype _).restrict _ _ fun f hf =>
      ⟨levelRing_mono_constants h.le f.2, isIntegral_mono h.le ((mem_normalisation _ h₀ ν).1 hf)⟩,
      fun f => (RingHom.coe_restrict_apply _ _ _ _ f).trans (Subring.subtype_apply _)⟩
  refine faithful ((isOrigin o.toIsModel u h₀ ν).eq_one (taylor o h₀ ν) (φ.comp j) two (ha (j _) (hj _)) σ₀
    fun f => inert (j f) (j _) ?_)
  simp only [hj]
  exact e f.1.1 _ f.1.2

end Cover

open Cover in
theorem modelsAreDyadic (ι : ℂ ≃+* ℂ_[2]) : ModelsAreDyadic ι := by
  intro K₀ n g l _ Φ z o u
  refine ⟨o.toIsModel, ?_, ?_, ?_⟩ <;> intro K le fin ν
  all_goals have h : MumfordTateTateForms.LG.Std (invertTwo Φ) K l := ⟨o.fam, le, fin⟩
  · exact fun m i α => ⟨thetaJet_mem_levelRing h ν m i α, isIntegral_torsionThetaJet o h ν m i α⟩
  · exact fun β f hf => ⟨hasse_mem_levelRing o h ν β ⟨f, hf.1⟩, (mem_normalisation _ h ν).1
      ((taylor o h ν).coeff_mem (f := ⟨f, hf.1⟩) ((mem_normalisation _ h ν).2 hf.2) β)⟩
  · exact actsFreely o u h ν

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
