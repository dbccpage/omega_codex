import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G}

theorem isFiniteRankAdditiveMap_congr {f f' : G → ℂ_[p]} (h : IsFiniteRankAdditiveMap U f) (e : ∀ g ∈ U, f' g = f g) : IsFiniteRankAdditiveMap U f' := by
  obtain ⟨h1, h2, h3, S, h4, h5⟩ := h
  exact ⟨h1, h2.congr e, fun g hg k hk => by rw [e _ (U.mul_mem hg hk), e g hg, e k hk, h3 g hg k hk], S, h4, fun g hg => e g hg ▸ h5 g hg⟩

theorem isFiniteRankAdditiveMap_zero (h : IsOpen (U : Set G)) : IsFiniteRankAdditiveMap U (0 : G → ℂ_[p]) := ⟨h, continuousOn_const, by simp, ⊥, inferInstance, by simp⟩

theorem isFiniteRankAdditiveMap_smul_add {f f' : G → ℂ_[p]} (c : ℂ_[p]) (h : IsFiniteRankAdditiveMap U f) (h' : IsFiniteRankAdditiveMap U f') : IsFiniteRankAdditiveMap U (c • f + f') := by
  obtain ⟨h1, h2, h3, S, h4, h5⟩ := h
  obtain ⟨-, k2, k3, S', k4, k5⟩ := h'
  refine ⟨h1, (h2.const_smul c).add k2, fun g hg k hk => ?_, S.map (LinearMap.mulLeft ℚ_[p] c) ⊔ S', inferInstance, fun g hg => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3 g hg k hk, k3 g hg k hk]; ring
  · exact Submodule.add_mem_sup ⟨_, h5 g hg, rfl⟩ (k5 g hg)
end
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p]} {U : Subgroup (Ω ≃ₐ[ℚ] Ω)}

theorem characterType_eq_zero_of_eqOn_zero (ha : IsAdditiveCharacterType a) (hw : ∀ τ : Ω →+* ℂ_[p], ∃ w, IsPlaceOfEmbedding₃ τ w) {f : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]} (h : IsFiniteRankAdditiveMap U f) (e : ∀ g ∈ U, f g = 0) : a f = 0 := by
  funext τ
  obtain ⟨w, hw⟩ := hw τ
  exact (ha U f h).2.2.2.1 τ w ⊤ hw (by simp) fun g _ => e g

theorem characterType_congr (ha : IsAdditiveCharacterType a) (hw : ∀ τ : Ω →+* ℂ_[p], ∃ w, IsPlaceOfEmbedding₃ τ w) {f f' : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]} (h : IsFiniteRankAdditiveMap U f) (e : ∀ g ∈ U, f' g = f g) : a f' = a f := by
  have h' := isFiniteRankAdditiveMap_congr h e
  have := characterType_eq_zero_of_eqOn_zero ha hw (isFiniteRankAdditiveMap_smul_add (-1) h h') fun g hg => by simp [e g hg]
  rw [(ha U f h).1 _ _ h', neg_one_smul, neg_add_eq_zero] at this
  exact this.symm

theorem isFiniteRankAdditiveMap_sum_and_characterType_sum (ha : IsAdditiveCharacterType a) (hw : ∀ τ : Ω →+* ℂ_[p], ∃ w, IsPlaceOfEmbedding₃ τ w) (hU : IsOpen (U : Set (Ω ≃ₐ[ℚ] Ω))) {ι : Type} (f : ι → (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) (c : ι → ℂ_[p])
    (h : ∀ i, IsFiniteRankAdditiveMap U (f i)) (T : Finset ι) : IsFiniteRankAdditiveMap U (∑ i ∈ T, c i • f i) ∧ a (∑ i ∈ T, c i • f i) = ∑ i ∈ T, c i • a (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨isFiniteRankAdditiveMap_zero hU, characterType_eq_zero_of_eqOn_zero ha hw (isFiniteRankAdditiveMap_zero hU) fun _ _ => rfl⟩
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    exact ⟨isFiniteRankAdditiveMap_smul_add _ (h i) ih.1, (ha U _ (h i)).1 _ _ ih.1⟩
end

theorem thO2 : PlacesOfPadicEmbeddings → O2 := by
  intro hP p _ Ω _ _ _ a D _ _ χ f s τ₀ ha hχ hf hc hs
  classical
  obtain ⟨p1, p2, -⟩ := hP p Ω
  have hw : ∀ τ : Ω →+* ℂ_[p], ∃ w, IsPlaceOfEmbedding₃ τ w := fun τ => (p1 τ).imp fun _ h => h.2.2
  have hU := (hf 1).1
  have hb : ∀ r (g : Ω ≃ₐ[ℚ] Ω), a (f r) (τ₀.comp g) = a (f (r * χ g)) τ₀ := fun r g => by
    rw [← (ha _ _ (hf r)).2.2.1, characterType_congr ha hw (hf (r * χ g)) (hc r g)]
  have key : Fintype.linearCombination ℂ_[p] s ∈ Submodule.span ℂ_[p] (Set.range fun t => Fintype.linearCombination ℂ_[p] fun r => a (f (r * t)) τ₀) := by
    refine mem_span_of_iInf_ker_le_ker fun c h => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul] at h ⊢
    obtain ⟨h1, h2⟩ := isFiniteRankAdditiveMap_sum_and_characterType_sum ha hw hU f c hf Finset.univ
    refine hs c fun x hx => ?_
    have := (ha _ _ h1).2.1 (funext fun τ => by
      obtain ⟨g, rfl⟩ := p2 τ₀ τ
      simp only [h2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, h, Pi.zero_apply]) x hx
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 key
  refine ⟨e, fun r g => ?_⟩
  have := DFunLike.congr_fun he (Pi.single (r * χ g) 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.linearCombination_apply_single, one_smul] at this
  rw [(isFiniteRankAdditiveMap_sum_and_characterType_sum ha hw hU _ e (fun t => hf (r * t)) Finset.univ).2, ← this]
  simp only [Finset.sum_apply, Pi.smul_apply, hb, mul_right_comm r]
end ProPGrothendieck.MeasureValuedCocycles
