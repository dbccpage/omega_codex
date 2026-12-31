import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.DiscSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Sequence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Tower
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index

variable {𝔉 : MumfordTateTateForms.LG.Families}
open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw ProP.Count Bound.Nearby

namespace Taylor

variable {G : Set ℂ} {ψ : ℂ → ℂ} {σ σ' : ℂ ≃+* ℂ} {c : ℂ}

theorem mem_hull_of_mem (hc : c ∈ G) : c ∈ hull G :=
  isIntegral_algebraMap (x := (⟨c, Algebra.subset_adjoin hc⟩ : Algebra.adjoin ℚ G))

theorem mem_hull_of_isAlgebraic (hc : IsAlgebraic ℚ c) : c ∈ hull G :=
  hc.isIntegral.tower_top (A := Algebra.adjoin ℚ G)

theorem mem_hull_of_isIntegral (hc : IsIntegral (hull G) c) : c ∈ hull G := by
  have h (R : Type) [CommRing R] [Algebra R ℂ] : IsIntegral (integralClosure R ℂ) c → IsIntegral R c :=
    isIntegral_trans c
  exact h (Algebra.adjoin ℚ G) hc

theorem apply_mem_hull (hσ : ∀ c ∈ G, σ c = c) (hc : c ∈ hull G) : σ c ∈ hull G :=
  IsIntegral.map_of_comp_eq (.id (Algebra.adjoin ℚ G)) σ.toRingHom (RingHom.ext fun a =>
    Eq.symm (AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ ℂ) hσ a.2)) hc

theorem exists_mul_of_lifts {J : Type} {u v : J → ℂ} (hψ : IsSpecialisation G ψ) (hσ : Lifts G ψ σ σ')
    (hu : ∀ i, u i ∈ hull G) (hv : ∀ i, v i ∈ hull G) {k : J} (hk : ψ (v k) ≠ 0)
    (h : ∀ i, σ (u i) = c * v i) : ∃ c', ∀ i, σ' (ψ (u i)) = c' * ψ (v i) := by
  have e i k : σ' (ψ (u i)) * ψ (v k) = ψ (c * v i * v k) := by
    rw [← h, hψ.map_mul _ (apply_mem_hull hσ.1 (hu i)) _ (hv k), hσ.2 _ (hu i)]
  exact ⟨σ' (ψ (u k)) / ψ (v k), fun i => by rw [div_mul_eq_mul_div, eq_div_iff hk, e, e, mul_right_comm]⟩

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {ι : ℂ ≃+* ℂ_[p]} {z : Fin n → ℂ} {x x' : Fin n → ℂ_[p]}

abbrev complexVal (ι : ℂ ≃+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) (f : BaseFunction Φ) : ℂ :=
  ι.symm (Φ.val ι.toRingHom z x (MumfordTateTateForms.LG.ext Φ f))

theorem complexVal_mem {N : ℕ} (h : Std Φ K l) (hz : z ∈ Φ.T) [FiniteDimensional ℚ (Φ.fld z)]
    (hg : Φ.Good ι.toRingHom z) (hx : Φ.Near ι.toRingHom z x) {X : Tow Φ K N} {f : BaseFunction Φ} (hf : f ∈ X.S) :
    complexVal ι z x f ∈ algebraicOver (Set.range (ι.symm ∘ x)) ∧
      complexVal ι z x f ∈ hull (complexVal ι z x '' generators Φ) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : X.S →+* ℂ, ∀ f, φ f = complexVal ι z x f.1 :=
    let ⟨φ, hφ⟩ := val_hom h X _ hz hg hx; ⟨ι.symm.toRingHom.comp φ, fun f => congrArg ι.symm (hφ f).1⟩
  rw [← hφ ⟨f, hf⟩]
  refine ⟨isAlgebraic_map h φ _ (fun i => ?_) _,
    mem_hull_of_isIntegral (isIntegral_map φ _ (fun f => ?_) _)⟩
  · exact IntermediateField.subset_adjoin _ _
      ⟨i, ((hφ (X.y i)).trans (congrArg ι.symm (value_extendZero_coordinate h.fam _ hz x i))).symm⟩
  refine mem_of_generators ((hull _).comap φ) (fun c hc => ?_) fun f hf => ?_
  · rw [Subring.mem_comap, hφ, complexVal, val_cst h.fam _ hz]
    exact mem_hull_of_isAlgebraic (by simpa using isAlgebraic_of_cst_mem h hz hc)
  · rw [Subring.mem_comap, hφ]
    exact mem_hull_of_mem ⟨f.1, hf, rfl⟩

theorem mem_gal_of_lifts [Fact l.Prime] (h : Std Φ K l) (hz : z ∈ Φ.T) [FiniteDimensional ℚ (Φ.fld z)]
    (hg : Φ.Good ι.toRingHom z) (hx : Φ.Near ι.toRingHom z x) (hx' : Φ.Near ι.toRingHom z x')
    (X : ∀ ν, Tow Φ K (l ^ ν)) (hψ : IsSpecialisation (complexVal ι z x '' generators Φ) ψ)
    (hval : ∀ ν, ∀ f ∈ (X ν).S, ψ (complexVal ι z x f) = complexVal ι z x' f)
    (hσ : Lifts (complexVal ι z x '' generators Φ) ψ σ σ') {L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ L] (hL : ∀ c ∈ L, σ c = c) {γ : Mx g ℤ_[l]}
    (hγ : Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom z x F)))) (Φ.val ι.toRingHom z x) γ) :
    γ ∈ Φ.Gal ι.toRingHom L z x' := by
  let τ := (ι.symm.trans σ').trans ι
  let F := (τ.toRingHom.eqLocusField (.id _)).toIntermediateField (K := ℚ) fun r => by simp
  have hF {y} (h : σ' (ι.symm y) = ι.symm y) : y ∈ F := ι.eq_symm_apply.1 h
  have hgen {f} (hf : f ∈ generators Φ) : Φ.val ι.toRingHom z x' (MumfordTateTateForms.LG.ext Φ f) ∈ F := by
    have := hσ.2 _ (mem_hull_of_mem ⟨f, hf, rfl⟩)
    rw [hσ.1 _ ⟨f, hf, rfl⟩, hval 0 f ((X 0).le (generators_subset hf))] at this
    exact hF this.symm
  have hfix : Φ.Kx ι.toRingHom L z x' ≤ F := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · rw [← val_res h.fam _ hz]
      exact hgen (.inl rfl)
    · have halg : IsAlgebraic ℚ c := IntermediateField.isAlgebraic_iff.1 (.of_finite ℚ (⟨c, hc⟩ : L))
      have := hσ.2 _ (mem_hull_of_isAlgebraic halg)
      rw [hL c hc, hψ.fixesAlgebraic c halg] at this
      exact hF (by simpa using this.symm)
    · rw [← value_extendZero_coordinate h.fam ι.toRingHom hz x' i]
      exact hgen (.inr (.inr ⟨i, rfl⟩))
  refine ⟨.ofRingEquiv (f := τ) fun y => hfix y.2, fun ν m m' hm => ?_⟩
  obtain ⟨c, hc⟩ := hγ ν m m' hm
  obtain ⟨φ, hφ⟩ := val_hom h (X ν) _ hz hg hx'
  obtain ⟨k, hk⟩ := (((X ν).sep _ φ).2.2 m').1
  rw [(hφ _).1] at hk
  have hmem m i := (complexVal_mem h hz hg hx ((X ν).fibreDerivative_mem m i 0)).2
  have hY m i := hval ν _ ((X ν).fibreDerivative_mem m i 0)
  simp only [← val_Y h.fam _ hz] at hc ⊢
  obtain ⟨c', hc'⟩ := exists_mul_of_lifts (c := ι.symm c) (k := k) hψ hσ (hmem m) (hmem m')
    (by rwa [hY, complexVal, ι.symm.map_ne_zero_iff])
    fun i => (ι.eq_symm_apply.2 (hc i)).trans (map_mul _ _ _)
  simp only [hY] at hc'
  exact ⟨ι c', fun i => (congrArg ι (hc' i)).trans (by rw [map_mul, ι.apply_symm_apply])⟩

end Taylor

open Taylor in
theorem specialisationsExist_of {K₀ K : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime]
    [Fact p.Prime] {Φ : Raw K₀ n g} (h : Std Φ K l) (X : ∀ ν, Tow Φ K (l ^ ν)) {ι : ℂ ≃+* ℂ_[p]}
    {z : Fin n → ℂ} {x : Fin n → ℂ_[p]} (A : Bound.Approximation x) (hz : z ∈ Φ.T)
    [FiniteDimensional ℚ (Φ.fld z)] (hg : Φ.Good ι.toRingHom z) (sheet : Φ.OnEtaleSheet ι.toRingHom z)
    (hx : Φ.Near ι.toRingHom z x) (halg : ∀ i, IsAlgebraic ℚ_[p] (x i)) :
    ∃ (Ψ : Specialisations ι (Set.range (ι.symm ∘ x))) (G : Finset ℂ), Ψ.filter = A.filter ∧
      Ψ.scale = A.scale ∧ ↑G ⊆ algebraicOver (Set.range (ι.symm ∘ x)) ∧ ∀ᶠ j in A.filter,
      ∀ σ ∈ decompositionSet G (Ψ.map j), ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
        (∀ c ∈ K, σ c = c) → ∀ γ : Mx g ℤ_[l],
        Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom z x F)))) (Φ.val ι.toRingHom z x) γ →
        γ ∈ Φ.Gal ι.toRingHom K z (A.point j) := by
  obtain ⟨T, hT, hTx⟩ :=
    exists_shrinks (tendsto_point A) (eventually_aeval_point A (norm_le_one_of_near hg hx))
  obtain ⟨Ψ, hfilter, exists_pow_mul_mem₂, hmap⟩ := exists_specialisations ι A hT hTx halg
  obtain ⟨G, hG⟩ := ((finite_generators Φ).image (complexVal ι z x)).exists_finset_coe
  obtain ⟨φ, hφ⟩ := val_reg h _ hz hg hx
  have hint f (hf : f ∈ generators Φ) :
      ∀ᶠ j in A.filter, (T j).series (Φ.val ι.toRingHom z x (MumfordTateTateForms.LG.ext Φ f)) ∈ IntS p 1 := by
    rw [← (hφ ⟨f, generators_subset hf⟩).1]
    exact eventually_term_mem ⟨_, hT _⟩ (hφ _).2.1
  refine ⟨Ψ, G, hfilter, exists_pow_mul_mem₂, hG ▸ Set.image_subset_iff.2 fun f hf =>
    (complexVal_mem h hz hg hx ((X 0).le (generators_subset hf))).1, ?_⟩
  filter_upwards [hT.eventually_isSpecialisation ι G, eventually_all.2 hTx,
    (finite_generators Φ).eventually_all.2 hint]
  rw [hG, hmap]
  rintro j hψ hpoint hint σ ⟨σ', hσ⟩ L _ hL γ hγ
  refine mem_gal_of_lifts h hz hg hx (near_point A hx j) X hψ (fun ν f hf => ?_) hσ hL hγ
  rw [Arc.complexValue, ι.apply_symm_apply,
    value_val h hz hg sheet hx (A.norm_sub_lt_one j) (T j) hpoint hint ⟨f, hf⟩]

theorem specialisationsExist : SpecialisationsExist := by
  intro K₀ n g l _ Φ hΦ p _ ι z x A hz fin hg
  have h : Std Φ (Φ.fld z) l := ⟨hΦ, le_sup_left, fin⟩
  exact specialisationsExist_of h (fun ν => (tow_gen h ν).choose) A hz hg
    (.inl (hg.ne_two h.invertsTwo.out))

end MainClauses.AnabelianReciprocity.ProP.Index
