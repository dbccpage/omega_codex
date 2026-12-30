import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Tails
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {L L' : Subfield F} {γ δ : RingAut F} {f : ℕ} {ω : PadicAlgCl p}

theorem norm_natCast_eq_one (hf : ¬ p ∣ f) : ‖(f : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hf

omit [Fact p.Prime] in
theorem ne_zero_of_not_dvd (hf : ¬ p ∣ f) : f ≠ 0 := fun h => hf (h ▸ dvd_zero p)

theorem norm_eq_one_of_pow_eq_one (hf : f ≠ 0) (h : ω ^ f = 1) : ‖ω‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hf).1 (by rw [← norm_pow, h, norm_one])

theorem eq_one_of_norm_sub_one_lt (hf : ¬ p ∣ f) (h : ω ^ f = 1) (hω : ‖ω - 1‖ < 1) : ω = 1 := by
  by_contra hne
  have hnorm := norm_eq_one_of_pow_eq_one (ne_zero_of_not_dvd hf) h
  have hsum : (∑ i ∈ Finset.range f, ∑ j ∈ Finset.range i, ω ^ j) * (ω - 1) = -f := by
    rw [Finset.sum_mul]
    simp only [geom_sum_mul]
    simp [geom_sum_eq hne, h]
  have hle : ‖∑ i ∈ Finset.range f, ∑ j ∈ Finset.range i, ω ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by simp [hnorm]
  have := (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt hω
  rw [← norm_mul, hsum, norm_neg, norm_natCast_eq_one hf] at this
  exact this.false

theorem padic_mem_padicSubfield (B : Finset F) (c : ℚ_[p]) :
    algebraMap (PadicAlgCl p) F (algebraMap _ _ c) ∈ padicSubfield p B :=
  Subfield.subset_closure (.inr ⟨c, rfl⟩)

theorem exists_algEquiv_constants (hL : ∀ c : ℚ_[p], algebraMap (PadicAlgCl p) F (algebraMap _ _ c) ∈ L)
    (hγ : ∀ z ∈ L, γ z = z) :
    ∃ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ c, γ (algebraMap _ F c) = algebraMap _ F (g c) := by
  obtain ⟨g, hg⟩ := ProPGrothendieck.CurveTowers.M.ci_cst (p := p) γ fun c => hγ _ (hL c)
  exact ⟨.ofRingEquiv (f := g) fun c =>
    (algebraMap (PadicAlgCl p) F).injective ((hg _).symm.trans (hγ _ (hL c))), hg⟩

theorem inertialOver_anti (h : L ≤ L') : inertialOver p L' ⊆ inertialOver p L :=
  fun _ hγ => ⟨fun z hz => hγ.1 z (h hz), hγ.2⟩

def inertialGroup (hL : ∀ c : ℚ_[p], algebraMap (PadicAlgCl p) F (algebraMap _ _ c) ∈ L) :
    Subgroup (RingAut F) where
  carrier := inertialOver p L
  one_mem' := ⟨fun _ _ => rfl, fun c _ => ⟨c, rfl, by simp⟩⟩
  mul_mem' {γ δ} hγ hδ := by
    refine ⟨fun z hz => (congrArg γ (hδ.1 z hz)).trans (hγ.1 z hz), fun c hc => ?_⟩
    obtain ⟨a, ha, hac⟩ := hδ.2 c hc
    obtain ⟨b, hb, hba⟩ := hγ.2 a
      (by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hac.le hc))
    exact ⟨b, (congrArg γ ha).trans hb,
      by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hba hac)⟩
  inv_mem' {γ} hγ := by
    obtain ⟨g, hg⟩ := exists_algEquiv_constants hL hγ.1
    refine ⟨fun z hz => γ.symm_apply_eq.2 (hγ.1 z hz).symm, g.surjective.forall.2 fun c hc => ?_⟩
    obtain ⟨a, ha, hac⟩ := hγ.2 c ((spectralNorm_eq_of_equiv g c).trans_le hc)
    obtain rfl := (algebraMap (PadicAlgCl p) F).injective ((hg c).symm.trans ha)
    exact ⟨c, γ.symm_apply_eq.2 ha.symm, by rwa [norm_sub_rev]⟩

theorem apply_rootOfUnity (hγ : γ ∈ inertialOver p L) (hf : ¬ p ∣ f) (h : ω ^ f = 1) :
    γ (algebraMap _ F ω) = algebraMap _ F ω := by
  have hnorm := norm_eq_one_of_pow_eq_one (ne_zero_of_not_dvd hf) h
  have hne : ω ≠ 0 := norm_ne_zero_iff.1 (hnorm ▸ one_ne_zero)
  obtain ⟨a, ha, hlt⟩ := hγ.2 ω hnorm.le
  have hpow : a ^ f = 1 := (algebraMap (PadicAlgCl p) F).injective (by
    rw [map_pow, ← ha, ← map_pow, ← map_pow, h, map_one, map_one])
  have : a / ω = 1 := eq_one_of_norm_sub_one_lt hf (by rw [div_pow, hpow, h, div_one])
    (by rwa [div_sub_one hne, norm_div, hnorm, div_one])
  rw [ha, (div_eq_one_iff_eq hne).1 this]

theorem mem_inertialOver_of_teichmuller
    (hL : ∀ c : ℚ_[p], algebraMap (PadicAlgCl p) F (algebraMap _ _ c) ∈ L) (hγ : ∀ z ∈ L, γ z = z)
    (h : ∀ c : PadicAlgCl p, ProPGrothendieck.CurveTowers.R.PadicElementCondition c → γ (algebraMap _ F c) = algebraMap _ F c) :
    γ ∈ inertialOver p L := by
  obtain ⟨g, hg⟩ := exists_algEquiv_constants hL hγ
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    (RingHom.eqLocusField g.toRingHom (.id _)).toIntermediateField g.commutes
  exact ⟨hγ, fun c hc => ⟨g c, hg c, ProPGrothendieck.CurveTowers.R.c2_res (K := K)
    (fun a ha => (algebraMap (PadicAlgCl p) F).injective ((hg a).symm.trans (h a ha)))
    (.ofRingEquiv (f := g.toRingEquiv) fun a => a.2) hc⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
