import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.QuadraticBaseChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionGenerator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetShalikaBound

theorem two_grp {G : Type*} [Group G] (h : Nat.card G = 2) :
    ∃ σ : G, σ ≠ 1 ∧ σ * σ = 1 ∧ ∀ τ : G, τ = 1 ∨ τ = σ := by
  obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 h
  have hall : ∀ x : G, x = a ∨ x = b := fun x => by
    have : x ∈ ({a, b} : Set G) := hu ▸ Set.mem_univ x
    simpa using this
  have hex : ∃ σ : G, σ ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hab ((hc a).trans (hc b).symm)
  obtain ⟨σ, hσ⟩ := hex
  have hd : ∀ τ : G, τ = 1 ∨ τ = σ := by
    intro τ
    by_contra hc
    push Not at hc
    rcases hall τ with h1 | h1 <;> rcases hall σ with h2 | h2 <;> rcases hall (1 : G) with h3 | h3
    all_goals first
      | exact hc.1 (h1.trans h3.symm)
      | exact hc.2 (h1.trans h2.symm)
      | exact hσ (h2.trans h3.symm)
  refine ⟨σ, hσ, ?_, hd⟩
  rcases hd (σ * σ) with h1 | h1
  · exact h1
  · exact absurd (mul_eq_left.1 h1) hσ

theorem root {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [IsGalois k k']
    [FiniteDimensional k k'] (σ : Gal(k'/k)) (h1 : σ ≠ 1) (h2 : σ * σ = 1) (h3 : ∀ τ : Gal(k'/k), τ = 1 ∨ τ = σ) :
    ∃ (d : 𝓞 k) (δ : k'), d ≠ 0 ∧ δ ^ 2 = algebraMap k k' d ∧ ¬ IsSquare (d : k) := by
  have hx : ∃ x : k', σ x ≠ x := by
    by_contra hc
    push Not at hc
    exact h1 (AlgEquiv.ext hc)
  obtain ⟨x, hx⟩ := hx
  have hss : σ (σ x) = x := by
    have := congrArg (fun τ : Gal(k'/k) => τ x) h2
    simpa using this
  set e : k' := x - σ x with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hse : σ e = -e := by rw [he, map_sub, hss]; ring
  have hfix : ∀ f : Gal(k'/k), f (e ^ 2) = e ^ 2 := by
    intro f
    rcases h3 f with rfl | rfl
    · rfl
    · rw [map_pow, hse]; ring
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := k) (E := k') (e ^ 2)).2 hfix
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 k) c
  have hb0 : (b : 𝓞 k) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbk : algebraMap (𝓞 k) k b ≠ 0 := by
    simpa using hb0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact he0 ((pow_eq_zero_iff (two_ne_zero)).1 hc.symm)
  have hdk : ((a * b : 𝓞 k) : k) = (algebraMap (𝓞 k) k b) ^ 2 * c := by
    rw [← hab]
    have : ((a * b : 𝓞 k) : k) = algebraMap (𝓞 k) k a * algebraMap (𝓞 k) k b := map_mul _ _ _
    rw [this]
    field_simp
  set δ : k' := algebraMap k k' (algebraMap (𝓞 k) k b) * e with hδ
  have hδ0 : δ ≠ 0 := mul_ne_zero (by simpa using hbk) he0
  have hsδ : σ δ = -δ := by rw [hδ, map_mul, hse, AlgEquiv.commutes]; ring
  have hsq : δ ^ 2 = algebraMap k k' ((a * b : 𝓞 k) : k) := by
    rw [hdk, map_mul, map_pow, hc, hδ]; ring
  refine ⟨a * b, δ, ?_, hsq, ?_⟩
  · intro h0
    rw [h0] at hsq
    have : δ ^ 2 = 0 := by rw [hsq]; simp
    exact hδ0 ((pow_eq_zero_iff (two_ne_zero)).1 this)
  · rintro ⟨r, hr⟩
    rw [hr, map_mul] at hsq
    have hf : (δ - algebraMap k k' r) * (δ + algebraMap k k' r) = 0 := by
      linear_combination hsq
    have hk : ∃ t : k, δ = algebraMap k k' t := by
      rcases mul_eq_zero.1 hf with h | h
      · exact ⟨r, sub_eq_zero.1 h⟩
      · exact ⟨-r, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩
    obtain ⟨t, ht⟩ := hk
    have : σ δ = δ := by rw [ht, AlgEquiv.commutes]
    rw [hsδ] at this
    have h2δ : (2 : k') * δ = 0 := by linear_combination -this
    exact hδ0 ((mul_eq_zero.1 h2δ).resolve_left two_ne_zero)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → NumberFieldPlaces.St_up → NumberFieldPlaces.St_sqrt → IsobaricUniqueness.St_law → Hk.St_gal → Rq.St_leg → QuadraticExtensionDataOffLargeSets := by
  intro _ hq3 _ hsqrt hlaw hgal hleg k k' _ _ _ _ _ hfr
  have : Algebra.IsQuadraticExtension k k' := ⟨hfr⟩
  have : FiniteDimensional k k' := Module.finite_of_finrank_pos (by omega)
  have : IsGalois k k' := inferInstance
  have hcard : Nat.card Gal(k'/k) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfr]
  obtain ⟨σ, h1, h2, h3⟩ := two_grp hcard
  obtain ⟨d, δ, hd0, hδ, hns⟩ := root σ h1 h2 h3
  obtain ⟨T, hT, -⟩ := hq3 k (2 * d) (mul_ne_zero two_ne_zero hd0)
  have G := hgal k k'
  refine ⟨leg d, σ, T, fun S hS S' hov => ?_⟩
  have hin : ∀ v : Pl k, 2 * d ∈ v.asIdeal → v ∈ S := fun v hv => hS ((hT v).2 hv)
  have law : QuadLaw k' (leg d) S := hsqrt k k' d δ hfr hδ hns S hin
  refine ⟨law, hov, fun w => (G.under σ w).1, fun w => ?_, fun w hw hκ => ?_, fun w hw => ?_,
    hleg k d S fun v hv h => hv (hin v h)⟩
  · rw [← G.mul, h2, G.one]
  · have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hov w).2 h)
    rcases law _ hv with ⟨-, w1, w2, hne, hiff, -, -⟩ | ⟨hm, -⟩
    · have key : ∀ w' : Pl k', w' ≠ w → w'.under (𝓞 k) = w.under (𝓞 k) → Hk.gal σ w ≠ w := by
        intro w' hne' hu
        obtain ⟨τ, hτ⟩ := G.trans w w' hu.symm
        rcases h3 τ with rfl | rfl
        · rw [G.one] at hτ; exact absurd hτ.symm hne'
        · rw [hτ]; exact hne'
      rcases (hiff w).1 rfl with rfl | rfl
      · exact key w2 hne.symm ((hiff w2).2 (Or.inr rfl))
      · exact key w1 hne ((hiff w1).2 (Or.inl rfl))
    · rw [hκ] at hm
      norm_num at hm
  · have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hov w).2 h)
    have hsi : Split k' (w.under (𝓞 k)) ∨ Inert k' (w.under (𝓞 k)) := by
      rcases law _ hv with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact ((hlaw k k' hfr).1 _).1 hsi w rfl

end GeneralLinearForms.Proofs₂.QuadraticExtensionGenerator
