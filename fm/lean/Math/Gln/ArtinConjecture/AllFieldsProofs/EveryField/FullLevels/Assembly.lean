import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.LiftingStep
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Polarisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Limit
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

theorem smulOrder_mul {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R} {a b : Mat n R}
    (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ 𝒜) : a * b ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr y hy => ?_) (fun y z hy hz => ?_)
  · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (𝒜.mul_mem hy hb)
  · rw [add_mul]; exact add_mem hy hz

theorem smulOrder_transpose {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R} {a : Mat n R}
    (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) (ha : a ∈ I • 𝒜.toSubmodule) : a.transpose ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr y hy => ?_) (fun y z hy hz => ?_)
  · rw [Matrix.transpose_smul]; exact Submodule.smul_mem_smul hr (htr y hy)
  · rw [Matrix.transpose_add]; exact add_mem hy hz

theorem smulOrder_le {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} (I : Ideal R) :
    I • 𝒜.toSubmodule ≤ 𝒜.toSubmodule := Submodule.smul_le_right

theorem cong_refl {R : Type} [CommRing R] (J : Submodule R (Mat n R)) (a : Mat n R) : Cong J a a :=
  ⟨0, J.zero_mem, by simp⟩

theorem cong_trans {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R} {a b c : Mat n R}
    (hab : Cong (I • 𝒜.toSubmodule) a b) (hbc : Cong (I • 𝒜.toSubmodule) b c) : Cong (I • 𝒜.toSubmodule) a c := by
  obtain ⟨e, he, rfl⟩ := hab
  obtain ⟨f, hf, rfl⟩ := hbc
  exact ⟨e + f + e * f, add_mem (add_mem he hf) (smulOrder_mul he (smulOrder_le I hf)), by noncomm_ring⟩

theorem cong_mono {R : Type} [CommRing R] {J J' : Submodule R (Mat n R)} (h : J ≤ J') {a b : Mat n R}
    (hab : Cong J a b) : Cong J' a b :=
  let ⟨e, he, h'⟩ := hab; ⟨e, h he, h'⟩

theorem inv_one_add_sub_one_mem {R : Type} [CommRing R] [IsLocalRing R] {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R}
    (hfg : 𝒜.toSubmodule.FG) (hI : I ≤ IsLocalRing.maximalIdeal R) {a : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) :
    (1 + a)⁻¹ - 1 ∈ I • 𝒜.toSubmodule := by
  have hmul : ∀ y ∈ 𝒜, a * y ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := fun y hy =>
    Submodule.smul_mono_left hI (smulOrder_mul ha hy)
  have h1a : (1 : Mat n R) + a ∈ 𝒜 := add_mem (one_mem 𝒜) (smulOrder_le I ha)
  have hle : 𝒜.toSubmodule ≤ 𝒜.toSubmodule.map (LinearMap.mulLeft R (1 + a)) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro y hy
    have e : y = (1 + a) * y + -(a * y) := by noncomm_ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem hy))
      (Submodule.mem_sup_right (neg_mem (hmul y hy)))
  obtain ⟨b, hb, hab⟩ := Submodule.mem_map.1 (hle (one_mem 𝒜))
  simp only [LinearMap.mulLeft_apply] at hab
  rw [Matrix.inv_eq_right_inv hab]
  have e : b - 1 = -(a * b) := by
    conv_lhs => rw [← hab]
    noncomm_ring
  rw [e]
  exact neg_mem (smulOrder_mul ha hb)

theorem isPrimeSet_pPlaces : IsPrimeSet D.F.toSubgroup (pPlaces p) :=
  ⟨fun _ _ _ hw => Place.smul_mem_pPlaces.mpr hw,
    (Set.finite_singleton _).subset (Set.image_subset_iff.2 fun _ hw => hw)⟩

theorem mul_c_mem_k {g : 𝔾 p} (hg : g ∈ D.F) (hgk : g ∉ D.k) : g * complexConjugation p ∈ D.k := by
  refine ⟨mul_mem hg D.c_mem, ?_⟩
  refine (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 ?_
  exact iff_of_false (fun h => hgk ⟨hg, h⟩) (fun h => D.c_notMem ⟨D.c_mem, h⟩)

theorem start {R : Type} [CommRing R] {Z : Set (Place p)} {𝒜 : Subalgebra R (Mat n R)} {𝔪 : Ideal R}
    {𝔠 : Place p → Ideal R} {J : Submodule R (Mat n R)} {c x : 𝔾 p → Mat n R} (hO : IsOrder D 𝒜 c x)
    (hx : IsPar D Z 𝔠 J x) {σ : Type} {v : σ → Place p} (hv : IsReps D.F.toSubgroup (pPlaces p) v) :
    IsOrdSol D Z 𝒜 𝔪 𝔠 J J c x v 0 where
  cont := hx.cont
  res := hx.res
  mul := hx.mul
  pol := hx.pol
  unr := hx.unr
  chart := hx.chart
  mem := hO.mem
  memΓ g hg := by
    have : x g ∈ Submodule.span R (x '' D.Γ) := Submodule.subset_span ⟨g, hg, rfl⟩
    rwa [hO.span] at this
  span := by rw [hO.span]; exact sup_eq_left.2 Submodule.smul_le_right
  frame i g hg hk := by
    simpa [hO.wild _ (hv.mem i) g hg hk] using cong_refl J (c g)
  frame' i g hg hk := by
    simpa [hO.wild _ (Place.smul_mem_pPlaces.mpr (hv.mem i)) g hg hk] using cong_refl J (c g)

theorem full_of_fills {M₁ M₂ : Subgroup (𝔾 p)} (hQ : IsTrivialisingSubgroupPair D n M₁ M₂) {Z : Set (Place p)} (hZ : ArtinSoluble.IsLevel D.K.G Z)
    (hZF : IsStable D.F Z) (hZA : ∀ w ∈ Z, w ∈ pPlaces p ∨ (w.IsMoving ∧ w.D ≤ D.Γ)) (hF : Fills D M₂ Z) :
    Full n D Z := by
  intro R _ _ _ hp 𝒜 𝔟 𝔠 c x h𝔠 hO hc hx
  set 𝔪 := IsLocalRing.maximalIdeal R with h𝔪
  obtain ⟨r, v, hv⟩ := (isPrimeSet_pPlaces (D := D)).exists_reps
  have hb𝔪 : 𝔟 ≤ 𝔪 :=
    ((h𝔠 (D.B.place 1)).1).trans (IsLocalRing.le_maximalIdeal (h𝔠 (D.B.place 1)).2.1)
  have hI : ∀ i : ℕ, 𝔪 ^ i * 𝔟 ≤ 𝔟 := fun i => Ideal.mul_le_right
  have hIA : ∀ i : ℕ, (𝔪 ^ i * 𝔟) • 𝒜.toSubmodule ≤ 𝔟 • 𝒜.toSubmodule := fun i =>
    Submodule.smul_mono_left (hI i)
  let P : ℕ → ((𝔾 p → Mat n R) × (Fin r → Mat n R)) → Prop := fun i s =>
    IsOrdSol D Z 𝒜 𝔪 𝔠 ((𝔪 ^ i * 𝔟) • 𝒜.toSubmodule) ((𝔪 ^ i * 𝔟) • 𝒜.toSubmodule) c s.1 v s.2 ∧
      ∀ j, s.2 j ∈ 𝔟 • 𝒜.toSubmodule
  have h0 : P 0 (x, 0) := by
    refine ⟨?_, fun j => zero_mem _⟩
    rw [pow_zero, one_mul]
    exact start hO hx hv
  have hstep : ∀ i s, P i s → ∃ s', P (i + 1) s' ∧
      (∀ g ∈ D.k, Cong ((𝔪 ^ i * 𝔟) • 𝒜.toSubmodule) (s'.1 g) (s.1 g)) ∧
      ∀ j, s'.2 j - s.2 j ∈ (𝔪 ^ i * 𝔟) • 𝒜.toSubmodule := by
    rintro i ⟨y, e⟩ ⟨hy, he⟩
    have h𝔠i : ∀ w, 𝔪 ^ i * 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w := fun w =>
      ⟨(hI i).trans (h𝔠 w).1, (h𝔠 w).2⟩
    obtain ⟨y₁, e₁, f₁, hy₁, hc₁, he₁, hf₁⟩ := exists_step hQ hZ hZF hZA hp 𝒜 (𝔪 ^ i * 𝔟) 𝔠 c y hv e h𝔠i hO.gen
      hO.transpose hO.normal hc (fun j => Submodule.smul_mono_left hb𝔪 (he j)) hF hy
    have he₁b : ∀ j, e₁ j ∈ 𝔟 • 𝒜.toSubmodule := fun j => by
      simpa using add_mem (hIA i (he₁ j)) (he j)
    obtain ⟨y₂, e₂, hy₂, hc₂, he₂⟩ := exists_polar hZ hZF hZA hp 𝒜 (𝔪 ^ i * 𝔟) 𝔠 c y₁ hv e₁ h𝔠i hO.gen
      hO.transpose hO.normal hc (fun j => Submodule.smul_mono_left hb𝔪 (he₁b j)) f₁ hy₁ (fun j => (hf₁ j).1) (fun j => (hf₁ j).2)
    refine ⟨(y₂, e₂), ⟨?_, fun j => ?_⟩, fun g hg => cong_trans (hc₂ g hg) (hc₁ g hg), fun j => ?_⟩
    · rw [pow_succ', mul_assoc]
      exact hy₂
    · simpa using add_mem (hIA i (he₂ j)) (he₁b j)
    · simpa using add_mem (he₂ j) (he₁ j)
  choose f hf using hstep
  let T : (i : ℕ) → {s // P i s} := fun i =>
    Nat.rec (motive := fun i => {s // P i s}) ⟨(x, 0), h0⟩ (fun i s => ⟨f i s.1 s.2, (hf i s.1 s.2).1⟩) i
  obtain ⟨x', e', hx', hcong, he', hfr, hfr'⟩ := exists_limit 𝒜 𝔟 𝔠 (fun w => (h𝔠 w).1) c v
    (fun i => (T i).1.1) (fun i => (T i).1.2) (fun i => (T i).2.1)
    (fun i => (hf i (T i).1 (T i).2).2.1) (fun i => (hf i (T i).1 (T i).2).2.2) (fun j => zero_mem _)
  refine ⟨x', hx', hcong, fun w hw => ?_⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
  by_cases hgk : g ∈ D.k
  · refine ⟨g⁻¹, inv_mem hgk, e' i, he' i, ?_⟩
    rw [inv_smul_smul]
    exact hfr i
  · refine ⟨(g * complexConjugation p)⁻¹, inv_mem (mul_c_mem_k hg hgk), ((1 + e' i).transpose)⁻¹ - 1, ?_, ?_⟩
    · obtain ⟨s, -, hs⟩ := hO.gen
      rw [Matrix.transpose_add, Matrix.transpose_one]
      exact inv_one_add_sub_one_mem ⟨s, hs⟩ hb𝔪 (smulOrder_transpose hO.transpose (he' i))
    · have e : (g * complexConjugation p)⁻¹ • g • v i = complexConjugation p • v i := by
        rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_eq_of_mul_eq_one_right complexConjugation_sq₂]
      rw [e, add_sub_cancel]
      exact hfr' i

end ArtinAllFieldsProofs.EventuallyFullOrder
