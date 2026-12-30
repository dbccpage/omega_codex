import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.TorsionPointReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.LocalParameters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
noncomputable section
open Filter Topology IsLocalRing
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model
variable {J : Type} [Fintype J] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {H H' : Matrix J J ℂ} {θ f f' g G : (J → ℂ) → ℂ} {x y z t : J → ℂ} {m n N : ℕ}
  {c c' : Chart ι L} {w : (J → ℂ) ⊕ (J → ℂ)}

def pts (c : Chart ι L) : Set ((J → ℂ) ⊕ (J → ℂ)) := {w | w.elim (· ∈ c.gen) (· ∈ c.tube)}

variable (ι) in
def nz (G : (J → ℂ) → ℂ) : Set ((J → ℂ) ⊕ (J → ℂ)) := {w | w.elim (G · ≠ 0) fun x => ‖ι (G x)‖ = 1}

theorem pts_mul : pts (c.mul c') = pts c ∩ pts c' := by ext (z | z) <;> simp [pts]
theorem pts_subset : pts c' ⊆ pts c ↔ c'.gen ⊆ c.gen ∧ c'.tube ⊆ c.tube := Sum.forall

theorem nz_iff (hw : w ∈ pts c) (h : c'.H = m • c.H) (e : ∀ z ∈ c.gen, G z = c'.θ z / c.θ z ^ m) :
    w ∈ nz ι G ↔ w ∈ pts c' := by
  obtain z | z := w
  · have hw : c.θ z ≠ 0 := hw
    simp [nz, pts, Chart.gen, e z hw, hw]
  · have hw : z ∈ c.tube := hw
    show ‖_‖ = 1 ↔ _ ∧ _
    rw [e z (c.tube_subset_gen hw), norm_frac hw, h, and_iff_right hw.1]

theorem IsGood.restrict (hL : IsGood ι L) (le : pts c' ⊆ pts c) (h : c.IsFn G) : c'.IsFn G :=
  (hL.isFn_iff c').2 ⟨h.isReg.subset (pts_subset.1 le).1, fun _ hx => isFn_le h ((pts_subset.1 le).2 hx)⟩

theorem IsGood.compl (hL : IsGood ι L) (h : IsPol L H) (hw : w ∈ pts c) :
    ∃ (m : ℕ) (d : Chart ι L), d.H + c.H = m • H ∧ w ∈ pts d := by
  obtain ⟨m, hm⟩ := Params.exists_pol h c.pol
  have h2 := hm.nsmul two_ne_zero
  obtain ⟨f, hf, k⟩ : ∃ (f : _) (hf : IsInt ι L _ f), w ∈ pts ⟨_, f, h2, hf⟩ := by
    obtain z | z := w
    · obtain ⟨f, hf, e⟩ := h2.exists_ne_zero z
      obtain ⟨n, hn⟩ := (hL.scale h2 hf).exists
      exact ⟨_, hn, mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) e⟩
    · obtain ⟨f, hf, e⟩ := hL.unit hm hw.1
      exact ⟨f, hf, hw.1, e⟩
  exact ⟨2 * m, .mul ⟨_, f, h2, hf⟩ c, by simp only [Chart.mul]; module, pts_mul.ge ⟨k, hw⟩⟩

theorem IsGood.principal (hL : IsGood ι L) (hw : w ∈ pts c) (hw' : w ∈ pts c') :
    ∃ G, c.IsFn G ∧ w ∈ nz ι G ∧ pts c ∩ nz ι G ⊆ pts c' := by
  obtain ⟨m, d, e, k⟩ := hL.compl c.pol hw'
  have I {w} (hw : w ∈ pts c) := nz_iff (c' := d.mul c') hw e fun _ _ => rfl
  exact ⟨_, isFn_div (e ▸ d.int.mul c'.int), (I hw).2 (pts_mul.ge ⟨k, hw'⟩), fun w h => (pts_mul.le ((I h.1).1 h.2)).2⟩

theorem IsGood.eq_top (hL : IsGood ι L) (I : Ideal c.ring)
    (h : ∀ w ∈ pts c, ∃ (G : _) (h : c.IsFn G), elt h ∈ I ∧ w ∈ nz ι G) : I = ⊤ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : c.ring) ^ k ∈ I := by
    have (z : c.gen) : ∃ (m : ℕ) (f : _), m ≠ 0 ∧ IsInt ι L (m • c.H) f ∧ fr c m f ∈ I ∧ f z ≠ 0 := by
      obtain ⟨G, hG, hI, k⟩ := h (.inl z) z.2
      obtain ⟨m, hm, f, hf, e⟩ := (exists_fr (elt hG)).exists
      have k : (elt hG).1 z ≠ 0 := k
      rw [e, fr_apply hf] at k
      exact ⟨m, f, hm, hf, e ▸ hI, left_ne_zero_of_mul k⟩
    choose m f hm hf hI h0 using this
    obtain ⟨n, s, g, hg, e⟩ := c.pol.nullstellensatz c.int.mem _ f (fun i => ⟨c.pol.nsmul (hm i), (hf i).mem⟩)
      fun z hz => ⟨_, h0 ⟨z, hz⟩⟩
    obtain ⟨k, hk⟩ := ((eventually_all_finset s).2 fun i _ => hL.scale (f := g i * c.θ ^ (m i + 1))
      (c.pol.nsmul n.add_one_ne_zero) (by
        rw [show (n + 1) • c.H = n • c.H - m i • c.H + (m i + 1) • c.H by module]
        exact mul_mem_theta (hg i) (c.int.pow _).mem)).exists
    suffices (p : c.ring) ^ k = ∑ i ∈ s, fr c (n + 1) ((p : ℂ) ^ k • (g i * c.θ ^ (m i + 1))) * fr c (m i) (f i) from
      ⟨k, this ▸ I.sum_mem fun i _ => I.mul_mem_left _ (hI i)⟩
    refine ring_ext fun z hz => ?_
    trans p ^ k / c.θ z ^ n * (c.θ ^ n) z
    · exact (div_mul_cancel₀ _ (pow_ne_zero n hz)).symm
    rw [e, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Subalgebra.coe_mul, Pi.mul_apply, fr_apply (hk i hi), fr_apply (hf i), Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    field_simp; ring
  by_contra ne
  obtain ⟨P, hP, le⟩ := I.exists_le_maximal ne
  obtain ⟨x, hx, e⟩ := hL.points c P (hP.isPrime.mem_of_pow_mem k (le hk))
  obtain ⟨G, hG, hI, k⟩ := h (.inr x) hx
  exact ((e _).1 (le hI)).ne k

theorem IsGood.nullstellensatz (hL : IsGood ι L) (c : Chart ι L) {I : Type} (c' : I → Chart ι L)
    (hg : c.gen ⊆ ⋃ i, (c' i).gen) (ht : c.tube ⊆ ⋃ i, (c' i).tube) :
    ∃ (m : ℕ) (s : Finset I) (g : I → (J → ℂ) → ℂ), (∀ i, IsInt ι L (m • c.H - (c' i).H) (g i)) ∧
      c.θ ^ m = ∑ i ∈ s, g i * (c' i).θ := by
  classical
  let W (m : ℕ) (f : (J → ℂ) → ℂ) := ∃ g : I →₀ (J → ℂ) → ℂ, (∀ i, IsInt ι L (m • c.H - (c' i).H) (g i)) ∧
    f = Finsupp.linearCombination _ (fun i => (c' i).θ) g
  have add {m f g} : W m f → W m g → W m (f + g) := fun ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
    ⟨a + b, fun i => (ha i).add (hb i), by rw [map_add, e, e']⟩
  have mul {m f} n : W m f → W (n + m) (c.θ ^ n * f) := fun ⟨a, ha, e⟩ =>
    ⟨c.θ ^ n • a, fun i => by rw [add_smul, add_sub_assoc]; exact (c.int.pow n).mul (ha i), by rw [map_smul, e]; rfl⟩
  let K : Ideal c.ring :=
    { carrier := {u | ∃ m f, W m f ∧ ∀ z : c.gen, f z = c.θ z ^ m * u.1 z}
      zero_mem' := ⟨0, 0, ⟨0, fun _ => isInt_zero, rfl⟩, by simp⟩
      add_mem' := fun ⟨m, f, hf, e⟩ ⟨n, g, hg, e'⟩ => ⟨_, _, add (mul n hf) (add_comm m n ▸ mul m hg), fun z => by
        simp [e z, e' z]; ring⟩
      smul_mem' := by
        rintro u v ⟨m, f, ⟨a, ha, ea⟩, e⟩
        obtain ⟨n, -, g, hg, rfl⟩ := (exists_fr u).exists
        refine ⟨n + m, g * f, ⟨g • a, fun i => ?_, by rw [map_smul, ea]; rfl⟩, fun z => ?_⟩
        · rw [add_smul, add_sub_assoc]; exact hg.mul (ha i)
        · have : c.θ z ≠ 0 := z.2
          simp only [smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply, e z, fr_apply hg, pow_add]; field_simp }
  obtain ⟨m, f, hf, e⟩ := K.eq_top_iff_one.1 <| hL.eq_top K fun w hw => by
    obtain ⟨i, hi⟩ : ∃ i, w ∈ pts (c' i) := by
      obtain z | z := w
      exacts [(Set.mem_iUnion.1 (hg hw) :), (Set.mem_iUnion.1 (ht hw) :)]
    obtain ⟨m, d, e, k⟩ := hL.compl c.pol hi
    refine ⟨_, isFn_div (e ▸ d.int.mul (c' i).int), ⟨m, d.θ * (c' i).θ, ⟨.single i d.θ, fun j => ?_, by simp⟩,
      fun z => (mul_div_cancel₀ _ (pow_ne_zero m z.2)).symm⟩,
      (nz_iff (c' := d.mul (c' i)) hw e fun _ _ => rfl).2 (pts_mul.ge ⟨k, hi⟩)⟩
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [← e, h, add_sub_cancel_right]; exact d.int
    · exact isInt_zero
  obtain ⟨g, hg, eg⟩ := mul 1 hf
  refine ⟨_, g.support, g, hg, Eq.trans (funext fun z => ?_) eg⟩
  by_cases hz : c.θ z = 0
  · simp [hz]
  · simp [e ⟨z, hz⟩, pow_add]

theorem monotone_ideals_stabilize {O B I : Type} [CommRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B] (M : Ideal O)
    [M.IsMaximal] (K : Finset I → Ideal B) (hK : Monotone K) (h : ∀ s, M.map (algebraMap O B) ≤ K s) :
    ∃ s, ∀ t, s ≤ t → K t ≤ K s := by
  have : IsNoetherianRing (O ⧸ M) := let := Ideal.Quotient.field M; inferInstance
  have := Algebra.FiniteType.of_restrictScalars_finiteType O (O ⧸ M) (B ⧸ M.map (algebraMap O B))
  have := Algebra.FiniteType.isNoetherianRing (O ⧸ M) (B ⧸ M.map (algebraMap O B))
  obtain ⟨s, -, hs⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True)
    (fun s => (K s).map (Ideal.Quotient.mk (M.map (algebraMap O B)))) ⟨∅, trivial⟩
  exact ⟨s, fun t le g hg => (Ideal.mem_quotient_iff_mem (h s)).1
    (hs (j := t) trivial (Ideal.map_mono (hK le)) (Ideal.mem_map_of_mem _ hg))⟩

theorem IsGood.finite_subcover (hL : IsGood ι L) {I : Type} (d : I → Chart ι L) :
    ∃ s : Finset I, ⋃ i ∈ s, (d i).tube = ⋃ i, (d i).tube := by
  classical
  have key (c : Chart ι L) : ∃ s : Finset I, ∀ x ∈ c.tube, ∀ i, x ∈ (d i).tube → ∃ i ∈ s, x ∈ (d i).tube := by
    have := hL.finiteType c
    obtain ⟨s, hs⟩ := monotone_ideals_stabilize (maximalIdeal (complexPadicIntegers ι))
      (fun s : Finset I => ⨅ (x : c.gen) (hx) (_ : ∀ i ∈ s, x.1 ∉ (d i).tube), idealAt x hx)
      (fun s t le => iInf₂_mono fun _ _ => iInf_const_mono fun h i hi => h i (le hi))
      fun s => le_iInf₂ fun x hx => le_iInf fun _ => special_le x hx
    refine ⟨s, fun x hx i hi => ?_⟩
    obtain ⟨G, hG, e, le⟩ := hL.principal (w := .inr x) (c := c) (c' := d i) hx hi
    have := hs _ (Finset.subset_insert i s) (x := elt hG)
    simp only [Ideal.mem_iInf, mem_idealAt] at this
    by_contra! k
    exact (this (fun y hy h => (isFn_le hG hy).lt_of_ne fun e => h i (by simp) (le (a := .inr y) ⟨hy, e⟩))
      ⟨x, c.tube_subset_gen hx⟩ hx k).ne e
  choose s hs using key
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty I
  · exact ⟨∅, by simp⟩
  have h := (d i₀).pol.nsmul two_ne_zero
  obtain ⟨r, y, b, hy, hb, e⟩ := hL.basis h
  refine ⟨Finset.univ.biUnion fun j => s ⟨_, _, h, hb j⟩, (Set.iUnion₂_subset_iUnion _ _).antisymm
    (Set.iUnion_subset fun i x hx => ?_)⟩
  obtain ⟨j, hj⟩ : ∃ j, x ∈ Chart.tube ⟨_, _, h, hb j⟩ := by
    obtain ⟨u, hu, k⟩ := hL.unit (d i₀).pol hx.1
    by_contra! ne
    refine LT.lt.ne ?_ k
    rw [e u hu.mem]
    refine Finset.sum_induction _ (fun f => ‖ι (normalisedValue _ f x)‖ < 1) (fun f g a b => ?_) (by simp [normalisedValue]) fun j _ => ?_
    · rw [normalizedValue_add_apply, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
    · rw [normalisedValue_smul, map_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hu.le _ (hy j)) (norm_nonneg _)
        (((hb j).le x hx.1).lt_of_ne fun e => ne j ⟨hx.1, e⟩)
  obtain ⟨i, hi, k⟩ := hs _ x hj i hx
  exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_biUnion.2 ⟨j, by simp, hi⟩, k⟩

end ArtinSoluble.Z.K.Model
