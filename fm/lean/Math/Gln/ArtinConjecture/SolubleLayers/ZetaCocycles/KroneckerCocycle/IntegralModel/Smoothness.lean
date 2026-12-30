import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.ClosedPoints
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.NormalGeneration
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.SmoothOverValuationRing
noncomputable section
open Filter Topology IsLocalRing
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model
variable {J : Type} [Fintype J] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {H H' : Matrix J J ℂ} {θ f f' g G : (J → ℂ) → ℂ} {x y z t : J → ℂ} {m n N : ℕ}
  {c c' : Chart ι L} {w : (J → ℂ) ⊕ (J → ℂ)}

def pullHom (φ : (J → ℂ) → J → ℂ) (h : Set.MapsTo φ c'.gen c.gen) (k : ∀ G, c.IsFn G → c'.IsFn (G ∘ φ)) :
    c.ring →ₐ[complexPadicIntegers ι] c'.ring where
  toFun g := ⟨fun z => g.1 ⟨φ z, h z.2⟩, by obtain ⟨G, hG, rfl⟩ := exists_eq_chartElement g; exact (elt (k G hG)).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem exists_principal (h : c.IsFn G) : ∃ d : Chart ι L, pts d = pts c ∩ nz ι G ∧
    ∀ G', d.IsFn G' → ∃ (n : ℕ) (F : _), c.IsFn F ∧ ∀ z ∈ d.gen, G' z * G z ^ n = F z := by
  obtain ⟨m, hm, f, hf, e⟩ := (eventually_frac h).exists
  refine ⟨c.mul ⟨_, f, c.pol.nsmul hm, hf⟩, pts_mul.trans (Set.ext fun w => and_congr_right fun hw => (nz_iff hw rfl e).symm), ?_⟩
  rintro G' ⟨n, g, hg, e'⟩
  refine ⟨n, _, isFn_div (m := n * (m + 1)) (f := g) (by rw [mul_smul, succ_nsmul']; exact hg), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ : c.θ z ≠ 0 ∧ f z ≠ 0 := mul_ne_zero_iff.1 hz
  rw [e' z hz, e z h1]
  simp only [Chart.mul, Pi.mul_apply, mul_pow, div_pow]
  field_simp; ring

theorem away_equiv {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] (φ : A →ₐ[O] B) (r : A)
    (h1 : IsUnit (φ r)) (h2 : ∀ s, ∃ (n : ℕ) (a : A), s * φ r ^ n = φ a) (h3 : ∀ a b, φ a = φ b → r * a = r * b) :
    Nonempty (Localization.Away r ≃ₐ[O] B) := by
  let := φ.toAlgebra
  have := IsScalarTower.of_algHom φ
  have : IsLocalization.Away r B := IsLocalization.Away.mk r h1 h2 fun a b h => ⟨1, by simpa using h3 a b h⟩
  exact ⟨(IsLocalization.algEquiv (.powers r) _ B).restrictScalars O⟩

theorem IsGood.away (hL : IsGood ι L) (h : c.IsFn G) (e : pts c' = pts c ∩ nz ι G) :
    Nonempty (Localization.Away (elt h) ≃ₐ[complexPadicIntegers ι] c'.ring) := by
  have le : pts c' ⊆ pts c := e ▸ Set.inter_subset_left
  have ne (z) (hz : z ∈ c'.gen) : G z ≠ 0 := ((Set.ext_iff.1 e (.inl z)).1 hz).2
  refine away_equiv (pullHom id (pts_subset.1 le).1 fun _ => hL.restrict le) _ ?_ (fun s => ?_) fun a b k => ring_ext fun z hz => ?_
  · have : c'.IsFn G⁻¹ := (hL.isFn_iff c').2 ⟨(hL.restrict le h).isReg.inv ne, fun x hx => by
      have : ‖ι (G x)‖ = 1 := ((Set.ext_iff.1 e (.inr x)).1 hx).2
      simp [this]⟩
    exact isUnit_iff_exists_inv.2 ⟨elt this, ring_ext fun z hz => mul_inv_cancel₀ (ne z hz)⟩
  · obtain ⟨G', hG', rfl⟩ := exists_eq_chartElement s
    obtain ⟨d, ed, k⟩ := exists_principal h
    rw [← e] at ed
    obtain ⟨n, F, hF, k⟩ := k G' (hL.restrict ed.le hG')
    exact ⟨n, elt hF, ring_ext fun z hz => k z ((pts_subset.1 ed.ge).1 hz)⟩
  · show G z * _ = G z * _
    by_cases h0 : G z = 0
    · simp [h0]
    · exact congrArg (fun g : c'.ring => G z * g.1 ⟨z, (Set.ext_iff.1 e (.inl z)).2 ⟨hz, h0⟩⟩) k

theorem smooth_of_span {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (h : Ideal.span {r : A | Algebra.Smooth O (Localization.Away r)} = ⊤) : Algebra.Smooth O A :=
  RingHom.smooth_algebraMap.1 (RingHom.Smooth.ofLocalizationSpanTarget _ _ h fun r => by
    rw [← IsScalarTower.algebraMap_eq]; exact RingHom.smooth_algebraMap.2 r.2)

theorem smooth_away {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (h : Algebra.Smooth O A) (r : A) :
    Algebra.Smooth O (Localization.Away r) :=
  Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 (by simp [Algebra.smoothLocus_eq_univ])

theorem IsGood.smooth_of_principal (hL : IsGood ι L) (h : ∀ w ∈ pts c, ∃ G, c.IsFn G ∧ w ∈ nz ι G ∧
    ∀ d : Chart ι L, pts d = pts c ∩ nz ι G → Algebra.Smooth (complexPadicIntegers ι) d.ring) : Algebra.Smooth (complexPadicIntegers ι) c.ring := by
  refine smooth_of_span (hL.eq_top _ fun w hw => ?_)
  obtain ⟨G, hG, k, h⟩ := h w hw
  obtain ⟨d, e, -⟩ := exists_principal hG
  have := h d e
  exact ⟨G, hG, Ideal.subset_span (.of_equiv (hL.away hG e).some.symm), k⟩

theorem IsGood.smooth_of_subset (hL : IsGood ι L) (le : pts c' ⊆ pts c) (h : Algebra.Smooth (complexPadicIntegers ι) c.ring) :
    Algebra.Smooth (complexPadicIntegers ι) c'.ring := by
  refine hL.smooth_of_principal fun w hw => ?_
  obtain ⟨G, hG, k, ge⟩ := hL.principal (le hw) hw
  have := smooth_away h (elt hG)
  exact ⟨G, hL.restrict le hG, k, fun d e => .of_equiv
    (hL.away hG (e.trans (Set.ext fun w => ⟨fun h => ⟨le h.1, h.2⟩, fun h => ⟨ge h, h.2⟩⟩))).some⟩

theorem exists_translate (c : Chart ι L) (ht : t ∈ tors L) : ∃ d : Chart ι L, (∀ z, z ∈ d.gen ↔ z + t ∈ c.gen) ∧
    (∀ z, z ∈ d.tube ↔ z + t ∈ c.tube) ∧ ∀ G, c.IsFn G → d.IsFn (G ∘ (· + t)) := by
  have ⟨N, hN, hl⟩ := ht
  have h2 := pow_ne_zero 2 hN
  let d : Chart ι L := ⟨_, _, c.pol.nsmul h2, isInt_shift c.pol hN hl (c.int.pow _)⟩
  have eg z : z ∈ d.gen ↔ z + t ∈ c.gen := by simp [d, Chart.gen, shift_apply, hN]
  refine ⟨d, eg, fun z => ?_, fun G hG => ?_⟩
  · have : z + t ∈ tors L ↔ z ∈ tors L := ⟨fun h => by simpa using add_mem_tors h (neg_mem_tors ht), (add_mem_tors · ht)⟩
    simp only [Chart.tube, Set.mem_setOf_eq, this, d]
    refine and_congr_right fun hz => ?_
    rw [norm_map_normalisedValue_shift (c.pol.nsmul h2) ht hz, normalisedValue_pow, map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) h2]
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (eventually_frac hG)
    obtain ⟨h0, f, hf, e⟩ := hm (N ^ 2 * m) (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_smul] at hf
    have := isInt_shift (c.pol.nsmul (right_ne_zero_of_mul h0)) hN hl hf
    rw [smul_comm] at this
    refine ⟨m, _, this, fun z hz => (e _ ((eg z).1 hz)).trans ?_⟩
    have := shift_prod' (H := N ^ 2 • c.H) (t := t) (fun _ => c.θ ^ N ^ 2) (.range m)
    simp only [Finset.prod_const, Finset.card_range] at this
    rw [← show _ = d.θ z ^ m from congrFun this z, shift_apply, shift_apply, mul_div_mul_left _ _ (Complex.exp_ne_zero _), pow_mul]
    rfl

theorem IsGood.translate (hL : IsGood ι L) (c : Chart ι L) (ht : t ∈ tors L) : ∃ d : Chart ι L,
    (∀ z, z ∈ d.gen ↔ z + t ∈ c.gen) ∧ (∀ z, z ∈ d.tube ↔ z + t ∈ c.tube) ∧ Nonempty (c.ring ≃ₐ[complexPadicIntegers ι] d.ring) := by
  obtain ⟨d, g, u, k⟩ := exists_translate c ht
  obtain ⟨d', g', u', k'⟩ := exists_translate d (neg_mem_tors ht)
  refine ⟨d, g, u, ⟨.ofAlgHom (pullHom (· + t) (fun z => (g z).1) k) (pullHom (· + -t) (fun z hz => by simpa [g])
    fun G h => hL.restrict (pts_subset.2 ⟨fun z hz => by simpa [g, g'], fun z hz => by simpa [u, u']⟩) (k' G h)) ?_ ?_⟩⟩
  · exact AlgHom.ext fun a => ring_ext fun z _ => congrArg a.1 (Subtype.ext (add_neg_cancel_right _ _))
  · exact AlgHom.ext fun a => ring_ext fun z _ => congrArg a.1 (Subtype.ext (neg_add_cancel_right _ _))

theorem IsGood.exists_smooth (hL : IsGood ι L) (h : IsPol L H) :
    ∃ c : Chart ι L, c.tube.Nonempty ∧ Algebra.Smooth (complexPadicIntegers ι) c.ring := by
  obtain ⟨c, hc⟩ : ∃ c : Chart ι L, c.tube.Nonempty := by
    obtain ⟨f, hf, e⟩ := hL.unit h (mem_tors (zero_mem L))
    exact ⟨⟨_, f, h.nsmul two_ne_zero, hf⟩, 0, mem_tors (zero_mem L), e⟩
  have := hL.finiteType c
  have : PerfectField (ResidueField (complexPadicIntegers ι)) := inferInstanceAs (PerfectField (Res ι))
  have : Module.IsTorsionFree (complexPadicIntegers ι) c.ring := inferInstance
  have := valuationRing ι
  obtain ⟨g, hg, k⟩ := ValuationRingAlgebras.ValSmooth.exists_smooth (complexPadicIntegers ι) c.ring (hL.isPrime hc)
  obtain ⟨x, hx⟩ := (hL.notMem_special hc).1 hg
  obtain ⟨G, hG, rfl⟩ := exists_eq_chartElement g
  obtain ⟨d, e, -⟩ := exists_principal hG
  exact ⟨d, ⟨x, (Set.ext_iff.1 e (.inr x)).2 hx⟩, .of_equiv (hL.away hG e).some⟩

theorem IsGood.smooth (hL : IsGood ι L) (c : Chart ι L) : Algebra.Smooth (complexPadicIntegers ι) c.ring := by
  obtain ⟨c₀, ⟨x, hx⟩, h⟩ := hL.exists_smooth c.pol
  refine hL.smooth_of_principal fun w hw => ?_
  obtain ⟨d, hd, ⟨e⟩⟩ : ∃ d : Chart ι L, w ∈ pts d ∧ Nonempty (c₀.ring ≃ₐ[complexPadicIntegers ι] d.ring) := by
    obtain z | z := w
    · obtain ⟨t, ⟨n, ht⟩, k⟩ := (ArtinSoluble.Z.K.Th.dense_pow c.pol.lat one_lt_two).exists_mem_open
        (c₀.isAff.isOpen.preimage (continuous_const_add z)) ⟨x - z, by simpa using c₀.tube_subset_gen hx⟩
      obtain ⟨d, g, -, e⟩ := hL.translate c₀ (t := t) ⟨_, by simp, ht⟩
      exact ⟨d, (g z).2 k, e⟩
    · obtain ⟨d, -, u, e⟩ := hL.translate c₀ (add_mem_tors (neg_mem_tors hw.1) hx.1)
      exact ⟨d, (u z).2 (by simpa), e⟩
  obtain ⟨G, hG, k, le⟩ := hL.principal hw hd
  exact ⟨G, hG, k, fun d' e' => hL.smooth_of_subset (e'.le.trans le) (.of_equiv e)⟩

theorem isGood {k n : Type} [Field k] [NumberField k] [Fintype n] (X : CMTypeData k p) {L : Submodule ℤ (n × X.Φ → ℂ)}
    (hL : tors L = X.M n) : IsGood X.ι L where
  alg := resAlg _
  max h hf := by
    obtain ⟨x, ⟨e, he⟩, k⟩ := X.exists_max hL h hf
    exact ⟨x, ⟨_, by simp, he⟩, hL ▸ k⟩
  basis h := by
    obtain ⟨r, x, b, h, -, e⟩ := X.exists_basis hL h
    exact ⟨r, x, b, fun i => let ⟨e, he⟩ := (h i).1; ⟨_, by simp, he⟩, fun i => (h i).2, e⟩
  unit h hx := by
    obtain ⟨x, rfl⟩ := hL.subset hx
    obtain ⟨c, e, k⟩ := X.exists_unit_two hL h {x}
    exact e ▸ ⟨c.θ, c.int, (k x (by simp)).2⟩
  inter := X.tube_inter hL hL
  normal := normal X hL

end ArtinSoluble.Z.K.Model
