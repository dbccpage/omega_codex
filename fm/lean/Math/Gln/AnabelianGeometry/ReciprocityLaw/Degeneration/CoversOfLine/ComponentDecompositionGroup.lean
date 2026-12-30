import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaussResidueField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField IsLocalRing Filter Topology MulAction

variable {q : ℕ} [Fact q.Prime] {G Ω B : Type} [Group G] [TopologicalSpace G] [Field Ω]
  [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω] {π : G →* LocalGalois q} {t s : Ω}
  {R V : ValuationSubring Ω} {P : Subgroup G}

variable (Ω π) in
structure IsArithmetic : Prop where
  continuous : Continuous π
  isOpen : IsOpen (Set.range π)
  smul_const : ∀ (g : G) c, g • algebraMap _ Ω c = algebraMap _ Ω (π g c)

theorem IsArithmetic.isSemilinear (A : IsArithmetic Ω π) (g : G) : IsSemilinear q Ω g :=
  ⟨π g, A.smul_const g⟩

structure IsStabilizerNearOne (π : G →* LocalGalois q) (M : Subgroup G) (V : ValuationSubring Ω) :
    Prop where
  isClosed : IsClosed (M : Set G)
  mem_iff : ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → (e ∈ M ↔ e • V = V)

variable [IsTopologicalGroup G]

omit [Algebra (PadicAlgCl q) Ω] in
theorem IsStabilizerNearOne.conjugate {M : Subgroup G} (h : IsStabilizerNearOne π M V) {y : G}
    (hy : y ∈ π.ker) : IsStabilizerNearOne π (conjugate y M) (y • V) :=
  ⟨h.isClosed.preimage (IsTopologicalGroup.continuous_conj y⁻¹), h.mem_iff.mono fun σ hσ e he => by
    rw [mem_conjugate, hσ _ (by simp [he, π.mem_ker.1 hy]), mul_smul, mul_smul, inv_smul_eq_iff]⟩

variable [CompactSpace G]

omit [IsTopologicalGroup G] in
theorem IsArithmetic.eventually_smul (A : IsArithmetic Ω π) (h : IsTameCover q π.ker t) :
    ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → e • t = t := by
  have := ((h.smooth t).isClosed_compl.isCompact.image A.continuous).isClosed
  filter_upwards [this.compl_mem_nhds (x := 1) fun ⟨e, he, k⟩ => he (h.smul_self k)] with σ hσ e he
  exact by_contra fun k => hσ ⟨e, k, he⟩

theorem IsArithmetic.eventually_lift (A : IsArithmetic Ω π) (h : IsTameCover q π.ker t)
    (hR : IsGauss q t R) (hV : IsEnd q t V) (le : V ≤ R) :
    ∀ᶠ σ in 𝓝 1, ∃ e, π e = σ ∧ e • t = t ∧ e • R = R ∧ e • V = V := by
  filter_upwards [A.eventually_smul h, A.isOpen.mem_nhds ⟨1, map_one π⟩] with σ hσ ⟨e, he⟩
  obtain ⟨g, hg, fix⟩ := h.conj_isEnd ((A.isSemilinear e).isEnd (hσ e he) hV) hV
  have hπ : π (g * e) = σ := by simp [he, π.mem_ker.1 hg]
  rw [← mul_smul] at fix
  exact ⟨g * e, hπ, hσ _ hπ, ((A.isSemilinear _).isGauss (hσ _ hπ) hR).eq_of_ge h.isAlgebraic hR
    (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 le) (fix.le.trans le), fix⟩

variable [TotallyDisconnectedSpace G]

theorem IsTameCover.exists_rational (h : IsTameCover q P t) (hR : Extends q R) (z : R)
    (fix : ∀ g ∈ stabilizer G R ⊓ P, R.valuation (g • z.1 - z) < 1) :
    ∃ f : R, f.1 ∈ adjoin (PadicAlgCl q) {t} ∧ residue R f = residue R z := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  obtain ⟨f, hf, lt⟩ := exists_fixed_congr (h.smooth_subgroup P) z.2 (fun H => hR.natCast <| by
    convert h.not_dvd_orbit (Subgroup.map_subtype_le H) z.1 using 3
    exact Set.ext fun w => ⟨fun ⟨g, e⟩ => ⟨⟨g.1, g, g.2, rfl⟩, e⟩,
      fun ⟨⟨_, g, hg, rfl⟩, e⟩ => ⟨⟨g, hg⟩, e⟩⟩) fun g hg => fix g ⟨hg, g.2⟩
  exact ⟨⟨f, by simpa using add_mem (R.mem_of_valuation_le_one _ lt.le) z.2⟩,
    (h.fixed f).1 fun g hg => hf ⟨g, hg⟩, residue_eq_iff.2 lt⟩

theorem isComponent [T2Space G] [Finite B] (covers : ResidueCovers) (A : IsArithmetic Ω π)
    (h : IsTameCover q π.ker t) (hR : IsGauss q t R) (V : B → ValuationSubring Ω) (M : B → Subgroup G)
    (le : ∀ b, V b ≤ R) (hV : ∀ b, ∃ s, IsTameCover q π.ker s ∧ IsGauss q s R ∧ IsEnd q s (V b))
    (hM : ∀ b, IsStabilizerNearOne π (M b) (V b))
    (distinct : ∀ b b', ∀ g ∈ π.ker, g • V b = V b' → b = b')
    (all : ∀ U < R, Extends q U → (∃ b, ∃ g ∈ π.ker, g • V b = U) ∨ ∀ g ∈ π.ker, g • U = U → g = 1) :
    IsComponent π (stabilizer G R) M (Nat.card B - 2) := by
  have := isAlgClosed_residueField (q := q)
  have := charP_residueField (q := q)
  obtain ⟨_, hκ⟩ := hR.constants.exists_algebra
  let N := stabilizer G R
  let D := N ⊓ π.ker
  let _ := restrictedAction (R := R) N le_rfl
  let _ := restrictedAction (R := R) D inf_le_left
  let x := residue R ⟨t, hR.mem⟩
  have closed : IsClosed (D : Set G) := (isClosed_stabilizer h.smooth R).inter h.isClosed
  have : CompactSpace D := isCompact_iff_compactSpace.1 closed.isCompact
  have memD {g b} (hg : g ∈ π.ker) (k : g • V b ≤ R) : g ∈ D :=
    ⟨(h.smul_isGauss hg hR).eq_of_ge h.isAlgebraic hR
      (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 (le b)) k, hg⟩
  have smooth (z : ResidueField R) : IsOpen {d : D | d • z = z} := by
    obtain ⟨z, rfl⟩ := residue_surjective z
    exact Subgroup.isOpen_mono (H₁ := stabilizer D z.1) (H₂ := stabilizer D (residue R z))
      (fun d hd => congrArg (residue R) (Subtype.ext hd)) (h.smooth_subgroup D z)
  have faithful (d : D) (hd : ∀ z : ResidueField R, d • z = z) : d = 1 :=
    Subtype.ext (h.eq_one_of_residue hR d.2.2 fun z hz => residue_eq_iff.1 (hd (residue R ⟨z, hz⟩)))
  have const (e : N) {Q} (he : IsResidualPower (π e) Q) (c : ResidueField (integers q)) :
      e • algebraMap _ (ResidueField R) c = algebraMap _ _ (c ^ Q) := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    rw [← map_pow (residue _), hκ, hκ, ← ResidueField.residue_smul, residue_eq_iff]
    change R.valuation (e.1 • algebraMap _ Ω c.1 - algebraMap _ Ω (c.1 ^ Q)) < 1
    rw [A.smul_const, ← map_sub, hR.constants.lt_one]
    exact he c (mem_integers.1 c.2)
  have self (e : N) (he : e.1 • t = t) : e • x = x := congrArg (residue R) (Subtype.ext he)
  have rational (e : N) (he : IsResidualPower (π e) 1) (ht : e.1 • t = t) {z}
      (hz : z ∈ adjoin (ResidueField (integers q)) {x}) : e • z = z :=
    rational_induction hz (by simp [const e he]) (by simp [smul_sub, const e he, self e ht])
      (fun f g hf hg => by rw [smul_mul', hf, hg]) fun f hf => by rw [smul_inv'', hf]
  let ι : D →* N := Subgroup.inclusion inf_le_left
  have hι (d : D) (z : ResidueField R) : d • z = ι d • z := by
    obtain ⟨z, rfl⟩ := residue_surjective z
    rfl
  have fixed (z : ResidueField R) :
      (∀ d : D, d • z = z) ↔ z ∈ adjoin (ResidueField (integers q)) {x} := by
    refine ⟨fun hz => ?_, fun hz d => (hι d z).trans (rational _
      (by simp [ι, IsResidualPower, show π d = 1 from d.2.2]) (h.smul_self d.2.2) hz)⟩
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨f, hf, e⟩ := h.exists_rational hR.constants z fun g hg => residue_eq_iff.1 (hz ⟨g, hg⟩)
    exact e ▸ residue_mem_adjoin hR hκ f hf
  have normal (e : N) (d : D) : ∃ d' : D, (d' : G) = e * d * (e : G)⁻¹ ∧
      ∀ z : ResidueField R, e • d • z = d' • e • z := by
    refine ⟨⟨(e * ι d * e⁻¹ : N), (e * ι d * e⁻¹).2, π.normal_ker.conj_mem _ d.2.2 _⟩, rfl, fun z => ?_⟩
    rw [hι, hι]
    change _ = (e * ι d * e⁻¹) • e • z
    simp [mul_smul]
  choose W hW using fun b => exists_composite_eq (le b)
  have move (d : D) (U U') : d • U = U' ↔ d.1 • composite R U = composite R U' := by
    rw [← composite_injective.eq_iff, composite_smul inf_le_left]
  obtain ⟨curve, frobenius⟩ := covers q G (ResidueField (integers q)) (ResidueField R) B D x W
    exists_pow_eq_self closed (h.isPrimeTo inf_le_right) smooth faithful
    (transcendental_residue hR hκ) fixed
    (fun b => by
      obtain ⟨s, -, gauss, k⟩ := hV b
      rw [isPlace_iff hR hκ, hW]
      exact ⟨fun e => (e ▸ k).lt_one.ne gauss.eq_one, k.constants⟩)
    (fun b b' d e => distinct b b' d d.2.2 (by simpa only [move, hW] using e))
    fun U hU => by
      obtain ⟨ne, ext⟩ := (isPlace_iff hR hκ).1 hU
      simp only [move, hW]
      exact (all _ ((composite_le U).lt_of_ne ne) ext).imp
        (fun ⟨b, g, hg, e⟩ => ⟨b, ⟨g, memD hg (e.le.trans (composite_le U))⟩, e⟩)
        fun k d e => Subtype.ext (k d d.2.2 e)
  obtain ⟨V₀, le₀, hV₀⟩ := hR.exists_isEnd
  have lifts := A.eventually_lift h hR hV₀ le₀
  refine ⟨isClosed_stabilizer h.smooth R, fun b => (hM b).isClosed, ?_,
    lifts.mono fun σ ⟨e, he, _, k, _⟩ => ⟨e, k, he⟩, fun b => ?_, ?_, ?_⟩
  · convert curve using 2 with b
    ext g
    constructor
    · rintro ⟨hg, ker⟩
      have e := ((hM b).mem_iff.self_of_nhds g ker).1 hg
      exact ⟨⟨g, memD ker (e.le.trans (le b))⟩, (move _ _ _).2 (by rwa [hW]), rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨((hM b).mem_iff.self_of_nhds d d.2.2).2 (hW b ▸ (move _ _ _).1 hd), d.2.2⟩
  · obtain ⟨s, hs, gauss, k⟩ := hV b
    filter_upwards [A.eventually_lift hs gauss k (le b), (hM b).mem_iff] with σ ⟨e, he, _, eR, eV⟩ hσ
    exact ⟨e, ⟨eR, (hσ e he).2 eV⟩, he⟩
  ·
    filter_upwards [lifts]
    rintro _ ⟨e, rfl, ht, eR, -⟩ inertia
    obtain ⟨k, hk⟩ := exists_smul_eq_apply smooth (MulSemiringAction.toRingHom N _ ⟨e, eR⟩)
      fun z hz => rational ⟨e, eR⟩ inertia ht ((fixed z).1 hz)
    let e' : N := (ι k)⁻¹ * ⟨e, eR⟩
    have triv (z : ResidueField R) : e' • z = z := by
      rw [mul_smul, inv_smul_eq_iff, ← hι]
      exact hk z
    refine ⟨e', e'.2, by simp [e', ι, show π k = 1 from k.2.2], fun d hd => ?_⟩
    obtain ⟨d', e₁, e₂⟩ := normal e' ⟨d, hd⟩
    obtain rfl : d' = ⟨d, hd⟩ := inv_mul_eq_one.1 (faithful _ fun z => by
      rw [mul_smul, inv_smul_eq_iff]
      simpa only [triv] using e₂ z)
    exact (eq_mul_inv_iff_mul_eq.1 e₁).symm
  · intro U hU e he Q hQ power ℓ _ f hf fix
    obtain ⟨n, hn, ht⟩ := exists_pow_smul_eq h.smooth e t
    obtain ⟨k, hk, const', fix'⟩ : ∃ k : N, k.1 = e ^ n ∧ (∀ c : ResidueField (integers q),
        k • algebraMap _ (ResidueField R) c = algebraMap _ _ (c ^ Q ^ n)) ∧
        ∀ y, f (k.1 * y * k.1⁻¹) = f y := by
      clear hn ht
      induction n with
      | zero => exact ⟨1, by simp, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨k, hk, const', fix'⟩ := ih
        refine ⟨(⟨e, he⟩ : N) * k, by simp [hk, pow_succ'], fun c => ?_, fun y => ?_⟩
        · rw [mul_smul, const', const ⟨e, he⟩ power, pow_succ, pow_mul]
        · exact (congrArg f (by simp [mul_assoc])).trans ((fix _).trans (fix' y))
    obtain ⟨φ, hφ⟩ : ∃ φ : RingAut (ResidueField R), ∀ z, φ z = k • z :=
      ⟨MulSemiringAction.toRingEquiv N _ k, fun z => by simp⟩
    exact frobenius k φ (Q ^ n) (one_lt_pow₀ hQ hn) (by simpa only [hφ] using const')
      ((hφ x).trans (self k (hk ▸ ht))) (by simpa only [hφ] using normal k) U hU ℓ f hf fix'

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
