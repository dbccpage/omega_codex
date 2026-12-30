import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
open Transfer Filter

variable {F K : Type} [Field F] [Algebra Qbar F] [Field K] [Algebra Qbar K] {X Y : IntermediateField Qbar F}
  {t t' : Set F} {s f g : F} {z z' : Point F}

theorem value_ne_zero_iff : z f ≠ 0 ↔ z.ring.valuation f = 1 := by
  by_cases h : f ∈ z.ring
  · rw [Ne, z.value_eq_zero_iff h, z.ring.mem_nonunits_iff, ((z.ring.valuation_le_one_iff f).2 h).not_lt_iff_eq]
  · exact iff_of_false (mt z.mem_of_value_ne_zero h) fun e => h (z.ring.mem_of_valuation_le_one _ e.le)

theorem div_mem_iff (hg : g ≠ 0) : f / g ∈ z.ring ↔ z.ring.valuation f ≤ z.ring.valuation g := by
  rw [← z.ring.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hg)]

theorem value_div_ne_zero_iff (hg : g ≠ 0) : z (f / g) ≠ 0 ↔ z.ring.valuation f = z.ring.valuation g := by
  rw [value_ne_zero_iff, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 hg)]

def near (X : IntermediateField Qbar F) (t : Set F) (z : Point F) : Filter (Point F) :=
  ⨅ f ∈ z.stalk X t, 𝓟 {z' | f ∈ z'.ring}

theorem eventually_mem (h : f ∈ z.stalk X t) : ∀ᶠ z' in near X t z, f ∈ z'.ring :=
  mem_iInf_of_mem f (mem_iInf_of_mem h (mem_principal_self _))

theorem eventually_value_ne_zero (h : f ∈ z.stalk X t) (hf : z f ≠ 0) : ∀ᶠ z' in near X t z, z' f ≠ 0 :=
  ((eventually_mem h).and (eventually_mem (Point.inv_mem_stalk h hf))).mono fun z' h =>
    z'.value_ne_zero_iff.2 ⟨z.ne_zero_of_value_ne_zero hf, h⟩

theorem eventually_inChart (ht : IsLinearSystem X t) (hs : z.InChart t s) : ∀ᶠ z' in near X t z, z'.InChart t s :=
  (ht.finite.eventually_all.2 fun _ h => eventually_mem (hs.mem_stalk (div_mem_chart ht hs.1 h))).mono
    fun _ h => ⟨hs.1, h⟩

theorem eventually_mem_stalk (ht : IsLinearSystem X t) (h : f ∈ z.stalk X t) :
    ∀ᶠ z' in near X t z, f ∈ z'.stalk X t := by
  obtain ⟨s, hs, b, hb, h0, h⟩ := h
  filter_upwards [eventually_inChart ht hs, eventually_value_ne_zero (hs.mem_stalk hb) h0] with z' hs h0
  exact ⟨s, hs, b, hb, h0, h⟩

theorem near_anti (h : X ≤ Y) : near Y t z ≤ near X t z := biInf_mono fun _ hf => Point.stalk_mono h hf

theorem exists_finite_of_eventually {Q : Point F → Prop} (h : ∀ᶠ z' in near X t z, Q z') :
    ∃ u : Set F, u.Finite ∧ u ⊆ z.stalk X t ∧ ∀ z' : Point F, u ⊆ z'.ring → Q z' := by
  obtain ⟨u, hu, hz, h⟩ := mem_biInf_principal.1 h
  exact ⟨u, hu, hz, fun z' h' => h (Set.mem_iInter₂.2 h')⟩

theorem of_eventually {Q : Point F → Prop} (h : ∀ᶠ z' in near X t z, Q z') : Q z := by
  obtain ⟨u, -, hz, h⟩ := exists_finite_of_eventually h
  exact h z fun _ hf => Point.mem_ring_of_mem_stalk (hz hf)

theorem exists_chart_of_eventually (ht : IsLinearSystem X t) (hs : z.InChart t s) {Q : Point F → Prop}
    (h : ∀ᶠ z' in near X t z, Q z') :
    ∃ b ∈ chart X t s, z b ≠ 0 ∧ ∀ z' : Point F, z'.InChart t s → z' b ≠ 0 → Q z' := by
  obtain ⟨u, hu, hz, h⟩ := exists_finite_of_eventually h
  obtain ⟨b, hb, hzb, hbu⟩ := hs.exists_denominator ht hu hz
  exact ⟨b, hb, hzb, fun z' hs' hb' => h z' fun f hf => Point.mem_ring_of_mem_stalk ⟨s, hs', b, hb, hb', hbu f hf⟩⟩

theorem mem_stalk_of_eventually (ht : IsLinearSystem X t) (hf : f ∈ X) (h : ∀ᶠ z' in near ⊤ t z, f ∈ z'.ring) :
    f ∈ z.stalk X t := by
  obtain ⟨u, -, hz, h⟩ := exists_finite_of_eventually h
  exact Point.mem_stalk_of_mem ht ((Point.mem_stalk_iff_forall (ht.mono le_top)).2 ⟨trivial, fun z' hz' =>
    h z' (hz.trans ((Point.sameCentre_iff_stalk_subset (ht.mono le_top)).1 hz'))⟩) hf

theorem eventually_valuation_eq (ht : IsLinearSystem ⊤ t) (hg : g ≠ 0)
    (h : ∀ᶠ z' in near ⊤ t z, z'.ring.valuation f ≤ z'.ring.valuation g)
    (hz : z.ring.valuation g ≤ z.ring.valuation f) :
    ∀ᶠ z' in near ⊤ t z, z'.ring.valuation f = z'.ring.valuation g := by
  simp only [← value_div_ne_zero_iff hg]
  exact eventually_value_ne_zero (mem_stalk_of_eventually ht trivial (h.mono fun _ => (div_mem_iff hg).2))
    ((value_div_ne_zero_iff hg).2 ((of_eventually h).antisymm hz))

theorem exists_finset_cover {Q : Point F → Point F → Prop} (h : ∀ z, ∀ᶠ z' in near X t z, Q z z') :
    ∃ T : Finset (Point F), ∀ z', ∃ z ∈ T, Q z z' := by
  choose u hu hz h using fun z => exists_finite_of_eventually (h z)
  obtain ⟨T, hT⟩ := Point.exists_finite_cover Set.finite_empty hu fun z _ =>
    ⟨z, fun _ hf => Point.mem_ring_of_mem_stalk (hz z hf)⟩
  exact ⟨T, fun z' => (hT z'.ring z'.algebraMap_mem (Set.empty_subset _)).imp fun z => And.imp_right (h z z')⟩

theorem mem_stalk_of_isIntegralElem (ht : IsLinearSystem ⊤ t) {A : Type} [CommRing A] {η : A →+* F}
    (h : ∀ a, η a ∈ z.stalk ⊤ t) (hf : η.IsIntegralElem f) : f ∈ z.stalk ⊤ t := by
  refine (Point.mem_stalk_iff_forall ht).2 ⟨trivial, fun z' hz' => z'.mem_of_isIntegral le_rfl ?_⟩
  obtain ⟨P, hP, e⟩ := hf
  refine ⟨P.map (η.codRestrict z'.subalgebra fun a => ((Point.mem_stalk_iff_forall ht).1 (h a)).2 z' hz'), hP.map _, ?_⟩
  rwa [Polynomial.eval₂_map]

theorem mem_stalk_of_mul_mem (ht : IsLinearSystem X t) (hg : g ∈ z.stalk X t) (hz : z g ≠ 0)
    (h : g * f ∈ z.stalk X t) : f ∈ z.stalk X t := by
  rw [← inv_mul_cancel_left₀ (z.ne_zero_of_value_ne_zero hz) f]
  exact (z.localRing ht).mul_mem (Point.inv_mem_stalk hg hz) h

theorem stalk_subset (ht : IsLinearSystem ⊤ t) (ht' : IsLinearSystem X t') (hs : s ∈ t')
    (h : ∀ s' ∈ t', s' / s ∈ z.stalk ⊤ t) : z.stalk X t' ⊆ z.stalk ⊤ t := by
  have hz : ∀ᶠ z' in near ⊤ t z, z'.InChart t' s :=
    (ht'.finite.eventually_all.2 fun _ hs => eventually_mem (h _ hs)).mono fun _ h => ⟨hs, h⟩
  have key {f} (hf : f ∈ chart X t' s) := mem_stalk_of_eventually ht trivial (hz.mono fun _ h => h.chart_le hf)
  intro f hf
  obtain ⟨b, hb, hzb, hf⟩ := ((of_eventually hz).mem_stalk_iff ht').1 hf
  exact mem_stalk_of_mul_mem ht (key hb) hzb (key hf)

theorem isAlgebraic_of_mem_stalk (ht : IsLinearSystem X t) (hs : z.InChart t s) (h : f ∈ z.stalk X t) :
    IsAlgebraic (Algebra.adjoin Qbar ((· / s) '' t)) f := by
  obtain ⟨b, hb, hzb, hf⟩ := (hs.mem_stalk_iff ht).1 h
  exact (mem_chart.1 hb).2.isAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (z.ne_zero_of_value_ne_zero hzb))
    (mem_chart.1 hf).2.isAlgebraic

section etale
variable {A R : Type} [CommRing A] [CommRing R] [Algebra Qbar A] [Algebra Qbar R] {φ : A →ₐ[Qbar] R}
  {η η' : R →ₐ[Qbar] F}

def centre (h : ∀ r, η r ∈ z.ring) : R →ₐ[Qbar] Qbar := (z.eval _ le_rfl).comp (η.codRestrict z.subalgebra h)

@[simp] theorem centre_apply (h : ∀ r, η r ∈ z.ring) (r : R) : centre h r = z (η r) := rfl

theorem eventually_forall_mem [Algebra.FiniteType Qbar R] (h : ∀ r, η r ∈ z.stalk X t) :
    ∀ᶠ z' in near X t z, ∀ r, η r ∈ z'.ring := by
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType Qbar R›
  filter_upwards [S.eventually_all.2 fun r _ => eventually_mem (h r)] with z' hz' r
  exact Algebra.adjoin_le (S := z'.subalgebra.comap η) hz' (hS.ge Algebra.mem_top)

theorem mem_stalk_of_etale (ht : IsLinearSystem ⊤ t) (hφ : φ.toRingHom.Etale) (hz : ∀ r, η r ∈ z.ring)
    (h : ∀ a, η (φ a) ∈ z.stalk ⊤ t) (r : R) : η r ∈ z.stalk ⊤ t := by
  algebraize [φ.toRingHom]
  have := RingHom.ker_isPrime (centre hz)
  obtain ⟨b, hb, hi, hm⟩ := Algebra.zariskisMainProperty_iff.1
    (Algebra.ZariskisMainProperty.of_finiteType (R := A) (RingHom.ker (centre hz)))
  have key {r} (hr : IsIntegral A r) : η r ∈ z.stalk ⊤ t :=
    mem_stalk_of_isIntegralElem ht (η := η.toRingHom.comp φ.toRingHom) h (RingHom.IsIntegralElem.map hr η.toRingHom)
  obtain ⟨m, hm⟩ := hm r
  refine mem_stalk_of_mul_mem ht (key (hi.pow m)) ?_ (map_mul η _ _ ▸ key hm)
  rw [map_pow, z.value_pow]
  exact pow_ne_zero _ hb

open TensorProduct in
theorem eq_of_etale (hφ : φ.toRingHom.Etale) (hz : ∀ r, η r ∈ z.ring) (hz' : ∀ r, η' r ∈ z.ring)
    (hv : ∀ r, z (η r) = z (η' r)) (h : ∀ a, η (φ a) = η' (φ a)) (r : R) : η r = η' r := by
  let := φ.toRingHom.toAlgebra
  let := (η.comp φ).toRingHom.toAlgebra
  have : Algebra.Etale A R := hφ
  let μ : R ⊗[A] R →ₐ[A] F := Algebra.TensorProduct.productMap ⟨η.toRingHom, fun _ => rfl⟩
    ⟨η'.toRingHom, fun a => (h a).symm⟩
  have hμ a b : μ (a ⊗ₜ b) = η a * η' b := rfl
  have key x : μ x ∈ z.ring ∧ z (μ x) = centre hz (Algebra.TensorProduct.lmul' A x) := by
    induction x with
    | tmul a b => exact ⟨mul_mem (hz a) (hz' b), by
        simp [hμ, z.value_mul (hz a) (hz' b), z.value_mul (hz a) (hz b), hv b]⟩
    | add x y hx hy => simp only [map_add, add_mem hx.1 hy.1, z.value_add hx.1 hy.1, hx.2, hy.2, and_self]
  obtain ⟨e, he, h1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := A) (S := R)).1 inferInstance
  have : μ e ≠ 0 := z.ne_zero_of_value_ne_zero (by simp [(key e).2, h1])
  symm
  simpa [hμ, this, sub_eq_zero] using congr(μ $(he r))

end etale

section comap
variable (j : F →ₐ[Qbar] K) {w : Point K}

theorem isEquiv_comap (w : Point K) : (w.comap j).ring.valuation.IsEquiv (w.ring.valuation.comap j.toRingHom) :=
  Valuation.isEquiv_iff_val_le_one.2 (by simp [ValuationSubring.valuation_le_one_iff])

theorem valuation_comap_le : (w.comap j).ring.valuation f ≤ (w.comap j).ring.valuation g ↔
    w.ring.valuation (j f) ≤ w.ring.valuation (j g) := isEquiv_comap j w f g

theorem valuation_comap_eq : (w.comap j).ring.valuation f = (w.comap j).ring.valuation g ↔
    w.ring.valuation (j f) = w.ring.valuation (j g) := by
  simp only [le_antisymm_iff, valuation_comap_le]

theorem isLinearSystem_image (ht : IsLinearSystem X t) : IsLinearSystem (X.map j) (j '' t) :=
  ⟨ht.finite.image j, ht.nonempty.image j, by simpa using ht.zero_notMem, Set.image_mono ht.subset⟩

theorem inChart_comap : (w.comap j).InChart t s ↔ w.InChart (j '' t) (j s) :=
  and_congr j.injective.mem_set_image.symm (by simp)

theorem chart_image (ht : t.Finite) (hs : s ∈ t) : chart (X.map j) (j '' t) (j s) = (chart X t s).map j := by
  ext f
  simp only [Subalgebra.mem_map, mem_chart_iff ht hs, mem_chart_iff (ht.image j) (Set.mem_image_of_mem j hs),
    (Point.comap_surjective j).forall, inChart_comap, Point.mem_comap, IntermediateField.mem_map]
  grind

theorem stalk_image (ht : IsLinearSystem X t) : w.stalk (X.map j) (j '' t) = j '' (w.comap j).stalk X t := by
  obtain ⟨s, hs⟩ := ht.exists_inChart (w.comap j)
  have key f : j f ∈ w.stalk (X.map j) (j '' t) ↔ f ∈ (w.comap j).stalk X t := by
    have inj : Function.Injective j := j.injective
    simp [hs.mem_stalk_iff ht, ((inChart_comap j).1 hs).mem_stalk_iff (isLinearSystem_image j ht),
      chart_image j ht.finite hs.1, ← map_mul, inj.eq_iff]
  refine subset_antisymm (fun f hf => ?_) (Set.image_subset_iff.2 fun f => (key f).2)
  obtain ⟨f, -, rfl⟩ := Point.mem_of_mem_stalk hf
  exact ⟨f, (key f).1 hf, rfl⟩

theorem mem_stalk_comap (ht : IsLinearSystem X t) :
    f ∈ (w.comap j).stalk X t ↔ f ∈ X ∧ j f ∈ w.stalk ⊤ (j '' t) :=
  ⟨fun h => ⟨Point.mem_of_mem_stalk h, Point.stalk_mono le_top ((stalk_image j ht).ge ⟨f, h, rfl⟩)⟩, fun h =>
    j.injective.mem_set_image.1 ((stalk_image j ht).le
      (Point.mem_stalk_of_mem (isLinearSystem_image j ht) h.2 ⟨f, h.1, rfl⟩))⟩

theorem sameCentre_comap (ht : IsLinearSystem X t) {w' : Point K} :
    Point.SameCentre X t (w.comap j) (w'.comap j) ↔ Point.SameCentre (X.map j) (j '' t) w w' := by
  rw [Point.sameCentre_iff_stalk_subset ht, Point.sameCentre_iff_stalk_subset (isLinearSystem_image j ht),
    stalk_image j ht, Set.image_subset_iff]
  rfl

theorem exists_sameCentre_comap [IsGalois X F] (ht : IsLinearSystem X t) (h : Point.SameCentre X t z (w.comap j)) :
    ∃ j' : F →ₐ[Qbar] K, (∀ f ∈ X, j' f = j f) ∧ Point.SameCentre ⊤ t z (w.comap j') := by
  obtain ⟨σ, hσ⟩ := h.symm.exists_map ht
  exact ⟨j.comp (σ.symm.restrictScalars Qbar).toAlgHom, fun f hf => congrArg j (σ.symm.commutes ⟨f, hf⟩), hσ.symm⟩

end comap
end MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
