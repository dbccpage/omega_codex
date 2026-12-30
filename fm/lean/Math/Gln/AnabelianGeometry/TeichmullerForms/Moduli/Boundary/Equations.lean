import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Descent
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CompactLevel
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
open Transfer Zariski Filter GenericCurve LocalModel

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  {w : Point 𝒳.K} {X : IntermediateField Qbar 𝒳.F} {t : Set 𝒳.F} {s f : 𝒳.F} {M : 𝒳.LocalModel N}
  {M' : 𝒳.LocalModel N'} {u : M.A →ₐ[Qbar] Qbar} {u' : M'.A →ₐ[Qbar] Qbar}

variable (M) in
theorem coordinate_ne_zero (i) : M.embed (M.coordinate i) ≠ 0 := M.isTranscendenceBasis.1.ne_zero i

variable (M) in
theorem equation_ne_zero : M.embed M.boundary ≠ 0 := by
  simp [Slice.boundary, Finset.prod_eq_zero_iff, coordinate_ne_zero]

variable (M) in
theorem isRadical_equation : (Ideal.span {M.boundary}).IsRadical := by
  have : Squarefree (∏ l, MvPolynomial.X (R := Qbar) (M.node l)) :=
    Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ h =>
      MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.2 (by simpa)) fun _ _ => MvPolynomial.X_prime.squarefree
  simpa [Ideal.map_span, Slice.boundary] using isRadical_map M.etale (isRadical_iff_span_singleton.1 this.isRadical)

theorem inChart_of_isEtaleOver (hX : 𝒳.IsCompactLevel N' X t) (hs : s ∈ t)
    (e : IsEtaleOver M.embed (𝒳.val.comp (chart X t s).val)) (h : M.HasCentre w u) : (w.comap 𝒳.val).InChart t s :=
  ⟨hs, fun _ hs' => e.forall_imp (· ∈ w.ring) h.embed_mem_ring ⟨_, div_mem_chart hX.isLinearSystem hs hs'⟩⟩

theorem exists_principal (ht : IsLinearSystem X t) (hs : (w.comap 𝒳.val).InChart t s) {Q : Point 𝒳.K → Prop}
    (h : ∀ᶠ w' in near (X.map 𝒳.val) (𝒳.val '' t) w, Q w') : ∃ b ∈ chart X t s, w (𝒳.val b) ≠ 0 ∧
      ∀ w' : Point 𝒳.K, (w'.comap 𝒳.val).InChart t s → w' (𝒳.val b) ≠ 0 → Q w' := by
  simpa [chart_image _ ht.finite hs.1, inChart_comap] using
    exists_chart_of_eventually (isLinearSystem_image _ ht) ((inChart_comap _).1 hs) h

def Vanishes (w : Point 𝒳.K) (f : 𝒳.K) : Prop := f ∈ w.ring ∧ (w.comap 𝒳.val ∉ 𝒳.interior → w f = 0)

theorem Vanishes.mono {f f' : 𝒳.K} (h : Vanishes w f) (le : w.ring.valuation f' ≤ w.ring.valuation f) :
    Vanishes w f' := by
  obtain ⟨a, rfl⟩ := (w.ring.valuation_le_iff _ _).1 le
  exact ⟨mul_mem a.2 h.1, fun hw => by rw [w.value_mul a.2 h.1, h.2 hw, mul_zero]⟩

variable (hg : 2 ≤ g)
include hg

theorem comap_mem_interior (h : M.HasCentre w u) : w.comap 𝒳.val ∈ 𝒳.interior ↔ u M.boundary ≠ 0 :=
  mem_interior_iff hg (fun _ => .rfl) h

theorem vanishes_equation (h : M.HasCentre w u) : Vanishes w (M.embed M.boundary) :=
  ⟨(h _).1, by simp [comap_mem_interior hg h, (h _).2]⟩

theorem valuation_embed_le (h : M.HasCentre w u) {a : M.A} (ha : ∀ w u, M.HasCentre w u → Vanishes w (M.embed a)) :
    w.ring.valuation (M.embed a) ≤ w.ring.valuation (M.embed M.boundary) := by
  have : a ∈ Ideal.span {M.boundary} := isRadical_equation M <| mem_radical fun u hu => by
    obtain ⟨w, h⟩ := M.exists_hasCentre u
    exact (h a).2 ▸ (ha w u h).2 (by simpa [comap_mem_interior hg h] using hu)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 this
  exact (w.ring.valuation_le_iff _ _).2 ⟨⟨_, (h c).1⟩, (map_mul _ _ _).symm⟩

theorem exists_le_valuation (h : M.HasCentre w u) {A : Type} [CommRing A] [Algebra Qbar A] [Algebra.FiniteType Qbar A]
    {ι : A →ₐ[Qbar] 𝒳.K} (e : IsEtaleOver M.embed ι) {I : Ideal A} (hI : I.IsRadical)
    (H : ∀ w u, M.HasCentre w u → w.comap 𝒳.val ∈ 𝒳.interior → ∃ a ∈ I, w (ι a) ≠ 0) :
    ∃ a ∈ I, w.ring.valuation (M.embed M.boundary) ≤ w.ring.valuation (ι a) := by
  obtain ⟨φ, hφ, rfl⟩ := e
  have := Algebra.FiniteType.isNoetherianRing Qbar A
  have : M.boundary ∈ I.map φ.toRingHom := isRadical_map hφ hI <| mem_radical fun u hu => by
    obtain ⟨w, h⟩ := M.exists_hasCentre u
    by_contra h0
    obtain ⟨a, ha, h0⟩ := H w u h ((comap_mem_interior hg h).2 h0)
    exact h0 ((h _).2.trans (hu (Ideal.mem_map_of_mem _ ha)))
  by_contra! lt
  suffices ∀ b ∈ I.map φ.toRingHom, w.ring.valuation (M.embed b) < w.ring.valuation (M.embed M.boundary) from
    (this _ ‹_›).false
  intro b hb
  induction hb using Submodule.span_induction with
  | mem b hb => exact hb.elim fun a h => h.2 ▸ lt a h.1
  | zero => simpa using lt 0 I.zero_mem
  | add _ _ _ _ h h' => exact map_add M.embed _ _ ▸ Valuation.map_add_lt _ h h'
  | smul c _ _ h' => exact ((w.ring.valuation_le_iff _ _).2 ⟨⟨_, (h c).1⟩, (map_mul _ _ _).symm⟩).trans_lt h'

theorem valuation_equation_of_isEtaleOver (e : IsEtaleOver M'.embed M.embed) (h' : M'.HasCentre w u') :
    w.ring.valuation (M'.embed M'.boundary) = w.ring.valuation (M.embed M.boundary) := by
  have down {w u'} (h : M'.HasCentre w u') := hasCentre_centre (e.forall_imp (· ∈ w.ring) h.embed_mem_ring)
  obtain ⟨a, ha, le⟩ := exists_le_valuation hg h' e (isRadical_equation M) fun w _ h hw =>
    ⟨_, Ideal.subset_span rfl, (comap_mem_interior hg (down h)).1 hw⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine (le.trans ((w.ring.valuation_le_iff _ _).2 ⟨⟨_, (down h' c).1⟩, (map_mul _ _ _).symm⟩)).antisymm ?_
  have ⟨φ, _, hφ⟩ := e
  rw [← hφ]
  exact valuation_embed_le hg h' fun w _ h => by simpa [← hφ] using vanishes_equation hg (down h)

variable (hX : 𝒳.IsCompactLevel N X t)
include hX

theorem valuation_le_equation (h : M.HasCentre w u) (hf : f ∈ X)
    (H : ∀ᶠ w' in near (X.map 𝒳.val) (𝒳.val '' t) w, Vanishes w' (𝒳.val f)) :
    w.ring.valuation (𝒳.val f) ≤ w.ring.valuation (M.embed M.boundary) := by
  obtain ⟨M', s, h', hs, e, e'⟩ := hX.exists_isEtaleOver hg h
  obtain ⟨b, hb, h0, H⟩ := exists_principal hX.isLinearSystem hs H
  obtain ⟨n, hn⟩ := (eventually_pow_mul_mem_chart hX.isLinearSystem.finite hs.1 hb hf
    ((Point.comap_surjective 𝒳.val).forall.2 fun w hs h0 => (H w hs (by simpa using h0)).1)).exists
  obtain ⟨a, ha⟩ : ∃ a, M'.embed a = 𝒳.val (b * (b ^ n * f)) :=
    e'.forall_imp (· ∈ Set.range M'.embed) Set.mem_range_self ⟨_, mul_mem hb hn⟩
  rw [← valuation_equation_of_isEtaleOver hg e h']
  refine le_trans (by simp [ha, value_ne_zero_iff.1 h0]) (valuation_embed_le hg (a := a) h' fun w _ h => ?_)
  have hs := inChart_of_isEtaleOver hX hs.1 e' h
  by_cases h0 : w (𝒳.val b) = 0
  · refine ⟨(h a).1, fun _ => ?_⟩
    rw [ha, ← Point.value_comap, Point.value_mul _ (hs.chart_le hb) (hs.chart_le hn), Point.value_comap, h0, zero_mul]
  · exact (H w hs h0).mono (by simp [ha, value_ne_zero_iff.1 h0])

variable [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

theorem exists_conjugate (hN : N' = N ∨ ∀ α : P ≃ₜ* P, ∀ γ ∈ N', α γ ∈ N') {τ : 𝒳.K ≃ₐ[Qbar] 𝒳.K}
    (hτ : τ ∈ (X.map 𝒳.val).fixingSubgroup) (h : M'.HasCentre (w.comap τ.toAlgHom) u') :
    ∃ (M'' : 𝒳.LocalModel N') (u : _), M''.HasCentre w u ∧ M''.embed M''.boundary = τ (M'.embed M'.boundary) ∧
      M''.embed ∘ M''.coordinate = τ ∘ M'.embed ∘ M'.coordinate := by
  obtain ⟨S, hS, H⟩ := 𝒳.exists_finset_induces N hg hP
  obtain ⟨α, hα, triv⟩ := H τ.toRingEquiv fun f hf => apply_eq_of_mem hτ ⟨f, hX.le (hS hf), rfl⟩
  obtain ⟨M'', φ, hφ, -, hc, hb, -⟩ := M'.exists_map (N' := N') hα fun γ => by
    obtain rfl | hN := hN
    · simpa using mul_mem_cancel_right (y := γ) (triv γ)
    · exact ⟨fun h => by simpa using hN α.symm _ h, hN α γ⟩
  exact ⟨M'', _, hasCentre_centre (φ.surjective.forall.2 fun a => hφ a ▸ (h a).1), by rw [← hb, hφ],
    funext fun i => by simp [← hc, hφ]⟩

theorem eventually_mem_interior (hw : w.comap 𝒳.val ∈ 𝒳.interior) :
    ∀ᶠ w' in near (X.map 𝒳.val) (𝒳.val '' t) w, w'.comap 𝒳.val ∈ 𝒳.interior := by
  have := hX.isGalois_map hg
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  filter_upwards [eventually_exists_conj (isLinearSystem_image _ hX.isLinearSystem) ((hX.eventually_hasCentre hg h).and
    (eventually_value_ne_zero (hX.embed_mem_stalk hg h _) ((h _).2.trans_ne ((comap_mem_interior hg h).1 hw))))]
    with w' ⟨τ, hτ, ⟨u, h⟩, h0⟩
  obtain ⟨M', u', h', e, -⟩ := exists_conjugate hg hX hP (.inl rfl) hτ h
  simpa [comap_mem_interior hg h', ← (h' _).2, e] using h0

theorem exists_equation (h : M.HasCentre w u) : ∃ f ∈ X,
    w.ring.valuation (M.embed M.boundary) ≤ w.ring.valuation (𝒳.val f) ∧ ∀ᶠ w' in near ⊤ (𝒳.val '' t) w,
      ∀ (M' : 𝒳.LocalModel N) u', M'.HasCentre w' u' →
        w'.ring.valuation (𝒳.val f) ≤ w'.ring.valuation (M'.embed M'.boundary) := by
  obtain ⟨M', s, h', hs, e, e'⟩ := hX.exists_isEtaleOver hg h
  have := hX.finiteType_chart hs.1
  let I : Ideal (chart X t s) :=
    ⨅ z : {z : Point 𝒳.F // z.InChart t s ∧ z ∉ 𝒳.interior}, RingHom.ker (z.1.eval _ z.2.1.chart_le)
  have hI f : f ∈ I ↔ ∀ w : Point 𝒳.K, (w.comap 𝒳.val).InChart t s → w.comap 𝒳.val ∉ 𝒳.interior →
      w (𝒳.val f) = 0 := by
    simp [I, (Point.comap_surjective 𝒳.val).forall]
  obtain ⟨f, hf, le⟩ := exists_le_valuation hg h' e' (I := I)
      (Ideal.isRadical_iInf _ fun _ => (RingHom.ker_isPrime _).isRadical) fun w _ h hw => by
    obtain ⟨b, hb, h0, H⟩ := exists_principal hX.isLinearSystem (inChart_of_isEtaleOver hX hs.1 e' h)
      (eventually_mem_interior hg hX hP hw)
    exact ⟨⟨b, hb⟩, (hI _).2 fun w hs => not_imp_comm.1 (H w hs), h0⟩
  refine ⟨f, f.2.1, valuation_equation_of_isEtaleOver hg e h' ▸ le, ?_⟩
  filter_upwards [eventually_inChart hX.isLinearSystem_top ((inChart_comap _).1 hs)] with w hs M u h
  refine valuation_le_equation hg hX h f.2.1 ?_
  filter_upwards [eventually_inChart (isLinearSystem_image _ hX.isLinearSystem) hs] with w hs
  rw [← inChart_comap] at hs
  exact ⟨hs.chart_le f.2, (hI f).1 hf w hs⟩

omit hX hP [Rigidity.RiemannExistence] in variable (𝒳 N) in
def ideal : BDivisor 𝒳.K := .mk _ fun w => equation_ne_zero (𝒳.exists_localModel N w hg).choose

theorem ideal_apply (h : M.HasCentre w u) : ideal 𝒳 N hg w = w.ring.valuation (M.embed M.boundary) := by
  have h' := (𝒳.exists_localModel N w hg).choose_spec
  obtain ⟨f, -, le, H⟩ := exists_equation hg hX hP h
  obtain ⟨f', -, le', H'⟩ := exists_equation hg hX hP h'
  exact (le'.trans (of_eventually H' _ _ h)).antisymm (le.trans (of_eventually H _ _ h'))

theorem eventually_ideal_apply (h : M.HasCentre w u) :
    ∀ᶠ w' in near ⊤ (𝒳.val '' t) w, ideal 𝒳 N hg w' = w'.ring.valuation (M.embed M.boundary) :=
  (hX.eventually_hasCentre hg h).mono fun _ ⟨_, h⟩ => ideal_apply hg hX hP h

omit hX hP [Rigidity.RiemannExistence] in
theorem ideal_eq_one (hw : w.comap 𝒳.val ∈ 𝒳.interior) : ideal 𝒳 N hg w = 1 :=
  have h := (𝒳.exists_localModel N w hg).choose_spec
  value_ne_zero_iff.1 ((h _).2.trans_ne ((comap_mem_interior hg h).1 hw))

theorem ideal_mem_invariant {X' t'} (hX' : 𝒳.IsCompactLevel N' X' t')
    (hN : N' = N ∨ ∀ α : P ≃ₜ* P, ∀ γ ∈ N', α γ ∈ N') : ideal 𝒳 N' hg ∈ BDivisor.invariant (X.map 𝒳.val) := by
  intro τ hτ w
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N' (w.comap τ.toAlgHom) hg
  obtain ⟨M', u', h', e, -⟩ := exists_conjugate hg hX hP hN hτ h
  exact ⟨_, ideal_apply hg hX' hP h, e ▸ ideal_apply hg hX' hP h'⟩

theorem ideal_mem_cartier : ideal 𝒳 N hg ∈ BDivisor.cartier (X.map 𝒳.val) (𝒳.val '' t) := by
  intro w
  have := hX.isGalois_map hg
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨f, hf, le, H⟩ := exists_equation hg hX hP h
  refine ⟨_, ⟨f, hf, rfl⟩, BDivisor.eventually_eq_of_invariant (isLinearSystem_image _ hX.isLinearSystem)
    (ideal_mem_invariant hg hX hP hX (.inl rfl)) ⟨f, hf, rfl⟩ ?_⟩
  filter_upwards [eventually_ideal_apply hg hX hP h, eventually_valuation_eq hX.isLinearSystem_top (equation_ne_zero M)
    ((H.and (hX.eventually_hasCentre hg h)).mono fun _ ⟨H, _, h⟩ => H _ _ h) le] with _ h h' using h.trans h'.symm

end MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
