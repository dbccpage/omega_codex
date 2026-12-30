import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Etale
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Fields
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.KodairaSpencer
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.LocalModels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
open Transfer Zariski Filter

variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P} {w : Point 𝒳.K}
  {X X' : IntermediateField Qbar 𝒳.F} {t t' : Set 𝒳.F} {T : Set 𝒳.K} {M : 𝒳.LocalModel N} {M' : 𝒳.LocalModel N'}
  {u : M.A →ₐ[Qbar] Qbar} {u' : M'.A →ₐ[Qbar] Qbar} {τ τ' : 𝒳.K →ₐ[Qbar] 𝒳.K}

namespace LocalModel

variable (M) in
def system : Set 𝒳.K := insert 1 (Set.range (M.embed ∘ M.coordinate))

variable (M) in
theorem isLinearSystem_system : IsLinearSystem ⊤ M.system :=
  isLinearSystem_coordinates M.isTranscendenceBasis.1 fun _ => trivial

variable (M) in
theorem isEtaleOver_aeval : IsEtaleOver M.embed (MvPolynomial.aeval (M.embed ∘ M.coordinate)) :=
  ⟨_, M.etale, MvPolynomial.comp_aeval _ _⟩

theorem hasCentre_centre (h : ∀ a, M.embed a ∈ w.ring) : M.HasCentre w (Zariski.centre h) := fun a => ⟨h a, rfl⟩

variable (M) in
theorem stalk_system_subset (hT : IsLinearSystem ⊤ T) (h : ∀ i, M.embed (M.coordinate i) ∈ w.stalk ⊤ T) :
    w.stalk ⊤ M.system ⊆ w.stalk ⊤ T :=
  stalk_subset hT M.isLinearSystem_system (Set.mem_insert _ _)
    (by simp [system, h, show 1 ∈ w.stalk ⊤ T from (w.localRing hT).one_mem])

variable (M M') in
structure IsKummer (r : Fin (3 * g - 3) → ℕ) : Prop where
  pow_eq : ∀ i, M'.embed (M'.coordinate i) ^ r i = M.embed (M.coordinate i)
  eq_one : ∀ i ∉ Set.range M.node, r i = 1
  boundary_eq : M'.boundary = ∏ l, M'.coordinate (M.node l)
  index_eq : ∀ l, ∃ l', M'.chart.index l' = M.chart.index l * r (M.node l)

theorem IsKummer.ne_zero {r} (h : M.IsKummer M' r) (i) : r i ≠ 0 := by
  by_cases hi : i ∈ Set.range M.node
  · obtain ⟨l, rfl⟩ := hi
    obtain ⟨l', e⟩ := h.index_eq l
    exact right_ne_zero_of_mul (e ▸ M'.chart.index_pos l').ne'
  · simp [h.eq_one i hi]

theorem exists_isKummer (hg : 2 ≤ g) (h : N' ≤ N) (hw : M.HasCentre w M.centre) :
    ∃ (M' : 𝒳.LocalModel N') (r : _), M'.HasCentre w M'.centre ∧ M.IsKummer M' r := by
  obtain ⟨M', φ, e, r, hw', hφ, hr, h1, he⟩ := M.exists_kummer hg h hw
  exact ⟨M', r, hw', fun i => by simp [← hφ, hr], h1, by simp [Slice.boundary, ← e.prod_comp, he],
    fun l => ⟨_, (he l).2⟩⟩

namespace HasCentre
variable (h : M.HasCentre w u)
include h

theorem embed_mem_ring (a : M.A) : M.embed a ∈ w.ring := (h a).1

theorem embed_mem_stalk (a : M.A) : M.embed a ∈ w.stalk ⊤ M.system := by
  have hT := M.isLinearSystem_system
  have h1 : w.InChart M.system 1 := by simp [Point.InChart, system, h.embed_mem_ring]
  refine (M.isEtaleOver_aeval.mem_stalk_iff h.embed_mem_ring hT).2 ((forall_aeval_mem (w.localRing hT)).2 fun i => ?_) a
  simpa using h1.mem_stalk (div_mem_chart hT h1.1 (.inr ⟨i, rfl⟩))

theorem exists_isEtaleOver (hg : 2 ≤ g) :
    ∃ M' : 𝒳.LocalModel N, M'.HasCentre w M'.centre ∧ IsEtaleOver M'.embed M.embed := by
  obtain ⟨M', ψ, h, hψ⟩ := M.exists_refinement hg (.id _ _) (.of_bijective Function.bijective_id) M.embed rfl
    h.embed_mem_ring
  exact ⟨M', h, ψ, hψ⟩

theorem derivation_mem_iff (D : Derivation Qbar 𝒳.K 𝒳.K) :
    (∀ a, D (M.embed a) ∈ w.ring) ↔ ∀ i, D (M.embed (M.coordinate i)) ∈ w.ring :=
  (M.isEtaleOver_aeval.derivation_mem_iff h.embed_mem_ring D).trans
    (forall_derivation_aeval_mem (fun _ => h.embed_mem_ring _) D)

theorem stalk_eq_of_isKummer (h' : M'.HasCentre w u') {r} (hr : M.IsKummer M' r) :
    w.stalk ⊤ M'.system = w.stalk ⊤ M.system := by
  have hT := M.isLinearSystem_system
  refine (M'.stalk_system_subset hT fun i => ?_).antisymm (M.stalk_system_subset M'.isLinearSystem_system fun i => ?_)
  · exact mem_stalk_of_isIntegralElem hT (η := M.embed.toRingHom) h.embed_mem_stalk
      ⟨_, Polynomial.monic_X_pow_sub_C (M.coordinate i) (hr.ne_zero i), by simp [hr.pow_eq]⟩
  · simpa [hr.pow_eq] using h'.embed_mem_stalk (M'.coordinate i ^ r i)

end HasCentre

theorem apply_embed_eq_iff (hT : IsLinearSystem ⊤ T) (h : ∀ a, M.embed a ∈ w.stalk ⊤ T)
    (hτ : Point.SameCentre ⊤ T w (w.comap τ)) (hτ' : Point.SameCentre ⊤ T w (w.comap τ')) :
    (∀ a, τ (M.embed a) = τ' (M.embed a)) ↔ ∀ i, τ (M.embed (M.coordinate i)) = τ' (M.embed (M.coordinate i)) :=
  (M.isEtaleOver_aeval.apply_eq_iff hT h hτ hτ').trans (forall_aeval_mem (τ.equalizer τ'))

end LocalModel

namespace IsCompactLevel
variable (hX : 𝒳.IsCompactLevel N X t)
include hX

theorem isLinearSystem_top : IsLinearSystem ⊤ (𝒳.val '' t) := (isLinearSystem_image _ hX.isLinearSystem).mono le_top

theorem finiteType_chart {s : 𝒳.F} (hs : s ∈ t) : Algebra.FiniteType Qbar (chart X t s) :=
  (Subalgebra.fg_iff_finiteType _).1 (chart_fg hX.isLinearSystem hs hX.fg)

variable (hg : 2 ≤ g)
include hg

theorem exists_isEtaleOver (h : M.HasCentre w u) : ∃ (M' : 𝒳.LocalModel N) (s : 𝒳.F), M'.HasCentre w M'.centre ∧
    (w.comap 𝒳.val).InChart t s ∧ IsEtaleOver M'.embed M.embed ∧
    IsEtaleOver M'.embed (𝒳.val.comp (chart X t s).val) := by
  obtain ⟨M₁, h₁, e₁⟩ := h.exists_isEtaleOver hg
  obtain ⟨s, hs, R, ψ, φ, hR, hψ, hφ, eψ, eφ⟩ := hX.exists_etale M₁ w h₁
  obtain ⟨M', χ, h', hχ⟩ := M₁.exists_refinement hg ψ eψ R.val (AlgHom.ext hψ) fun r => hR _ r.2
  have e : IsEtaleOver M'.embed R.val := ⟨χ, hχ⟩
  refine ⟨M', s, h', ⟨hs, fun s' hs' => ?_⟩, (e.trans ⟨ψ, eψ, AlgHom.ext hψ⟩).trans e₁, e.trans ⟨φ, eφ, AlgHom.ext hφ⟩⟩
  simpa only [hφ, Point.mem_comap] using hR _ (φ ⟨_, div_mem_chart hX.isLinearSystem hs hs'⟩).2

theorem stalk_system (h : M.HasCentre w u) : w.stalk ⊤ M.system = w.stalk ⊤ (𝒳.val '' t) := by
  obtain ⟨M', s, h', hs, e, e'⟩ := hX.exists_isEtaleOver hg h
  have key {T} (hT : IsLinearSystem ⊤ T) :=
    (e.mem_stalk_iff h'.embed_mem_ring hT).symm.trans (e'.mem_stalk_iff h'.embed_mem_ring hT)
  refine (M.stalk_system_subset hX.isLinearSystem_top fun i => (key hX.isLinearSystem_top).2
    (fun f => ((mem_stalk_comap _ hX.isLinearSystem).1 (hs.mem_stalk f.2)).2) _).antisymm
    (stalk_subset M.isLinearSystem_system hX.isLinearSystem_top ⟨s, hs.1, rfl⟩ ?_)
  rintro _ ⟨s', hs', rfl⟩
  simpa using (key M.isLinearSystem_system).1 h.embed_mem_stalk ⟨_, div_mem_chart hX.isLinearSystem hs.1 hs'⟩

theorem embed_mem_stalk (h : M.HasCentre w u) (a : M.A) : M.embed a ∈ w.stalk ⊤ (𝒳.val '' t) :=
  hX.stalk_system hg h ▸ h.embed_mem_stalk a

theorem eventually_hasCentre (h : M.HasCentre w u) : ∀ᶠ w' in near ⊤ (𝒳.val '' t) w, ∃ u', M.HasCentre w' u' :=
  (eventually_forall_mem (hX.embed_mem_stalk hg h)).mono fun _ h => ⟨_, LocalModel.hasCentre_centre h⟩

theorem stalk_top_eq (hX' : 𝒳.IsCompactLevel N' X' t') (hN : N' ≤ N) (w : Point 𝒳.K) :
    w.stalk ⊤ (𝒳.val '' t') = w.stalk ⊤ (𝒳.val '' t) := by
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨M', r, h', hr⟩ := M.exists_isKummer hg hN h
  rw [← hX.stalk_system hg h, ← hX'.stalk_system hg h', h.stalk_eq_of_isKummer h' hr]

theorem isAlgebraic_chart {s : 𝒳.F} (hs : (w.comap 𝒳.val).InChart t s) :
    Algebra.IsAlgebraic (Algebra.adjoin Qbar ((· / 𝒳.val s) '' (𝒳.val '' t))) 𝒳.K := by
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  exact M.isTranscendenceBasis.isAlgebraic_iff.2 fun i =>
    isAlgebraic_of_mem_stalk hX.isLinearSystem_top ((inChart_comap _).1 hs) (hX.embed_mem_stalk hg h _)

theorem exists_mul_mem_chart {s f : 𝒳.F} (hs : (w.comap 𝒳.val).InChart t s) (hf : f ∈ X) :
    ∃ b ∈ chart X t s, b ≠ 0 ∧ b * f ∈ chart X t s := by
  obtain ⟨b, h0, hi⟩ := ((hX.isAlgebraic_chart hg hs).1 (𝒳.val f)).exists_integral_multiple
  have hb : b.1 ∈ chart (X.map 𝒳.val) (𝒳.val '' t) (𝒳.val s) := Algebra.adjoin_le (Set.image_subset_iff.2 fun _ =>
    div_mem_chart (isLinearSystem_image _ hX.isLinearSystem) ⟨s, hs.1, rfl⟩) b.2
  have hbf : b.1 * 𝒳.val f ∈ chart (X.map 𝒳.val) (𝒳.val '' t) (𝒳.val s) :=
    mem_chart.2 ⟨mul_mem (mem_chart.1 hb).1 ⟨f, hf, rfl⟩, hi⟩
  rw [chart_image _ hX.isLinearSystem.finite hs.1, Subalgebra.mem_map] at hb hbf
  obtain ⟨a, ha, e⟩ := hb
  rw [← e, ← map_mul] at hbf
  exact ⟨a, ha, fun h => h0 (by simpa [h] using e.symm), 𝒳.val.injective.mem_set_image.1 hbf⟩

theorem apply_val_eq_iff (h : M.HasCentre w u) (hτ : Point.SameCentre ⊤ (𝒳.val '' t) w (w.comap τ))
    (hτ' : Point.SameCentre ⊤ (𝒳.val '' t) w (w.comap τ')) : (∀ f ∈ X, τ (𝒳.val f) = τ' (𝒳.val f)) ↔
      ∀ i, τ (M.embed (M.coordinate i)) = τ' (M.embed (M.coordinate i)) := by
  obtain ⟨M', s, h', hs, e, e'⟩ := hX.exists_isEtaleOver hg h
  have hT := hX.isLinearSystem_top
  rw [← M.apply_embed_eq_iff hT (hX.embed_mem_stalk hg h) hτ hτ', ← e.apply_eq_iff hT (hX.embed_mem_stalk hg h') hτ hτ',
    e'.apply_eq_iff hT (hX.embed_mem_stalk hg h') hτ hτ']
  refine ⟨fun h f => h _ f.2.1, fun h f hf => ?_⟩
  obtain ⟨b, hb, h0, hbf⟩ := hX.exists_mul_mem_chart hg hs hf
  have : τ (𝒳.val b) = τ' (𝒳.val b) := h ⟨b, hb⟩
  simpa [this, h0] using h ⟨_, hbf⟩

theorem derivation_mem_iff (h : M.HasCentre w u) (D : Derivation Qbar 𝒳.K 𝒳.K) :
    (∀ a, D (M.embed a) ∈ w.ring) ↔ ∀ f ∈ (w.comap 𝒳.val).stalk X t, D (𝒳.val f) ∈ w.ring := by
  obtain ⟨M', s, h', hs, e, e'⟩ := hX.exists_isEtaleOver hg h
  rw [← e.derivation_mem_iff h'.embed_mem_ring, e'.derivation_mem_iff h'.embed_mem_ring]
  refine ⟨fun h f hf => ?_, fun h f => h _ (hs.mem_stalk f.2)⟩
  obtain ⟨b, hb, h0, hbf⟩ := (hs.mem_stalk_iff hX.isLinearSystem).1 hf
  rw [Point.value_comap] at h0
  have hf : 𝒳.val f ∈ w.ring := Point.mem_ring_of_mem_stalk (z := w.comap 𝒳.val) hf
  simpa [w.ne_zero_of_value_ne_zero h0] using w.div_mem (sub_mem (h ⟨_, hbf⟩) (mul_mem hf (h ⟨b, hb⟩))) h0

theorem isGalois_map : IsGalois (X.map 𝒳.val) 𝒳.K := by
  have := 𝒳.isAlgebraic_moduliField N hg
  have le : 𝒳.moduliField N ≤ X.map 𝒳.val :=
    (IntermediateField.map_comap_eq_self (𝒳.fieldRange_val ▸ le_iSup _ N)).ge.trans (IntermediateField.map_mono _ hX.le)
  exact isGalois_of_isAlgebraic ⟨fun f => (this.1 f).tower_top_of_subalgebra_le (A := (𝒳.moduliField N).toSubalgebra)
    (B := (X.map 𝒳.val).toSubalgebra) le⟩

end IsCompactLevel
end MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
