import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Lagrangian

namespace ArtinSoluble.Charts
open Matrix Function

variable {ι κ κ' A 𝔬 O : Type} [CommRing A] [CommRing 𝔬] [CommRing O] {e : A →+* 𝔬} {π : A →+* O}

def fracRange (e : A →+* 𝔬) : Subring 𝔬 where
  carrier := {z | ∃ d ∈ nonZeroDivisors A, ∃ a, e d * z = e a}
  one_mem' := ⟨1, one_mem _, 1, by simp⟩
  zero_mem' := ⟨1, one_mem _, 0, by simp⟩
  neg_mem' := fun ⟨d, hd, a, h⟩ => ⟨d, hd, -a, by simp [h]⟩
  mul_mem' := fun ⟨d, hd, a, h⟩ ⟨d', hd', a', h'⟩ => ⟨d * d', mul_mem hd hd', a * a', by
    simp only [map_mul, ← h, ← h']; ring⟩
  add_mem' := fun ⟨d, hd, a, h⟩ ⟨d', hd', a', h'⟩ => ⟨d * d', mul_mem hd hd', d' * a + d * a', by
    simp only [map_mul, map_add, ← h, ← h']; ring⟩

lemma specialize_mono {𝓖 𝓖' : Submodule 𝔬 (κ → 𝔬)} (h : 𝓖 ≤ 𝓖') : specialize e π 𝓖 ≤ specialize e π 𝓖' :=
  Submodule.span_mono fun _ ⟨v, hv, hx⟩ => ⟨v, h hv, hx⟩

lemma comp_mem_specialize {𝓖 : Submodule 𝔬 (κ → 𝔬)} {𝓖' : Submodule 𝔬 (κ' → 𝔬)} (φ : κ' → κ)
    (h : ∀ v ∈ 𝓖, v ∘ φ ∈ 𝓖') {x : κ → O} (hx : x ∈ specialize e π 𝓖) : x ∘ φ ∈ specialize e π 𝓖' := by
  refine (Submodule.span_le (p := (specialize e π 𝓖').comap (LinearMap.funLeft O O φ))).2 ?_ hx
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.subset_span ⟨v ∘ φ, h _ hv, rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem specialize_graph (he : Injective e) (π : A →+* O) (J : Finset ι) (B : Matrix ι ι A) :
    specialize e π (graph J (B.map e)) = graph J (B.map π) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_graph π ((map_mem_graph_iff he).1 hv)
  · rw [← colSpan_frame, colSpan, range_mulVecLin, ← frame_map]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨(frame J B).col j, map_mem_graph e ?_, rfl⟩
    simpa using frame_mulVec_mem J B (Pi.single j 1)

lemma pluckerVector₂_frame_mem (s : Subring 𝔬) (J : Finset ι) {G : Matrix ι ι 𝔬} (h : ∀ i j, G i j ∈ s)
    (a : ι → ι ⊕ ι) : pluckerVector₂ (frame J G) a ∈ s := by
  have : G = (Matrix.of fun i j => (⟨G i j, h i j⟩ : s)).map s.subtype := rfl
  rw [this, ← frame_map, pluckerVector₂_map]
  exact Subtype.prop _

theorem exists_vec [IsDomain A] [IsIntegrallyClosed A] [IsDomain 𝔬] (he : Injective e) {c : ι → ι}
    {G : Matrix ι ι 𝔬} (hG : IsLagrangianPlucker c (pluckerVector₂ (frame ∅ G))) (hfr : ∀ i j, G i j ∈ fracRange e)
    {D : Finset ι → A} (hD : ∀ J, e (D J) = e (D ∅) * pminor G J) :
    ∃ w, e ∘ w = e (D ∅) • pluckerVector₂ (frame ∅ G) ∧ IsLagrangianPlucker c w ∧ ∀ J, w (sel J) = D J := by
  choose d hd n hn using pluckerVector₂_frame_mem _ ∅ hfr
  have hE : ∏ a, d a ≠ 0 := nonZeroDivisors.ne_zero (prod_mem fun a _ => hd a)
  choose t ht using fun a => Finset.dvd_prod_of_mem d (Finset.mem_univ a)
  generalize ∏ a, d a = E at hE ht
  have h1 (a) : e (D ∅ * t a * n a) = e E * (e (D ∅) * pluckerVector₂ (frame ∅ G) a) := by
    simp only [ht a, map_mul, ← hn a]; ring
  have h2 : IsLagrangianPlucker c (e ∘ fun a => D ∅ * t a * n a) := by
    convert (hG.smul (e (D ∅))).smul (e E) using 1; exact funext h1
  obtain ⟨w, hw, h3⟩ := (h2.of_map he).exists_div hE (D := D) fun J => he (by
    rw [h1, pluckerVector₂_frame_empty, map_mul, hD J])
  refine ⟨w, funext fun a => mul_left_cancel₀ ((map_ne_zero_iff e he).2 hE) ?_, h3⟩
  exact ((map_mul e _ _).symm.trans (congrArg e (congrFun hw a).symm)).trans (h1 a)

theorem graph_eq_of_vec {G : Matrix ι ι 𝔬} {θ : 𝔬} {w : (ι → ι ⊕ ι) → A}
    (hw : e ∘ w = θ • pluckerVector₂ (frame ∅ G)) {J : Finset ι} (hJ : IsUnit (w (sel J))) :
    graph ∅ G = graph J ((chart w J).map e) := by
  have h : IsUnit ((θ • pluckerVector₂ (frame ∅ G)) (sel J)) := hw ▸ hJ.map e
  rw [← chart_map e hJ, hw, ← ((isPlucker_pluckerVector₂ _).smul θ).space_eq h,
    space_smul_pluckerVector₂ (isUnit_of_mul_isUnit_left h) (a := sel ∅) (by rw [pluckerVector₂_frame_self]; simp),
    colSpan_frame]

theorem graph_submatrix {ι' : Type} [Fintype ι'] [DecidableEq ι'] (φ : ι' ↪ ι) {I J : Finset ι'}
    {G B : Matrix ι ι O} (h : graph (I.map φ) G = graph (J.map φ) B) :
    graph I (G.submatrix φ φ) = graph J (B.submatrix φ φ) := by
  have hs (J : Finset ι') (i) : Sum.map φ φ (sel J i) = sel (J.map φ) (φ i) := by
    by_cases h : i ∈ J <;> simp [sel, h]
  have hc (J : Finset ι') (i) : Sum.map φ φ (complementCoordinate J i) = complementCoordinate (J.map φ) (φ i) := by
    by_cases h : i ∈ J <;> simp [complementCoordinate, h]
  have ho (J : Finset ι') {i} (hi : i ∉ Set.range φ) : sel (J.map φ) i = .inl i :=
    if_neg fun h => hi ((Finset.mem_map.1 h).imp fun _ => And.right)
  have key (J : Finset ι') (B : Matrix ι ι O) (v) (hv : v ∈ graph (J.map φ) B)
      (h0 : ∀ i ∉ Set.range φ, v (.inl i) = 0) : v ∘ Sum.map φ φ ∈ graph J (B.submatrix φ φ) := by
    rw [mem_graph'] at hv ⊢
    intro i
    simp only [Function.comp_apply, hs, hc, hv]
    exact (Fintype.sum_of_injective φ φ.injective _ _
      (fun j hj => by rw [ho J hj, h0 j hj, mul_zero]) fun _ => rfl).symm
  refine graph_eq_of_le fun x hx => ?_
  obtain ⟨v, hv, hsel⟩ : ∃ v ∈ graph (I.map φ) G, v ∘ sel (I.map φ) = extend φ (x ∘ sel I) 0 :=
    ⟨_, frame_mulVec_mem _ _ _, frame_mulVec_comp_chartCoordinate _ _ _⟩
  have h0 (i) (hi : i ∉ Set.range φ) : v (.inl i) = 0 := by
    rw [← ho I hi]; exact (congrFun hsel i).trans (extend_apply' _ _ _ hi)
  convert key J B v (h ▸ hv) h0
  rw [eq_frame_mulVec hx, eq_frame_mulVec (key I G v hv h0)]
  congr 1
  ext i
  simp only [Function.comp_apply, hs]
  exact ((congrFun hsel (φ i)).trans (φ.injective.extend_apply _ _ _)).symm

end ArtinSoluble.Charts
