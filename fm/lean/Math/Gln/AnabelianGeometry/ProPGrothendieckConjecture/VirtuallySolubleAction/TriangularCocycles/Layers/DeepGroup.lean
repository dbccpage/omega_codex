import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Layers.TrivialOnHomology

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (G : Subgroup (MulAut Q)) (U₀ : Subgroup Q) (Y X : ∀ U : Subgroup Q, Fa p U)
structure lb_D (V O : Subgroup Q) (d : ℕ) : Prop where
  cr : IsOpenCharacteristicSubgroup O
  le : O ≤ V
  gn : IsDeepGroupForFamilies (rs (dr (HomologyTrivialStabilizer p G O) d) V) (Y V) (X V)
  un : HoldsForDeepGroups p G V fun N' => ∀ (I : Type) [Finite I] (ζ : I → Pt p V), (∀ i, ζ i ∈ FiniteOrderCharacters₂ p V) → HoldsOffThinSet fun ψ => LiesInSpanOnPointSum (rs (dr (HomologyTrivialStabilizer p G O) d) V) N' fun i => ψ * ζ i
  st : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule (rs (dr (HomologyTrivialStabilizer p G O) d) V) ψ (Y V ψ)
def lb_C : Set (LayerData p) := {L | ∃ V ≤ U₀, ∃ (O : Subgroup Q) (d : ℕ) (a : HasFamiliesOnPowers p V) (D : lb_D G Y X V O d), IsOpen (V : Set Q) ∧ L = ⟨V, rs (dr (HomologyTrivialStabilizer p G O) d) V, Y V, X V, a, D.gn⟩}
structure lb_S (m s : ℕ) : Prop where
  cr : ∀ V : Subgroup Q, IsOpen (V : Set Q) → ∃ O ≤ V, IsOpenCharacteristicSubgroup O
  pk : ∀ V : Subgroup Q, IsOpen (V : Set Q) → HasFamiliesOnPowers p V
  pl : ∀ V : Subgroup Q, IsOpen (V : Set Q) → ∃ d, layerDualityProperties p V d
  ke : ∀ V ≤ U₀, IsOpen (V : Set Q) → ∀ O ≤ V, IsOpenCharacteristicSubgroup O → HomologyTrivialStabilizer p G O ≤ HomologyTrivialStabilizer p G V ∧ (∀ d, G ≤ Subgroup.normalizer (dr (HomologyTrivialStabilizer p G O) d : Set _) ∧ dr (HomologyTrivialStabilizer p G O) (d + 1) = ⁅dr (HomologyTrivialStabilizer p G O) d, dr (HomologyTrivialStabilizer p G O) d⁆) ∧
    ∀ K ≤ HomologyTrivialStabilizer p G V, ∃ r : K →* MulAut V, rs K V = Set.range (fun k => ⇑(r k)) ∧ ∀ k, Continuous (r k) ∧ (∀ y, (r k y).1 = k.1 y) ∧ ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (r k y) = ψ y
  py : IsPersistentOfRank G U₀ Y m
  pd : IsPersistentOfRank G U₀ (fun U => pp (Y U)) s
  px : IsRisingFamily G U₀ X
  ey : ∀ V ≤ U₀, ∀ W (h : IsOpenAbelianQuotient W V), HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 (Y V) ψ = Y W (ψ.comp (Subgroup.inclusion h.2.1))
  ep : ∀ V ≤ U₀, ∀ W (h : IsOpenAbelianQuotient W V), HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 (pp (Y V)) ψ = pp (Y W) (ψ.comp (Subgroup.inclusion h.2.1))
  tm : ∀ V ≤ U₀, IsOpen (V : Set Q) → Tm G (Y V)
  ng : ∀ V ≤ U₀, IsOpen (V : Set Q) → HoldsForDeepGroups p G V fun N => GenericallyNoInvariantMap N (Y V)
  dp : ∀ V ≤ U₀, IsOpen (V : Set Q) → ∃ O d, IsOpenCharacteristicSubgroup O ∧ ∀ O' ≤ O, ∀ d' ≥ d, IsOpenCharacteristicSubgroup O' → lb_D G Y X V O' d'
omit [IsTopologicalGroup Q] in
theorem lb_ab {V : Subgroup Q} (oV : IsOpen (V : Set Q)) {ψ : Pt p V} (hψ : ψ ∈ FiniteOrderCharacters₂ p V) : ∃ W, IsOpenAbelianQuotient W V ∧ ∀ y : V, y.1 ∈ W ↔ ψ y = 1 := by
  have wm : ∀ y : V, y.1 ∈ ψ.ker.map V.subtype ↔ ψ y = 1 := fun y => ⟨fun ⟨x, m, e⟩ => (Subtype.ext e : x = y) ▸ MonoidHom.mem_ker.1 m, fun m => ⟨y, m, rfl⟩⟩
  refine ⟨ψ.ker.map V.subtype, ⟨?_, Subgroup.map_subtype_le _, Subgroup.commutator_le.2 fun x hx y hy => (wm (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹)).2 (lb_c1 ψ _ _)⟩, wm⟩
  rw [Subgroup.coe_map]
  exact oV.isOpenEmbedding_subtypeVal.isOpenMap _ (hψ.isOpen_fiber 1)
variable {G U₀ Y X} [CompactSpace Q]
theorem covering_of_deep_layers {m s : ℕ} (S : lb_S G U₀ Y X m s) {V O : Subgroup Q} {d : ℕ} (lV : V ≤ U₀) (oV : IsOpen (V : Set Q)) (a : HasFamiliesOnPowers p V) (D : lb_D G Y X V O d) {ψ : Pt p V} (hψ : ψ ∈ FiniteOrderCharacters₂ p V) :
    ∃ W ≤ U₀, ∃ (O' : Subgroup Q) (d' : ℕ) (a' : HasFamiliesOnPowers p W) (D' : lb_D G Y X W O' d'), IsOpen (W : Set Q) ∧
      Cv ⟨V, rs (dr (HomologyTrivialStabilizer p G O) d) V, Y V, X V, a, D.gn⟩ ⟨W, rs (dr (HomologyTrivialStabilizer p G O') d') W, Y W, X W, a', D'.gn⟩ ψ := by
  obtain ⟨W, h, wm⟩ := lb_ab oV hψ
  have lW : W ≤ U₀ := h.2.1.trans lV
  obtain ⟨O₁, d₁, c₁, e₁⟩ := ev_and₂ (ev_and₂ D.un (S.ng V lV oV)) (S.tm V lV oV)
  obtain ⟨O₂, d₂, c₂, e₂⟩ := S.dp W lW h.1
  obtain ⟨O₃, l₃, c₃⟩ := S.cr W h.1
  obtain ⟨δ, L⟩ := S.pl V oV
  obtain ⟨δ', L'⟩ := S.pl W h.1
  have := L.dom
  obtain ⟨O', c', l1, l2, l3, lO⟩ : ∃ O', IsOpenCharacteristicSubgroup O' ∧ O' ≤ O₁ ∧ O' ≤ O₂ ∧ O' ≤ O₃ ∧ O' ≤ O :=
    ⟨O₁ ⊓ O₂ ⊓ (O₃ ⊓ O), cr_inf₂ (cr_inf₂ c₁ c₂) (cr_inf₂ c₃ D.cr), inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right⟩
  obtain ⟨d', g1, g2, g3⟩ : ∃ d', d₁ ≤ d' ∧ d₂ ≤ d' ∧ d ≤ d' := ⟨max (max d₁ d₂) d, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), le_max_right _ _⟩
  have D' := e₂ O' l2 d' g2 c'
  obtain ⟨⟨un, ng⟩, tm⟩ := e₁ O' l1 d' g1 c'
  obtain ⟨nV, nm, rV⟩ := S.ke V lV oV O' (lO.trans D.le) c'
  obtain ⟨nW, -, rW⟩ := S.ke W lW h.1 O' (l3.trans l₃) c'
  obtain ⟨nO, -, -⟩ := S.ke O (D.le.trans lV) D.cr.1 O' lO c'
  obtain ⟨ρ, eρ, hρ⟩ := rV _ ((dr_le_self d').trans nV)
  obtain ⟨σ, eσ, hσ⟩ := rW _ ((dr_le_self d').trans nW)
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have t1 : ψ.comp (Subgroup.inclusion h.2.1) = 1 := MonoidHom.ext fun y => (wm (Subgroup.inclusion h.2.1 y)).1 y.2
  have rn : ∀ k ∈ rs (dr (HomologyTrivialStabilizer p G O') d') V, ∃ k' ∈ rs (dr (HomologyTrivialStabilizer p G O') d') W, Subgroup.inclusion h.2.1 ∘ k' = k ∘ Subgroup.inclusion h.2.1 := fun k i => by
    obtain ⟨k, rfl⟩ := eρ.le i
    exact ⟨σ k, eσ.ge ⟨k, rfl⟩, funext fun y => Subtype.ext (((hσ k).2.1 y).trans ((hρ k).2.1 (Subgroup.inclusion h.2.1 y)).symm)⟩
  have t' : HoldsOffThinSet fun χ => finrank ℂ_[p] (Y W χ) = m * V.relIndex U₀ * W.relIndex V + 1 := by
    have := S.py.2 W lW h.1
    rwa [← Subgroup.relIndex_mul_relIndex W V U₀ h.2.1 lV, mul_comm (W.relIndex V), ← mul_assoc] at this
  have u' : HoldsOffThinSet fun χ => finrank ℂ_[p] (pp (Y W) χ) = s * V.relIndex U₀ * W.relIndex V + 1 := by
    have := S.pd.2 W lW h.1
    rwa [← Subgroup.relIndex_mul_relIndex W V U₀ h.2.1 lV, mul_comm (W.relIndex V), ← mul_assoc] at this
  have ok := Th_Ok_restriction L L' h rn (S.py.1.2 V lV oV).1.1 (S.py.2 V lV oV) t' (S.ey V lV W h) (S.pd.2 V lV oV) u' (S.ep V lV W h) tm D'.st
  have le := un (Fin 2) ![1, ψ] fun i => by fin_cases i; exacts [one_mem_finiteOrderCharacters_point, hψ]
  refine ⟨W, lW, O', d', S.pk W h.1, D', h.1, Subgroup.inclusion h.2.1, rs (dr (HomologyTrivialStabilizer p G O') d') V, fun k ⟨k₀, i, e⟩ => ⟨k₀, derived_le_derived_of_le₃ nO g3 i, e⟩,
    (Topology.IsOpenEmbedding.of_comp_iff _ oV.isOpenEmbedding_subtypeVal).1 h.1.isOpenEmbedding_subtypeVal, t1, ng, ?_, fun k i => ⟨rn k i, fun c mc => ?_⟩, ?_⟩
  · rintro k ⟨k₀, mk, ek⟩ u iu
    obtain ⟨u, rfl⟩ := eρ.le iu
    have q := (Subgroup.mem_normalizer_iff.1 ((nm d').1 (mem_nn_iff.1 (dr_le_self d mk)).1) _).1 u.2
    refine ⟨ρ ⟨_, q⟩, eρ.ge ⟨_, rfl⟩, funext fun y => Subtype.ext ?_⟩
    have e1 := (hρ ⟨_, q⟩).2.1 (k y)
    have e2 := (hρ u).2.1 y
    simp only [Function.comp_apply] at *
    rw [e1, ek, ek, e2]
    simp
  · obtain ⟨k, rfl⟩ := eρ.le i
    have cψ := hψ.continuous
    refine lb_bd (sub_mem (comp_aut_mem_cocycles (fun k => (hρ k).1) (fun k => (hρ k).2.2 ψ cψ) k mc) mc) fun y q => sub_eq_zero.2 ?_
    exact cocycle_one_apply_eq_of_mem_nn h.1 (nW (dr_le_self d' k.2)) (f := c ∘ Subgroup.inclusion h.2.1) (by rw [← t1]; exact comp_mem_zc_comp o mc) ⟨y.1, (wm y).2 q⟩ ⟨(ρ k y).1, (wm _).2 (((hρ k).2.2 ψ cψ y).trans q)⟩ ((hρ k).2.1 y)
  · refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain le ok) (Th_and_of_isDomain ((S.py.1.2 V lV oV).2 W h) ((S.px.2 V lV oV).2 W h))) fun χ _ _ b => ⟨?_, b.1.2, fun c mc => b.2.1 (comp_inclusion_mem_up h ⟨1, rfl⟩ ?_), fun c mc => b.2.2 (comp_inclusion_mem_up h ⟨1, rfl⟩ ?_)⟩
    · have : (fun i => χ * ![1, ψ] i) = ![χ, χ * ψ] := funext fun i => by fin_cases i <;> simp
      exact this ▸ b.1.1
    · change c ∈ Y V (χ * 1)
      rwa [mul_one]
    · change c ∈ X V (χ * 1)
      rwa [mul_one]
end
end ProPGrothendieck.VirtuallySolubleAction
