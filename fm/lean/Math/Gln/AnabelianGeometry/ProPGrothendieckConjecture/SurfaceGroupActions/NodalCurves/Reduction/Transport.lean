import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem valuation_ringEquiv_lt_one_iff₂ {A B : Type} [Field A] [Field B] (θ : A ≃+* B) {R : ValuationSubring A} {S : ValuationSubring B} (h : ∀ f, θ f ∈ S ↔ f ∈ R) (f : A) : S.valuation (θ f) < 1 ↔ R.valuation f < 1 := by
  have e : R.valuation.IsEquiv (S.valuation.comap θ.toRingHom) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact (h x).symm
  exact e.lt_one_iff_lt_one.symm
theorem valuation_ringEquiv_eq_one {A B : Type} [Field A] [Field B] (θ : A ≃+* B) {R : ValuationSubring A} {S : ValuationSubring B} (h : ∀ f, θ f ∈ S ↔ f ∈ R) (f : A) (e : R.valuation f = 1) : S.valuation (θ f) = 1 :=
  le_antisymm ((S.valuation_le_one_iff _).2 ((h f).2 ((R.valuation_le_one_iff _).1 e.le))) (not_lt.1 fun l => e.not_lt ((valuation_ringEquiv_lt_one_iff₂ θ h f).1 l))
theorem ringEquiv_symm_mem_valuationSubring_iff {A B : Type} [Field A] [Field B] (θ : A ≃+* B) {R : ValuationSubring A} {S : ValuationSubring B} (h : ∀ f, θ f ∈ S ↔ f ∈ R) (f : B) : θ.symm f ∈ R ↔ f ∈ S := by
  rw [← h, θ.apply_symm_apply]
theorem exists_residueField_equiv_of_mem_iff {A B a b : Type} [Field A] [Field B] [Field a] [Field b] (θ : A ≃+* B) {R : ValuationSubring A} {S : ValuationSubring B} {r : A → a} {s : B → b} (hr : IsResidueMap₂ R r) (hs : IsResidueMap₂ S s)
    (h : ∀ f, θ f ∈ S ↔ f ∈ R) : ∃ τ : a ≃+* b, ∀ f ∈ R, τ (r f) = s (θ f) := by
  choose l hl hl' using hr.sur
  have key : ∀ f ∈ R, s (θ (l (r f))) = s (θ f) := fun f hf => by
    rw [hs.eq_iff ((h _).2 (hl _)) ((h _).2 hf), ← map_sub, valuation_ringEquiv_lt_one_iff₂ θ h, ← hr.eq_iff (hl _) hf, hl']
  let t : a →+* b :=
    { toFun := fun y => s (θ (l y))
      map_one' := by rw [← hr.one, key 1 R.one_mem, map_one, hs.one]
      map_zero' := by rw [← hr.zero, key 0 R.zero_mem, map_zero, hs.zero]
      map_mul' := fun y z => by
        conv_lhs => rw [← hl' y, ← hl' z, ← hr.mul _ (hl _) _ (hl _), key _ (mul_mem (hl _) (hl _)), map_mul, hs.mul _ ((h _).2 (hl _)) _ ((h _).2 (hl _))]
      map_add' := fun y z => by
        conv_lhs => rw [← hl' y, ← hl' z, ← hr.add _ (hl _) _ (hl _), key _ (add_mem (hl _) (hl _)), map_add, hs.add _ ((h _).2 (hl _)) _ ((h _).2 (hl _))] }
  refine ⟨RingEquiv.ofBijective t ⟨t.injective, fun y => ?_⟩, key⟩
  obtain ⟨g, hg, rfl⟩ := hs.sur y
  exact ⟨r (θ.symm g), (key _ ((ringEquiv_symm_mem_valuationSubring_iff θ h g).2 hg)).trans (by rw [θ.apply_symm_apply])⟩
section
variable {K : Type} [Field K] {M M' : CoordinatisedFunctionField K}
def LiesOverFixingCoordinate (σ : K ≃+* K) (θ : M.F ≃+* M'.F) : Prop := (∀ a, θ (M.κ a) = M'.κ (σ a)) ∧ θ M.x = M'.x
def MapsPlace (θ : M.F ≃+* M'.F) (P : M.FunctionFieldPlace) (Q : M'.FunctionFieldPlace) : Prop := ∀ f, θ f ∈ Q.1 ↔ f ∈ P.1
variable {σ : K ≃+* K} {θ : M.F ≃+* M'.F}
theorem LiesOverFixingCoordinate.symm (h : LiesOverFixingCoordinate σ θ) : LiesOverFixingCoordinate σ.symm θ.symm :=
  ⟨fun a => by rw [θ.symm_apply_eq, h.1, σ.apply_symm_apply], by rw [θ.symm_apply_eq, h.2]⟩
theorem MapsPlace.symm {P : M.FunctionFieldPlace} {Q : M'.FunctionFieldPlace} (h : MapsPlace θ P Q) : MapsPlace θ.symm Q P := ringEquiv_symm_mem_valuationSubring_iff θ h
theorem LiesOverFixingCoordinate.pl (h : LiesOverFixingCoordinate σ θ) (P : M.FunctionFieldPlace) : ∃! Q, MapsPlace θ P Q := by
  refine ⟨⟨P.1.comap θ.symm.toRingHom, fun c => ?_, fun e => P.2.2 (eq_top_iff.2 fun f _ => ?_)⟩, fun f => ?_, fun Q hQ => Subtype.ext (SetLike.ext fun f => (hQ.symm f).symm)⟩
  · change θ.symm (M'.κ c) ∈ P.1
    rw [h.symm.1]; exact P.2.1 _
  · have : θ f ∈ P.1.comap θ.symm.toRingHom := by rw [e]; trivial
    simpa using this
  · simp
variable [CharZero K] [IsAlgClosed K]
theorem LiesOverFixingCoordinate.ev (h : LiesOverFixingCoordinate σ θ) {P : M.FunctionFieldPlace} {Q : M'.FunctionFieldPlace} (m : MapsPlace θ P Q) (f : M.F) : CoordinatisedFunctionField.ev Q (θ f) = σ (CoordinatisedFunctionField.ev P f) := by
  by_cases hf : f ∈ P.1
  · refine ev_eq_of_valuation_sub_lt_one Q ?_
    rw [← h.1, ← map_sub, valuation_ringEquiv_lt_one_iff₂ θ m]
    exact valuation_sub_ev_lt_one P hf
  · rw [place_ev_of_not_mem P hf, place_ev_of_not_mem Q (mt (m f).1 hf), map_zero]
theorem LiesOverFixingCoordinate.xp (h : LiesOverFixingCoordinate σ θ) {P : M.FunctionFieldPlace} {Q : M'.FunctionFieldPlace} (m : MapsPlace θ P Q) : CoordinatisedFunctionField.xp Q = (CoordinatisedFunctionField.xp P).map σ := by
  unfold CoordinatisedFunctionField.xp
  rw [← h.2, h.ev m]
  by_cases hx : M.x ∈ P.1
  · rw [if_pos hx, if_pos ((m _).2 hx)]; rfl
  · rw [if_neg hx, if_neg (mt (m _).1 hx)]; rfl
end
section
variable {K k : Type} [Field K] [Field k] (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (σ : K ≃+* K) (σ' : k ≃+* k)
def PreservesTreeAndInducesResidue : Prop := (∀ a, σ a ∈ O ↔ a ∈ O) ∧ (∀ a ∈ O, π (σ a) = σ' (π a)) ∧ (∀ j, σ (T.c j) = T.c j ∧ σ (T.ρ j) = T.ρ j) ∧ ∀ j ≠ T.o, (T.c j - T.c (T.pa j)) / T.ρ (T.pa j) ∈ O
abbrev wm : Option (T.I × k) → Option (T.I × k) := Option.map (Prod.map id σ')
variable {O π T σ σ'}
theorem PreservesTreeAndInducesResidue.symm (s : PreservesTreeAndInducesResidue O π T σ σ') : PreservesTreeAndInducesResidue O π T σ.symm σ'.symm :=
  ⟨ringEquiv_symm_mem_valuationSubring_iff σ s.1, fun a ha => by rw [eq_comm, σ'.symm_apply_eq, ← s.2.1 _ ((ringEquiv_symm_mem_valuationSubring_iff σ s.1 a).2 ha), σ.apply_symm_apply],
    fun j => ⟨by rw [σ.symm_apply_eq, (s.2.2.1 j).1], by rw [σ.symm_apply_eq, (s.2.2.1 j).2]⟩, s.2.2.2⟩
theorem wm_symm_wm (w : Option (T.I × k)) : wm T σ'.symm (wm T σ' w) = w := by
  rcases w with _ | ⟨j, ξ⟩ <;> simp [wm]
theorem PreservesTreeAndInducesResidue.cl (s : PreservesTreeAndInducesResidue O π T σ σ') (j : T.I) (x : Option K) : cl O π (T.c j) (T.ρ j) (x.map σ) = (cl O π (T.c j) (T.ρ j) x).map σ' := by
  rcases x with _ | x
  · rfl
  · have e : (σ x - T.c j) / T.ρ j = σ ((x - T.c j) / T.ρ j) := by rw [map_div₀, map_sub, (s.2.2.1 j).1, (s.2.2.1 j).2]
    simp only [Option.map, NodalCurveReduction.cl, e, s.1]
    split_ifs with h
    · rw [s.2.1 _ h]
    · rfl
theorem PreservesTreeAndInducesResidue.In (s : PreservesTreeAndInducesResidue O π T σ σ') {w : Option (T.I × k)} {x : Option K} (h : In O π T w x) : In O π T (wm T σ' w) (x.map σ) := by
  rcases w with _ | ⟨j, ξ⟩
  · change NodalCurveReduction.cl _ _ _ _ _ = _ at h ⊢
    rw [s.cl, h]; rfl
  · refine ⟨?_, fun l hl e => ?_⟩
    · change NodalCurveReduction.cl O π (T.c j) (T.ρ j) _ = some (σ' ξ)
      rw [s.cl, show NodalCurveReduction.cl O π (T.c j) (T.ρ j) x = some ξ from h.1]; rfl
    · rw [s.cl, h.2 l hl e]; rfl
theorem PreservesTreeAndInducesResidue.rd (s : PreservesTreeAndInducesResidue O π T σ σ') (j : T.I) (ξ : Option k) : rd π T j (ξ.map σ') = wm T σ' (rd π T j ξ) := by
  rcases ξ with _ | ξ
  · simp only [Option.map, NodalCurveReduction.rd]
    split_ifs with h
    · rfl
    · simp only [wm, Option.map, Prod.map, id, ← s.2.1 _ (s.2.2.2 j h), map_div₀, map_sub, (s.2.2.1 _).1, (s.2.2.1 _).2]
  · rfl
variable {M M' : CoordinatisedFunctionField K} {Φ : Fa O π M T.c T.ρ} {Ψ : Fa O π M' T.c T.ρ}
def MapsVertex (θ : M.F ≃+* M'.F) (v : Φ.V) (w : Ψ.V) : Prop := Ψ.i w = Φ.i v ∧ ∀ f, θ f ∈ Ψ.R w ↔ f ∈ Φ.R v
def MapsDirection (θ : M.F ≃+* M'.F) (δ : Φ.GaussFamilyDirection) (ε : Ψ.GaussFamilyDirection) : Prop := MapsVertex θ δ.1 ε.1 ∧ ∀ f ∈ Φ.R δ.1, Ψ.r ε.1 (θ f) ∈ ε.2.1 ↔ Φ.r δ.1 f ∈ δ.2.1
variable {θ : M.F ≃+* M'.F}
theorem MapsVertex.symm {v : Φ.V} {w : Ψ.V} (m : MapsVertex θ v w) : MapsVertex θ.symm w v := ⟨m.1.symm, ringEquiv_symm_mem_valuationSubring_iff θ m.2⟩
theorem MapsDirection.symm {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} (m : MapsDirection θ δ ε) : MapsDirection θ.symm ε δ := ⟨m.1.symm, fun f hf => by rw [← m.2 _ ((m.1.symm.2 f).2 hf), θ.apply_symm_apply]⟩
theorem map_discCoordinate_of_ov (s : PreservesTreeAndInducesResidue O π T σ σ') (h : LiesOverFixingCoordinate σ θ) (j : T.I) : θ ((M.x - M.κ (T.c j)) / M.κ (T.ρ j)) = (M'.x - M'.κ (T.c j)) / M'.κ (T.ρ j) := by
  rw [map_div₀, map_sub, h.1, h.1, h.2, (s.2.2.1 j).1, (s.2.2.1 j).2]
theorem existsUnique_vertex_mv (s : PreservesTreeAndInducesResidue O π T σ σ') (h : LiesOverFixingCoordinate σ θ) (Ψ : Fa O π M' T.c T.ρ) (v : Φ.V) : ∃! w : Ψ.V, MapsVertex θ v w := by
  have m : ∀ f, θ f ∈ (Φ.R v).comap θ.symm.toRingHom ↔ f ∈ Φ.R v := fun f => by simp
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := Ψ.all (Φ.i v) ((Φ.R v).comap θ.symm.toRingHom) ⟨fun a => by
    rw [← σ.apply_symm_apply a, ← h.1, m, (Φ.ga v).1, s.1], fun a ha => by
    rw [← σ.apply_symm_apply a, ← h.1, ← map_discCoordinate_of_ov s h, ← map_sub]
    exact valuation_ringEquiv_eq_one θ m _ ((Φ.ga v).2 _ ((s.symm.1 a).2 ha))⟩
  exact ⟨w, ⟨h1, h2 ▸ m⟩, fun u hu => h3 u ⟨hu.1, SetLike.ext fun f => (hu.symm.2 f).symm⟩⟩
theorem exists_vertexField_equiv_of_mv (hπ : IsResidueMap₂ O π) (s : PreservesTreeAndInducesResidue O π T σ σ') (h : LiesOverFixingCoordinate σ θ) {v : Φ.V} {w : Ψ.V} (m : MapsVertex θ v w) : ∃ τ : (Φ.F v).F ≃+* (Ψ.F w).F, LiesOverFixingCoordinate σ' τ ∧ ∀ f ∈ Φ.R v, τ (Φ.r v f) = Ψ.r w (θ f) := by
  obtain ⟨τ, hτ⟩ := exists_residueField_equiv_of_mem_iff θ (Φ.rs v) (Ψ.rs w) m.2
  refine ⟨τ, ⟨fun y => ?_, ?_⟩, hτ⟩
  · obtain ⟨a, ha, rfl⟩ := hπ.sur y
    rw [← Φ.cs v a ha, hτ _ (((Φ.ga v).1 a).2 ha), h.1, Ψ.cs w _ ((s.1 a).2 ha), s.2.1 a ha]
  · have := (Φ.ga v).2 0 O.zero_mem
    rw [map_zero, sub_zero] at this
    rw [← Φ.tx, hτ _ (((Φ.R v).valuation_le_one_iff _).1 this.le), map_discCoordinate_of_ov s h, ← m.1, Ψ.tx]
theorem md_iff_mp {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} (m : MapsVertex θ δ.1 ε.1) {τ : (Φ.F δ.1).F ≃+* (Ψ.F ε.1).F} (hτ : ∀ f ∈ Φ.R δ.1, τ (Φ.r δ.1 f) = Ψ.r ε.1 (θ f)) : MapsDirection θ δ ε ↔ MapsPlace τ δ.2 ε.2 := by
  refine ⟨fun d y => ?_, fun d => ⟨m, fun f hf => by rw [← hτ f hf, d]⟩⟩
  obtain ⟨f, hf, rfl⟩ := (Φ.rs δ.1).sur y
  rw [hτ f hf, d.2 f hf]
theorem existsUnique_direction_md (hπ : IsResidueMap₂ O π) (s : PreservesTreeAndInducesResidue O π T σ σ') (h : LiesOverFixingCoordinate σ θ) (Ψ : Fa O π M' T.c T.ρ) (δ : Φ.GaussFamilyDirection) : ∃! ε : Ψ.GaussFamilyDirection, MapsDirection θ δ ε := by
  obtain ⟨w, m, hw⟩ := existsUnique_vertex_mv s h Ψ δ.1
  obtain ⟨τ, o, hτ⟩ := exists_vertexField_equiv_of_mv hπ s h m
  obtain ⟨Q, hQ, uQ⟩ := o.pl δ.2
  refine ⟨⟨w, Q⟩, (md_iff_mp (ε := ⟨w, Q⟩) m hτ).2 hQ, ?_⟩
  rintro ⟨u, Q'⟩ d
  obtain rfl := hw u d.1
  rw [uQ Q' ((md_iff_mp (ε := ⟨u, Q'⟩) m hτ).1 d)]
variable [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] (hπ : IsResidueMap₂ O π) (s : PreservesTreeAndInducesResidue O π T σ σ') (h : LiesOverFixingCoordinate σ θ)
include hπ s h
theorem xp_dw_ch_eq_of_md {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} (d : MapsDirection θ δ ε) : CoordinatisedFunctionField.xp ε.2 = (CoordinatisedFunctionField.xp δ.2).map σ' ∧ Ψ.dw ε = wm T σ' (Φ.dw δ) ∧ ∀ f ∈ Φ.R δ.1, Ψ.ch ε (θ f) = σ' (Φ.ch δ f) := by
  obtain ⟨τ, o, hτ⟩ := exists_vertexField_equiv_of_mv hπ s h d.1
  have m := (md_iff_mp d.1 hτ).1 d
  refine ⟨o.xp m, ?_, fun f hf => ?_⟩
  · unfold Fa.dw; rw [o.xp m, d.1.1, s.rd]
  · unfold Fa.ch; rw [← hτ f hf, o.ev m]
theorem mem_b_of_map_mem_b_wm (Φ : Fa O π M T.c T.ρ) {w : Option (T.I × k)} {f : M.F} (hf : θ f ∈ Ψ.B (wm T σ' w)) : f ∈ Φ.B w := by
  refine ⟨fun P hP => ?_, fun δ e => ?_⟩
  · obtain ⟨Q, m, -⟩ := h.pl P
    exact (m f).1 (hf.1 Q (by rw [h.xp m]; exact s.In hP))
  · obtain ⟨ε, d, -⟩ := existsUnique_direction_md hπ s h Ψ δ
    exact (d.1.2 f).1 (hf.2 ε (by rw [(xp_dw_ch_eq_of_md hπ s h d).2.1, e]))
theorem ed_of_md {δ δ' : Φ.GaussFamilyDirection} {ε ε' : Ψ.GaussFamilyDirection} (d : MapsDirection θ δ ε) (d' : MapsDirection θ δ' ε') (e : Φ.AreEdgeDirections δ δ') : Ψ.AreEdgeDirections ε ε' := by
  obtain ⟨-, a, b⟩ := xp_dw_ch_eq_of_md hπ s h d
  obtain ⟨-, a', b'⟩ := xp_dw_ch_eq_of_md hπ s h d'
  refine ⟨by rw [a, a', e.1], fun g hg => ?_⟩
  obtain ⟨f, rfl⟩ := θ.surjective g
  have hf := mem_b_of_map_mem_b_wm hπ s h Φ (a ▸ hg)
  rw [b f (hf.2 δ rfl), b' f (hf.2 δ' e.1.symm), e.2 f hf]
theorem sp_of_md_of_mp {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} {P : M.FunctionFieldPlace} {Q : M'.FunctionFieldPlace} (hO : ∀ f ∈ Φ.B (Φ.dw δ), CoordinatisedFunctionField.ev P f ∈ O) (d : MapsDirection θ δ ε) (m : MapsPlace θ P Q) (e : Φ.SpecializesToDirection P δ) : Ψ.SpecializesToDirection Q ε := by
  obtain ⟨-, a, b⟩ := xp_dw_ch_eq_of_md hπ s h d
  refine ⟨by rw [a, h.xp m]; exact s.In e.1, fun g hg => ?_⟩
  obtain ⟨f, rfl⟩ := θ.surjective g
  have hf := mem_b_of_map_mem_b_wm hπ s h Φ (a ▸ hg)
  rw [b f (hf.2 δ rfl), h.ev m, s.2.1 _ (hO f hf), e.2 f hf]
end
end ProPGrothendieck.NodalCurveReduction
