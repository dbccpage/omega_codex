import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
section
variable {E F : Type} [Field E] [Field F] (θ : E ≃+* F) {R : ValuationSubring E} {S : ValuationSubring F} (h : ∀ f, θ f ∈ S ↔ f ∈ R)
include h
theorem valuation_map_lt_one_iff₃ (f : E) : S.valuation (θ f) < 1 ↔ R.valuation f < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]
theorem valuation_map_eq_one_iff₂ (f : E) : S.valuation (θ f) = 1 ↔ R.valuation f = 1 := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, valuation_map_lt_one_iff₃ θ h, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, h]
theorem exists_induced_residueField_equiv {A B : Type} [Field A] [Field B] {r : E → A} {s : F → B} (hr : IsResidueMap₂ R r) (hs : IsResidueMap₂ S s) :
    ∃ φ : A ≃+* B, ∀ f ∈ R, φ (r f) = s (θ f) := by
  choose l l1 l2 using hr.sur
  have key : ∀ f ∈ R, s (θ (l (r f))) = s (θ f) := fun f hf => by
    rw [hs.eq_iff ((h _).2 (l1 _)) ((h _).2 hf), ← map_sub, valuation_map_lt_one_iff₃ θ h, ← hr.eq_iff (l1 _) hf, l2]
  let φ : A →+* B :=
    { toFun := fun y => s (θ (l y))
      map_one' := by rw [← hr.one, key _ R.one_mem, map_one, hs.one]
      map_zero' := by rw [← hr.zero, key _ R.zero_mem, map_zero, hs.zero]
      map_add' := fun y z => by
        conv_lhs => rw [← l2 y, ← l2 z, ← hr.add _ (l1 _) _ (l1 _), key _ (add_mem (l1 _) (l1 _)), map_add,
          hs.add _ ((h _).2 (l1 _)) _ ((h _).2 (l1 _))]
      map_mul' := fun y z => by
        conv_lhs => rw [← l2 y, ← l2 z, ← hr.mul _ (l1 _) _ (l1 _), key _ (mul_mem (l1 _) (l1 _)), map_mul,
          hs.mul _ ((h _).2 (l1 _)) _ ((h _).2 (l1 _))] }
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, fun y => ?_⟩, key⟩
  obtain ⟨g, hg, rfl⟩ := hs.sur y
  obtain ⟨f, rfl⟩ := θ.surjective g
  exact ⟨r f, key f ((h f).1 hg)⟩
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {σ : k ≃+* k} {M N : CoordinatisedFunctionField k} {θ : M.F ≃+* N.F} (h : IsSemilinearCoordEquiv σ θ)
  {P : M.FunctionFieldPlace} {Q : N.FunctionFieldPlace} (hP : CarriesPlace θ P Q)
include h hP
theorem ev_map_eq_of_carriesPlace (f : M.F) : CoordinatisedFunctionField.ev Q (θ f) = σ (CoordinatisedFunctionField.ev P f) := by
  by_cases hf : f ∈ P.1
  · refine ev_eq_of_valuation_sub_lt_one Q ?_
    rw [← h.cs, ← map_sub, valuation_map_lt_one_iff₃ θ hP]
    exact valuation_sub_ev_lt_one P hf
  · rw [place_ev_of_not_mem P hf, place_ev_of_not_mem Q (fun e => hf ((hP f).1 e)), map_zero]
theorem xp_eq_map_of_carriesPlace : CoordinatisedFunctionField.xp Q = (CoordinatisedFunctionField.xp P).map σ := by
  unfold CoordinatisedFunctionField.xp
  rw [← h.x, ev_map_eq_of_carriesPlace h hP]
  by_cases hx : M.x ∈ P.1
  · rw [if_pos hx, if_pos ((hP _).2 hx)]; rfl
  · rw [if_neg hx, if_neg fun e => hx ((hP _).1 e)]; rfl
end
variable {K k : Type} [Field K] [Field k]
structure PreservesTreeAndResidue (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (σ : K ≃+* K) (τ : k ≃+* k) : Prop where
  o : ∀ a, σ a ∈ O ↔ a ∈ O
  c : ∀ j, σ (T.c j) = T.c j
  ρ : ∀ j, σ (T.ρ j) = T.ρ j
  π : ∀ a ∈ O, π (σ a) = τ (π a)
variable {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {σ : K ≃+* K} {τ : k ≃+* k}
theorem cl_map_of_preservesTreeAndResidue (h : PreservesTreeAndResidue O π T σ τ) (j : T.I) (x : Option K) :
    cl O π (T.c j) (T.ρ j) (x.map σ) = (cl O π (T.c j) (T.ρ j) x).map τ := by
  cases x with
  | none => rfl
  | some x =>
    have e : (σ x - T.c j) / T.ρ j = σ ((x - T.c j) / T.ρ j) := by rw [map_div₀, map_sub, h.c, h.ρ]
    simp only [Option.map_some, cl]
    by_cases hx : (x - T.c j) / T.ρ j ∈ O
    · rw [if_pos hx, if_pos (by rw [e, h.o]; exact hx), e, h.π _ hx]; rfl
    · rw [if_neg hx, if_neg (by rw [e, h.o]; exact hx)]; rfl
theorem in_map_iff_of_preservesTreeAndResidue (h : PreservesTreeAndResidue O π T σ τ) (w : Option (T.I × k)) (x : Option K) :
    In O π T (w.map (Prod.map id τ)) (x.map σ) ↔ In O π T w x := by
  cases w with
  | none => simp only [Option.map_none, In, cl_map_of_preservesTreeAndResidue h, Option.map_eq_none_iff]
  | some w =>
    simp only [Option.map_some, In, cl_map_of_preservesTreeAndResidue h, Option.map_eq_none_iff, Prod.map_fst, Prod.map_snd, id]
    rw [← Option.map_some, (Option.map_injective τ.injective).eq_iff]
theorem rd_map_of_preservesTreeAndResidue {B : Finset K} (hT : IsTreeOfFinset O π T B) (h : PreservesTreeAndResidue O π T σ τ) (j : T.I) (ξ : Option k) :
    rd π T j (ξ.map τ) = (rd π T j ξ).map (Prod.map id τ) := by
  cases ξ with
  | some ξ => rfl
  | none =>
    simp only [Option.map_none, rd]
    split_ifs with hj
    · rfl
    · rw [Option.map_some, Prod.map_apply, ← h.π _ (hT.up j hj).2, map_div₀, map_sub, h.c, h.c, h.ρ]; rfl
variable {M N : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ) (Ψ : Fa O π N T.c T.ρ)
structure CarriesVertexInducing (θ : M.F → N.F) (v : Φ.V) (w : Ψ.V) (φ : (Φ.F v).F → (Ψ.F w).F) : Prop where
  i : Ψ.i w = Φ.i v
  R : ∀ f, θ f ∈ Ψ.R w ↔ f ∈ Φ.R v
  r : ∀ f ∈ Φ.R v, φ (Φ.r v f) = Ψ.r w (θ f)
variable {θ : M.F ≃+* N.F} (hb : PreservesTreeAndResidue O π T σ τ) (hs : IsSemilinearCoordEquiv σ θ)
include hb hs
theorem map_scaled_coord_eq (j : T.I) : θ ((M.x - M.κ (T.c j)) / M.κ (T.ρ j)) = (N.x - N.κ (T.c j)) / N.κ (T.ρ j) := by
  rw [map_div₀, map_sub, hs.x, hs.cs, hs.cs, hb.c, hb.ρ]
theorem exists_carriesVertexInducing (v : Φ.V) : ∃ (w : Ψ.V) (φ : (Φ.F v).F ≃+* (Ψ.F w).F), CarriesVertexInducing Φ Ψ θ v w φ := by
  have e : ∀ f, θ f ∈ (Φ.R v).comap (θ.symm : N.F →+* M.F) ↔ f ∈ Φ.R v := fun f => by simp
  obtain ⟨w, ⟨h1, h2⟩, -⟩ := Ψ.all (Φ.i v) ((Φ.R v).comap (θ.symm : N.F →+* M.F)) ⟨fun a => by
    obtain ⟨a, rfl⟩ := σ.surjective a
    rw [← hs.cs, e, hb.o]; exact (Φ.ga v).1 a, fun a ha => by
    obtain ⟨a, rfl⟩ := σ.surjective a
    rw [← map_scaled_coord_eq hb hs, ← hs.cs, ← map_sub, valuation_map_eq_one_iff₂ θ e]
    exact (Φ.ga v).2 a ((hb.o a).1 ha)⟩
  rw [← h2] at e
  obtain ⟨φ, hφ⟩ := exists_induced_residueField_equiv θ e (Φ.rs v) (Ψ.rs w)
  exact ⟨w, φ, h1, e, hφ⟩
variable {Φ Ψ}
theorem CarriesVertexInducing.sl (hπ : IsResidueMap₂ O π) {v : Φ.V} {w : Ψ.V} {φ : (Φ.F v).F ≃+* (Ψ.F w).F} (h : CarriesVertexInducing Φ Ψ θ v w φ) : IsSemilinearCoordEquiv τ φ := by
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hπ.sur a
    rw [← Φ.cs v a ha, h.r _ (((Φ.ga v).1 a).2 ha), hs.cs, Ψ.cs w _ ((hb.o a).2 ha), hb.π a ha]
  · have := (Φ.ga v).2 0 O.zero_mem
    rw [map_zero, sub_zero] at this
    rw [← Φ.tx, h.r _ (((Φ.R v).valuation_le_one_iff _).1 this.le), map_scaled_coord_eq hb hs, ← h.i, Ψ.tx]
variable [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] {B : Finset K} (hT : IsTreeOfFinset O π T B) (hπ : IsResidueMap₂ O π)
include hT hπ
omit [CharZero K] [IsAlgClosed K] in
theorem dw_eq_map_of_carriesVertexInducing {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} {φ : (Φ.F δ.1).F ≃+* (Ψ.F ε.1).F} (h : CarriesVertexInducing Φ Ψ θ δ.1 ε.1 φ) (h' : CarriesPlace φ δ.2 ε.2) :
    Ψ.dw ε = (Φ.dw δ).map (Prod.map id τ) := by
  unfold Fa.dw
  rw [h.i, xp_eq_map_of_carriesPlace (h.sl hb hs hπ) h', rd_map_of_preservesTreeAndResidue hT hb]
theorem mem_regionRing_of_map_mem (w : Option (T.I × k)) (f : M.F) (hf : θ f ∈ Ψ.B (w.map (Prod.map id τ))) : f ∈ Φ.B w := by
  refine ⟨fun P hP => ?_, fun δ hδ => ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_carriesPlace_of_semilinear hs P
    exact (hQ f).1 (hf.1 Q (by rw [xp_eq_map_of_carriesPlace hs hQ, in_map_iff_of_preservesTreeAndResidue hb]; exact hP))
  · obtain ⟨w, φ, h⟩ := exists_carriesVertexInducing Φ Ψ hb hs δ.1
    obtain ⟨Q, hQ⟩ := exists_carriesPlace_of_semilinear (h.sl hb hs hπ) δ.2
    exact (h.R f).1 (hf.2 ⟨w, Q⟩ (by rw [dw_eq_map_of_carriesVertexInducing hb hs hT hπ (ε := ⟨w, Q⟩) h hQ, hδ]))
variable {δ : Φ.GaussFamilyDirection} {ε : Ψ.GaussFamilyDirection} {φ : (Φ.F δ.1).F ≃+* (Ψ.F ε.1).F} (h : CarriesVertexInducing Φ Ψ θ δ.1 ε.1 φ) (h' : CarriesPlace φ δ.2 ε.2)
include h h'
omit [CharZero K] [IsAlgClosed K] hT in
theorem ch_map_eq_of_mem (f : M.F) (hf : f ∈ Φ.R δ.1) : Ψ.ch ε (θ f) = τ (Φ.ch δ f) := by
  unfold Fa.ch
  rw [← h.r f hf, ev_map_eq_of_carriesPlace (h.sl hb hs hπ) h']
theorem sp_of_carriesPlace {P : M.FunctionFieldPlace} {Q : N.FunctionFieldPlace} (hP : CarriesPlace θ P Q) (hO : ∀ f ∈ Φ.B (Φ.dw δ), CoordinatisedFunctionField.ev P f ∈ O) (a : Φ.SpecializesToDirection P δ) : Ψ.SpecializesToDirection Q ε := by
  unfold Fa.SpecializesToDirection
  rw [dw_eq_map_of_carriesVertexInducing hb hs hT hπ h h', xp_eq_map_of_carriesPlace hs hP, in_map_iff_of_preservesTreeAndResidue hb]
  refine ⟨a.1, fun g hg => ?_⟩
  obtain ⟨f, rfl⟩ := θ.surjective g
  have hf : f ∈ Φ.B _ := mem_regionRing_of_map_mem hb hs hT hπ _ f hg
  rw [ev_map_eq_of_carriesPlace hs hP, hb.π _ (hO f hf), a.2 f hf, ch_map_eq_of_mem hb hs hπ h h' f (hf.2 δ rfl)]
theorem ed_of_carriesVertexInducing {δ1 : Φ.GaussFamilyDirection} {ε1 : Ψ.GaussFamilyDirection} {φ1 : (Φ.F δ1.1).F ≃+* (Ψ.F ε1.1).F} (g : CarriesVertexInducing Φ Ψ θ δ1.1 ε1.1 φ1) (g' : CarriesPlace φ1 δ1.2 ε1.2)
    (a : Φ.AreEdgeDirections δ δ1) : Ψ.AreEdgeDirections ε ε1 := by
  unfold Fa.AreEdgeDirections
  rw [dw_eq_map_of_carriesVertexInducing hb hs hT hπ h h', dw_eq_map_of_carriesVertexInducing hb hs hT hπ g g']
  refine ⟨by rw [a.1], fun u hu => ?_⟩
  obtain ⟨f, rfl⟩ := θ.surjective u
  have hf : f ∈ Φ.B _ := mem_regionRing_of_map_mem hb hs hT hπ _ f hu
  rw [ch_map_eq_of_mem hb hs hπ h h' f (hf.2 δ rfl), ch_map_eq_of_mem hb hs hπ g g' f (hf.2 δ1 a.1.symm), a.2 f hf]
end ProPGrothendieck.NodalCurveReduction
