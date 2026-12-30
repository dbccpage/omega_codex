import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ConjugateRepresentation
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjugateCoefficientVector
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr
section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {B : Type} [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] (A : UnitaryTraceComparison.Arch N (E := E) B)
abbrev ind (w : CP E) : GL (Fin N) ℂ →* (A.I → GL (Fin N) ℂ) :=
  (MulEquiv.ofBijective _ (qA_bijective A)).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => GL (Fin N) ℂ) w)
def sw (w : CP E) (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  if A.φ (A.ix w) = coE w then φ else φ.map fun a => (-a.1, a.2)
theorem infinitePlace_mk_ix (w : CP E) : InfinitePlace.mk (A.φ (A.ix w)) = w.1 := (A.bij.2 w.1).choose_spec
theorem archIndex_injective {w w' : CP E} (e : A.ix w = A.ix w') : w = w' :=
  Subtype.ext (by rw [← infinitePlace_mk_ix A, ← infinitePlace_mk_ix A, e])
theorem ix_surjective (i : A.I) : ∃ w, A.ix w = i :=
  ⟨⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk (A.φ i))⟩, A.bij.1 (infinitePlace_mk_ix A _)⟩
theorem ind_pos {w : CP E} (c : A.φ (A.ix w) = coE w) (g) : ind A w g = singleTerm₂ (A.ix w) g := by
  show (MulEquiv.ofBijective _ (qA_bijective A)).symm (Pi.mulSingle w g) = _
  rw [MulEquiv.symm_apply_eq]
  funext w'
  by_cases e : w' = w
  · subst e; simp [qA, c]
  · have : A.ix w' ≠ A.ix w := fun h => e (archIndex_injective A h)
    simp [qA, e, this]
theorem ind_neg {w : CP E} (c : ¬ A.φ (A.ix w) = coE w) (g) : ind A w (Loc.cjG g) = singleTerm₂ (A.ix w) g := by
  show (MulEquiv.ofBijective _ (qA_bijective A)).symm (Pi.mulSingle w (Loc.cjG g)) = _
  rw [MulEquiv.symm_apply_eq]
  funext w'
  by_cases e : w' = w
  · subst e
    simp [qA, c]
    rfl
  · have : A.ix w' ≠ A.ix w := fun h => e (archIndex_injective A h)
    simp [qA, e, this]
theorem pack (Pi : Cusp E (Fin N)) (cs : IsConjugateSelfDual₂ Pi) (X : URep (A.I → GL (Fin N) ℂ)) (hX : ArchGL A Pi X) :
    ∃ (Y : CP E → URep (GL (Fin N) ℂ)) (a : ∀ w, (Y w).E), (∀ w, a w ≠ 0) ∧ (∀ w, BoundedIntertwiners (Y w) (ur X) (ind A w) ≠ ⊥) ∧
      ∀ w, Maps (jC w) (MatrixCoefficientModule (Y w) (a w)) Pi.1 := by
  obtain ⟨μ, D, hμ, hD, o⟩ := hX
  obtain ⟨d, s0, nd⟩ := dat' Pi (centralExponent_zero_of_isConjugateSelfDual cs) μ D hμ hD
  rw [iH_eq] at o
  have h := homG_ne_bot_of_occursIn_cusp X _ d s0 nd o
  choose Y a a0 y m using loc_maps d s0
  exact ⟨Y, a, a0, fun w => in_X A d h w (y w), m⟩
theorem z_of (I : T.LocInf) {Pi : Cusp E (Fin N)} {X : URep (A.I → GL (Fin N) ℂ)} {w : CP E} {Y : URep (GL (Fin N) ℂ)}
    {a : Y.E} (a0 : a ≠ 0) (y : BoundedIntertwiners Y (ur X) (ind A w) ≠ ⊥) (m : Maps (jC w) (MatrixCoefficientModule Y a) Pi.1) :
    ∃ (Z : URep (GL (Fin N) ℂ)) (z : Z.E), z ≠ 0 ∧ BoundedIntertwiners Z (ur X) (singleTerm₂ (A.ix w)) ≠ ⊥ ∧
      HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Z z) (sw A w (Pi.parC w)) ∧
      ∀ φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Z z) φ → φ = sw A w (Pi.parC w) := by
  have c1 : Ch (1 : GL (Fin N) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  have P := fun φ => parC_iff_eq_of_irrGK_maps I (π := Pi) (w := w) ⟨irrGK_range_coefficient Y c1 a0, m⟩ φ
  have cs : Function.Surjective (Loc.cjG : GL (Fin N) ℂ → GL (Fin N) ℂ) := fun g => ⟨_, Loc.conjGL_conjGL₃ g⟩
  by_cases c : A.φ (A.ix w) = coE w
  · rw [sw, if_pos c]
    refine ⟨Y, a, a0, ?_, (P _).2 rfl, fun φ h => (P φ).1 h⟩
    rwa [show ind A w = singleTerm₂ (A.ix w) from MonoidHom.ext (ind_pos A c)] at y
  · rw [sw, if_neg c]
    obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 y
    refine ⟨complexConjugateRep Y, a, a0, (Submodule.ne_bot_iff _).2 ⟨T, fun g u => ?_, T0⟩, ?_, fun φ h => ?_⟩
    · exact (hT (Loc.cjG g) u).trans (congrArg (fun x => X.ρ x (T u)) (ind_neg A c g))
    · exact Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_twc Y a hf) ((P _).2 rfl)
    · have := (P _).1 (Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_of_twc Y a hf) h)
      rw [← this, Multiset.map_map]
      simp
theorem maps_same {Pi Pi' : Cusp E (Fin N)} {w : CP E} {M} (h : ShintaniLocalBaseChange.Comp (jC w) Pi.1 M) (h' : ShintaniLocalBaseChange.Comp (jC w) Pi'.1 M)
    {Y Y' : URep (GL (Fin N) ℂ)} {a : Y.E} {a' : Y'.E} (a0 : a ≠ 0) (a0' : a' ≠ 0) (m : Maps (jC w) (MatrixCoefficientModule Y a) Pi.1)
    (m' : Maps (jC w) (MatrixCoefficientModule Y' a') Pi'.1) : BoundedIntertwiners Y (ur Y') (MonoidHom.id _) ≠ ⊥ := by
  have c1 : Ch (1 : GL (Fin N) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  obtain ⟨M0, -, i0, k0⟩ := coreC Pi w
  obtain ⟨M1, -, i1, k1⟩ := coreC Pi' w
  have P := irrGK_range_coefficient Y c1 a0
  have P' := irrGK_range_coefficient Y' c1 a0'
  have e1 : Maps (MonoidHom.id _) (MatrixCoefficientModule Y a) M :=
    AutomorphicRepresentationsGL.Loc.maps_comp i0 ((k0 _ P.1).1 m) (BadulescuRenardClassification.maps_symm h.1 i0 ((k0 _ h.1.1).1 h.2))
  have e2 : Maps (MonoidHom.id _) M (MatrixCoefficientModule Y' a') :=
    AutomorphicRepresentationsGL.Loc.maps_comp i1 ((k1 _ h'.1.1).1 h'.2) (BadulescuRenardClassification.maps_symm P' i1 ((k1 _ P'.1).1 m'))
  exact hom_of_maps Y Y' c1 a0 a0' (AutomorphicRepresentationsGL.Loc.maps_comp h.1 e1 e2)
theorem pz_map_neg_fst (φ : Multiset (ℤ × ℂ)) : pz (φ.map fun a => (-a.1, a.2)) = antiholomorphicExponents φ := by
  rw [pz, antiholomorphicExponents, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp; ring
theorem qz_map_neg_fst (φ : Multiset (ℤ × ℂ)) : antiholomorphicExponents (φ.map fun a => (-a.1, a.2)) = pz φ := by
  rw [pz, antiholomorphicExponents, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp; ring
theorem infinityType_eq_swap_parameter (Pi : Cusp E (Fin N)) (w : CP E) : Pi.inf (A.φ (A.ix w)) = pz (sw A w (Pi.parC w)) ∧
    Pi.inf (ComplexEmbedding.conjugate (A.φ (A.ix w))) = antiholomorphicExponents (sw A w (Pi.parC w)) := by
  have sp := infinitePlace_mk_ix A w
  obtain ⟨w, hw⟩ := w
  have nr := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have a : ∀ τ, InfinitePlace.mk τ = w → Pi.inf τ = if τ = w.embedding then pz (Pi.parC ⟨w, hw⟩) else antiholomorphicExponents (Pi.parC ⟨w, hw⟩) := by
    rintro τ rfl; rw [Cusp.inf, dif_neg nr]
  have sc := (InfinitePlace.mk_conjugate_eq _).trans sp
  rw [a _ sp, a _ sc, sw]
  by_cases c : A.φ (A.ix ⟨w, hw⟩) = w.embedding
  · have c' : ¬ ComplexEmbedding.conjugate (A.φ (A.ix ⟨w, hw⟩)) = w.embedding := fun e => nr
      (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (by rwa [c] at e)))
    rw [if_pos c, if_neg c', if_pos (show _ = coE _ from c)]
    exact ⟨rfl, rfl⟩
  · have c' : ComplexEmbedding.conjugate (A.φ (A.ix ⟨w, hw⟩)) = w.embedding := by
      rcases InfinitePlace.embedding_mk_eq (A.φ (A.ix ⟨w, hw⟩)) with h | h
      · exact absurd (by rw [← h, sp]) c
      · rw [← h, sp]
    rw [if_neg c, if_pos c', if_neg (show ¬ _ = coE _ from c), pz_map_neg_fst, qz_map_neg_fst]
    exact ⟨rfl, rfl⟩
theorem forall_mem_sw_snd {P : ℂ → Prop} {w : CP E} {φ : Multiset (ℤ × ℂ)} (h : ∀ p ∈ φ, P p.2) : ∀ p ∈ sw A w φ, P p.2 := by
  intro p hp
  rw [sw] at hp
  split_ifs at hp
  · exact h p hp
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact h q hq
theorem dec (i : A.I) (h : A.I → GL (Fin N) ℂ) : ∃ g c, (∀ a, c * singleTerm₂ i a = singleTerm₂ i a * c) ∧ h = c * singleTerm₂ i g := by
  refine ⟨h i, Function.update h i 1, fun a => funext fun k => ?_, funext fun k => ?_⟩
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
end cm
end UnitaryBaseChange.ConjugateCoefficientVector
namespace UnitaryBaseChange.ConjSelfDualComponents
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr UnitaryBaseChange.ConjugateCoefficientVector
theorem arb : ConjSelfDualArchComponent := by
  intro MS H2 E _ _ _ N B _ _ _ _ A Pi X hN u cs hX
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨Y, a, a0, y, m⟩ := pack A Pi cs X hX
  choose Z z z0 zX zP zU using fun w => z_of A I (a0 w) (y w) (m w)
  have c1 : Ch (1 : GL (Fin N) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  refine ⟨fun j => ?_, fun j Y' hO u₀ u0 φ P => ?_, fun Pi' X' u' cs' hX' e => ?_⟩
  · obtain ⟨w, rfl⟩ := ix_surjective A j
    obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 (zX w)
    exact ⟨Z w, ⟨T, hT, T0⟩, z w, z0 w, _, by rw [kFiniteCoefficientSpan_eq]; exact zP w⟩
  · obtain ⟨w, rfl⟩ := ix_surjective A j
    obtain ⟨T, hT, T0⟩ := hO
    have hY : BoundedIntertwiners Y' (ur X) (singleTerm₂ (A.ix w)) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨T, hT, T0⟩
    have h1 : BoundedIntertwiners (Z w) (ur Y') (MonoidHom.id _) ≠ ⊥ := down hY (dec A _) (ι := MonoidHom.id _)
      (by rw [MonoidHom.comp_id]; exact zX w)
    rw [kFiniteCoefficientSpan_eq] at P
    have i1 := irrGK_range_coefficient Y' c1 u0
    have h2 := BadulescuRenardClassification.maps_symm (irrGK_range_coefficient (Z w) c1 (z0 w)) i1 (maps_coefficientModule_of_equiv h1 (z0 w) u0)
    obtain ⟨b, b1, b2, b3⟩ := P
    obtain rfl := zU w φ ⟨b, b1, b2, AutomorphicRepresentationsGL.Loc.maps_comp i1 b3 h2⟩
    exact ⟨(infinityType_eq_swap_parameter A Pi w).1, (infinityType_eq_swap_parameter A Pi w).2, forall_mem_sw_snd A (P := fun c => |c.re| < 1 / 2)
      ((MS E N Pi hN u).2 w _ ((((I E N Pi).2 w).1 _).2 rfl))⟩
  · obtain ⟨Y2, a2, a02, y2, m2⟩ := pack A Pi' cs' X' hX'
    have S := H2 E N Pi Pi' u u' e
    refine unitaryEquiv_of_forall_factor_hom_ne_bot (MulEquiv.ofBijective _ (qA_bijective A)).symm.toMonoidHom (MulEquiv.ofBijective _ (qA_bijective A)).symm.surjective
      Y X X' y fun w => ?_
    obtain ⟨M, h1, h2⟩ := S.2 w
    exact hom_comp (maps_same h1 h2 (a0 w) (a02 w) (m w) (m2 w)) (y2 w)
end UnitaryBaseChange.ConjSelfDualComponents
