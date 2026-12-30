import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.EmbeddingLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem fixedField_antitone₃_atEveryPrime (T : Pre0AtEveryPrime A) {U W : Subgroup X.F} (hWU : W ≤ U) : T.M U ≤ T.M W :=
  fun z hz d hd => hz d ⟨hd.1, hWU hd.2⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_tendsto_embedding_apply_atEveryPrime (h : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {n n' : ℕ}
    (G : GaussField₂ p n) (G' : GaussField₂ p n') (φ : G.CC →+* G'.CC) (hφ : ∀ a, φ (G.io a) = G'.io a)
    (θ' : Fin n → G'.CC) (hθ : ∀ j, φ (G.θ j) = θ' j) (f : Fin n → T.KK) (hf : ∀ j, f j ∈ T.M V) (hf0 : f ≠ 0)
    (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* G'.CC)) (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C)
    (hov : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverAlgClosure₃AtEveryPrime T G' (io N))
    (hz : Tendsto (fun N => ∑ j, θ' j * io N (f j)) 𝒰 (𝓝 0)) :
    ∀ a, ∃ c, Tendsto (fun N => io N a) 𝒰 (𝓝 (φ c)) := by
  classical
  intro a
  obtain ⟨W, hW, haW⟩ := (h.h.gal X A T V hV).2.2.2.2.1 a
  have hW' : IsOpen ((W ⊓ V : Subgroup X.F) : Set X.F) := by rw [Subgroup.coe_inf]; exact hW.inter hV
  have := (h.h.gal X A T (W ⊓ V) hW').1
  have hc := (h.ff (T.M (W ⊓ V))).2.1
  let χ : G.CC →+* (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) := (algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰))).comp ((constantSequenceHom 𝒰).comp φ)
  letI : Algebra (Qb p) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) := (χ.comp (G.io.comp (algebraMap (Qb p) ℂ_[p]))).toAlgebra
  haveI : CharZero (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) := (RingHom.charZero_iff χ.injective).mp inferInstance
  letI := gaussFieldAlgebraOverPadicAlgCl G
  let χa : G.CC →ₐ[Qb p] (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) := { χ with commutes' := fun s => rfl }
  have hθi : AlgebraicIndependent (Qb p) (χa ∘ G.θ) :=
    (algebraicIndependent_theta_over_algClosure G).map' (show Function.Injective χa from χ.injective)
  let fK : Fin n → T.M (W ⊓ V) := fun j => ⟨f j, fixedField_antitone₃_atEveryPrime T inf_le_right (hf j)⟩
  obtain ⟨m, b, hbi, hsp⟩ : ∃ (m : ℕ) (b : Fin m → T.M (W ⊓ V)), LinearIndependent (Qb p) b ∧
      Submodule.span (Qb p) (Set.range b) = Submodule.span (Qb p) (Set.range fK) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range fK)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range fK)
    let bb := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range fK))
    refine ⟨_, (Submodule.subtype _) ∘ bb, bb.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, bb.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · refine (hf0 (funext fun l => ?_)).elim
      have h1 : fK l ∈ Submodule.span (Qb p) (Set.range b) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h2 : fK l = 0 := by simpa using h1
      exact congrArg Subtype.val h2
    · exact h'
  have hhb : ∀ s : Qb p, ultraproductRingHomClass 𝒰 io hb (algebraMap (Qb p) T.KK s) =
      constantSequenceHom 𝒰 (φ (G.io (algebraMap (Qb p) ℂ_[p] s))) := fun s =>
    ultraproductRingHomClass_eq' 𝒰 io hb _ _ (hov.mono fun N hN => by rw [hN s, hφ])
  let pt : T.M (W ⊓ V) →ₐ[Qb p] (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) :=
    { ((algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰))).comp (ultraproductRingHomClass 𝒰 io hb)).comp (algebraMap (T.M (W ⊓ V)) T.KK) with
      commutes' := fun s => by
        change algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (ultraproductRingHomClass 𝒰 io hb (algebraMap (Qb p) T.KK s)) = _
        rw [hhb]
        rfl }
  have hZ : pt ∈ HyperplanePointSet (Qb p) fK (χa ∘ G.θ) := by
    change ∑ j, χ (G.θ j) * pt (fK j) = 0
    have e1 : ∀ j, χ (G.θ j) * pt (fK j) = algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (constantSequenceHom 𝒰 (θ' j) * ultraproductRingHomClass 𝒰 io hb (f j)) := fun j => by
      rw [map_mul, ← hθ j]
      rfl
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← map_sum, ultraproductRingHomClass_lin 𝒰 io hb θ' f 0 hz, map_zero, map_zero]
  obtain ⟨-, -, h3⟩ := hc (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) n m fK (χa ∘ G.θ) b hθi hbi hm hsp
  have h4 := h3 pt hZ χ.fieldRange (fun s => RingHom.mem_fieldRange.mpr ⟨_, rfl⟩)
    (fun j => RingHom.mem_fieldRange.mpr ⟨G.θ j, rfl⟩) ⟨a, fixedField_antitone₃_atEveryPrime T inf_le_left haW⟩
  obtain ⟨c, hc'⟩ := mem_range_of_algebraic_over_fieldRange χ h4
  refine ⟨c, (ultraproductRingHomClass_eq 𝒰 io hb a (φ c)).mp ?_⟩
  have hc2 : algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (constantSequenceHom 𝒰 (φ c)) = algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (ultraproductRingHomClass 𝒰 io hb a) := hc'
  exact ((algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰))).injective hc2).symm

end

end AbsoluteGrothendieck.W82.Ff
