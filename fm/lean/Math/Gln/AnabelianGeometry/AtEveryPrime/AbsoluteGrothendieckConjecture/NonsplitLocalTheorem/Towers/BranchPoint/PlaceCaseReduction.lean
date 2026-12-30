import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCaseReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ZeroNotConstant


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem fixedField_M_antitone_atEveryPrime (T : Pre0AtEveryPrime A) {U W : Subgroup X.F} (hWU : W ≤ U) : T.M U ≤ T.M W :=
  fun z hz d hd => hz d ⟨hd.1, hWU hd.2⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_tendsto_point_of_tendsto_zero_atEveryPrime (h : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {n n' : ℕ}
    (G : GaussField₂ p n) (G' : GaussField₂ p n') (φ : G.CC →+* G'.CC) (hφ : ∀ a, φ (G.io a) = G'.io a)
    (θ' : Fin n → G'.CC) (hθ : ∀ j, φ (G.θ j) = θ' j) (f : Fin n → T.KK) (hf : ∀ j, f j ∈ T.M V) (hf0 : f ≠ 0)
    (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* G'.CC)) (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C)
    (hov : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverAlgClosure₄AtEveryPrime T G' (io N))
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
  let fK : Fin n → T.M (W ⊓ V) := fun j => ⟨f j, fixedField_M_antitone_atEveryPrime T inf_le_right (hf j)⟩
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
    (fun j => RingHom.mem_fieldRange.mpr ⟨G.θ j, rfl⟩) ⟨a, fixedField_M_antitone_atEveryPrime T inf_le_left haW⟩
  obtain ⟨c, hc'⟩ := mem_range_of_algebraic_over_fieldRange χ h4
  refine ⟨c, (ultraproductRingHomClass_eq 𝒰 io hb a (φ c)).mp ?_⟩
  have hc2 : algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (constantSequenceHom 𝒰 (φ c)) = algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰)) (ultraproductRingHomClass 𝒰 io hb a) := hc'
  exact ((algebraMap (boundedUltraproductField (CC := G'.CC) 𝒰) (AlgebraicClosure (boundedUltraproductField (CC := G'.CC) 𝒰))).injective hc2).symm

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M M' : ModAtEveryPrime X}

theorem omZ_comp_step_embedding₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (hz' : (L0.PtAtEveryPrime.AlgAtEveryPrime z') A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) : OmZAtEveryPrime T.toPre0AtEveryPrime z fun j => g (s.ι j) := fun j => by
  have hle : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1
  obtain ⟨g0, h0⟩ := exists_Om_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j)
  have h1 := (Om_restrict_subgroup_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j) h0 M'.ex.1 hle).2
  have h2 : T.IsDifferentialFormOf₂ M'.V (fun v => form (z'.c (s.ι j)) (M'.ab v)) g0 :=
    Om_congr₄_atEveryPrime _ h1 fun v hv => by rw [s.hc, s.hπ v hv]
  have h3 := Om_unique₃_atEveryPrime h.h.gal h.h.om T M'.ex.1 ((h.span X A M' z' hz').1 (s.ι j)) h2 (hg (s.ι j))
  show T.IsDifferentialFormOf₂ M.V _ (g (s.ι j))
  rw [← h3]
  exact h0

theorem ept_eq_neg_mul_div_sum_scalingFactor_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hz' : (L0.PtAtEveryPrime.AlgAtEveryPrime z') A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) (hne : ∃ j, g (s.ι j) ≠ 0) {N : ℕ}
    {io : T.KK →+* z'.G.CC} {q : z'.G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G io q)
    (h0 : ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) q j k = 0) :
    ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (g l)) = 0 ∧
    ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 →
      ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) ≠ 0 ∧
      ∀ j k, EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) q (s.ι j) (s.ι k) = -(io (g (s.ι j)) * io (g (s.ι k))) /
        ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) := by
  set J := Set.range s.ι
  have hsc : OmZAtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z' (s.pt N)) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l :=
    OmZ_scale₂_atEveryPrime h.h.gal h.h.om T z' (h.span X A M' z' hz').1 hg J N
  have hal : (L0.PtAtEveryPrime.AlgAtEveryPrime (onAtEveryPrime z' (s.pt N))) A := alg_scale_point_atEveryPrime z' J N hz'
  obtain ⟨h1, h2⟩ := (pointFormValueAtZero_of_in₂_atEveryPrime h X A T M').2 (onAtEveryPrime z' (s.pt N)) _ io q hal hsc hq
  have hZ := h1.mpr h0
  have hexp : ∀ l (a : T.KK), io (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * a) = scalingFactorImage z'.G J N l * io a :=
    fun l a => by rw [map_mul, hq.1]; rfl
  have hold : ∀ j, scaledLatticeFactor p J N (s.ι j) = 1 := fun j => if_pos ⟨j, rfl⟩
  have hgne : (fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h3
    have h4 := congrFun h3 (s.ι j)
    simp only [Pi.zero_apply, hold, map_one, one_mul] at h4
    exact hj h4
  refine ⟨by simpa only [hexp] using hZ, fun Dx hDx => ?_⟩
  obtain ⟨-, h4⟩ := h2 hZ hgne
  obtain ⟨h5, h6⟩ := h4 Dx hDx
  have hD : ∀ l, io (Dx (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l)) = scalingFactorImage z'.G J N l * io (Dx (g l)) := fun l => by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, hexp]
  simp only [hD] at h5 h6
  refine ⟨h5, fun j k => ?_⟩
  rw [h6]
  simp only [hold, map_one, one_mul]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isPt_of_sum_theta_eq_zero_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) {f : Fin (M.d + 1) → T.KK}
    (hf : OmZAtEveryPrime T.toPre0AtEveryPrime z f) (hf0 : f ≠ 0) (io0 : T.KK →+* z.G.CC) (hov : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z.G io0)
    (hzero : ∑ j, z.G.θ j * io0 (f j) = 0) : ∃ q0, IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 := by
  have hx := zero_coordinate_not_mem_constants_atEveryPrime h T.toPre0AtEveryPrime z.G io0 hov f hf0 hzero
  have hV := M.ex.1
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hc := (h.ff (T.M M.V)).2.1
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  let fK : Fin (M.d + 1) → T.M M.V := fun j => ⟨f j, mem_M_of_Om₂_atEveryPrime h.h.gal h.h.om T hV ((h.span X A M z hz).1 j) (hf j)⟩
  obtain ⟨m, b, hbi, hsp⟩ : ∃ (m : ℕ) (b : Fin m → T.M M.V), LinearIndependent (Qb p) b ∧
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
  let pt : T.M M.V →ₐ[Qb p] z.G.CC :=
    { io0.comp (algebraMap (T.M M.V) T.KK) with
      commutes' := fun s => by
        change io0 (algebraMap (Qb p) T.KK s) = _
        exact hov s }
  have hZ : pt ∈ HyperplanePointSet (Qb p) fK z.G.θ := hzero
  obtain ⟨-, -, h3⟩ := hc z.G.CC (M.d + 1) m fK z.G.θ b (algebraicIndependent_theta_over_algClosure z.G) hbi hm hsp
  have hxM : T.x ∈ T.M M.V := (T.M M.V).algebraMap_mem RatFunc.X
  have hA := h3 pt hZ z.G.FF (fun s => mem_FF_of_mem_constantField z.G ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
    (fun j => gaussField_theta_mem_FF z.G j) ⟨T.x, hxM⟩
  obtain ⟨q0, hq0⟩ := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).2.2.2.2.2.2.2 (M.d + 1) z.G io0 hov hA
  exact ⟨q0, hov, hx, hA, hq0⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M M' : ModAtEveryPrime X}

open Classical in
theorem exists_isPt_tendsto_ept_ne_zero_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {g : Fin (M'.d + 1) → T.KK}
    {𝒰 : Ultrafilter ℕ} {io : ℕ → (T.KK →+* z'.G.CC)} {q : ℕ → z'.G.De → X.F} (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (hz' : (L0.PtAtEveryPrime.AlgAtEveryPrime z') A)
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) (hne : ∃ j, g (s.ι j) ≠ 0) (hU : (𝒰 : Filter ℕ) ≤ atTop)
    (hev : ∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0)
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C) :
    ∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧ (∃ j k, EptAtEveryPrime z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (EptAtEveryPrime z q0 j k))) := by
  have := (h.h.gal X A T.toPre0AtEveryPrime M'.V M'.ex.1).1
  obtain ⟨Dx, hDx, -⟩ := (h.h.om X A T M'.V M'.ex.1).2
  have hov : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z'.G (io N) := hev.mono fun N hN => hN.1.1
  have hf0 : (fun j => g (s.ι j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact fun h0 => hj (congrFun h0 j)
  have hw : ∀ l, Tendsto (fun N => scalingFactorImage z'.G (Set.range s.ι) N l) 𝒰
      (𝓝 (if l ∈ Set.range s.ι then 1 else 0)) := fun l => by
    convert (tendsto_scalingFactorImage z'.G (Set.range s.ι) l).mono_left hU
  have hzl : Tendsto (fun N => ∑ j, z'.G.θ (s.ι j) * io N (g (s.ι j))) 𝒰 (𝓝 0) := by
    have h1 := (tendsto_weighted_sum_sub_sum_zero s.ι 𝒰 z'.G.θ (fun N l => scalingFactorImage z'.G (Set.range s.ι) N l) (fun N l => io N (g l)) hw
      fun l => hb (g l)).neg
    rw [neg_zero] at h1
    refine h1.congr' (hev.mono fun N hN => ?_)
    simp only
    rw [(ept_eq_neg_mul_div_sum_scalingFactor_atEveryPrime h T s hz' hg hne hN.1 hN.2).1]
    ring
  obtain ⟨io0, hio0⟩ := exists_limit_ringHom s.φ 𝒰 io (exists_tendsto_point_of_tendsto_zero_atEveryPrime h T.toPre0AtEveryPrime M'.ex.1 z.G z'.G s.φ s.mapCompEmbedding
    (fun j => z'.G.θ (s.ι j)) s.φ_θ (fun j => g (s.ι j))
    (fun j => mem_M_of_Om₂_atEveryPrime h.h.gal h.h.om T M'.ex.1 ((h.span X A M' z' hz').1 (s.ι j)) (hg (s.ι j))) hf0 𝒰 io hb
    hov hzl)
  have hov0 : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z.G io0 := fun s0 => s.φ.injective (tendsto_nhds_unique (hio0 _)
    (tendsto_const_nhds.congr' (hov.mono fun N hN => ((hN s0).trans (s.mapCompEmbedding _).symm).symm)))
  have hzero : ∑ j, z.G.θ j * io0 (g (s.ι j)) = 0 := by
    apply s.φ.injective
    rw [map_zero, map_sum]
    simp only [map_mul, s.φ_θ]
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hio0 _)) hzl
  have hom := omZ_comp_step_embedding₂_atEveryPrime h T s hz hz' hg
  obtain ⟨q0, hq0⟩ := exists_isPt_of_sum_theta_eq_zero_atEveryPrime h T z hz hom hf0 io0 hov0 hzero
  obtain ⟨-, hEF⟩ := (pointFormValueAtZero_of_in₂_atEveryPrime h X A T M).2 z _ io0 q0 hz hom hq0
  obtain ⟨-, hEF2⟩ := hEF hzero hf0
  obtain ⟨hS0, hE0⟩ := hEF2 Dx hDx
  have hSl : Tendsto (fun N => ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io N (Dx (g l)))) 𝒰
      (𝓝 (s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))))) := by
    have e : s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))) =
        ∑ l, z'.G.θ l * ((if l ∈ Set.range s.ι then 1 else 0) * s.φ (io0 (Dx (g l)))) := by
      rw [map_sum]
      simp only [map_mul, s.φ_θ]
      rw [← sum_ite_mem_range_eq s.ι (fun l => z'.G.θ l * s.φ (io0 (Dx (g l))))]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    rw [e]
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul ((hw l).mul (hio0 _))
  refine ⟨io0, q0, hq0, ?_, fun j k => ?_⟩
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, j, ?_⟩
    rw [hE0]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero io0).mpr hj) ((map_ne_zero io0).mpr hj))) hS0
  · rw [hE0, map_div₀, map_neg, map_mul]
    have hS0' : s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))) ≠ 0 := (map_ne_zero s.φ).mpr hS0
    refine (((hio0 _).mul (hio0 _)).neg.div hSl hS0').congr' (hev.mono fun N hN => ?_)
    exact (((ept_eq_neg_mul_div_sum_scalingFactor_atEveryPrime h T s hz' hg hne hN.1 hN.2).2 Dx hDx).2 j k).symm

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

variable (p) in
def placeCaseAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → (L0.PtAtEveryPrime.AlgAtEveryPrime z') A → OmZAtEveryPrime T.toPre0AtEveryPrime z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0) →
    ∀ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O →
      (∀ a, a ∈ O.1 ↔ ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C) →
      (∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l)

theorem legendreCurveDensityTheorem_of_placeCase₂_atEveryPrime (h : InAtEveryPrime p) (hpl : placeCaseAtEveryPrime p) : ThirdPartStatementAtEveryPrime p := by
  intro X A T M M' z z' s g 𝒰 io q hz hz' hg hne hU hev
  obtain ⟨O, hO⟩ := h.lim T.KK z'.G.CC io 𝒰
  by_cases htop : ∀ a : T.KK, a ∈ O
  · left
    exact exists_isPt_tendsto_ept_ne_zero_atEveryPrime h T s hz hz' hg hne hU hev fun a => (hO a).1.mp (htop a)
  · right
    push Not at htop
    obtain ⟨a0, ha0⟩ := htop
    let O' : Place (Qb p) T.KK := ⟨O, fun c => (hO _).1.mpr ⟨‖z'.G.io (algebraMap (Qb p) ℂ_[p] c)‖,
      hev.mono fun N hN => by rw [hN.1.1 c]⟩, fun hT => ha0 (by rw [hT]; trivial)⟩
    obtain ⟨h1, h2⟩ := hpl X A T M M' z z' s g 𝒰 io q hz hz' hg hne hU hev O' (fun a => (hO a).2) fun a => (hO a).1
    exact ⟨h1, O', fun a => (hO a).2, h2⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end
