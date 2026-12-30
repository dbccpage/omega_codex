import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Generators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def IsEmbeddingOverConstantsAtEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)

def IsPtAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverConstantsAtEveryPrime T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)

end

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

section
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def GensAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : ArithSemidirectProductAtEveryPrime A).left ∈ V ∧ (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b

def TwoAtEveryPrime (T : Pre0AtEveryPrime A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']

end
variable (p)

def GeneratorsOpenStabiliserAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ GensAtEveryPrime T V B U

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem deckAction_def_of_mem_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨SemidirectProduct.inl d, h⟩ z := by
  have h' : SemidirectProduct.inl d ∈ T.E := h
  simp only [Pre0AtEveryPrime.a, dif_pos h']

theorem act_algebraMap_const_of_right_eq_one_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (he : (e : ArithSemidirectProductAtEveryPrime A).right = 1) (s : Qb p) :
    T.act e (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [T.semi, he]
  rfl

theorem exists_place_below_fixedField_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) : ∃ b : Place (Qb p) (T.M V), O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨t, ht, ht0, ht1, -⟩ := ((hg X A T V hV).2.2.2.2.2.1 O).1
  refine ⟨⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ?_, fun h => ?_⟩, rfl⟩
  · exact O.2.1 c
  · have h1 : (⟨t, ht⟩⁻¹ : T.M V) ∈ O.1.comap (algebraMap (T.M V) T.KK) := h ▸ trivial
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O.1 t).mp ht1 with h2 | h2
    · exact ht0 h2
    · exact h2 h1

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem moves_mul₂_atEveryPrime (T : Pre0AtEveryPrime A) {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') (h' : T.MapsTowerPlaceTo d' O' O'') :
    T.MapsTowerPlaceTo (d' * d) O O'' := by
  refine ⟨T.D.mul_mem h'.1 h.1, fun z => ?_⟩
  rw [h.2, h'.2, deckAction_def_of_mem_atEveryPrime T h.1, deckAction_def_of_mem_atEveryPrime T h'.1, deckAction_def_of_mem_atEveryPrime T (T.D.mul_mem h'.1 h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d', h'.1⟩ * ⟨SemidirectProduct.inl d, h.1⟩ : T.E) =
    ⟨SemidirectProduct.inl (d' * d), T.D.mul_mem h'.1 h.1⟩ := Subtype.ext (map_mul _ _ _).symm
  rw [this]

theorem moves_one₂_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) : T.MapsTowerPlaceTo 1 O O := by
  refine ⟨T.D.one_mem, fun z => ?_⟩
  have : (⟨SemidirectProduct.inl 1, T.D.one_mem⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [deckAction_def_of_mem_atEveryPrime T T.D.one_mem, this, map_one]
  rfl

theorem moves_inv₃_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') : T.MapsTowerPlaceTo d⁻¹ O' O := by
  refine ⟨T.D.inv_mem h.1, fun z => ?_⟩
  rw [h.2, deckAction_def_of_mem_atEveryPrime T h.1, deckAction_def_of_mem_atEveryPrime T (T.D.inv_mem h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d, h.1⟩ * ⟨SemidirectProduct.inl d⁻¹, T.D.inv_mem h.1⟩ : T.E) = 1 :=
    Subtype.ext (by change SemidirectProduct.inl d * SemidirectProduct.inl d⁻¹ = 1; rw [← map_mul]; simp)
  rw [this, map_one]
  rfl

theorem moves_pow₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O) (k : ℕ) : T.MapsTowerPlaceTo (d ^ k) O O := by
  induction k with
  | zero => rw [pow_zero]; exact moves_one₂_atEveryPrime T O
  | succ k ih => rw [pow_succ]; exact moves_mul₂_atEveryPrime T h ih

theorem exists_moves_to_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (h : d ∈ T.D) (O : Place (Qb p) T.KK) : ∃ O', T.MapsTowerPlaceTo d O' O := by
  refine ⟨⟨O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom, fun c => ?_, fun h1 => ?_⟩,
    h, fun z => ?_⟩
  · change T.act _ _ ∈ O.1
    rw [act_algebraMap_const_of_right_eq_one_atEveryPrime T _ rfl]
    exact O.2.1 c
  · refine O.2.2 (eq_top_iff.mpr fun z _ => ?_)
    obtain ⟨w, rfl⟩ := (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).surjective z
    have : w ∈ O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom := by
      rw [h1]; trivial
    exact this
  · rw [deckAction_def_of_mem_atEveryPrime T h]
    rfl

theorem exists_pos_pow_mem_of_isOpen_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (d : X.F) : ∃ k : ℕ, 0 < k ∧ d ^ k ∈ V := by
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, h0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := V)) d
  exact ⟨k, h0, hk⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints

noncomputable section

theorem pt_Gens_atEveryPrime (p : ℕ) [Fact p.Prime] (h : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) : GeneratorsOpenStabiliserAtEveryPrime p := by
  classical
  intro X A T V B0 hV hB0
  have := (h X A T V hV).1
  let bs := Module.finBasis (RatFunc (Qb p)) (T.M V)
  let B : Finset T.KK := B0 ∪ Finset.univ.image (fun i => ((bs i : T.M V) : T.KK)) ∪ {T.x}
  have hbB : ∀ i, ((bs i : T.M V) : T.KK) ∈ B := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hxB : T.x ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hBM : ∀ b ∈ B, b ∈ T.M V := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hB0 b hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
        exact (bs i).2
    · rw [Finset.mem_singleton.mp hb]
      exact (T.M V).algebraMap_mem RatFunc.X
  choose N U hN hU hact using T.cont
  obtain ⟨WN, hWN, hWNs⟩ := pt_finOpen B N (fun b _ => hN b)
  obtain ⟨WU, hWU, hWUs⟩ := pt_finOpen B U (fun b _ => hU b)
  obtain ⟨U1, hU1, hU1e⟩ := T.img (V ⊓ WN) (by rw [Subgroup.coe_inf]; exact hV.inter hWN)
  refine ⟨B, (U1 ⊓ WU).comap (padicInertiaSubgroup p).subtype, ?_, ?_, hBM, ?_, ?_⟩
  · intro b hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  · rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hU1.inter hWU).preimage continuous_subtype_val
  · intro a ha
    have hr : ∀ r : RatFunc (Qb p),
        algebraMap (RatFunc (Qb p)) T.KK r ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK) := by
      intro r
      refine IntermediateField.adjoin.mono (Qb p) _ _ ?_ (pt_rat r)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, Finset.mem_coe]
      exact hxB
    have key := congrArg (fun y : T.M V => (y : T.KK)) (bs.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at key
    rw [← key]
    refine IntermediateField.sum_mem _ (fun i _ => IntermediateField.mul_mem _ (hr _) ?_)
    exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (hbB i))
  · intro u hu
    have hu' : (u : padicAbsGaloisGroup p) ∈ U1 ⊓ WU := hu
    obtain ⟨e, he1, he2⟩ := hU1e _ hu'.1
    refine ⟨e, he1.1, he2, fun b hb => hact b e (hWNs b hb he1.2) ?_⟩
    rw [he2]
    exact hWUs b hb hu'.2

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT

end

theorem AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.closedSurfaceTowers_Gens_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.GeneratorsOpenStabiliserAtEveryPrime p :=
  AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT.pt_Gens_atEveryPrime p (AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal_atEveryPrime p)
