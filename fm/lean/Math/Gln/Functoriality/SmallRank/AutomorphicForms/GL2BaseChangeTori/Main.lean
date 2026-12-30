import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.CharactersOverExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.Comparison
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.TelescopingIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.AdelicFramePairing
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.TestFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.PartialFourierTransforms
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.CentraliserConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Splitting
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InvariantMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiSums
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.DegreeInduction
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.IntegrableWeight
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ArchimedeanTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatFinitePlaces
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.SplitPlaceNorm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L]

theorem continuous_nP {h : k ≤ L} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl L} (hw : w ∈ ov h v) : Continuous (nP h v w) :=
  letI : Algebra k L := (incl h).toAlgebra
  Continuous.units_map (nmL v w : Fv L w →* Fv k v) (continuous_localNorm hw)

theorem nP_bijective_and_norm_eq {h : k ≤ L} {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn h v) {w : AutomorphicTensorProduct.Pl L} (hw : w ∈ ov h v) :
    Function.Surjective (nP h v w) ∧ Function.Injective (nP h v w) ∧
      ∀ x : (Fv L w)ˣ, ‖(nP h v w x).val‖ = ‖x.val‖ := by
  have hu : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 hw
  obtain ⟨f1, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn hs hu
  have tp := splE_incl he f1
  have key : ∀ c : (ptV k v).Kˣ, nP h v w (Units.map e.toRingHom.toMonoidHom c) = c := BaseChangeAndInduction.SplitPlaceTransport.localNorm_map_localIso he
  have sur : Function.Surjective (Units.map e.toRingHom.toMonoidHom : (ptV k v).Kˣ →* (ptV L w).Kˣ) := fun y =>
    ⟨Units.map e.symm.toRingHom.toMonoidHom y, Units.ext (by simp)⟩
  refine ⟨fun x => ⟨_, key x⟩, fun x y e' => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := sur x
    obtain ⟨b, rfl⟩ := sur y
    rw [key, key] at e'
    rw [e']
  · obtain ⟨a, rfl⟩ := sur x
    rw [key]
    exact (tp.nrm a.val).symm

theorem ramified_comp_norm_of_split {h : k ≤ L} {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn h v) {w : AutomorphicTensorProduct.Pl L} (hw : w ∈ ov h v)
    {χ : (Fv k v)ˣ →* ℂˣ} (r : Ram χ) : Ram (v := w) (cN h w χ) := by
  obtain ⟨s, -, n⟩ := nP_bijective_and_norm_eq hs hw
  obtain ⟨c, u, x, hx, hn⟩ := r
  obtain ⟨y, rfl⟩ := s x
  exact ⟨c.comp (continuous_nP hw), fun z => u _, y, (n y).symm.trans hx, hn⟩

theorem norm_eq_one_iff_valuation_eq_one {v : AutomorphicTensorProduct.Pl k} (x : Fv k v) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  constructor
  · intro e
    refine le_antisymm (Valued.toNormedField.norm_le_one_iff.1 e.le) (not_lt.1 fun l => ?_)
    have := Valued.toNormedField.norm_lt_one_iff.2 l
    rw [e] at this
    exact lt_irrefl _ this
  · intro e
    refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 e.le) (not_lt.1 fun l => ?_)
    have := Valued.toNormedField.norm_lt_one_iff.1 l
    rw [e] at this
    exact lt_irrefl _ this

theorem tame_ex (v : AutomorphicTensorProduct.Pl k) : ∃ ζ : (Fv k v)ˣ →* ℂˣ, Continuous ζ ∧ (∀ x, ‖(ζ x : ℂ)‖ = 1) ∧
    (∀ x : (Fv k v)ˣ, ‖x.val - 1‖ < 1 → ζ x = 1) ∧
    ∀ j : ℕ, 0 < j → (j : ℝ) < SymplecticTransfer.qv v - 1 → ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ ζ x ^ j ≠ 1 := by
  classical
  let O := v.adicCompletionIntegers k
  let 𝔽 := IsLocalRing.ResidueField O
  have cq : Nat.card 𝔽 = Ideal.absNorm v.asIdeal := AutomorphyLiftingStatement.card_res v
  have a0 : Ideal.absNorm v.asIdeal ≠ 0 := fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have : Finite 𝔽 := Nat.finite_of_card_ne_zero (by rw [cq]; exact a0)
  have hI : Valuation.Integers (Valued.v : Valuation (Fv k v) _) O :=
    ⟨Subtype.val_injective, fun x => x.2, fun r hr => ⟨⟨r, hr⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := 𝔽ˣ)
  have og : orderOf g = Ideal.absNorm v.asIdeal - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, cq]
  set N := orderOf g with hN
  have N0 : N ≠ 0 := (orderOf_pos g).ne'
  have pr := Complex.isPrimitiveRoot_exp N N0
  let ω : ℂˣ := pr.isUnit N0 |>.unit
  have oω : orderOf ω = N := by
    rw [← orderOf_units]; exact (pr.eq_orderOf).symm
  let f : 𝔽ˣ →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := ω) (by rw [oω])
  have fg : f g = ω := monoidHomOfForallMemZpowers_apply_gen hg _
  let ψ : MulChar 𝔽 ℂ := MulChar.ofUnitHom f
  let ρ : Fv k v → 𝔽 := fun x => if h : Valued.v x ≤ 1 then IsLocalRing.residue O ⟨x, h⟩ else 0
  have ρe : ∀ (x : Fv k v) (h : Valued.v x ≤ 1), ρ x = IsLocalRing.residue O ⟨x, h⟩ := fun x h => dif_pos h
  let χ : Fv k v → ℂ := fun x => ψ (ρ x)
  have un : ∀ x : Fv k v, Valued.v x = 1 → ∃ U : 𝔽ˣ, ρ x = U := by
    intro x hx
    rw [ρe x hx.le]
    have : IsUnit (⟨x, hx.le⟩ : O) := hI.isUnit_iff_valuation_eq_one.2 hx
    exact ⟨(this.map (IsLocalRing.residue O)).unit, rfl⟩
  have ρ1 : ∀ x : Fv k v, Valued.v (x - 1) < 1 → Valued.v x = 1 ∧ ρ x = 1 := by
    intro x hx
    have h1 : Valued.v x = 1 := by
      have := Valuation.map_one_add_of_lt (v := Valued.v) hx
      simpa using this
    refine ⟨h1, ?_⟩
    rw [ρe x h1.le]
    have hm : (⟨x, h1.le⟩ - 1 : O) ∈ IsLocalRing.maximalIdeal O := by
      refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
      have := hI.isUnit_iff_valuation_eq_one.1 hu
      exact absurd this (ne_of_lt hx)
    have := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have tc : TameTaylorWilesSystems.IsTameChar v χ := by
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · show ψ (ρ 1) = 1
      rw [(ρ1 1 (by simp)).2, map_one]
    · show ψ (ρ (x * y)) = ψ (ρ x) * ψ (ρ y)
      have hxy : Valued.v (x * y) ≤ 1 := by rw [map_mul, hx, hy, one_mul]
      rw [← map_mul, ρe _ hxy, ρe _ hx.le, ρe _ hy.le, ← map_mul]
      rfl
    · show ψ (ρ x) = 1
      rw [(ρ1 x hx).2, map_one]
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi v
  have hϖ : TameTaylorWilesSystems.Unif (v := v) π := by
    have := WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ π
    rw [hπ] at this
    exact this
  obtain ⟨Ξ, c, e1, e2⟩ := TameTaylorWilesSystems.ParahoricBlocks.mkChr tc hϖ (c := 1) one_ne_zero
  have Ξπ : Ξ π = 1 := Units.ext e2
  have Ξu : ∀ t : (Fv k v)ˣ, Ξ (TameTaylorWilesSystems.ParahoricBlocks.up π t) = Ξ t := by
    intro t
    simp only [TameTaylorWilesSystems.ParahoricBlocks.up, map_mul, map_zpow, Ξπ, _root_.one_zpow, mul_one]
  have Ξf : ∀ t : (Fv k v)ˣ, Valued.v t.val = 1 → ∃ U : 𝔽ˣ, ρ t.val = U ∧ Ξ t = f U := by
    intro t ht
    obtain ⟨U, hU⟩ := un _ ht
    refine ⟨U, hU, Units.ext ?_⟩
    rw [e1 t ht]
    show ψ (ρ t.val) = _
    rw [hU]
    exact MulChar.ofUnitHom_coe f U
  refine ⟨Ξ, c, fun t => ?_, fun x hx => ?_, fun j j0 hj => ?_⟩
  · obtain ⟨U, -, hU⟩ := Ξf (TameTaylorWilesSystems.ParahoricBlocks.up π t) (TameTaylorWilesSystems.ParahoricBlocks.v_up hϖ t)
    rw [← Ξu, hU]
    have e : (f U) ^ N = 1 := by
      have cN : N = Nat.card 𝔽ˣ := orderOf_eq_card_of_forall_mem_zpowers hg
      have uN : U ^ N = 1 := by rw [cN]; exact pow_card_eq_one'
      rw [← map_pow, uN, map_one]
    have e' : ((f U : ℂˣ) : ℂ) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one e' N0
  · have hv : Valued.v (x.val - 1) < 1 := Valued.toNormedField.norm_lt_one_iff.1 hx
    obtain ⟨h1, h2⟩ := ρ1 _ hv
    exact Units.ext ((e1 x h1).trans (by
      show ψ (ρ x.val) = 1
      rw [h2, map_one]))
  · obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (g : 𝔽)
    have yu : IsUnit y := by
      by_contra hn
      exact g.ne_zero (hy ▸ (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
    have yv : Valued.v y.val = 1 := hI.isUnit_iff_valuation_eq_one.1 yu
    have y0 : y.val ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [yv]; exact one_ne_zero)
    let x : (Fv k v)ˣ := Units.mk0 y.val y0
    refine ⟨x, (norm_eq_one_iff_valuation_eq_one _).2 yv, ?_⟩
    obtain ⟨U, hU, hΞ⟩ := Ξf x yv
    have : U = g := Units.ext (hU.symm.trans ((ρe y.val yv.le).trans hy))
    rw [hΞ, this, fg]
    intro e
    have jN : j < N := by
      have e3 : (N : ℝ) = SymplecticTransfer.qv v - 1 := by
        rw [og, SymplecticTransfer.qv, Nat.cast_sub (Nat.pos_of_ne_zero a0)]; simp
      have : (j : ℝ) < N := by rw [e3]; exact hj
      exact_mod_cast this
    have e' : (Complex.exp (2 * Real.pi * Complex.I / N)) ^ j = 1 := by
      have := congrArg Units.val e
      simpa [ω] using this
    exact pr.pow_ne_one_of_pos_of_lt j0.ne' jN e'

end CyclicBaseChange.E.SplitPlaceNorm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.SplitPlaceNorm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section act
variable {A : Type} [CommRing A] {j : ℕ}
theorem act_act (x y : GL (Fin j) A) (p : X A j) : act y (act x p) = act (x * y) p := by
  have e1 : ∀ g v w, mt (mk g v w : X A j) = g := fun _ _ _ => rfl
  have e2 : ∀ g v w, rw (mk g v w : X A j) = v := fun _ _ _ => rfl
  have e3 : ∀ g v w, cl (mk g v w : X A j) = w := fun _ _ _ => rfl
  simp only [act, e1, e2, e3, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
end act
section psv
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {j : ℕ}
def detCharacterRatio (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : ℂ :=
  (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ)
theorem detCharacter_mul₃ (C : UnitaryIdeleCharacterPair K) (x y : GLv (Fin j) v) : detCharacterRatio C (x * y) = detCharacterRatio C x * detCharacterRatio C y := by
  simp only [detCharacterRatio, map_mul, localIdeleInclusion_mul, Units.val_mul]
  have := (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x))).ne_zero
  have := (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y))).ne_zero
  field_simp
theorem detCharacter_ne_zero (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : detCharacterRatio C x ≠ 0 :=
  div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
theorem localOrbitalIntegral_eq_mul_act (C : UnitaryIdeleCharacterPair K) [MeasurableSpace (GLv (Fin j) v)] [BorelSpace (GLv (Fin j) v)] (μ : Measure (GLv (Fin j) v))
    [μ.IsHaarMeasure] (g : X (Fv K v) j → ℂ) (y : GLv (Fin j) v) (p : X (Fv K v) j) :
    localOrbitalIntegral C μ g p = detCharacterRatio C y * localOrbitalIntegral C μ g (act y p) := by
  have e := integral_mul_left_eq_self (μ := μ) (fun x => g (act x p) * detCharacterRatio C x) y
  have e' : ∀ x, g (act (y * x) p) * detCharacterRatio C (y * x) = detCharacterRatio C y * (g (act x (act y p)) * detCharacterRatio C x) := fun x => by
    rw [act_act, detCharacter_mul₃]; ring
  simp only [e', integral_const_mul] at e
  exact e.symm
end psv
section core
variable {k L : Fld} [NumberField k] [NumberField L] {h : k ≤ L} {n : ℕ}

theorem ex_mu (k : Fld) [NumberField k] (n : ℕ) : ∃ μ : ∀ v : AutomorphicTensorProduct.Pl k, Measure (GLv (Fin n) v), ∀ v, (μ v).IsHaarMeasure := by
  have : ∀ v : AutomorphicTensorProduct.Pl k, ∃ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure := fun v => @DedekindConjecture.cmp.exH _ _ _ _ ((SimpleTraceFormula.soft k n).hasCompactOpenSubgroupBasis_local v)
  choose μ hμ using this
  exact ⟨μ, hμ⟩

theorem prod_places_over_eq_prod_prod {S' : Finset (AutomorphicTensorProduct.Pl k)} {E : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → AutomorphicTensorProduct.Pl L}
    (hEm : ∀ v ∈ S', ∀ i, E v i ∈ ov h v) (hEi : ∀ v ∈ S', Function.Injective (E v))
    (hEs : ∀ v ∈ S', ∀ w ∈ ov h v, ∃ i, E v i = w) (F : AutomorphicTensorProduct.Pl L → ℂ) :
    ∏ w ∈ ovS h S', F w = ∏ v ∈ S', ∏ i, F (E v i) := by
  rw [ovS, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have e : ov h v = Finset.univ.image (E v) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hEs v hv w, fun ⟨i, hi⟩ => hi ▸ hEm v hv i⟩
    rw [e, Finset.prod_image fun a _ b _ c => hEi v hv c]
  · intro a _ b _ ab
    refine Finset.disjoint_left.2 fun w h1 h2 => ab ?_
    exact (BaseChangeAndInduction.mem_placesOver₆.1 h1).symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 h2)

def IdeleCoordinatesOver (h : k ≤ L) (E : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → AutomorphicTensorProduct.Pl L) (v : AutomorphicTensorProduct.Pl k) (a : IdeleGroup₃ L) : Fin n → (Fv k v)ˣ :=
  fun i => nP h v (E v i) (cu (E v i) a)

theorem core (C : UnitaryIdeleCharacterPair k) (C' : UnitaryIdeleCharacterPair L) (S' : Finset (AutomorphicTensorProduct.Pl k)) (E : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → AutomorphicTensorProduct.Pl L)
    (hEm : ∀ v ∈ S', ∀ i, E v i ∈ ov h v) (hEi : ∀ v ∈ S', Function.Injective (E v))
    (hEs : ∀ v ∈ S', ∀ w ∈ ov h v, ∃ i, E v i = w) (hsp : ∀ v ∈ S', SplitIn h v)
    (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) (l : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → Fv k v) (P : ∀ v : AutomorphicTensorProduct.Pl k, IdeleGroup₃ L → X (Fv k v) n)
    (y : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin n) v) (ρ r : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → (Fv k v)ˣ)
    (f : ∀ v : AutomorphicTensorProduct.Pl k, (Fin n → (Fv k v)ˣ) → ℂ)
    (hP : ∀ v ∈ S', ∀ a, act (y v) (P v a) = mk (diagonal (l v)) (fun i => (IdeleCoordinatesOver h E v a i * ρ v i).val) 1)
    (HL : ∀ v ∈ S', ∀ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ a : Fin n → (Fv k v)ˣ,
      (localOrbitalIntegral C μ (g v) (mk (diagonal (l v)) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r v i).val‖) ∧
      ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
        localOrbitalIntegral C μ (g v) (mk (diagonal (l v)) (fun i => (r v i * u i).val) 1) = c * f v u)
    (Φ₀ : V2 L → ℂ)
    (HG : ∀ (m : Measure (IdelesSupportedAt (ovS h S'))) (μ : ∀ v : AutomorphicTensorProduct.Pl k, Measure (GLv (Fin n) v)), m.IsHaarMeasure →
      (∀ v, (μ v).IsHaarMeasure) → ∃ c : ℂ, c ≠ 0 ∧ ∀ a : IdeleGroup₃ L, WL C' (ovS h S') m Φ₀ a = c * ∏ v ∈ S', localOrbitalIntegral C (μ v) (g v) (P v a)) :
    ∃ a₀ : IdelesSupportedAt (ovS h S'),
      (∀ (m : Measure (IdelesSupportedAt (ovS h S'))) (a : IdelesSupportedAt (ovS h S')), m.IsHaarMeasure → WL C' (ovS h S') m Φ₀ a.1 ≠ 0 →
        ∀ w ∈ ovS h S', ‖(cu w a.1).val‖ ≤ ‖(cu w a₀.1).val‖) ∧
      ∀ m : Measure (IdelesSupportedAt (ovS h S')), m.IsHaarMeasure → ∃ K : ℂ, K ≠ 0 ∧ ∀ u : IdeleGroup₃ L, (∀ w ∈ ovS h S', ‖(cu w u).val‖ = 1) →
        WL C' (ovS h S') m Φ₀ (a₀.1 * u) = K * ∏ v ∈ S', f v (IdeleCoordinatesOver h E v u) := by
  obtain ⟨μ, hμ⟩ := ex_mu k n
  have mS : ∀ v ∈ S', ∀ i, E v i ∈ ovS h S' := fun v hv i => Finset.mem_biUnion.2 ⟨v, hv, hEm v hv i⟩
  have hx : ∀ w : AutomorphicTensorProduct.Pl L, ∃ x : (Fv L w)ˣ, ∀ i, E (und h w) i = w → und h w ∈ S' →
      nP h (und h w) w x * ρ (und h w) i = r (und h w) i := by
    intro w
    by_cases c : ∃ i, E (und h w) i = w ∧ und h w ∈ S'
    · obtain ⟨i, hi, hw⟩ := c
      have m : w ∈ ov h (und h w) := BaseChangeAndInduction.mem_placesOver₆.2 rfl
      obtain ⟨x, hx⟩ := (nP_bijective_and_norm_eq (hsp _ hw) m).1 (r (und h w) i / ρ (und h w) i)
      refine ⟨x, fun j hj _ => ?_⟩
      obtain rfl := hEi _ hw (hj.trans hi.symm)
      rw [hx, div_mul_cancel]
    · exact ⟨1, fun i hi hw => absurd ⟨i, hi, hw⟩ c⟩
  choose x hx using hx
  have ha : ∀ v ∈ S', ∀ i, nP h v (E v i) (cu (E v i) (sj (ovS h S') x)) * ρ v i = r v i := by
    intro v hv i
    rw [cu_sj_eq_ite, if_pos (mS v hv i)]
    obtain ⟨w, hw⟩ : ∃ w, w = E v i := ⟨_, rfl⟩
    rw [← hw]
    have hu : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ hEm v hv i)
    subst hu
    exact hx w i hw.symm hv
  refine ⟨⟨sj _ x, prod_localInclusion_mem_sIdeles _ _⟩, fun m a hm ne w hw => ?_, fun m hm => ?_⟩
  · obtain ⟨c, c0, hc⟩ := HG m μ hm hμ
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨i, rfl⟩ := hEs v hv w hwv
    rw [hc] at ne
    have p := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) v hv
    have := hμ v
    rw [localOrbitalIntegral_eq_mul_act C (μ v) (g v) (y v), hP v hv] at p
    obtain ⟨c', -, hc'⟩ := HL v hv (μ v) (hμ v)
    have := (hc' _).1 (right_ne_zero_of_mul p) i
    rw [← ha v hv i, Units.val_mul, Units.val_mul, norm_mul, norm_mul] at this
    have n1 := (nP_bijective_and_norm_eq (hsp v hv) (hEm v hv i)).2.2
    have ρ0 : 0 < ‖(ρ v i).val‖ := norm_pos_iff.2 (Units.ne_zero _)
    have := le_of_mul_le_mul_right this ρ0
    simp only [IdeleCoordinatesOver] at this
    rwa [n1, n1] at this
  · obtain ⟨c, c0, hc⟩ := HG m μ hm hμ
    have hl : ∀ v, ∃ c' : ℂ, v ∈ S' → c' ≠ 0 ∧ ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
        localOrbitalIntegral C (μ v) (g v) (mk (diagonal (l v)) (fun i => (r v i * u i).val) 1) = c' * f v u := by
      intro v
      by_cases hv : v ∈ S'
      · obtain ⟨c', c1, hc'⟩ := HL v hv (μ v) (hμ v)
        exact ⟨c', fun _ => ⟨c1, fun u hu => (hc' u).2 u hu⟩⟩
      · exact ⟨1, fun e => absurd e hv⟩
    choose c' hc' using hl
    refine ⟨c * ∏ v ∈ S', detCharacterRatio C (y v) * c' v, mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun v hv =>
      mul_ne_zero (detCharacter_ne_zero _ _) (hc' v hv).1), fun u hu => ?_⟩
    rw [hc, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
    have := hμ v
    rw [localOrbitalIntegral_eq_mul_act C (μ v) (g v) (y v), hP v hv]
    have e : (fun i => (IdeleCoordinatesOver h E v (sj (ovS h S') x * u) i * ρ v i).val) = fun i => (r v i * IdeleCoordinatesOver h E v u i).val := by
      funext i
      rw [← ha v hv i]
      simp only [IdeleCoordinatesOver, idele_component_mul, map_mul]
      congr 1
      exact mul_right_comm _ _ _
    rw [e, (hc' v hv).2 (IdeleCoordinatesOver h E v u) fun i => ((nP_bijective_and_norm_eq (hsp v hv) (hEm v hv i)).2.2 _).trans (hu _ (mS v hv i))]
    ring

theorem nzm (C' : UnitaryIdeleCharacterPair L) (S' : Finset (AutomorphicTensorProduct.Pl k)) (E : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → AutomorphicTensorProduct.Pl L)
    (hEm : ∀ v ∈ S', ∀ i, E v i ∈ ov h v) (hEi : ∀ v ∈ S', Function.Injective (E v))
    (hEs : ∀ v ∈ S', ∀ w ∈ ov h v, ∃ i, E v i = w) (hsp : ∀ v ∈ S', SplitIn h v)
    (f : ∀ v : AutomorphicTensorProduct.Pl k, (Fin n → (Fv k v)ˣ) → ℂ) (Φ₀ : V2 L → ℂ) (a₀ : IdelesSupportedAt (ovS h S'))
    (HK : ∀ m : Measure (IdelesSupportedAt (ovS h S')), m.IsHaarMeasure → ∃ K : ℂ, K ≠ 0 ∧ ∀ u : IdeleGroup₃ L, (∀ w ∈ ovS h S', ‖(cu w u).val‖ = 1) →
        WL C' (ovS h S') m Φ₀ (a₀.1 * u) = K * ∏ v ∈ S', f v (IdeleCoordinatesOver h E v u))
    (ξ : IdeleGroup₃ L → ℂ) (ω : ∀ w : AutomorphicTensorProduct.Pl L, (Fv L w)ˣ → ℂ) (hξ : ∀ u : IdelesSupportedAt (ovS h S'), ξ u.1 = ∏ w ∈ ovS h S', ω w (cu w u.1))
    (B : ∀ v : AutomorphicTensorProduct.Pl k, Set (Fin n → (Fv k v)ˣ)) (hBo : ∀ v ∈ S', IsOpen (B v)) (hB1 : ∀ v ∈ S', 1 ∈ B v)
    (hw : ∀ v ∈ S', ∀ x : ∀ i, (Fv L (E v i))ˣ, (∀ i, ‖(x i).val‖ = 1) →
      f v (fun i => nP h v (E v i) (x i)) * ∏ i, ω (E v i) (x i) = if (fun i => nP h v (E v i) (x i)) ∈ B v then 1 else 0) :
    NzM C' (ovS h S') Φ₀ a₀ ξ := by
  intro m hm
  obtain ⟨K, K0, hK⟩ := HK m hm
  have mS : ∀ v ∈ S', ∀ i, E v i ∈ ovS h S' := fun v hv i => Finset.mem_biUnion.2 ⟨v, hv, hEm v hv i⟩
  let V : Set (IdelesSupportedAt (ovS h S')) := SIdeleUnits (ovS h S') ∩ ⋂ v ∈ S', (fun u : IdelesSupportedAt (ovS h S') => IdeleCoordinatesOver h E v u.1) ⁻¹' B v
  have Vo : IsOpen V := (sIdeleUnits_isOpen _).inter (isOpen_biInter_finset fun v hv => (hBo v hv).preimage
    (continuous_pi fun i => (continuous_nP (hEm v hv i)).comp ((idele_component_continuous _).comp continuous_subtype_val)))
  have q1 : ∀ v, IdeleCoordinatesOver h E v (1 : IdeleGroup₃ L) = 1 := fun v => by
    funext i
    simp only [IdeleCoordinatesOver, idele_component_one, map_one, Pi.one_apply]
  have V1 : (1 : IdelesSupportedAt (ovS h S')) ∈ V := ⟨fun w _ => by
      show ‖(cu w (1 : IdeleGroup₃ L)).val‖ = 1
      rw [idele_component_one]; simp,
    Set.mem_iInter₂.2 fun v hv => by
      show IdeleCoordinatesOver h E v (1 : IdeleGroup₃ L) ∈ B v
      rw [q1]; exact hB1 v hv⟩
  refine nz_of m _ V K K0 Vo ⟨1, V1⟩ Set.inter_subset_left fun u hu => ?_
  rw [hK u.1 hu, hξ u, prod_places_over_eq_prod_prod hEm hEi hEs (fun w => ω w (cu w u.1)), mul_assoc, ← Finset.prod_mul_distrib]
  have e : ∀ v ∈ S', f v (IdeleCoordinatesOver h E v u.1) * ∏ i, ω (E v i) (cu (E v i) u.1) = if IdeleCoordinatesOver h E v u.1 ∈ B v then 1 else 0 :=
    fun v hv => hw v hv (fun i => cu (E v i) u.1) fun i => hu _ (mS v hv i)
  rw [Finset.prod_congr rfl e, Finset.prod_ite_zero]
  by_cases c : ∀ v ∈ S', IdeleCoordinatesOver h E v u.1 ∈ B v
  · rw [if_pos c, if_pos ⟨hu, Set.mem_iInter₂.2 c⟩]; simp
  · rw [if_neg c, if_neg fun hV => c fun v hv => Set.mem_iInter₂.1 hV.2 v hv]; simp
end core
end CyclicBaseChange.E.SplitPlaceNorm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.SplitPlaceNorm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L] {h : k ≤ L} {n : ℕ}

theorem prod_zpow_eq_zpow_sum₁₆ {ι : Type} (z : ℂˣ) (s : Finset ι) (d : ι → ℤ) : ∏ i ∈ s, z ^ d i = z ^ ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add]

def dE (i₀ i : Fin n) : ℤ := 1 - if i = i₀ then (n : ℤ) else 0
theorem sum_exponent_eq_zero (i₀ : Fin n) : ∑ i, dE i₀ i = 0 := by
  simp [dE, Finset.sum_sub_distrib]

theorem triv {v : AutomorphicTensorProduct.Pl k} {ζ : (Fv k v)ˣ →* ℂˣ} (h1 : ∀ x : (Fv k v)ˣ, ‖x.val - 1‖ < 1 → ζ x = 1) (i₀ : Fin n)
    {u : Fin n → (Fv k v)ˣ} (hu : ∀ i j, ‖(u i).val‖ = 1 ∧ ‖(u i).val - (u j).val‖ < 1) :
    ∏ i, ζ (u i) ^ dE i₀ i = 1 := by
  have e : ∀ i, ζ (u i) = ζ (u i₀) := fun i => by
    have t : ζ (u i / u i₀) = 1 := h1 _ (by
      have : ((u i / u i₀ : (Fv k v)ˣ) : Fv k v) - 1 = ((u i).val - (u i₀).val) * ((u i₀)⁻¹ : (Fv k v)ˣ).val := by
        rw [div_eq_mul_inv, Units.val_mul, sub_mul, Units.mul_inv]
      rw [this, norm_mul, Units.val_inv_eq_inv_val, norm_inv, (hu i₀ i).1, inv_one, mul_one]
      exact (hu i i₀).2)
    rw [map_div, div_eq_one] at t
    exact t
  simp only [e]
  rw [prod_zpow_eq_zpow_sum₁₆, sum_exponent_eq_zero, zpow_zero]

theorem ramified_zpow_of_exists_ne_one {v : AutomorphicTensorProduct.Pl k} {ζ : (Fv k v)ˣ →* ℂˣ} (c : Continuous ζ) (u : ∀ x, ‖(ζ x : ℂ)‖ = 1) {d : ℤ}
    (hd : ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ ζ x ^ d ≠ 1) : Ram (ζ ^ d) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · have : (⇑(ζ ^ d) : (Fv k v)ˣ → ℂˣ) = fun x => ζ x ^ d := by
      funext x; rw [MonoidHom.zpow_apply]
    rw [this]
    exact c.zpow d
  · rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, u, _root_.one_zpow]
  · obtain ⟨x, a, b⟩ := hd
    exact ⟨x, a, by rwa [MonoidHom.zpow_apply]⟩

def localCharacterFamily₂ (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)) (η ζ : ∀ v : AutomorphicTensorProduct.Pl k, (Fv k v)ˣ →* ℂˣ) (dd : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl L → ℤ) (w : AutomorphicTensorProduct.Pl L) :
    (Fv L w)ˣ →* ℂˣ :=
  cN h w (if und h w ∈ S then η (und h w) else ζ (und h w) ^ dd (und h w) w)
theorem xi_S {S : Finset (AutomorphicTensorProduct.Pl k)} {η ζ dd} {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ S) {w : AutomorphicTensorProduct.Pl L} (hw : w ∈ ov h v) :
    localCharacterFamily₂ h S η ζ dd w = cN h w (η v) := by
  obtain rfl := BaseChangeAndInduction.mem_placesOver₆.1 hw
  rw [localCharacterFamily₂, if_pos hv]
theorem xi_R {S : Finset (AutomorphicTensorProduct.Pl k)} {η ζ dd} {v : AutomorphicTensorProduct.Pl k} (hv : v ∉ S) {w : AutomorphicTensorProduct.Pl L} (hw : w ∈ ov h v) :
    localCharacterFamily₂ h S η ζ dd w = cN (v := v) h w (ζ v ^ dd v w) := by
  obtain rfl := BaseChangeAndInduction.mem_placesOver₆.1 hw
  rw [localCharacterFamily₂, if_neg hv]

theorem localOrbitalIntegral_diagonal_eq_prod_char {v : AutomorphicTensorProduct.Pl k} {C : UnitaryIdeleCharacterPair k} [MeasurableSpace (GLv (Fin n) v)] {μ : Measure (GLv (Fin n) v)} {g : X (Fv k v) n → ℂ}
    {l : Fin n → Fv k v} {r : Fin n → (Fv k v)ˣ} {c : ℂ} {η : (Fv k v)ˣ →* ℂˣ}
    (H : ∀ a : Fin n → (Fv k v)ˣ, localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) =
      if ∀ i, ‖(a i).val‖ = ‖(r i).val‖ then c * ∏ i, (η (a i / r i) : ℂ) else 0) (a : Fin n → (Fv k v)ˣ) :
    (localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
      ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
        localOrbitalIntegral C μ g (mk (diagonal l) (fun i => (r i * u i).val) 1) = c * ∏ i, (η (u i) : ℂ) := by
  refine ⟨fun ne i => ?_, fun u hu => ?_⟩
  · rw [H] at ne
    by_cases c' : ∀ i, ‖(a i).val‖ = ‖(r i).val‖
    · exact (c' i).le
    · rw [if_neg c'] at ne; exact absurd rfl ne
  · have := H (r * u)
    simp only [Pi.mul_apply] at this
    rw [this, if_pos fun i => by rw [Units.val_mul, norm_mul, hu, mul_one]]
    simp only [mul_div_cancel_left]

theorem localOrbitalIntegral_diagonal_eq_ite {v : AutomorphicTensorProduct.Pl k} {C : UnitaryIdeleCharacterPair k} [MeasurableSpace (GLv (Fin n) v)] {μ : Measure (GLv (Fin n) v)} {g : X (Fv k v) n → ℂ}
    {l : Fin n → Fv k v} {r : Fin n → (Fv k v)ˣ} {c : ℂ} {U : Set (Fin n → (Fv k v)ˣ)}
    (H : ∀ a : Fin n → (Fv k v)ˣ, (localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
      ((∀ i, ‖(a i).val‖ = ‖(r i).val‖) → localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) = if a / r ∈ U then c else 0))
    (a : Fin n → (Fv k v)ˣ) :
    (localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
      ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
        localOrbitalIntegral C μ g (mk (diagonal l) (fun i => (r i * u i).val) 1) = c * if u ∈ U then 1 else 0 := by
  refine ⟨(H a).1, fun u hu => ?_⟩
  have := (H (r * u)).2 fun i => by rw [Pi.mul_apply, Units.val_mul, norm_mul, hu, mul_one]
  simp only [Pi.mul_apply] at this
  rw [this, mul_div_cancel_left]
  split_ifs <;> simp

theorem inj_open {v : AutomorphicTensorProduct.Pl k} : IsOpen {l : Fin n → Fv k v | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1} := by
  have e : {l : Fin n → Fv k v | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1} =
      (⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {l | l p.1.1 ≠ l p.1.2}) ∩ ⋂ i, {l | ‖l i - 1‖ < 1} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨a, b⟩ => ⟨fun p e => p.2 (a e), b⟩, fun ⟨a, b⟩ => ⟨fun i j e => by_contra fun ne => a ⟨(i, j), ne⟩ e, b⟩⟩
  rw [e]
  refine (isOpen_iInter_of_finite fun p => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  · exact isOpen_lt (continuous_norm.comp ((continuous_apply i).sub continuous_const)) continuous_const

theorem inj_ne (v : AutomorphicTensorProduct.Pl k) : {l : Fin n → Fv k v | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1}.Nonempty := by
  obtain ⟨π, hπ⟩ : ∃ π : Fv k v, π ≠ 0 ∧ ‖π‖ < 1 := by
    refine ⟨(SymplecticTransfer.unif v).val, Units.ne_zero _, ?_⟩
    rw [SymplecticTransfer.norm_unif]
    exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  refine ⟨fun i => 1 + π ^ (i.val + 1), fun i j e => ?_, fun i => ?_⟩
  · have e' : π ^ (i.val + 1) = π ^ (j.val + 1) := add_left_cancel e
    have n0 : ‖π‖ ≠ 0 := norm_ne_zero_iff.2 hπ.1
    have := congrArg (fun z : Fv k v => ‖z‖) e'
    rw [norm_pow, norm_pow] at this
    have := pow_right_injective₀ (norm_pos_iff.2 hπ.1) (ne_of_lt hπ.2) this
    exact Fin.ext (by omega)
  · rw [add_sub_cancel_left, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ.2 (by omega)

theorem low_data {v : AutomorphicTensorProduct.Pl k} {C : UnitaryIdeleCharacterPair k} {g : X (Fv k v) n → ℂ} {l : Fin n → Fv k v} (H : Low C g l) :
    ∃ (r : Fin n → (Fv k v)ˣ) (B : Set (Fin n → (Fv k v)ˣ)), (∀ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧
      ∀ a : Fin n → (Fv k v)ˣ, (localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
      ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
        localOrbitalIntegral C μ g (mk (diagonal l) (fun i => (r i * u i).val) 1) = c * if u ∈ B then 1 else 0) ∧
      IsOpen B ∧ 1 ∈ B ∧ ∀ u ∈ B, ∀ i j, ‖(u i).val‖ = 1 ∧ ‖(u i).val - (u j).val‖ < 1 := by
  obtain ⟨r, U, o, hU, H⟩ := H
  refine ⟨r, (U : Set _), fun μ hμ => ?_, o, U.one_mem, hU⟩
  obtain ⟨c, c0, hc⟩ := H μ hμ
  exact ⟨c, c0, fun a => localOrbitalIntegral_diagonal_eq_ite (μ := μ) (g := g) (l := l) (r := r) (c := c) (U := (U : Set (Fin n → (Fv k v)ˣ))) (fun a => hc a) a⟩

theorem exists_unit_zpow_ne_one {v : AutomorphicTensorProduct.Pl k} {ζ : (Fv k v)ˣ →* ℂˣ}
    (H : ∀ j : ℕ, 0 < j → (j : ℝ) < SymplecticTransfer.qv v - 1 → ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ ζ x ^ j ≠ 1) (hn : 2 ≤ n)
    (hq : (n : ℝ) + 1 < SymplecticTransfer.qv v) {d : ℤ} (hd : d = 1 ∨ d = 1 - n) : ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ ζ x ^ d ≠ 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hd with rfl | rfl
  · obtain ⟨x, a, b⟩ := H 1 one_pos (by push_cast; linarith)
    exact ⟨x, a, by rwa [zpow_one, ← pow_one (ζ x)]⟩
  · obtain ⟨x, a, b⟩ := H (n - 1) (by omega) (by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    refine ⟨x, a, fun e => b ?_⟩
    have e2 : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e2, _root_.zpow_neg, inv_eq_one, zpow_natCast] at e
    exact e

end CyclicBaseChange.E.SplitPlaceNorm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open RankinSelbergTheory (rv)
open LocalHarmonicAnalysis.FlathNumberField (ideleToAdele)
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SplitPlaceNorm

theorem topLevelImplication_holds : TopLevelImplication := by
  intro hFr hTh hCu hLi hGl hTR hPR hLO hGEO hyp286 k _ _ hBase D L _ h S hn hSig hu hsp hV C' η B hN hR
  obtain ⟨u, huS, huD⟩ := hu
  obtain ⟨n, hnn⟩ : ∃ n, n = k.relfinrank L := ⟨_, rfl⟩
  rw [← hnn] at hn hV
  have hn0 : 0 < n := by omega
  obtain ⟨𝒰, hG⟩ := hGEO
  obtain ⟨G1, G2, G3⟩ := hG k D.C n hn0
  have hg : ∀ v : AutomorphicTensorProduct.Pl k, ∃ (g : X (Fv k v) n → ℂ) (O : Set (Fin n → Fv k v)), v ∈ S → 𝒰 k D.C v (η v) n g ∧ IsRegularSplitEquivariant (η v) g ∧
      (∀ p, g p ≠ 0 → (mt p).det ≠ 0) ∧ IsOpen O ∧ O.Nonempty ∧ ∀ l ∈ O, Function.Injective l ∧ ∃ r : Fin n → (Fv k v)ˣ,
        ∀ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ a : Fin n → (Fv k v)ˣ,
        localOrbitalIntegral D.C μ g (mk (diagonal l) (fun i => a i) 1) = if ∀ i, ‖(a i).val‖ = ‖(r i).val‖ then c * ∏ i, (η v (a i / r i) : ℂ) else 0 := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨g, a, b, c, O, d, e, f⟩ := G1 v (η v) (hR v hv)
      refine ⟨g, O, fun _ => ⟨a, b, c, d, e, fun l hl => ⟨(f l hl).1, ?_⟩⟩⟩
      obtain ⟨r, hr⟩ := (f l hl).2
      exact ⟨r, fun μ hμ => by
        obtain ⟨c, c0, hc⟩ := hr μ hμ
        exact ⟨c, c0, hc⟩⟩
    · exact ⟨0, ∅, fun e => absurd e hv⟩
  choose g₀ O₀ hg using hg
  obtain ⟨T1, T2, T3⟩ := hTh k L h n hnn.symm hn0
  obtain ⟨v₂, nv₂, sp₂, q₂⟩ := T1 (B ∪ S) (n + 1)
  obtain ⟨v₃, nv₃, sp₃, q₃⟩ := T1 (insert v₂ (B ∪ S)) (n + 1)
  have s2 : v₂ ∉ S := fun e => nv₂ (Finset.mem_union_right _ e)
  have s3 : v₃ ∉ S := fun e => nv₃ (Finset.mem_insert_of_mem (Finset.mem_union_right _ e))
  have n32 : v₃ ≠ v₂ := fun e => nv₃ (e ▸ Finset.mem_insert_self _ _)
  obtain ⟨t₂, ⟨F₂, rd₂, eq₂⟩, -, lw₂⟩ := hCu k D.C v₂ n hn
  obtain ⟨t₃, -, ⟨F₃, rd₃, eq₃⟩, lw₃⟩ := hCu k D.C v₃ n hn
  obtain ⟨g, g2, g3, gS⟩ : ∃ g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ, g v₂ = orbitalTestFunction t₂ true ∧ g v₃ = orbitalTestFunction t₃ false ∧ ∀ v ∈ S, g v = g₀ v := by
    refine ⟨Function.update (Function.update g₀ v₂ (orbitalTestFunction t₂ true)) v₃ (orbitalTestFunction t₃ false), ?_, ?_, fun v hv => ?_⟩
    · rw [Function.update_of_ne n32.symm, Function.update_self]
    · rw [Function.update_self]
    · have a : v ≠ v₃ := fun e => s3 (e ▸ hv)
      have b : v ≠ v₂ := fun e => s2 (e ▸ hv)
      rw [Function.update_of_ne a, Function.update_of_ne b]
  obtain ⟨F, F2, F3, FS⟩ : ∃ F : ∀ v : AutomorphicTensorProduct.Pl k, YL v n → ℂ, F v₂ = F₂ ∧ F v₃ = F₃ ∧ ∀ v ∈ S, F v = lift (g₀ v) := by
    refine ⟨Function.update (Function.update (fun v => lift (g₀ v)) v₂ F₂) v₃ F₃, ?_, ?_, fun v hv => ?_⟩
    · rw [Function.update_of_ne n32.symm, Function.update_self]
    · rw [Function.update_self]
    · have a : v ≠ v₃ := fun e => s3 (e ▸ hv)
      have b : v ≠ v₂ := fun e => s2 (e ▸ hv)
      rw [Function.update_of_ne a, Function.update_of_ne b]
  obtain ⟨S', hS'⟩ : ∃ S', S' = S ∪ {v₂, v₃} := ⟨_, rfl⟩
  have mS' : ∀ v, v ∈ S' ↔ v ∈ S ∨ v = v₂ ∨ v = v₃ := fun v => by
    rw [hS']; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hsp' : ∀ v ∈ S', SplitIn h v := fun v hv => by
    rcases (mS' v).1 hv with a | rfl | rfl
    · exact hsp v a
    · exact sp₂
    · exact sp₃
  have hRed : ∀ v ∈ S', IsLocalReduction D.C (F v) (g v) := fun v hv => by
    rcases (mS' v).1 hv with a | rfl | rfl
    · rw [FS v a, gS v a]
      obtain ⟨-, b, c, -⟩ := hg v a
      exact hLi k D.C v n (g₀ v) b.1 c
    · rw [F2, g2]; exact rd₂
    · rw [F3, g3]; exact rd₃
  have hTop : GlobalIdentityWithComponentsAt D.C S' F v₂ v₃ t₂ t₃ := by
    refine ⟨(mS' _).2 (.inr (.inl rfl)), (mS' _).2 (.inr (.inr rfl)), by rw [F2]; exact eq₂, by rw [F3]; exact eq₃,
      fun T μ h2 h3 hsub hF hμ => ?_⟩
    obtain ⟨Dm, hD⟩ := RankinSelbergTheory.L2.exists_FD (K := k) (n := n) 0 μ
    have hTF : ∀ v ∈ S, T.F v = lift (g₀ v) := fun v hv => (hF v ((mS' v).2 (.inl hv))).trans (FS v hv)
    have mono : ∀ v ∈ S, Mono D.C (T.F v) ∧ Mono D.C.dual (Fdv (T.F v)) := fun v hv => by
      rw [hTF v hv]; exact G2 v (η v) (g₀ v) (hg v hv).1
    have sub : S ⊆ T.S' := fun v hv => hsub ((mS' v).2 (.inl hv))
    refine G3 T S η g₀ μ Dm ⟨u, huS⟩ sub (fun v hv => ⟨hR v hv, (hg v hv).1, hTF v hv⟩) hμ hD hV ?_
    refine hyp286 k hBase D n T μ Dm hn (hSig.trans sub) (by rw [h2]; exact fun e => s2 (hSig e))
      (by rw [h3]; exact fun e => s3 (hSig e)) (fun v hv => mono v (hSig hv)) ⟨u, sub huS, huD, ?_, ?_, mono u huS⟩ hμ hD
    · rw [h2]; exact fun e => s2 (e ▸ huS)
    · rw [h3]; exact fun e => s3 (e ▸ huS)
  have hE : ∀ v, ∃ E' : Fin n → AutomorphicTensorProduct.Pl L, v ∈ S' → ∃ e : Fin n ≃ ov h v, E' = fun i => (e i).1 := by
    intro v
    obtain ⟨e₀⟩ := T2 u (hsp u huS)
    by_cases hv : v ∈ S'
    · obtain ⟨e⟩ := T2 v (hsp' v hv)
      exact ⟨fun i => (e i).1, fun _ => ⟨e, rfl⟩⟩
    · exact ⟨fun i => (e₀ i).1, fun c => absurd c hv⟩
  choose E hE using hE
  choose e he using hE
  have hEm : ∀ v ∈ S', ∀ i, E v i ∈ ov h v := fun v hv i => by rw [he v hv]; exact (e v hv i).2
  have hEi : ∀ v ∈ S', Function.Injective (E v) := fun v hv a b c => by
    rw [he v hv] at c; exact (e v hv).injective (Subtype.ext c)
  have hEs : ∀ v ∈ S', ∀ w ∈ ov h v, ∃ i, E v i = w := fun v hv w hw =>
    ⟨(e v hv).symm ⟨w, hw⟩, by rw [he v hv]; simp⟩
  obtain ⟨O, OS, OR⟩ : ∃ O : ∀ v : AutomorphicTensorProduct.Pl k, Set (Fin n → Fv k v), (∀ v ∈ S, O v = O₀ v) ∧
      ∀ v, v ∉ S → O v = {l | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1} :=
    ⟨fun v => if v ∈ S then O₀ v else {l | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1}, fun v hv => if_pos hv, fun v hv => if_neg hv⟩
  obtain ⟨θ, γ, irr, ev0, det0, hmem⟩ := T3 S' (fun v => e v.1 v.2) O ⟨u, (mS' u).2 (.inl huS)⟩ (fun v hv => by
    refine ⟨hsp' v hv, ?_⟩
    by_cases c : v ∈ S
    · rw [OS v c]
      obtain ⟨-, -, -, a, b, d⟩ := hg v c
      exact ⟨a, b, fun l hl => (d l hl).1⟩
    · rw [OR v c]
      exact ⟨inj_open, inj_ne v, fun l hl => hl.1⟩)
  obtain ⟨Fm⟩ := hFr k L h n θ.val γ hnn.symm irr ev0
  obtain ⟨Φ₀, hLoc, hP0, hW⟩ := hGl k L h n θ.val γ Fm D.C C' S' F g v₂ v₃ t₂ t₃ hn0 irr det0 hN hRed hTop
  obtain ⟨l, hl⟩ : ∃ l : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → Fv k v, ∀ v, l v = fun i =>
      (nP h v (E v i) (Units.map (algebraMap L (Fv L (E v i))).toMonoidHom θ)).val := ⟨_, fun _ => rfl⟩
  have hlm : ∀ v ∈ S', l v ∈ O v := fun v hv => by
    rw [hl v, he v hv]; exact hmem ⟨v, hv⟩
  have hdia : ∀ v : AutomorphicTensorProduct.Pl k, ∃ (y : GLv (Fin n) v) (ρ : Fin n → (Fv k v)ˣ), v ∈ S' → ∀ a : IdeleGroup₃ L,
      act y (mk (gL v γ) (cv v (Fm.R.symm (ideleToAdele a))) (cv v (rv Fm.w₀))) =
        mk (diagonal (l v)) (fun i => (SplitPlaceNorm.IdeleCoordinatesOver h E v a i * ρ i).val) 1 := by
    intro v
    by_cases hv : v ∈ S'
    · obtain ⟨y, ρ, hd⟩ := Fm.existsLocalDiagonalisation v (e v hv) θ rfl
      refine ⟨y, ρ, fun _ a => ?_⟩
      rw [hl v]
      simp only [SplitPlaceNorm.IdeleCoordinatesOver]
      rw [he v hv]
      exact hd a
    · exact ⟨1, 1, fun c => absurd c hv⟩
  choose y ρ hP using hdia
  have hloc : ∀ v : AutomorphicTensorProduct.Pl k, ∃ (r : Fin n → (Fv k v)ˣ) (f : (Fin n → (Fv k v)ˣ) → ℂ) (Bv : Set (Fin n → (Fv k v)ˣ)), v ∈ S' →
      (∀ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ a : Fin n → (Fv k v)ˣ,
        (localOrbitalIntegral D.C μ (g v) (mk (diagonal (l v)) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
        ∀ u : Fin n → (Fv k v)ˣ, (∀ i, ‖(u i).val‖ = 1) →
          localOrbitalIntegral D.C μ (g v) (mk (diagonal (l v)) (fun i => (r i * u i).val) 1) = c * f u) ∧
      IsOpen Bv ∧ 1 ∈ Bv ∧ (v ∈ S → f = (fun u => ∏ i, (η v (u i) : ℂ)) ∧ Bv = Set.univ) ∧
      (v ∉ S → f = (fun u => if u ∈ Bv then 1 else 0) ∧ ∀ u ∈ Bv, ∀ i j, ‖(u i).val‖ = 1 ∧ ‖(u i).val - (u j).val‖ < 1) := by
    intro v
    by_cases hv : v ∈ S'
    swap
    · exact ⟨1, 0, ∅, fun c => absurd c hv⟩
    by_cases c : v ∈ S
    · have hlO : l v ∈ O₀ v := OS v c ▸ hlm v hv
      obtain ⟨-, -, -, -, -, d⟩ := hg v c
      obtain ⟨-, r, hr⟩ := d (l v) hlO
      refine ⟨r, fun u => ∏ i, (η v (u i) : ℂ), Set.univ, fun _ => ⟨fun μ hμ => ?_, isOpen_univ, trivial,
        fun _ => ⟨rfl, rfl⟩, fun nn => absurd c nn⟩⟩
      obtain ⟨c', c0, hc⟩ := hr μ hμ
      refine ⟨c', c0, fun a => ?_⟩
      rw [gS v c]
      exact localOrbitalIntegral_diagonal_eq_prod_char hc a
    · have hlo : l v ∈ {l : Fin n → Fv k v | Function.Injective l ∧ ∀ i, ‖l i - 1‖ < 1} := OR v c ▸ hlm v hv
      have lw : Low D.C (g v) (l v) := by
        rcases (mS' v).1 hv with a | a | a
        · exact absurd a c
        · subst a; rw [g2]; exact lw₂ true _ hlo.1 hlo.2
        · subst a; rw [g3]; exact lw₃ false _ hlo.1 hlo.2
      obtain ⟨r, Bv, a, b, d, f⟩ := low_data lw
      exact ⟨r, fun u => if u ∈ Bv then 1 else 0, Bv, fun _ => ⟨a, b, d, fun nn => absurd nn c, fun _ => ⟨rfl, f⟩⟩⟩
  choose r f Bs hloc using hloc
  obtain ⟨a₀, hsup, hK⟩ := core D.C C' S' E hEm hEi hEs hsp' g l
    (fun v a => mk (gL v γ) (cv v (Fm.R.symm (ideleToAdele a))) (cv v (rv Fm.w₀))) y ρ r f (fun v hv a => hP v hv a)
    (fun v hv => (hloc v hv).1) Φ₀ (fun m μ hm hμ => hW m μ hm hμ)
  have tm : ∀ v : AutomorphicTensorProduct.Pl k, _ := fun v => tame_ex (k := k) v
  choose ζ c1 c2 c3 c4 using tm
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl L → ℤ, ∀ v w, dd v w = if w = E v i₀ then 1 - (n : ℤ) else 1 := ⟨_, fun _ _ => rfl⟩
  have dd1 : ∀ v ∈ S', ∀ i, dd v (E v i) = dE i₀ i := fun v hv i => by
    rw [hdd, dE]
    by_cases c : i = i₀
    · rw [if_pos (congrArg _ c), if_pos c]
    · rw [if_neg fun e => c (hEi v hv e), if_neg c]; simp
  have dd2 : ∀ v w, dd v w = 1 ∨ dd v w = 1 - n := fun v w => by
    rw [hdd]; split_ifs <;> simp
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = localCharacterFamily₂ h S η ζ dd := ⟨_, rfl⟩
  have xS : ∀ v, v ∈ S → ∀ w ∈ ov h v, ξ w = cN h w (η v) := fun v c w hw => by rw [hξ]; exact xi_S c hw
  have xR : ∀ v, v ∉ S → ∀ w ∈ ov h v, ξ w = cN (v := v) h w (ζ v ^ dd v w) := fun v c w hw => by rw [hξ]; exact xi_R c hw
  have hRam : ∀ w ∈ ovS h S', Ram (ξ w) := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
    by_cases c : v ∈ S
    · rw [xS v c w hwv]
      exact ramified_comp_norm_of_split (hsp' v hv) hwv (hR v c)
    · rw [xR v c w hwv]
      have hq : (n : ℝ) + 1 < SymplecticTransfer.qv v := by
        rcases (mS' v).1 hv with a | a | a
        · exact absurd a c
        · rw [a]; exact q₂
        · rw [a]; exact q₃
      exact ramified_comp_norm_of_split (hsp' v hv) hwv (ramified_zpow_of_exists_ne_one (c1 v) (c2 v) (exists_unit_zpow_ne_one (c4 v) hn hq (dd2 v w)))
  have hBo : ∀ v ∈ S', IsOpen (Bs v) := fun v hv => (hloc v hv).2.1
  have hB1 : ∀ v ∈ S', 1 ∈ Bs v := fun v hv => (hloc v hv).2.2.1
  have hNz1 : NzM C' (ovS h S') Φ₀ a₀ (fun u => ∏ w ∈ ovS h S', ((ξ w (cu w u))⁻¹ : ℂˣ)) := by
    refine nzm C' S' E hEm hEi hEs hsp' f Φ₀ a₀ hK _ (fun w x => (((ξ w x)⁻¹ : ℂˣ) : ℂ)) (fun u => rfl) Bs hBo hB1 ?_
    intro v hv x hx
    by_cases c : v ∈ S
    · obtain ⟨hf, hB⟩ := (hloc v hv).2.2.2.1 c
      rw [hf, hB, if_pos (Set.mem_univ _)]
      beta_reduce
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [xS v c _ (hEm v hv i)]
      exact Units.mul_inv _
    · obtain ⟨hf, hB⟩ := (hloc v hv).2.2.2.2 c
      rw [hf]
      beta_reduce
      by_cases b : (fun i => nP h v (E v i) (x i)) ∈ Bs v
      · rw [if_pos b, one_mul]
        have e1 : ∀ i, ξ (E v i) (x i) = ζ v (nP h v (E v i) (x i)) ^ dE i₀ i := fun i => by
          rw [xR v c _ (hEm v hv i), ← dd1 v hv i]
          rfl
        have e2 : ∏ i, ξ (E v i) (x i) = 1 := by
          simp only [e1]
          exact SplitPlaceNorm.triv (c3 v) i₀ (hB _ b)
        have e3 : ∏ i, (ξ (E v i) (x i))⁻¹ = 1 := by rw [Finset.prod_inv_distrib, e2, inv_one]
        have := congrArg (Units.coeHom ℂ) e3
        rw [map_prod, map_one] at this
        exact this
      · rw [if_neg b, zero_mul]
  have hP1C := hTR L C' (ovS h S') Φ₀ hLoc hP0
  obtain ⟨c, c0, hc⟩ := hPR L C' (ovS h S') Φ₀ a₀ ξ hLoc hP0 hRam hNz1
  refine ⟨{v₂, v₃}, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun v hv hb => ?_
    rcases Finset.mem_insert.1 hv with a | a
    · exact nv₂ (a ▸ hb)
    · rw [Finset.mem_singleton] at a
      exact nv₃ (a ▸ Finset.mem_insert_of_mem hb)
  · rw [← hS']
    exact ⟨ξ, c, fun v hv w hw => xS v hv w hw, hRam, c0, hc⟩
  · intro ξ' ν hC hUH hOpp hUnr
    have hNz2 : NzM C' (ovS h S') Φ₀ a₀ (fun u => ν.χ u) := by
      refine nzm C' S' E hEm hEi hEs hsp' f Φ₀ a₀ hK _ (fun w x => (ν.χ (localIdeleEmbedding₂ w x) : ℂ)) (fun u => ?_) Bs hBo hB1 ?_
      · rw [chi_IS ν.χ u.2]
        exact map_prod (Units.coeHom ℂ) _ _
      intro v hv x hx
      by_cases c : v ∈ S
      · obtain ⟨hf, hB⟩ := (hloc v hv).2.2.2.1 c
        rw [hf, hB, if_pos (Set.mem_univ _)]
        beta_reduce
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        have m : E v i ∈ ovS h S := Finset.mem_biUnion.2 ⟨v, c, hEm v hv i⟩
        have o := hOpp _ m (x i) (hx i)
        rw [hC v c _ (hEm v hv i)] at o
        have := congrArg Units.val o
        rw [Units.val_mul, Units.val_one, mul_comm] at this
        exact this
      · obtain ⟨hf, -⟩ := (hloc v hv).2.2.2.2 c
        have vR : v ∈ ({v₂, v₃} : Finset (AutomorphicTensorProduct.Pl k)) := by
          rcases (mS' v).1 hv with a | a | a
          · exact absurd a c
          · exact Finset.mem_insert.2 (.inl a)
          · exact Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 a))
        have e1 : ∏ i, (ν.χ (localIdeleEmbedding₂ (E v i) (x i)) : ℂ) = 1 := Finset.prod_eq_one fun i _ => by
          have m : E v i ∈ ovS h {v₂, v₃} := Finset.mem_biUnion.2 ⟨v, vR, hEm v hv i⟩
          have := hUnr _ m (x i) (hx i)
          rw [Hecke.loc_apply] at this
          rw [this, Units.val_one]
        rw [e1, mul_one, hf]
    obtain ⟨Φ, hA, hPu, hSch, hZ⟩ := hLO L C' (ovS h S') Φ₀ a₀ ν hLoc hUH hsup hNz2
    exact ⟨Φ₀ * Φ, hSch, hP1C Φ hA hPu, hZ⟩

end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}

theorem t2 : T2Space (GLv (Fin k) v) := (SymplecticTransfer.gl_closedEmb (ι := Fin k) (A := Fv K v)).isEmbedding.t2Space
attribute [local instance] t2
theorem t2z : T2Space (GLv (Fin k) v × (Fin k → Fv K v) × (Fin k → Fv K v)) := inferInstance
attribute [local instance] t2z
abbrev InvertibleMatrixRowColumn (v : Pl K) (k : ℕ) : Type := GLv (Fin k) v × (Fin k → Fv K v) × (Fin k → Fv K v)
theorem cval : Continuous fun g : GLv (Fin k) v => g.val := Units.continuous_val
def InvertibleTripleInclusion (z : InvertibleMatrixRowColumn v k) : X (Fv K v) k := mk z.1.val z.2.1 z.2.2
theorem continuous_invertibleTripleInclusion : Continuous (InvertibleTripleInclusion (v := v) (k := k)) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact (continuous_apply_apply a b).comp (cval.comp continuous_fst)
  · exact (continuous_apply a).comp continuous_snd.fst
  · exact (continuous_apply a).comp continuous_snd.snd
theorem continuous_matrixPart₂ : Continuous (mt : X (Fv K v) k → Matrix (Fin k) (Fin k) (Fv K v)) :=
  continuous_matrix fun a b => continuous_apply _
theorem c_rw : Continuous (rw : X (Fv K v) k → Fin k → Fv K v) := continuous_pi fun a => continuous_apply _
theorem c_cl : Continuous (cl : X (Fv K v) k → Fin k → Fv K v) := continuous_pi fun a => continuous_apply _
abbrev InvertibleMatrixLocus (v : Pl K) (k : ℕ) : Type := {p : X (Fv K v) k // (mt p).det ≠ 0}
def sg (p : InvertibleMatrixLocus v k) : InvertibleMatrixRowColumn v k := (GeneralLinearGroup.mkOfDetNeZero _ p.2, rw p.1, cl p.1)
theorem continuous_auxiliaryLocalMap : Continuous (sg (v := v) (k := k)) := by
  refine Continuous.prodMk (Units.continuous_iff.2 ⟨?_, ?_⟩) ((c_rw.comp continuous_subtype_val).prodMk (c_cl.comp continuous_subtype_val))
  · exact continuous_matrixPart₂.comp continuous_subtype_val
  · have e : (fun p : InvertibleMatrixLocus v k => ((GeneralLinearGroup.mkOfDetNeZero _ p.2)⁻¹ : GLv (Fin k) v).val) =
        fun p => ((mt p.1).det)⁻¹ • (mt p.1).adjugate := funext fun p => by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    show Continuous (fun p : InvertibleMatrixLocus v k => ((GeneralLinearGroup.mkOfDetNeZero _ p.2)⁻¹ : GLv (Fin k) v).val)
    rw [e]
    have c : Continuous fun p : InvertibleMatrixLocus v k => mt p.1 := continuous_matrixPart₂.comp continuous_subtype_val
    exact (Continuous.inv₀ c.matrix_det fun p => p.2).smul c.matrix_adjugate
theorem Jz_sg_eq_fst (p : InvertibleMatrixLocus v k) : InvertibleTripleInclusion (sg p) = p.1 := by
  funext i
  rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem sg_Jz_eq_self (z : InvertibleMatrixRowColumn v k) (h) : sg ⟨InvertibleTripleInclusion z, h⟩ = z :=
  Prod.ext (Units.ext rfl) (Prod.ext rfl rfl)
def xt (h : InvertibleMatrixRowColumn v k → ℂ) (p : X (Fv K v) k) : ℂ := if d : (mt p).det ≠ 0 then h (sg ⟨p, d⟩) else 0
theorem LCC_xt_of_LCC {h : InvertibleMatrixRowColumn v k → ℂ} (lz : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (xt h) := by
  have Jc : IsCompact (InvertibleTripleInclusion '' tsupport h) := lz.2.isCompact.image continuous_invertibleTripleInclusion
  have zero : ∀ p ∉ InvertibleTripleInclusion '' tsupport h, xt h p = 0 := fun p hp => by
    by_cases d : (mt p).det ≠ 0
    · rw [xt, dif_pos d]
      refine image_eq_zero_of_notMem_tsupport fun m => hp ⟨_, m, Jz_sg_eq_fst ⟨p, d⟩⟩
    · rw [xt, dif_neg d]
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, HasCompactSupport.intro Jc zero⟩
  by_cases d : (mt p).det ≠ 0
  · have o : IsOpen {p : X (Fv K v) k | (mt p).det ≠ 0} :=
      isOpen_ne_fun (Continuous.matrix_det continuous_matrixPart₂) continuous_const
    have l := (lz.1.comp_continuous continuous_auxiliaryLocalMap).eventually_eq (⟨p, d⟩ : InvertibleMatrixLocus v k)
    have : ∀ᶠ q in 𝓝 p, ∃ h' : (mt q).det ≠ 0, h (sg ⟨q, h'⟩) = h (sg ⟨p, d⟩) := by
      rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨p, d⟩ : InvertibleMatrixLocus v k), eventually_map]
      filter_upwards [l] with q hq
      exact ⟨q.2, hq⟩
    filter_upwards [this] with q ⟨hq, e⟩
    rw [xt, dif_pos hq, e, xt, dif_pos d]
  · have : p ∉ InvertibleTripleInclusion '' tsupport h := by
      rintro ⟨z, -, rfl⟩
      exact d (GeneralLinearGroup.det z.1).ne_zero
    filter_upwards [Jc.isClosed.isOpen_compl.mem_nhds this] with q hq
    rw [zero q hq, zero p this]
theorem locallyConstantCompactSupport_restrict_invertible {g : X (Fv K v) k → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (h0 : ∀ p, g p ≠ 0 → (mt p).det ≠ 0) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g ∘ InvertibleTripleInclusion (v := v) (k := k)) := by
  refine ⟨hg.1.comp_continuous continuous_invertibleTripleInclusion, ?_⟩
  have cl' : IsClosed (Function.support g) := hg.1.isClopen_fiber 0 |>.compl.isClosed |> fun h => by
    simpa [Function.support, Set.compl_ofPred] using h
  have ts : tsupport g = Function.support g := cl'.closure_eq
  have cS : IsCompact (Function.support g) := ts ▸ hg.2.isCompact
  let S : Set (InvertibleMatrixLocus v k) := Subtype.val ⁻¹' Function.support g
  have hS : IsCompact S := by
    rw [Subtype.isCompact_iff]
    convert cS using 1
    ext p
    simp only [S, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h => h.1, fun h => ⟨h, h0 p h⟩⟩
  refine HasCompactSupport.intro (hS.image continuous_auxiliaryLocalMap) fun z hz => ?_
  by_contra c
  have d := h0 _ c
  exact hz ⟨⟨InvertibleTripleInclusion z, d⟩, c, sg_Jz_eq_self z d⟩
theorem locallyConstantCompactSupport_prod_mul {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {f : A → ℂ} {g : B → ℂ}
    (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : A × B => f p.1 * g p.2 := by
  refine ⟨(hf.1.comp_continuous continuous_fst).mul (hg.1.comp_continuous continuous_snd),
    HasCompactSupport.intro (hf.2.isCompact.prod hg.2.isCompact) fun p hp => ?_⟩
  by_contra c
  exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul c), subset_tsupport _ (right_ne_zero_of_mul c)⟩
theorem locallyConstantCompactSupport_indicator_clopen {A : Type} [TopologicalSpace A] [T2Space A] {C : Set A} (h : IsClopen C) (c : IsCompact C) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun x => if x ∈ C then (1 : ℂ) else 0) := by
  refine ⟨?_, HasCompactSupport.intro c fun x hx => if_neg hx⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases m : x ∈ C
  · filter_upwards [h.isOpen.mem_nhds m] with y hy
    simp [m, hy]
  · filter_upwards [h.compl.isOpen.mem_nhds m] with y hy
    simp [m, show y ∉ C from hy]
def oB (v : Pl K) (k : ℕ) (x : Fin k → Fv K v) : ℂ := if ‖x‖ ≤ 1 then 1 else 0
theorem ball_eq : {x : Fin k → Fv K v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => {y : Fv K v | ‖y‖ ≤ 1} := by
  ext x
  simp [pi_norm_le_iff_of_nonneg]
theorem oB_LCC : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (oB v k) := by
  have c : IsCompact {x : Fin k → Fv K v | ‖x‖ ≤ 1} := by
    rw [ball_eq]; exact isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v
  have o : IsOpen {x : Fin k → Fv K v | ‖x‖ ≤ 1} := by
    rw [ball_eq]; exact isOpen_set_pi Set.finite_univ fun _ _ => SymplecticTransfer.isOpen_int v
  exact locallyConstantCompactSupport_indicator_clopen (C := {x : Fin k → Fv K v | ‖x‖ ≤ 1}) ⟨c.isClosed, o⟩ c
def Tm : (InvertibleMatrixRowColumn v k × GLv (Fin k) v) ≃ₜ YL v k where
  toFun q := (q.1.1 * q.2, q.2, q.1.2.1, (q.2⁻¹).val *ᵥ q.1.2.2)
  invFun x := ((x.1 * x.2.1⁻¹, x.2.2.1, x.2.1.val *ᵥ x.2.2.2), x.2.1)
  left_inv q := by
    refine Prod.ext (Prod.ext (by simp) (Prod.ext rfl ?_)) rfl
    simp only [mulVec_mulVec]
    rw [← Units.val_mul]; simp
  right_inv x := by
    refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl ?_))
    simp only [mulVec_mulVec]
    rw [← Units.val_mul]; simp
  continuous_toFun := by
    have c : Continuous fun q : InvertibleMatrixRowColumn v k × GLv (Fin k) v => (q.2⁻¹).val := cval.comp (continuous_inv.comp continuous_snd)
    have := c.matrix_mulVec (continuous_snd.comp (continuous_snd.comp continuous_fst))
    exact ((continuous_fst.fst.mul continuous_snd)).prodMk (continuous_snd.prodMk ((continuous_fst.snd.fst).prodMk this))
  continuous_invFun := by
    have c : Continuous fun x : YL v k => x.2.1.val := cval.comp continuous_snd.fst
    have d := c.matrix_mulVec (continuous_snd.snd.snd)
    exact ((continuous_fst.mul (continuous_inv.comp continuous_snd.fst)).prodMk (continuous_snd.snd.fst.prodMk d)).prodMk continuous_snd.fst
theorem lgB [m : MeasurableSpace (GLv (Fin k) v)] [b : BorelSpace (GLv (Fin k) v)] : SimpleTraceFormula.LG (GLv (Fin k) v) := by
  obtain rfl := b.measurable_eq
  exact (SimpleTraceFormula.soft K k).hasCompactOpenSubgroupBasis_local v
theorem uhB [m : MeasurableSpace (GLv (Fin k) v)] [b : BorelSpace (GLv (Fin k) v)] (μ : Measure (GLv (Fin k) v))
    (h : μ.IsHaarMeasure) : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := by
  obtain rfl := b.measurable_eq
  exact (SimpleTraceFormula.soft K k).localHaarTwoSided v μ h
theorem locallyConstantCompactSupport_comp_inv {f : GLv (Fin k) v → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun a => f a⁻¹ :=
  ⟨h.1.comp_continuous continuous_inv, h.2.comp_homeomorph (Homeomorph.inv _)⟩
theorem locConstCompact_f_zero (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (t.f 0) := by
  let _ : MeasurableSpace (GLv (Fin k) v) := borel _
  have : SimpleTraceFormula.LG (GLv (Fin k) v) := (SimpleTraceFormula.soft K k).hasCompactOpenSubgroupBasis_local v
  exact t.ty.testFunction_locallyConstant_compactSupport 0
theorem locallyConstantCompactSupport_lift {g : X (Fv K v) k → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (h0 : ∀ p, g p ≠ 0 → (mt p).det ≠ 0) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (lift g) := by
  have l := locallyConstantCompactSupport_prod_mul (locallyConstantCompactSupport_restrict_invertible hg h0) (locallyConstantCompactSupport_indicator_clopen (C := (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v))) ⟨SymplecticTransfer.integralGLSubgroup_compact.isClosed, SymplecticTransfer.integralGLSubgroup_open⟩ SymplecticTransfer.integralGLSubgroup_compact)
  have l2 : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ((fun p : InvertibleMatrixRowColumn v k × GLv (Fin k) v => (g ∘ InvertibleTripleInclusion) p.1 * if p.2 ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v)) then (1 : ℂ) else 0) ∘ Tm.symm) :=
    ⟨l.1.comp_continuous Tm.symm.continuous, l.2.comp_homeomorph Tm.symm⟩
  convert l2 using 1
  funext x
  by_cases m : x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
  · simp [lift, m, Tm, InvertibleTripleInclusion]
  · simp [lift, m, Tm]
theorem int_vec {M : Matrix (Fin k) (Fin k) (Fv K v)} (h : SymplecticTransfer.IsIntegralMatrix₃ v M) {y : Fin k → Fv K v} (hy : ‖y‖ ≤ 1) : ‖M *ᵥ y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  show ‖∑ j, M i j * y j‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h i j) (norm_nonneg _) ((norm_le_pi_norm _ j).trans hy)
theorem oB_mulVec_of_mem_integral {B : GLv (Fin k) v} (h : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (y : Fin k → Fv K v) : oB v k (B.val *ᵥ y) = oB v k y := by
  have a := SymplecticTransfer.mem_integralGLSubgroup.1 h
  have e : (B⁻¹).val *ᵥ (B.val *ᵥ y) = y := by rw [mulVec_mulVec, ← Units.val_mul]; simp
  have : ‖B.val *ᵥ y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := ⟨fun c => e ▸ int_vec a.2 c, int_vec a.1⟩
  simp only [oB, this]
theorem wt_K (C : UnitaryIdeleCharacterPair K) {B : GLv (Fin k) v} (h : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) :
    (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ = 1 := by
  have n1 := SymplecticTransfer.norm_det_integralGLSubgroup h
  have := (C.unr v (GeneralLinearGroup.det B) (by simpa using n1)).2
  simp [this, n1]
theorem real_ne [MeasurableSpace (GLv (Fin k) v)] [BorelSpace (GLv (Fin k) v)] (μ : Measure (GLv (Fin k) v)) (hμ : μ.IsHaarMeasure)
    {H : Subgroup (GLv (Fin k) v)} (ho : IsOpen (H : Set (GLv (Fin k) v))) (hc : IsCompact (H : Set (GLv (Fin k) v))) : μ.real H ≠ 0 := by
  have := lgB (v := v) (k := k)
  exact (ENNReal.toReal_pos (ho.measure_pos μ ⟨1, one_mem _⟩).ne' hc.measure_lt_top.ne).ne'
theorem liftL0 : LocalLiftExists := by
  intro K _ _ C v n g hg h0
  refine ⟨locallyConstantCompactSupport_lift hg h0, hg, h0, ?_⟩
  intro _ _ μ hμ
  have := lgB (v := v) (k := n)
  refine ⟨(μ.real (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)) : ℂ), Complex.ofReal_ne_zero.2 (real_ne μ hμ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact), fun a x y => ?_⟩
  have e : ∀ B : GLv (Fin n) v, lift g (a * B, B, x, (B⁻¹).val *ᵥ y) * (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ =
      (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun _ => g (mk a.val x y)) B := fun B => by
    by_cases m : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
    · rw [Set.indicator_of_mem (show B ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from m), wt_K C m, mul_one]
      have e1 : B.val *ᵥ ((B⁻¹).val *ᵥ y) = y := by rw [mulVec_mulVec, ← Units.val_mul]; simp
      simp [lift, m]
    · rw [Set.indicator_of_notMem (show B ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from m)]
      simp [lift, m]
  simp only [e]
  rw [integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet, Complex.real_smul]
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
attribute [local instance] t2 t2z

theorem orbitalTestFunction_mk (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (b : Bool) (a : GLv (Fin k) v) (x y : Fin k → Fv K v) :
    orbitalTestFunction t b (mk a.val x y) = t.f 0 (if b then a else a⁻¹) * (oB v k x * oB v k y) := by
  have d : (mt (mk a.val x y : X (Fv K v) k)).det ≠ 0 := (GeneralLinearGroup.det a).ne_zero
  have e : GeneralLinearGroup.mkOfDetNeZero (mt (mk a.val x y : X (Fv K v) k)) d = a := Units.ext rfl
  by_cases h1 : ‖x‖ ≤ 1 <;> by_cases h2 : ‖y‖ ≤ 1
  · have h : (mt (mk a.val x y : X (Fv K v) k)).det ≠ 0 ∧ ‖rw (mk a.val x y : X (Fv K v) k)‖ ≤ 1 ∧ ‖cl (mk a.val x y : X (Fv K v) k)‖ ≤ 1 := ⟨d, h1, h2⟩
    rw [orbitalTestFunction, dif_pos h, e]
    simp [oB, h1, h2]
  · have h : ¬ ((mt (mk a.val x y : X (Fv K v) k)).det ≠ 0 ∧ ‖rw (mk a.val x y : X (Fv K v) k)‖ ≤ 1 ∧ ‖cl (mk a.val x y : X (Fv K v) k)‖ ≤ 1) := fun c => h2 c.2.2
    rw [orbitalTestFunction, dif_neg h]
    simp [oB, h2]
  · have h : ¬ ((mt (mk a.val x y : X (Fv K v) k)).det ≠ 0 ∧ ‖rw (mk a.val x y : X (Fv K v) k)‖ ≤ 1 ∧ ‖cl (mk a.val x y : X (Fv K v) k)‖ ≤ 1) := fun c => h1 c.2.1
    rw [orbitalTestFunction, dif_neg h]
    simp [oB, h1]
  · have h : ¬ ((mt (mk a.val x y : X (Fv K v) k)).det ≠ 0 ∧ ‖rw (mk a.val x y : X (Fv K v) k)‖ ≤ 1 ∧ ‖cl (mk a.val x y : X (Fv K v) k)‖ ≤ 1) := fun c => h1 c.2.1
    rw [orbitalTestFunction, dif_neg h]
    simp [oB, h1]
theorem mk_eta (p : X (Fv K v) k) : (mk (mt p) (rw p) (cl p) : X (Fv K v) k) = p := by
  funext i
  rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem orbitalTestFunction_eq_xt (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (b : Bool) :
    orbitalTestFunction t b = xt fun z => t.f 0 (if b then z.1 else z.1⁻¹) * (oB v k z.2.1 * oB v k z.2.2) := by
  funext p
  by_cases d : (mt p).det ≠ 0
  · rw [xt, dif_pos d]
    have := orbitalTestFunction_mk t b (GeneralLinearGroup.mkOfDetNeZero _ d) (rw p) (cl p)
    rw [show (GeneralLinearGroup.mkOfDetNeZero _ d).val = mt p from rfl, mk_eta] at this
    exact this
  · rw [xt, dif_neg d, orbitalTestFunction, dif_neg fun c => d c.1]
theorem locConstCompact_gcu (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (b : Bool) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (orbitalTestFunction t b) := by
  rw [orbitalTestFunction_eq_xt]
  refine LCC_xt_of_LCC ?_
  have l : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun a : GLv (Fin k) v => t.f 0 (if b then a else a⁻¹) := by
    cases b
    · simpa using locallyConstantCompactSupport_comp_inv (locConstCompact_f_zero t)
    · simpa using locConstCompact_f_zero t
  exact locallyConstantCompactSupport_prod_mul l (locallyConstantCompactSupport_prod_mul oB_LCC oB_LCC)
theorem det_ne_zero_of_orbitalTestFunction_ne_zero (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (b : Bool) (p) : orbitalTestFunction t b p ≠ 0 → (mt p).det ≠ 0 := fun h c => h (by
  rw [orbitalTestFunction, dif_neg fun e => e.1 c])
abbrev SupercuspidalLevelSubgroup (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : Subgroup (GLv (Fin k) v) := t.ty.K
theorem isOpen_supercuspidalLevelSubgroup (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : IsOpen (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) := t.ty.K_open
theorem isCompact_supercuspidalLevelSubgroup (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : IsCompact (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) :=
  t.cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_supercuspidalLevelSubgroup t)) fun a h => h.1
theorem mem_integralGL_of_mem_Kp (t : SimpleTraceFormula.SimpleSupercuspidalType v k) {B : GLv (Fin k) v} (h : B ∈ SupercuspidalLevelSubgroup t) : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := t.le h.1
def oK (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (b : GLv (Fin k) v) : ℂ := if b ∈ (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) then 1 else 0
theorem oK_LCC (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (oK t) :=
  locallyConstantCompactSupport_indicator_clopen ⟨Subgroup.isClosed_of_isOpen _ (isOpen_supercuspidalLevelSubgroup t), isOpen_supercuspidalLevelSubgroup t⟩ (isCompact_supercuspidalLevelSubgroup t)
theorem apply_mul_of_mem_supercuspidalLevelSubgroup (t : SimpleTraceFormula.SimpleSupercuspidalType v k) {B : GLv (Fin k) v} (h : B ∈ SupercuspidalLevelSubgroup t) (a) : t.f 0 (a * B) = t.f 0 a := by
  have h1 : t.f 0 (a * B) = t.f 0 a * conj (t.χ B) := t.ty.f_r 0 h.1 a
  have e : t.χ B = 1 := h.2
  rw [h1, e]
  simp
def F1 (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (x : YL v k) : ℂ := t.f 0 x.1 * (oK t x.2.1 * (oB v k x.2.2.1 * oB v k x.2.2.2))
def F2 (t : SimpleTraceFormula.SimpleSupercuspidalType v k) (x : YL v k) : ℂ := oK t x.1 * (t.f 0 x.2.1 * (oB v k x.2.2.1 * oB v k x.2.2.2))
theorem locConstCompact_F1 (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F1 t) := locallyConstantCompactSupport_prod_mul (locConstCompact_f_zero t) (locallyConstantCompactSupport_prod_mul (oK_LCC t) (locallyConstantCompactSupport_prod_mul oB_LCC oB_LCC))
theorem locConstCompact_F2 (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F2 t) := locallyConstantCompactSupport_prod_mul (oK_LCC t) (locallyConstantCompactSupport_prod_mul (locConstCompact_f_zero t) (locallyConstantCompactSupport_prod_mul oB_LCC oB_LCC))
theorem F1_eq (t : SimpleTraceFormula.SimpleSupercuspidalType v k) {j} (h : j ∈ t.J) (a b x y) : F1 t (a * j, b, x, y) = conj (t.χ j) * F1 t (a, b, x, y) := by
  have := t.ty.f_r 0 h a
  simp only [F1]
  rw [show t.f 0 (a * j) = t.f 0 a * conj (t.χ j) from this]
  ring
theorem F2_eq (t : SimpleTraceFormula.SimpleSupercuspidalType v k) {j} (h : j ∈ t.J) (a b x y) : F2 t (a, b * j, x, y) = conj (t.χ j) * F2 t (a, b, x, y) := by
  have := t.ty.f_r 0 h b
  simp only [F2]
  rw [show t.f 0 (b * j) = t.f 0 b * conj (t.χ j) from this]
  ring
theorem isLocalReduction_orbitalTestFunction_true (C : UnitaryIdeleCharacterPair K) (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : IsLocalReduction C (F1 t) (orbitalTestFunction t true) := by
  refine ⟨locConstCompact_F1 t, locConstCompact_gcu t _, det_ne_zero_of_orbitalTestFunction_ne_zero t _, ?_⟩
  intro _ _ μ hμ
  have := lgB (v := v) (k := k)
  refine ⟨(μ.real (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) : ℂ), Complex.ofReal_ne_zero.2 (real_ne μ hμ (isOpen_supercuspidalLevelSubgroup t) (isCompact_supercuspidalLevelSubgroup t)), fun a x y => ?_⟩
  have e : ∀ B : GLv (Fin k) v, F1 t (a * B, B, x, (B⁻¹).val *ᵥ y) * (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ =
      (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)).indicator (fun _ => orbitalTestFunction t true (mk a.val x y)) B := fun B => by
    by_cases m : B ∈ SupercuspidalLevelSubgroup t
    · rw [Set.indicator_of_mem (show B ∈ (SupercuspidalLevelSubgroup t : Set _) from m), wt_K C (mem_integralGL_of_mem_Kp t m), mul_one, orbitalTestFunction_mk]
      simp only [F1, oK, if_true, apply_mul_of_mem_supercuspidalLevelSubgroup t m, oB_mulVec_of_mem_integral (inv_mem (mem_integralGL_of_mem_Kp t m))]
      simp [show B ∈ (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) from m]
    · rw [Set.indicator_of_notMem (show B ∉ (SupercuspidalLevelSubgroup t : Set _) from m)]
      simp [F1, oK, show B ∉ (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) from m]
  simp only [e]
  rw [integral_indicator_const _ (isOpen_supercuspidalLevelSubgroup t).measurableSet, Complex.real_smul]
theorem isLocalReduction_orbitalTestFunction_false (C : UnitaryIdeleCharacterPair K) (t : SimpleTraceFormula.SimpleSupercuspidalType v k) : IsLocalReduction C (F2 t) (orbitalTestFunction t false) := by
  refine ⟨locConstCompact_F2 t, locConstCompact_gcu t _, det_ne_zero_of_orbitalTestFunction_ne_zero t _, ?_⟩
  intro _ _ μ hμ
  have := lgB (v := v) (k := k)
  have := uhB μ hμ
  refine ⟨(μ.real (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) : ℂ), Complex.ofReal_ne_zero.2 (real_ne μ hμ (isOpen_supercuspidalLevelSubgroup t) (isCompact_supercuspidalLevelSubgroup t)), fun a x y => ?_⟩
  rw [← integral_mul_left_eq_self _ a⁻¹]
  have e : ∀ B : GLv (Fin k) v, F2 t (a * (a⁻¹ * B), a⁻¹ * B, x, ((a⁻¹ * B)⁻¹).val *ᵥ y) * (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det (a⁻¹ * B))) * √‖(a⁻¹ * B).val.det‖ : ℂ)⁻¹ =
      (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)).indicator (fun _ => orbitalTestFunction t false (mk a.val x y)) B := fun B => by
    by_cases m : B ∈ SupercuspidalLevelSubgroup t
    · rw [Set.indicator_of_mem (show B ∈ (SupercuspidalLevelSubgroup t : Set _) from m), orbitalTestFunction_mk]
      simp only [F2, oK, mul_inv_cancel_left]
      rw [if_pos (show B ∈ (SupercuspidalLevelSubgroup t : Set _) from m), apply_mul_of_mem_supercuspidalLevelSubgroup t m, one_mul]
      by_cases hJ : a⁻¹ ∈ t.J
      · have hk : a⁻¹ * B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := mul_mem (t.le hJ) (mem_integralGL_of_mem_Kp t m)
        have ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := by simpa using inv_mem (t.le hJ)
        have e1 : ((a⁻¹ * B)⁻¹).val *ᵥ y = (B⁻¹).val *ᵥ (a.val *ᵥ y) := by
          rw [mulVec_mulVec, ← Units.val_mul]; simp
        rw [wt_K C hk, mul_one, e1, oB_mulVec_of_mem_integral (inv_mem (mem_integralGL_of_mem_Kp t m)), oB_mulVec_of_mem_integral ha]
        simp
      · have : t.f 0 a⁻¹ = 0 := by
          simp [SimpleTraceFormula.SimpleSupercuspidalType.f, hJ]
        simp [this]
    · rw [Set.indicator_of_notMem (show B ∉ (SupercuspidalLevelSubgroup t : Set _) from m)]
      simp [F2, oK, show B ∉ (SupercuspidalLevelSubgroup t : Set (GLv (Fin k) v)) from m]
  simp only [e]
  rw [integral_indicator_const _ (isOpen_supercuspidalLevelSubgroup t).measurableSet, Complex.real_smul]
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
attribute [local instance] t2 t2z

def LocalIntegerSubring₃ (v : Pl K) : Subring (Fv K v) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} h h' := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ h (norm_nonneg _) h'
  one_mem' := by simp
  add_mem' h h' := SymplecticTransfer.norm_add_le_of_le_local h h'
  zero_mem' := by simp
  neg_mem' {a} h := by simpa using h
theorem mem_localIntegerSubring_iff_norm_le_one {x : Fv K v} : x ∈ LocalIntegerSubring₃ v ↔ ‖x‖ ≤ 1 := Iff.rfl
abbrev LocalIntegerPolynomial (v : Pl K) := Polynomial (LocalIntegerSubring₃ v)
variable {n : ℕ} {l : Fin n → Fv K v}
def ShiftedVandermonde (l : Fin n → Fv K v) : Matrix (Fin n) (Fin n) (Fv K v) := of fun i j => (l j - 1) ^ (i : ℕ)
theorem det_Vd_ne_zero (hi : Function.Injective l) : (ShiftedVandermonde l).det ≠ 0 := by
  have : ShiftedVandermonde l = (vandermonde fun j => l j - 1)ᵀ := by ext i j; simp [ShiftedVandermonde, vandermonde_apply]
  rw [this, det_transpose]
  exact det_vandermonde_ne_zero_iff.2 fun a b h => hi (by simpa using h)
theorem isUnit_det_Vd (hi : Function.Injective l) : IsUnit (ShiftedVandermonde l).det := isUnit_iff_ne_zero.2 (det_Vd_ne_zero hi)
theorem vecMul_vandermonde_apply (p : Fin n → Fv K v) (j) : (p ᵥ* ShiftedVandermonde l) j = ∑ i, p i * (l j - 1) ^ (i : ℕ) := rfl
theorem pol_of (p : Fin n → Fv K v) (hp : ∀ i, ‖p i‖ ≤ 1) : ∃ P : LocalIntegerPolynomial v, ∀ j, (p ᵥ* ShiftedVandermonde l) j = Polynomial.aeval (l j - 1) P := by
  refine ⟨∑ i, Polynomial.C (⟨p i, hp i⟩ : LocalIntegerSubring₃ v) * Polynomial.X ^ (i : ℕ), fun j => ?_⟩
  rw [vecMul_vandermonde_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  rfl
theorem of_pol (hn : 0 < n) (hl : ∀ i, ‖l i - 1‖ < 1) (P : LocalIntegerPolynomial v) :
    ∃ p : Fin n → Fv K v, (∀ i, ‖p i‖ ≤ 1) ∧ ∀ j, (p ᵥ* ShiftedVandermonde l) j = Polynomial.aeval (l j - 1) P := by
  let lo : Fin n → LocalIntegerSubring₃ v := fun i => ⟨l i - 1, (hl i).le⟩
  let Q : LocalIntegerPolynomial v := ∏ i, (Polynomial.X - Polynomial.C (lo i))
  have qm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have qd : Q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have q1 : Q ≠ 1 := fun c => by rw [c, Polynomial.natDegree_one] at qd; omega
  have rd : (P %ₘ Q).natDegree < n := qd ▸ Polynomial.natDegree_modByMonic_lt P qm q1
  refine ⟨fun i => ((P %ₘ Q).coeff i : LocalIntegerSubring₃ v), fun i => ((P %ₘ Q).coeff i).2, fun j => ?_⟩
  have q0 : Polynomial.aeval (l j - 1) Q = 0 := by
    have e : (l j - 1 : Fv K v) = algebraMap (LocalIntegerSubring₃ v) (Fv K v) (lo j) := rfl
    rw [e, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp), map_zero]
  have e2 : Polynomial.aeval (l j - 1) P = Polynomial.aeval (l j - 1) (P %ₘ Q) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div P Q]
    rw [map_add, map_mul, q0, zero_mul, add_zero]
  rw [e2, Polynomial.aeval_eq_sum_range' rd, vecMul_vandermonde_apply, Finset.sum_range]
  rfl
theorem pol_iff (hn : 0 < n) (hi : Function.Injective l) (hl : ∀ i, ‖l i - 1‖ < 1) (c : Fin n → Fv K v) :
    (∃ P : LocalIntegerPolynomial v, ∀ j, c j = Polynomial.aeval (l j - 1) P) ↔ ∀ i, ‖(c ᵥ* (ShiftedVandermonde l)⁻¹) i‖ ≤ 1 := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨p, h1, h2⟩ := of_pol hn hl P
    have e : c = p ᵥ* ShiftedVandermonde l := funext fun j => by rw [hP, h2]
    rw [e, vecMul_vecMul, mul_nonsing_inv _ (isUnit_det_Vd hi), vecMul_one]
    exact h1
  · intro h
    obtain ⟨P, hP⟩ := pol_of (l := l) _ h
    refine ⟨P, fun j => ?_⟩
    rw [← hP, vecMul_vecMul, nonsing_inv_mul _ (isUnit_det_Vd hi), vecMul_one]
def GeneratedOrderUnits (l : Fin n → Fv K v) : Subgroup (Fin n → (Fv K v)ˣ) where
  carrier := {u | (∀ i, ‖(u i).val‖ = 1) ∧ ∃ P : LocalIntegerPolynomial v, ∀ j, (u j).val = Polynomial.aeval (l j - 1) P}
  one_mem' := ⟨fun i => by simp, 1, fun j => by simp⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨h1, P, hP⟩ := ha
    obtain ⟨h2, Q, hQ⟩ := hb
    exact ⟨fun i => by simp [h1, h2], P * Q, fun j => by simp [hP, hQ]⟩
  inv_mem' {u} hu := by
    obtain ⟨h1, P, hP⟩ := hu
    let oc : Fin n → LocalIntegerSubring₃ v := fun i => ⟨(u i).val, (h1 i).le⟩
    let oi : Fin n → LocalIntegerSubring₃ v := fun i => ⟨((u i)⁻¹).val, by simp [mem_localIntegerSubring_iff_norm_le_one, h1]⟩
    have co : ∀ i, oc i * oi i = 1 := fun i => Subtype.ext (by simp [oc, oi])
    let T : LocalIntegerPolynomial v := ∏ i, (Polynomial.X - Polynomial.C (oc i))
    let w : LocalIntegerSubring₃ v := ∏ i, (-oi i)
    have t0 : T.coeff 0 * w = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [co]
    have key : ∀ i, oc i * (-w * T.divX.eval (oc i)) = 1 := fun i => by
      have e := congrArg (Polynomial.eval (oc i)) (Polynomial.divX_mul_X_add T)
      have z : T.eval (oc i) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, z] at e
      linear_combination (-w) * e + t0
    refine ⟨fun i => by simp [h1], Polynomial.C (-w) * T.divX.comp P, fun j => ?_⟩
    have e1 : Polynomial.aeval (l j - 1) P = algebraMap (LocalIntegerSubring₃ v) (Fv K v) (oc j) := (hP j).symm
    rw [map_mul, Polynomial.aeval_comp, e1, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Polynomial.aeval_C,
      ← map_mul]
    have k := congrArg Subtype.val (key j)
    have k' : (u j).val * ((-w * T.divX.eval (oc j) : LocalIntegerSubring₃ v) : Fv K v) = 1 := by simpa [oc] using k
    show (((u⁻¹) j : (Fv K v)ˣ)).val = ((-w * T.divX.eval (oc j) : LocalIntegerSubring₃ v) : Fv K v)
    simp only [Pi.inv_apply]
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right k'
theorem mem_Ug_iff (hn : 0 < n) (hi : Function.Injective l) (hl : ∀ i, ‖l i - 1‖ < 1) (u : Fin n → (Fv K v)ˣ) :
    u ∈ GeneratedOrderUnits l ↔ (∀ i, ‖(u i).val‖ = 1) ∧ ∀ i, ‖((fun j => (u j).val) ᵥ* (ShiftedVandermonde l)⁻¹) i‖ ≤ 1 :=
  and_congr_right fun _ => pol_iff hn hi hl fun j => (u j).val
theorem isOpen_Ug (hn : 0 < n) (hi : Function.Injective l) (hl : ∀ i, ‖l i - 1‖ < 1) : IsOpen (GeneratedOrderUnits l : Set (Fin n → (Fv K v)ˣ)) := by
  have e : (GeneratedOrderUnits l : Set (Fin n → (Fv K v)ˣ)) = (⋂ i, {u | ‖(u i).val‖ = 1}) ∩ ⋂ i, {u | ‖((fun j => (u j).val) ᵥ* (ShiftedVandermonde l)⁻¹) i‖ ≤ 1} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_Ug_iff hn hi hl u
  have c1 : Continuous fun u : Fin n → (Fv K v)ˣ => fun j => (u j).val :=
    continuous_pi fun j => Units.continuous_val.comp (continuous_apply j)
  have c2 : Continuous fun u : Fin n → (Fv K v)ˣ => (fun j => (u j).val) ᵥ* (ShiftedVandermonde l)⁻¹ := c1.matrix_vecMul continuous_const
  rw [e]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
  · have s : IsOpen {x : Fv K v | ‖x‖ = 1} := by
      simpa [Metric.sphere, dist_zero_right] using IsUltrametricDist.isOpen_sphere (0 : Fv K v) one_ne_zero
    exact s.preimage (Units.continuous_val.comp (continuous_apply i))
  · exact (SymplecticTransfer.isOpen_int v).preimage ((continuous_apply i).comp c2)
theorem norm_sub_lt_one_of_mem_Ug (hl : ∀ i, ‖l i - 1‖ < 1) {u : Fin n → (Fv K v)ˣ} (hu : u ∈ GeneratedOrderUnits l) (i j : Fin n) : ‖(u i).val‖ = 1 ∧ ‖(u i).val - (u j).val‖ < 1 := by
  obtain ⟨h1, P, hP⟩ := hu
  refine ⟨h1 i, ?_⟩
  let lo : Fin n → LocalIntegerSubring₃ v := fun i => ⟨l i - 1, (hl i).le⟩
  obtain ⟨d, hd⟩ := Polynomial.sub_dvd_eval_sub (lo i) (lo j) P
  have e : ∀ i, (u i).val = ((P.eval (lo i) : LocalIntegerSubring₃ v) : Fv K v) := fun i => by
    rw [hP i]
    have e : (l i - 1 : Fv K v) = algebraMap (LocalIntegerSubring₃ v) (Fv K v) (lo i) := rfl
    rw [e, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    rfl
  have hd' : ((P.eval (lo i) : LocalIntegerSubring₃ v) : Fv K v) - ((P.eval (lo j) : LocalIntegerSubring₃ v) : Fv K v) = ((lo i - lo j : LocalIntegerSubring₃ v) : Fv K v) * (d : Fv K v) :=
    congrArg Subtype.val hd
  rw [e i, e j, hd', norm_mul]
  have a : ‖((lo i - lo j : LocalIntegerSubring₃ v) : Fv K v)‖ < 1 := by
    have : ((lo i - lo j : LocalIntegerSubring₃ v) : Fv K v) = (l i - 1) + -(l j - 1) := by simp [lo, sub_eq_add_neg]
    rw [this]
    exact SymplecticTransfer.norm_add_lt_of_lt_local (hl i) (by rw [norm_neg]; exact hl j)
  exact (mul_le_of_le_one_right (norm_nonneg _) d.2).trans_lt a
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
attribute [local instance] t2 t2z

open SimpleTraceFormula.SimpleSupercuspidal DedekindConjecture.SimpleSupercuspidalPlace
section mat
variable {n : ℕ} {l : Fin n → Fv K v} {r : ℝ} [V : Val (Fv K v) n r]
abbrev LocalMatrix₂ (v : Pl K) (n : ℕ) := Matrix (Fin n) (Fin n) (Fv K v)
theorem int_row {M : LocalMatrix₂ v n} (h : SymplecticTransfer.IsIntegralMatrix₃ v M) {y : Fin n → Fv K v} (hy : ‖y‖ ≤ 1) : ‖y ᵥ* M‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  show ‖∑ i, y i * M i j‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ ((norm_le_pi_norm _ i).trans hy) (norm_nonneg _) (h i j)
theorem norm_eL_le_one : ‖eL (Fv K v) n‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  simp only [eL]
  split_ifs <;> simp
theorem col_int (hn : 0 < n) {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hK : k⁻¹ * g * k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (hw : ‖(k⁻¹).val *ᵥ eL _ n‖ ≤ 1) : SymplecticTransfer.IsIntegralMatrix₃ v (k⁻¹).val := by
  obtain ⟨R, e, hR, hz⟩ := hc
  have hk := k_conj g k
  rw [e, add_sub_cancel_left] at hk
  generalize hY : (k⁻¹ * g * k).val - 1 = Y at hk
  have hYi : SymplecticTransfer.IsIntegralMatrix₃ v Y := fun i j => hY ▸ SymplecticTransfer.norm_sub_le_of_le_local ((SymplecticTransfer.mem_integralGLSubgroup.1 hK).1 i j) (SymplecticTransfer.IsIntegralMatrix₃.one (v := v) i j)
  have hRi : SymplecticTransfer.IsIntegralMatrix₃ v R := fun i j => (hR.mono (m' := 0) (by omega)).int i j
  generalize hL : (k⁻¹).val = L at hw ⊢
  have hLk : L * k.val = 1 := by rw [← hL]; exact Units.inv_mul k
  have hkL : k.val * L = 1 := by rw [← hL]; exact Units.mul_inv k
  have hLS : L * (SuperdiagonalOnesMatrix n + R) = Y * L := by
    calc L * (SuperdiagonalOnesMatrix n + R) = L * ((SuperdiagonalOnesMatrix n + R) * k.val) * L := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hkL, Matrix.mul_one]
      _ = L * (k.val * Y) * L := by rw [hk]
      _ = Y * L := by rw [← Matrix.mul_assoc, hLk, Matrix.one_mul]
  let la : Fin n := ⟨n - 1, by omega⟩
  have base : ∀ a, ‖L a la‖ ≤ 1 := fun a => by
    have h1 := (norm_le_pi_norm _ a).trans hw
    have h2 : (L *ᵥ eL _ n) a = L a la := by
      show ∑ b, L a b * eL _ n b = _
      rw [Finset.sum_eq_single la]
      · simp only [eL, la]; rw [if_pos (by omega), mul_one]
      · intro b _ hb
        simp only [eL]
        rw [if_neg fun c => hb (Fin.ext (by simp only [la]; omega)), mul_zero]
      · simp
    rwa [h2] at h1
  have step : ∀ m : ℕ, ∀ j : Fin n, (j : ℕ) + m + 1 = n → ∀ a, ‖L a j‖ ≤ 1 := fun m => by
    induction m with
    | zero =>
      intro j hj a
      have : j = la := Fin.ext (by simp only [la]; omega)
      rw [this]; exact base a
    | succ m ih =>
      intro j hj a
      let j' : Fin n := ⟨j + 1, by omega⟩
      have e1 := congrFun (congrFun hLS a) j'
      rw [mul_apply, mul_apply] at e1
      have e2 : ∑ b, L a b * (SuperdiagonalOnesMatrix n + R : LocalMatrix₂ v n) b j' = L a j + L a la * R la j' := by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp [SuperdiagonalOnesMatrix, j']
          · intro b _ hb
            simp only [SuperdiagonalOnesMatrix, of_apply, j']
            rw [if_neg fun c => hb (Fin.ext (by omega)), mul_zero]
          · simp
        · rw [Finset.sum_eq_single la]
          · intro b _ hb
            rw [hz b j' fun c => hb (Fin.ext (by simp only [la]; omega)), mul_zero]
          · simp
      rw [e2] at e1
      have e3 : L a j = ∑ b, Y a b * L b j' - L a la * R la j' := by rw [← e1]; ring
      rw [e3]
      refine SymplecticTransfer.norm_sub_le_of_le_local (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_) ?_
      · rw [norm_mul]
        exact mul_le_one₀ (hYi a b) (norm_nonneg _) (ih j' (by simp only [j']; omega) b)
      · rw [norm_mul]
        exact mul_le_one₀ (base a) (norm_nonneg _) (hRi _ _)
  intro a j
  exact step (n - j - 1) j (by have := j.2; omega) a
theorem aeval_semi {A B k : LocalMatrix₂ v n} (h : A * k = k * B) (P : LocalIntegerPolynomial v) :
    Polynomial.aeval A P * k = k * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial m a =>
    have hm : A ^ m * k = k * B ^ m := (show SemiconjBy k B A from h.symm).pow_right m |>.eq.symm
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Algebra.commutes]
theorem aeval_int {B : LocalMatrix₂ v n} (hB : SymplecticTransfer.IsIntegralMatrix₃ v B) (P : LocalIntegerPolynomial v) : SymplecticTransfer.IsIntegralMatrix₃ v (Polynomial.aeval B P) := by
  have hp : ∀ i : ℕ, SymplecticTransfer.IsIntegralMatrix₃ v (B ^ i) := fun i => by
    induction i with
    | zero => simpa using SymplecticTransfer.IsIntegralMatrix₃.one (v := v)
    | succ i ih => rw [pow_succ]; exact ih.mul hB
  induction P using Polynomial.induction_on' with
  | add p q hp' hq' =>
    intro i j
    rw [map_add, Matrix.add_apply]
    exact SymplecticTransfer.norm_add_le_of_le_local (hp' i j) (hq' i j)
  | monomial m a =>
    intro i j
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]
    show ‖(a : Fv K v) * (B ^ m) i j‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ a.2 (norm_nonneg _) (hp m i j)
theorem aeval_diag (d : Fin n → Fv K v) (P : LocalIntegerPolynomial v) :
    Polynomial.aeval (diagonal d) P = diagonal fun i => Polynomial.aeval (d i) P := by
  have e := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (LocalIntegerSubring₃ v) : (Fin n → Fv K v) →ₐ[LocalIntegerSubring₃ v] LocalMatrix₂ v n) d P
  have e1 : (Polynomial.aeval d P) = fun i => Polynomial.aeval (d i) P := funext fun i =>
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom (LocalIntegerSubring₃ v) (fun _ : Fin n => Fv K v) i) d P).symm
  rw [e1] at e
  exact e
theorem row_int (hn : 0 < n) {g k H : GLv (Fin n) v} {Y : LocalMatrix₂ v n} {d ρ u u' p : Fin n → Fv K v} (hY : SymplecticTransfer.IsIntegralMatrix₃ v Y)
    (hS : (g.val - 1) * H.val = H.val * diagonal d) (hk : k.val * Y = (g.val - 1) * k.val)
    (hp : p ᵥ* H.val = fun j => ρ j * u j) (hu : ∀ j, u j * u' j = 1) {R : LocalIntegerPolynomial v} (hR : ∀ j, u' j = Polynomial.aeval (d j) R)
    (h0 : H.val ⟨0, hn⟩ = ρ) (hi : ‖p ᵥ* k.val‖ ≤ 1) (j : Fin n) : ‖k.val ⟨0, hn⟩ j‖ ≤ 1 := by
  set Z := Polynomial.aeval (g.val - 1) R with hZ
  have z1 : Z * H.val = H.val * diagonal u' := by
    rw [hZ, aeval_semi hS, aeval_diag]
    congr 2
    funext j
    exact (hR j).symm
  have q1 : (p ᵥ* Z) ᵥ* H.val = H.val ⟨0, hn⟩ := by
    rw [vecMul_vecMul, z1, ← vecMul_vecMul, hp, h0]
    funext j
    rw [vecMul_diagonal, mul_assoc, hu, mul_one]
  have q2 : p ᵥ* Z = Pi.single ⟨0, hn⟩ 1 := by
    have e : (Pi.single ⟨0, hn⟩ 1 : Fin n → Fv K v) ᵥ* H.val = H.val ⟨0, hn⟩ := by
      funext j
      simp [vecMul, dotProduct, Pi.single_apply]
    have := congrArg (· ᵥ* (H⁻¹).val) (q1.trans e.symm)
    simp only [vecMul_vecMul] at this
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, vecMul_one] at this
    exact this
  have q3 : k.val ⟨0, hn⟩ = (p ᵥ* k.val) ᵥ* Polynomial.aeval Y R := by
    have s : Z * k.val = k.val * Polynomial.aeval Y R := aeval_semi hk.symm R
    rw [vecMul_vecMul, ← s, ← vecMul_vecMul, q2]
    funext j
    simp [vecMul, dotProduct, Pi.single_apply]
  rw [q3]
  exact (norm_le_pi_norm _ j).trans (int_row (aeval_int hY R) hi)
theorem euler (hi : Function.Injective l) (i : Fin n) :
    ∑ j, Lagrange.nodalWeight Finset.univ l j * (l j - 1) ^ (i : ℕ) = eL (Fv K v) n i := by
  have hm : ((Polynomial.X - Polynomial.C (1 : Fv K v)) ^ (i : ℕ)).Monic := (Polynomial.monic_X_sub_C _).pow _
  have hd : ((Polynomial.X - Polynomial.C (1 : Fv K v)) ^ (i : ℕ)).natDegree = (i : ℕ) := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := l) hi.injOn (P := (Polynomial.X - Polynomial.C (1 : Fv K v)) ^ (i : ℕ))
    (by rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]; simp)
  have e : ∀ j, Polynomial.eval (l j) ((Polynomial.X - Polynomial.C (1 : Fv K v)) ^ (i : ℕ)) / ∏ m ∈ Finset.univ.erase j, (l j - l m) =
      Lagrange.nodalWeight Finset.univ l j * (l j - 1) ^ (i : ℕ) := fun j => by
    simp [Lagrange.nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]
  simp only [e] at h
  rw [← h]
  simp only [Finset.card_univ, Fintype.card_fin, eL]
  split_ifs with c
  · rw [show n - 1 = (i : ℕ) by omega]
    have := hm.coeff_natDegree
    rwa [hd] at this
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; have := i.2; omega)
end mat
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
attribute [local instance] t2 t2z
open SimpleTraceFormula.SimpleSupercuspidal DedekindConjecture.SimpleSupercuspidalPlace
section orb
variable {n : ℕ} {l : Fin n → Fv K v} {r : ℝ} [V : Val (Fv K v) n r]
def mu (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin n) v) : ℂ := (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ)
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (x y : GLv (Fin n) v) : mu C (x * y) = mu C x * mu C y := by
  simp only [mu, map_mul, localIdeleInclusion_mul, Units.val_mul]
  rw [mul_div_mul_comm]
theorem mu_one (C : UnitaryIdeleCharacterPair K) : mu C (1 : GLv (Fin n) v) = 1 := by
  have h := (C.unr v 1 (by simp)).1
  have h' := (C.unr v 1 (by simp)).2
  simp [mu, h, h']
theorem mu_ne (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin n) v) : mu C x ≠ 0 := by
  simp only [mu]
  exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
theorem mu_K (C : UnitaryIdeleCharacterPair K) {x : GLv (Fin n) v} (h : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : mu C x = 1 := by
  have n1 : ‖(GeneralLinearGroup.det x).val‖ = 1 := by simpa using SymplecticTransfer.norm_det_integralGLSubgroup h
  simp [mu, (C.unr v _ n1).1, (C.unr v _ n1).2]
theorem mu_inv (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin n) v) : mu C x⁻¹ = (mu C x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mu_mul, inv_mul_cancel, mu_one])
theorem act_eq (γ H k : GLv (Fin n) v) (a w : Fin n → Fv K v) : act (H⁻¹ * k) (mk γ.val a w : X (Fv K v) n) =
    mk (k⁻¹ * (H * γ * H⁻¹) * k).val ((a ᵥ* (H⁻¹).val) ᵥ* k.val) ((k⁻¹).val *ᵥ (H.val *ᵥ w)) := by
  have e1 : ((H⁻¹ * k)⁻¹).val * γ.val * (H⁻¹ * k).val = (k⁻¹ * (H * γ * H⁻¹) * k).val := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have e2 : ((H⁻¹ * k)⁻¹).val *ᵥ w = (k⁻¹).val *ᵥ (H.val *ᵥ w) := by
    rw [mulVec_mulVec, ← Units.val_mul]
    simp
  simp only [act]
  show mk (((H⁻¹ * k)⁻¹).val * γ.val * (H⁻¹ * k).val) (a ᵥ* (H⁻¹ * k).val) (((H⁻¹ * k)⁻¹).val *ᵥ w) = _
  rw [e1, e2, vecMul_vecMul, ← Units.val_mul]
def sgn (b : Bool) (y : GLv (Fin n) v) : GLv (Fin n) v := if b then y else y⁻¹
def CompanionIntegrand (C : UnitaryIdeleCharacterPair K) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (b : Bool) (g : GLv (Fin n) v) (p : Fin n → Fv K v) (k : GLv (Fin n) v) : ℂ :=
  t.f 0 (sgn b (k⁻¹ * g * k)) * (oB v n (p ᵥ* k.val) * oB v n ((k⁻¹).val *ᵥ eL _ n)) * mu C k
theorem localOrbitalIntegral_eq_integral_companionIntegrand [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) (hμ : μ.IsHaarMeasure)
    (C : UnitaryIdeleCharacterPair K) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (b : Bool) (γ H : GLv (Fin n) v) (a w : Fin n → Fv K v) (hw : H.val *ᵥ w = eL _ n) :
    localOrbitalIntegral C μ (orbitalTestFunction t b) (mk γ.val a w) = (mu C H)⁻¹ * ∫ k, CompanionIntegrand C t b (H * γ * H⁻¹) (a ᵥ* (H⁻¹).val) k ∂μ := by
  have := lgB (v := v) (k := n)
  have := uhB μ hμ
  rw [localOrbitalIntegral, ← integral_mul_left_eq_self _ H⁻¹, ← integral_const_mul]
  congr 1
  funext k
  rw [act_eq, hw, orbitalTestFunction_mk]
  show _ * mu C (H⁻¹ * k) = _
  rw [mu_mul, mu_inv]
  simp only [CompanionIntegrand, sgn]
  ring
theorem f_mem (t : SimpleTraceFormula.SimpleSupercuspidalType v n) {x : GLv (Fin n) v} (h : t.f 0 x ≠ 0) : x ∈ t.J := by
  by_contra c
  exact h (by simp [SimpleTraceFormula.SimpleSupercuspidalType.f, c])
theorem sgn_mem (t : SimpleTraceFormula.SimpleSupercuspidalType v n) {b : Bool} {y : GLv (Fin n) v} (h : sgn b y ∈ t.J) : y ∈ t.J := by
  cases b
  · simpa [sgn] using h
  · simpa [sgn] using h
theorem norm_le_one_of_oB_ne_zero {x : Fin n → Fv K v} (h : oB v n x ≠ 0) : ‖x‖ ≤ 1 := by
  by_contra c
  exact h (by simp [oB, c])
theorem oB_eq_one_of_norm_le_one {x : Fin n → Fv K v} (h : ‖x‖ ≤ 1) : oB v n x = 1 := by simp [oB, h]
theorem bounds_of_Gk_ne_zero (hn : 0 < n) {C : UnitaryIdeleCharacterPair K} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {b : Bool} {g k : GLv (Fin n) v} {p : Fin n → Fv K v} (hc : IsUnipotentCompanionForm r g)
    (h : CompanionIntegrand C t b g p k ≠ 0) : k⁻¹ * g * k ∈ t.J ∧ SymplecticTransfer.IsIntegralMatrix₃ v (k⁻¹).val ∧ ‖p ᵥ* k.val‖ ≤ 1 ∧ ∀ i, ‖p i‖ ≤ 1 := by
  have h1 := left_ne_zero_of_mul h
  have h2 := left_ne_zero_of_mul h1
  have h3 := right_ne_zero_of_mul h1
  have j1 := sgn_mem t (f_mem t h2)
  have v1 := norm_le_one_of_oB_ne_zero (left_ne_zero_of_mul h3)
  have v2 := norm_le_one_of_oB_ne_zero (right_ne_zero_of_mul h3)
  have i1 := col_int hn hc (t.le j1) v2
  refine ⟨j1, i1, v1, fun i => ?_⟩
  have e : p = (p ᵥ* k.val) ᵥ* (k⁻¹).val := by
    rw [vecMul_vecMul, ← Units.val_mul]; simp
  rw [e]
  exact (norm_le_pi_norm _ i).trans (int_row i1 v1)
end orb
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace OrbitalTestFunctions
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
attribute [local instance] t2 t2z
open SimpleTraceFormula.SimpleSupercuspidal DedekindConjecture.SimpleSupercuspidalPlace
section low
variable {n : ℕ} {l : Fin n → Fv K v} {r : ℝ} [V : Val (Fv K v) n r]
def Avb [MeasurableSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (b : Bool) (g : GLv (Fin n) v) : ℂ :=
  ∫ k, (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun k => t.f 0 (sgn b (k⁻¹ * g * k))) k ∂μ
theorem sgn_f (y : GLv (Fin n) v) : sgn false y = y⁻¹ := by simp [sgn]
theorem f_inv (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (y : GLv (Fin n) v) : t.f 0 y⁻¹ = conj (t.f 0 y) := by
  by_cases h : y ∈ t.J
  · have e : t.f 0 y = conj (t.χ y) := by simp [SimpleTraceFormula.SimpleSupercuspidalType.f, h]
    have e' : t.f 0 y⁻¹ = conj (t.χ y⁻¹) := by simp [SimpleTraceFormula.SimpleSupercuspidalType.f, inv_mem h]
    have c : conj (t.χ y⁻¹) = t.χ y := t.ty.conj_inv h
    rw [e, e', c]
    simp
  · have e : t.f 0 y = 0 := by simp [SimpleTraceFormula.SimpleSupercuspidalType.f, h]
    have e' : t.f 0 y⁻¹ = 0 := by simp [SimpleTraceFormula.SimpleSupercuspidalType.f, h]
    rw [e, e']
    simp
theorem Avb_ne (hn : 2 ≤ n) (D : SimpleTraceFormula.SimpleSupercuspidal.Dat (Fv K v) n r) [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v))
    (hμ : μ.IsHaarMeasure) {t : SimpleTraceFormula.SimpleSupercuspidalType v n} (hJ : t.J = J (Fv K v) n r) (hχ : t.χ = D.χ) (b : Bool) {g : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g)
    (hd : ‖g.val.det‖ = 1) : Avb μ t b g ≠ 0 := by
  have := lgB (v := v) (k := n)
  have := uhB μ hμ
  have h := conjugationAverage_ne_zero hn D μ hJ hχ hc hd
  cases b
  · have e : Avb μ t false g = conj (ConjugationAverage μ t g) := by
      rw [ConjugationAverage, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      by_cases m : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
      · simp only [Set.indicator_of_mem (show k ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from m), sgn_f]
        exact f_inv t _
      · simp only [Set.indicator_of_notMem (show k ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from m)]
        simp
    rw [e]
    exact (map_ne_zero (starRingEnd ℂ)).2 h
  · have e : Avb μ t true g = ConjugationAverage μ t g := by simp [Avb, ConjugationAverage, sgn]
    rw [e]
    exact h
theorem cyc_diag (d ξ : Fin n → Fv K v) (i j : Fin n) : DedekindConjecture.cyc (diagonal d) ξ i j = ξ j * d j ^ (i : ℕ) := by
  show (ξ ᵥ* diagonal d ^ (i : ℕ)) j = _
  rw [diagonal_pow, vecMul_diagonal]
  rfl
theorem norm_vecMul_vandermonde_le_one (hl : ∀ i, ‖l i - 1‖ < 1) {p : Fin n → Fv K v} (hp : ∀ i, ‖p i‖ ≤ 1) (j : Fin n) : ‖(p ᵥ* ShiftedVandermonde l) j‖ ≤ 1 := by
  rw [vecMul_vandermonde_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hp i) (by positivity) (pow_le_one₀ (norm_nonneg _) (hl j).le)
theorem pi_le {p : Fin n → Fv K v} (hp : ∀ i, ‖p i‖ ≤ 1) : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hp
theorem low (hn : 2 ≤ n) (D : SimpleTraceFormula.SimpleSupercuspidal.Dat (Fv K v) n r) {t : SimpleTraceFormula.SimpleSupercuspidalType v n} (hJ : t.J = J (Fv K v) n r) (hχ : t.χ = D.χ) (C : UnitaryIdeleCharacterPair K) (b : Bool)
    (hi : Function.Injective l) (hl : ∀ i, ‖l i - 1‖ < 1) : Low C (orbitalTestFunction t b) l := by
  have hn0 : 0 < n := by omega
  have l0 : ∀ i, l i ≠ 0 := fun i e => by
    have := hl i
    rw [e, zero_sub, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  let γ : GLv (Fin n) v := GeneralLinearGroup.mkOfDetNeZero (diagonal l) (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => l0 i)
  have hγ : γ.val = diagonal l := rfl
  let ρ : Fin n → Fv K v := Lagrange.nodalWeight Finset.univ l
  have ρ0 : ∀ i, ρ i ≠ 0 := fun i => Lagrange.nodalWeight_ne_zero hi.injOn (Finset.mem_univ i)
  let rU : Fin n → (Fv K v)ˣ := fun i => Units.mk0 (ρ i) (ρ0 i)
  have hs : DedekindConjecture.Spl γ := ⟨l, hi, hl, by rw [hγ, charpoly_diagonal]⟩
  have hd : (DedekindConjecture.cyc γ.val ρ).det ≠ 0 := by
    have e : DedekindConjecture.cyc γ.val ρ = (vandermonde l)ᵀ * diagonal ρ := by
      ext i j
      rw [hγ, cyc_diag, mul_diagonal, transpose_apply, vandermonde_apply, mul_comm]
    rw [e, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hi) (Finset.prod_ne_zero_iff.2 fun i _ => ρ0 i)
  obtain ⟨H, hH, hc, hdet⟩ := ex_comp (r := r) hn hs hd
  have dm : γ.val - 1 = diagonal fun j => l j - 1 := by
    rw [hγ, ← diagonal_one, diagonal_sub]
  have hHe : ∀ i j, H.val i j = ρ j * (l j - 1) ^ (i : ℕ) := fun i j => by
    rw [hH, dm, cyc_diag]
  have hw : H.val *ᵥ 1 = eL _ n := funext fun i => by
    rw [← euler hi i]
    show ∑ j, H.val i j * 1 = _
    simp only [hHe, mul_one]
    rfl
  have h0 : H.val ⟨0, hn0⟩ = ρ := funext fun j => by
    rw [hHe]; simp
  generalize hg : H * γ * H⁻¹ = g at hc hdet
  have hS : (g.val - 1) * H.val = H.val * diagonal fun j => l j - 1 := by
    have e : g.val * H.val = H.val * γ.val := by
      rw [← Units.val_mul, ← Units.val_mul, ← hg]
      congr 1
      group
    rw [← dm, sub_mul, mul_sub, e, Matrix.one_mul, Matrix.mul_one]
  have hvec : ∀ (p : Fin n → Fv K v) j, (p ᵥ* H.val) j = ρ j * (p ᵥ* ShiftedVandermonde l) j := fun p j => by
    rw [vecMul_vandermonde_apply, Finset.mul_sum]
    show ∑ i, p i * H.val i j = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hHe]; ring
  have hpH : ∀ a : Fin n → Fv K v, (a ᵥ* (H⁻¹).val) ᵥ* H.val = a := fun a => by
    rw [vecMul_vecMul, ← Units.val_mul]; simp
  refine ⟨rU, GeneratedOrderUnits l, isOpen_Ug hn0 hi hl, fun u hu i j => norm_sub_lt_one_of_mem_Ug hl hu i j, ?_⟩
  intro _ _ μ hμ
  refine ⟨(mu C H)⁻¹ * Avb μ t b g, mul_ne_zero (inv_ne_zero (mu_ne C H)) (Avb_ne hn D μ hμ hJ hχ b hc hdet), fun a => ?_⟩
  have ps := localOrbitalIntegral_eq_integral_companionIntegrand μ hμ C t b γ H (fun i => (a i).val) 1 hw
  rw [hg, hγ] at ps
  rw [ps]
  generalize hp : (fun i => (a i).val) ᵥ* (H⁻¹).val = p at *
  have hap : ∀ j, (a j).val = ρ j * (p ᵥ* ShiftedVandermonde l) j := fun j => by
    rw [← hvec, ← hp, hpH]
  refine ⟨fun h j => ?_, fun hsh => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, CompanionIntegrand C t b g p k ≠ 0 := by
      by_contra c
      push Not at c
      exact h (by simp [c])
    have hpi := (bounds_of_Gk_ne_zero hn0 hc hk).2.2.2
    rw [hap j, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_vecMul_vandermonde_le_one hl hpi j)
  · have hu1 : ∀ j, ((a / rU) j).val = (p ᵥ* ShiftedVandermonde l) j := fun j => by
      simp only [Pi.div_apply, Units.val_div_eq_div_val, rU, Units.val_mk0]
      rw [hap j]
      field_simp [ρ0 j]
    have hn1 : ∀ j, ‖((a / rU) j).val‖ = 1 := fun j => by
      simp only [Pi.div_apply, Units.val_div_eq_div_val, norm_div]
      rw [hsh j]
      exact div_self (norm_ne_zero_iff.2 (Units.ne_zero _))
    have hvp : (fun j => ((a / rU) j).val) ᵥ* (ShiftedVandermonde l)⁻¹ = p := by
      have : (fun j => ((a / rU) j).val) = p ᵥ* ShiftedVandermonde l := funext hu1
      rw [this, vecMul_vecMul, mul_nonsing_inv _ (isUnit_det_Vd hi), vecMul_one]
    have hU : a / rU ∈ GeneratedOrderUnits l ↔ ∀ i, ‖p i‖ ≤ 1 := by
      rw [mem_Ug_iff hn0 hi hl, hvp]
      exact ⟨fun h => h.2, fun h => ⟨hn1, h⟩⟩
    by_cases hm : a / rU ∈ GeneratedOrderUnits l
    · rw [if_pos hm]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      have hpi := hU.1 hm
      by_cases hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
      · have i1 := SymplecticTransfer.mem_integralGLSubgroup.1 hk
        rw [Set.indicator_of_mem (show k ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from hk), CompanionIntegrand, oB_eq_one_of_norm_le_one (int_row i1.1 (pi_le hpi)),
          oB_eq_one_of_norm_le_one (int_vec i1.2 norm_eL_le_one), mu_K C hk]
        simp
      · rw [Set.indicator_of_notMem (show k ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _) from hk)]
        by_contra c
        obtain ⟨j1, i1, v1, -⟩ := bounds_of_Gk_ne_zero hn0 hc c
        have hK := t.le j1
        have hY : SymplecticTransfer.IsIntegralMatrix₃ v ((k⁻¹ * g * k).val - 1) := fun i j => SymplecticTransfer.norm_sub_le_of_le_local ((SymplecticTransfer.mem_integralGLSubgroup.1 hK).1 i j) (SymplecticTransfer.IsIntegralMatrix₃.one (v := v) i j)
        obtain ⟨-, R, hR⟩ := (GeneratedOrderUnits l).inv_mem hm
        have row := row_int hn0 (u := fun j => ((a / rU) j).val) (u' := fun j => (((a / rU)⁻¹) j).val) (ρ := ρ) hY hS (k_conj g k)
          (funext fun j => by rw [hvec, hu1]) (fun j => by simp) hR h0 v1
        exact hk (SymplecticTransfer.mem_integralGLSubgroup.2 ⟨int_k hn0 hc hK row, i1⟩)
    · rw [if_neg hm]
      have : ∀ k, CompanionIntegrand C t b g p k = 0 := fun k => by
        by_contra c
        exact hm (hU.2 (bounds_of_Gk_ne_zero hn0 hc c).2.2.2)
      simp [this]
end low
end OrbitalTestFunctions
end CyclicBaseChange.E
end
end
section
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open OrbitalTestFunctions
theorem localCuspidalDataExists_holds : LocalCuspidalDataExists := by
  intro K _ _ C v n hn
  have hn0 : 0 < n := by omega
  obtain ⟨r, V, hq⟩ := DedekindConjecture.SimpleSupercuspidalPlace.setup (F := K) (v := v) hn0
  obtain ⟨D⟩ := SimpleTraceFormula.SimpleSupercuspidal.ex_dat (DedekindConjecture.SimpleSupercuspidalPlace.unif_r V hq)
  obtain ⟨t, hJ, hχ⟩ := DedekindConjecture.SimpleSupercuspidalPlace.ex_t hn0 hq D
  exact ⟨t, ⟨F1 t, isLocalReduction_orbitalTestFunction_true C t, fun j hj a b x y => F1_eq t hj a b x y⟩, ⟨F2 t, isLocalReduction_orbitalTestFunction_false C t, fun j hj a b x y => F2_eq t hj a b x y⟩,
    fun b l hi hl => low hn D hJ hχ C b hi hl⟩
theorem localLiftExists_holds : LocalLiftExists := liftL0
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem geometricOrbitSumConvergence_holds : GeometricOrbitSumConvergence := orbitSum_absolutelyConvergent
theorem geometricExtensionExists_holds : GeometricExtensionExists := fun K _ _ k C T μ h => by
  obtain ⟨-, ⟨Φ, a, r⟩, -⟩ := extR_of_extF schLib extF_holds K k C T μ ∅ h (Finset.empty_subset _)
  exact ⟨_, schwartzClosure_holds K _ Unit |>.2.2.2.2 ∅ _ Φ (fun _ h => absurd h (Finset.notMem_empty _)) a, r⟩
theorem sA' : GeometricSumAbsolutelyConvergent := geometricSumAbsolutelyConvergent_of_orbitSum geometricOrbitSumConvergence_holds schwartzClosure_holds
theorem hV : FieldsToEtaleAlgebras := torus_voronoi_implication (hVa sA' schwartzClosure_holds (schwartzSliceFourier_of_schwartzClosure schwartzClosure_holds) (uNF sA' schwartzClosure_holds)) (vTi (vTc schwartzClosure_holds) (vTp schwartzClosure_holds (torusSumAbsolutelyConvergent_of_geometricSum sA' schwartzClosure_holds))) (vT1 frEx wF nEx schwartzTwoVariableClosure_holds)
theorem hT (I : AutomorphicTensorProduct.In) : InductionTopLevelStatement := topLevelImplication_holds frEx (theta I) localCuspidalDataExists_holds localLiftExists_holds
  (glob schwartzClosure_holds (schwartzSliceFourier_of_schwartzClosure schwartzClosure_holds) sA' (geometricReductionExtension_of_exists geometricExtensionExists_holds) (uNF sA' schwartzClosure_holds) wF schwartzTwoVariableClosure_holds wS) (tRL schwartzTwoVariableClosure_holds wS) (pRJ schwartzTwoVariableClosure_holds wS (tRL schwartzTwoVariableClosure_holds wS)) (lOW schwartzTwoVariableClosure_holds wS (doubleTateEulerProduct_of_voronoiSumProperties schwartzTwoVariableClosure_holds wS))
end CyclicBaseChange.E
end
