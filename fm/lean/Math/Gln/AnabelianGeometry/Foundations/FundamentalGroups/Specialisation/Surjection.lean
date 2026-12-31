import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueRational
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.OrbitSum
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace GaloisReductionSurjection

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData GaussResidueInRatFunc Polynomial

theorem isGalois_ratFunc_ma {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'} : IsGalois (RatFunc k') (MarkedLineTower l a) :=
  twT_isGalois k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

attribute [local instance] isGalois_ratFunc_ma

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def restrictToValuationRing (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) : P.w ≃+* P.w where
  toFun x := ⟨σ (x : MarkedLineTower l a), (hk σ x).2 x.2⟩
  invFun x := ⟨σ.symm (x : MarkedLineTower l a), (hk σ (σ.symm x)).1 (by simp)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def sb (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) :
    IsLocalRing.ResidueField P.w ≃+* IsLocalRing.ResidueField P.w :=
  IsLocalRing.ResidueField.mapEquiv (restrictToValuationRing P hk σ)

theorem sb_apply_residue (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) (x : P.w) :
    sb P hk σ (IsLocalRing.residue P.w x) = IsLocalRing.residue P.w (restrictToValuationRing P hk σ x) := by
  rw [sb, IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]; rfl

theorem residueAction_one (P : Pre l a u) (hk : Keep l P) (m : IsLocalRing.ResidueField P.w) : sb P hk 1 m = m := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective m
  rw [sb_apply_residue]; congr 1

theorem residueAction_mul (P : Pre l a u) (hk : Keep l P) (σ τ : MarkedLineGaloisGroup l a) (m : IsLocalRing.ResidueField P.w) :
    sb P hk (σ * τ) m = sb P hk σ (sb P hk τ m) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective m
  rw [sb_apply_residue, sb_apply_residue, sb_apply_residue]; congr 1

def residueEmbeddingPreimage (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (y : MarkedLineTower l (abar u a)) :
    IsLocalRing.ResidueField P.w := (ho y).choose

theorem j_apply_jinv (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (y : MarkedLineTower l (abar u a)) :
    P.j (residueEmbeddingPreimage P ho y) = y := (ho y).choose_spec

theorem jinv_eq_of_j_eq (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) {y : MarkedLineTower l (abar u a)}
    {m : IsLocalRing.ResidueField P.w} (h : P.j m = y) : residueEmbeddingPreimage P ho y = m :=
  P.j.injective ((j_apply_jinv P ho y).trans h.symm)

theorem lift_w (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (y : MarkedLineTower l (abar u a)) :
    ∃ x : P.w, P.j (IsLocalRing.residue P.w x) = y := by
  obtain ⟨m, hm⟩ := ho y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective m
  exact ⟨x, hm⟩

def g (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u)) := P.j (sb P hk σ (residueEmbeddingPreimage P ho y))

theorem g_eq (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    {y : MarkedLineTower l (abar u a)} {m : IsLocalRing.ResidueField P.w} (h : P.j m = y) :
    g P hk ho σ y = P.j (sb P hk σ m) := by
  rw [g, jinv_eq_of_j_eq P ho h]

theorem residue_action_fixes_ratFunc_preimage (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) (c : RatFunc (ClosureResidueField u))
    (m : IsLocalRing.ResidueField P.w)
    (h : P.j m = algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) c) : sb P hk σ m = m := by
  have hq : ∀ q : u[X], sb P hk σ (IsLocalRing.residue P.w (phi P q)) = IsLocalRing.residue P.w (phi P q) := by
    intro q
    rw [sb_apply_residue]; congr 1
    apply Subtype.ext
    show σ ((phi P q : P.w) : MarkedLineTower l a) = _
    rw [phi_coe]; exact σ.commutes _
  have hp : ∀ p : (ClosureResidueField u)[X], ∃ q : u[X], P.j (IsLocalRing.residue P.w (phi P q)) =
      algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) (algebraMap _ (RatFunc (ClosureResidueField u)) p) := by
    intro p
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    exact ⟨q, j_phi P q⟩
  obtain ⟨q1, h1⟩ := hp c.num
  obtain ⟨q2, h2⟩ := hp c.denom
  have hm : m = IsLocalRing.residue P.w (phi P q1) / IsLocalRing.residue P.w (phi P q2) := by
    apply P.j.injective
    rw [map_div₀, h1, h2, ← map_div₀, RatFunc.num_div_denom, h]
  rw [hm, map_div₀, hq, hq]

def gA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineTower l (abar u a) →ₐ[RatFunc (ClosureResidueField u)] AlgebraicClosure (RatFunc (ClosureResidueField u)) where
  toFun := g P hk ho σ
  map_one' := by
    rw [g_eq P hk ho σ (m := 1) (by rw [map_one]; rfl), map_one, map_one]
  map_mul' y z := by
    rw [g_eq P hk ho σ (m := residueEmbeddingPreimage P ho y * residueEmbeddingPreimage P ho z)
      (by rw [map_mul, j_apply_jinv, j_apply_jinv]; rfl), map_mul, map_mul]; rfl
  map_zero' := by
    rw [g_eq P hk ho σ (m := 0) (by rw [map_zero]; rfl), map_zero, map_zero]
  map_add' y z := by
    rw [g_eq P hk ho σ (m := residueEmbeddingPreimage P ho y + residueEmbeddingPreimage P ho z)
      (by rw [map_add, j_apply_jinv, j_apply_jinv]; rfl), map_add, map_add]; rfl
  commutes' c := by
    have h : P.j (residueEmbeddingPreimage P ho (algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) c)) =
        algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) c := j_apply_jinv P ho _
    show P.j (sb P hk σ _) = _
    rw [residue_action_fixes_ratFunc_preimage P hk σ c _ h, h]

theorem gA_mem_ma_abar (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : gA P hk ho σ y ∈ MarkedLineTower l (abar u a) := by
  exact (AlgHom.fieldRange_of_normal (gA P hk ho σ)).le (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)

def eA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineTower l (abar u a) →ₐ[RatFunc (ClosureResidueField u)] MarkedLineTower l (abar u a) where
  toFun y := ⟨gA P hk ho σ y, gA_mem_ma_abar P hk ho σ y⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' y z := Subtype.ext (map_mul _ y z)
  map_zero' := Subtype.ext (map_zero _)
  map_add' y z := Subtype.ext (map_add _ y z)
  commutes' c := Subtype.ext ((gA P hk ho σ).commutes c)

def rA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineGaloisGroup l (abar u a) :=
  AlgEquiv.ofBijective (eA P hk ho σ)
    (haveI : Module.IsTorsionFree (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    Algebra.IsAlgebraic.algHom_bijective _)

theorem coe_rA_apply (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : ((rA P hk ho σ y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      g P hk ho σ y := rfl

def r (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) :
    MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l (abar u a) where
  toFun := rA P hk ho
  map_one' := by
    ext y
    rw [coe_rA_apply, g_eq P hk ho 1 (j_apply_jinv P ho y), residueAction_one, j_apply_jinv]; rfl
  map_mul' σ τ := by
    ext y
    rw [AlgEquiv.mul_apply, coe_rA_apply, coe_rA_apply, g_eq P hk ho _ (j_apply_jinv P ho y), residueAction_mul,
      g_eq P hk ho σ (m := sb P hk τ (residueEmbeddingPreimage P ho y)) (by rw [coe_rA_apply, g])]

theorem r_comp (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) :
    Comp l P hk (r P hk ho) := by
  intro σ x hx y hy
  show g P hk ho σ y = _
  rw [g_eq P hk ho σ hy.symm, sb_apply_residue]; rfl

set_option maxHeartbeats 800000 in
theorem r_cont (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) :
    Continuous (r P hk ho) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  let b := Module.finBasis (RatFunc (ClosureResidueField u)) E
  choose x hx using fun i => lift_w P ho ((b i : E) : MarkedLineTower l (abar u a))
  let E' := IntermediateField.adjoin (RatFunc (HE.Cl K)) (Set.range fun i => ((x i : P.w) : MarkedLineTower l a))
  have hE' : FiniteDimensional (RatFunc (HE.Cl K)) E' :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  refine Filter.mem_map.2 ((krullTopology_mem_nhds_one_iff _ _ _).2 ⟨E', hE', fun σ hσ => hEs ?_⟩)
  have hσ' := (IntermediateField.mem_fixingSubgroup_iff E' σ).1 hσ
  have hfix : ∀ i, r P hk ho σ ((b i : E) : MarkedLineTower l (abar u a)) = ((b i : E) : MarkedLineTower l (abar u a)) := by
    intro i
    apply Subtype.ext
    show g P hk ho σ _ = _
    rw [g_eq P hk ho σ (hx i), sb_apply_residue, ← hx i]
    congr 2
    exact Subtype.ext (hσ' _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  show r P hk ho σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro e he
  have he' : e = ∑ i, (b.repr ⟨e, he⟩ i) • ((b i : E) : MarkedLineTower l (abar u a)) := by
    have := congrArg E.val (b.sum_repr ⟨e, he⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  rw [he', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hfix]

theorem r_surj (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y)
    {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (hl : l.Prime) (hc : CharP (ClosureResidueField u) p) :
    Function.Surjective (r P hk ho) := by
  have : T2Space (MarkedLineGaloisGroup l (abar u a)) := krullTopology_t2
  have hcl : IsClosed (Set.range (r P hk ho)) := (isCompact_range (r_cont P hk ho)).isClosed
  let H : ClosedSubgroup (MarkedLineGaloisGroup l (abar u a)) :=
    { toSubgroup := (r P hk ho).range, isClosed' := by
        show IsClosed ((r P hk ho).range : Set (MarkedLineGaloisGroup l (abar u a)))
        rw [MonoidHom.coe_range]; exact hcl }
  have hfix : IntermediateField.fixedField (H : Subgroup (MarkedLineGaloisGroup l (abar u a))) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy
    obtain ⟨x, hx⟩ := lift_w P ho y
    obtain ⟨N, e, σs, hdvd, -, hsum⟩ := orbitSumFixedPrimePowerCard_holds (HE.Cl K) (RatFunc (HE.Cl K))
      (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a) (x : MarkedLineTower l a) ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)
    have hs_mem : (∑ i, σs i (x : MarkedLineTower l a)) ∈ P.w := sum_mem (fun i _ => (hk _ _).2 x.2)
    have hs_bot : (∑ i, σs i (x : MarkedLineTower l a)) ∈ (⊥ : IntermediateField (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot,
        IntermediateField.mem_fixedField_iff]
      intro τ _; exact hsum τ (Subgroup.mem_top τ)
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.1 hs_bot
    have hfO : f ∈ P.Ot := (mem_w_iff P f).1 (hf ▸ hs_mem)
    obtain ⟨gq, hgq⟩ := exists_ratFunc_eq_j_residue P f hfO
    have hw : (⟨algebraMap _ (MarkedLineTower l a) f, (mem_w_iff P f).2 hfO⟩ : P.w) = ∑ i, restrictToValuationRing P hk (σs i) x := by
      apply Subtype.ext
      rw [show ((∑ i, restrictToValuationRing P hk (σs i) x : P.w) : MarkedLineTower l a) = P.w.subtype (∑ i, restrictToValuationRing P hk (σs i) x) from rfl,
        map_sum]
      exact hf
    have hi : ∀ i, P.j (IsLocalRing.residue P.w (restrictToValuationRing P hk (σs i) x)) = y := by
      intro i
      rw [← sb_apply_residue, ← g_eq P hk ho (σs i) hx]
      exact congrArg Subtype.val (hy (r P hk ho (σs i)) ⟨σs i, rfl⟩)
    rw [hw, map_sum, map_sum] at hgq
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgq
    have hN0 : (N : AlgebraicClosure (RatFunc (ClosureResidueField u))) ≠ 0 := by
      intro h0
      obtain ⟨c, hc'⟩ := hdvd
      have h1 : (((l ^ e : ℕ) : ClosureResidueField u)) = 0 := by
        apply ((algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
          (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)))).injective
        rw [map_natCast, map_zero, hc', Nat.cast_mul, h0, zero_mul]
      have h2 : p ∣ l ^ e := (CharP.cast_eq_zero_iff (ClosureResidueField u) p _).1 h1
      exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h2))
    refine IntermediateField.mem_bot.2 ⟨gq / N, Subtype.ext ?_⟩
    show algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) (gq / N) = _
    rw [map_div₀, map_natCast, ← hgq, mul_div_cancel_left₀ _ hN0]
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h
  intro τ
  have hτ : τ ∈ (H : Subgroup (MarkedLineGaloisGroup l (abar u a))) := h ▸ Subgroup.mem_top τ
  exact hτ

end GaloisReductionSurjection

open GaloisReductionSurjection

theorem reductionContinuousSurjective_holds : ReductionContinuousSurjective := by
  intro K _ p l n a u hl _ _ hu P hk ho
  obtain ⟨_, hp, hpl, hc, -, -⟩ := hu
  exact ⟨r P hk ho, r_cont P hk ho, r_surj P hk ho hp hpl hl hc, r_comp P hk ho⟩

end G
end PadicSections
