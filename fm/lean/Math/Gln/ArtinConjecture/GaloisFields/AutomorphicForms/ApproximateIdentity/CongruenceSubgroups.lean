import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.ArchimedeanCoordinates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.CompactSubgroupConjugate
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Set IsDedekindDomain
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem valued_entry_le_one_of_mem_integralGL {v : RamanujanSelberg.Pl k} {x : GL (Fin r) (v.adicCompletion k)} (h : x ∈ RamanujanSelberg.KO v r) (i j : Fin r) :
    Valued.v (x.val i j) ≤ 1 ∧ Valued.v ((x⁻¹).val i j) ≤ 1 := by
  rw [ArtinGaloisProofs.LevelConjugation₂.mem_integralGL_iff₄] at h
  exact ⟨(HeightOneSpectrum.mem_adicCompletionIntegers (K := k) (v := v)).1 (h.1 i j),
    (HeightOneSpectrum.mem_adicCompletionIntegers (K := k) (v := v)).1 (h.2 i j)⟩

theorem val_mul_le {v : RamanujanSelberg.Pl k} {P Q : Matrix (Fin r) (Fin r) (v.adicCompletion k)} {c : WithZero (Multiplicative ℤ)}
    (hP : ∀ i l, Valued.v (P i l) ≤ 1) (hQ : ∀ l j, Valued.v (Q l j) ≤ c) (i j : Fin r) :
    Valued.v ((P * Q) i j) ≤ c := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  calc Valued.v (P i l) * Valued.v (Q l j) ≤ 1 * c := mul_le_mul' (hP i l) (hQ l j)
    _ = c := one_mul c

def LevelCongruenceCondition (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (g : RamanujanSelberg.G k r) : Prop := ∀ v, cpt v g ∈ RamanujanSelberg.KO v r ∧
  (v ∈ Sg → ∀ i j, Valued.v ((cpt v g).val i j - (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j) ≤
    Valued.v (N : v.adicCompletion k))

theorem valued_natCast_le_one (v : RamanujanSelberg.Pl k) (N : ℕ) : Valued.v (N : v.adicCompletion k) ≤ 1 := valued_natCast_le_one₃ v N

def CongruenceSubgroupAtPlaces (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) : Subgroup (RamanujanSelberg.G k r) where
  carrier := {g | LevelCongruenceCondition Sg N g}
  one_mem' := fun v => ⟨by rw [map_one]; exact (RamanujanSelberg.KO v r).one_mem, fun _ i j => by simp⟩
  mul_mem' := by
    intro g h hg hh v
    refine ⟨by rw [map_mul]; exact (RamanujanSelberg.KO v r).mul_mem (hg v).1 (hh v).1, fun hv i j => ?_⟩
    have e : (cpt v (g * h)).val - 1 = (cpt v g).val * ((cpt v h).val - 1) + ((cpt v g).val - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [← Matrix.sub_apply, e, Matrix.add_apply]
    refine Valuation.map_add_le _ (val_mul_le (fun i l => (valued_entry_le_one_of_mem_integralGL (hg v).1 i l).1)
      (fun l j => ?_) i j) ?_
    · rw [Matrix.sub_apply]; exact (hh v).2 hv l j
    · rw [Matrix.sub_apply]; exact (hg v).2 hv i j
  inv_mem' := by
    intro g hg v
    refine ⟨by rw [map_inv]; exact (RamanujanSelberg.KO v r).inv_mem (hg v).1, fun hv i j => ?_⟩
    have e : (cpt v g⁻¹).val - 1 = -((cpt v g)⁻¹.val * ((cpt v g).val - 1)) := by
      rw [map_inv, mul_sub, Units.inv_mul, mul_one]; abel
    rw [← Matrix.sub_apply, e, Matrix.neg_apply, Valuation.map_neg]
    refine val_mul_le (fun i l => (valued_entry_le_one_of_mem_integralGL (hg v).1 i l).2) (fun l j => ?_) i j
    rw [Matrix.sub_apply]; exact (hg v).2 hv l j

theorem mem_congruenceSubgroupAtPlaces {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {g : RamanujanSelberg.G k r} : g ∈ CongruenceSubgroupAtPlaces Sg N ↔ LevelCongruenceCondition Sg N g := Iff.rfl

theorem entry_cont (i j : Fin r) : Continuous fun g : RamanujanSelberg.G k r => g.val i j :=
  (Units.continuous_val (M := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).matrix_elem i j

theorem entry_inv_cont (i j : Fin r) : Continuous fun g : RamanujanSelberg.G k r => (g⁻¹).val i j :=
  (entry_cont i j).comp continuous_inv

theorem cpt_entry_cont (v : RamanujanSelberg.Pl k) (i j : Fin r) : Continuous fun g : RamanujanSelberg.G k r => (cpt v g).val i j :=
  (RestrictedProduct.continuous_eval v).comp (continuous_snd.comp (entry_cont i j))

theorem isOpen_congruenceSubgroup₂ (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) : IsOpen ((CongruenceSubgroupAtPlaces (r := r) Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) := by
  have hO : ∀ v : RamanujanSelberg.Pl k, IsOpen (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => Valued.isOpen_valuationSubring _
  have hN0 : ∀ v : RamanujanSelberg.Pl k, (N : v.adicCompletion k) ≠ 0 := fun v => by exact_mod_cast hN.ne'
  have e : ((CongruenceSubgroupAtPlaces (r := r) Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) =
      (⋂ i, ⋂ j, {g : RamanujanSelberg.G k r | ∀ v, (cpt v g).val i j ∈ v.adicCompletionIntegers k}) ∩
      (⋂ i, ⋂ j, {g : RamanujanSelberg.G k r | ∀ v, (cpt v g⁻¹).val i j ∈ v.adicCompletionIntegers k}) ∩
      ⋂ v ∈ Sg, ⋂ i, ⋂ j, {g : RamanujanSelberg.G k r | ((cpt v g).val i j - (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j) *
        (N : v.adicCompletion k)⁻¹ ∈ v.adicCompletionIntegers k} := by
    ext g
    simp only [SetLike.mem_coe, mem_congruenceSubgroupAtPlaces, LevelCongruenceCondition, mem_inter_iff, mem_iInter, mem_ofPred_eq, ArtinGaloisProofs.LevelConjugation₂.mem_integralGL_iff₄, map_inv]
    constructor
    · intro h
      refine ⟨⟨fun i j v => (h v).1.1 i j, fun i j v => (h v).1.2 i j⟩, fun v hv i j => ?_⟩
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ ((h v).2 hv i j) zero_le
    · rintro ⟨⟨h1, h2⟩, h3⟩ v
      refine ⟨⟨fun i j => h1 i j v, fun i j => h2 i j v⟩, fun hv i j => ?_⟩
      have := h3 v hv i j
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀] at this
      have hne : Valued.v (N : v.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 (hN0 v)
      calc _ = Valued.v ((cpt v g).val i j - (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j) *
            (Valued.v (N : v.adicCompletion k))⁻¹ * Valued.v (N : v.adicCompletion k) := by
            rw [inv_mul_cancel_right₀ hne]
        _ ≤ 1 * Valued.v (N : v.adicCompletion k) := mul_le_mul' this le_rfl
        _ = _ := one_mul _
  rw [e]
  refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, x v ∈ v.adicCompletionIntegers k} :=
      RestrictedProduct.isOpen_forall_mem hO
    exact this.preimage (continuous_snd.comp (entry_cont i j))
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, x v ∈ v.adicCompletionIntegers k} :=
      RestrictedProduct.isOpen_forall_mem hO
    exact this.preimage (continuous_snd.comp (entry_inv_cont i j))
  · refine isOpen_biInter_finset fun v _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (hO v).preimage (((cpt_entry_cont v i j).sub continuous_const).mul continuous_const)


def congruenceIndicator (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) : RamanujanSelberg.G k r → ℂ :=
  Set.indicator ((CongruenceSubgroupAtPlaces Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) fun _ => 1

theorem isClopen_congruenceSubgroup (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) :
    IsClopen ((CongruenceSubgroupAtPlaces (r := r) Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) :=
  ⟨Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup₂ Sg N hN), isOpen_congruenceSubgroup₂ Sg N hN⟩

theorem continuous_congruenceIndicator (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) : Continuous (congruenceIndicator (r := r) Sg N) :=
  (isClopen_congruenceSubgroup Sg N hN).continuous_indicator continuous_const

theorem cpt_of_snd (c : RamanujanSelberg.G k r) (hc : ∀ i j, (c.val i j).2 = if i = j then 1 else 0) (v : RamanujanSelberg.Pl k) :
    cpt v c = 1 := by
  ext i j
  rw [cpt_apply, hc, Units.val_one, Matrix.one_apply]
  split_ifs <;> rfl

theorem mem_congruenceSubgroupAtPlaces_of_snd_eq_one {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} (c : RamanujanSelberg.G k r)
    (hc : ∀ i j, (c.val i j).2 = if i = j then 1 else 0) : c ∈ CongruenceSubgroupAtPlaces Sg N := by
  intro v
  rw [cpt_of_snd c hc v]
  exact ⟨(RamanujanSelberg.KO v r).one_mem, fun _ i j => by simp⟩

theorem isArchInvariantContinuous_congruenceIndicator [IsTotallyComplex k] (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) : IsArchInvariantContinuous (congruenceIndicator (r := r) Sg N) := by
  refine ⟨continuous_congruenceIndicator Sg N hN, fun g w M => ?_⟩
  have hm : (complexPlaceInclusion₂ w M : RamanujanSelberg.G k r) ∈ CongruenceSubgroupAtPlaces Sg N := mem_congruenceSubgroupAtPlaces_of_snd_eq_one _ (complexPlaceEmbedding_finite_entry w M)
  simp only [congruenceIndicator, Set.indicator, SetLike.mem_coe, Subgroup.mul_mem_cancel_right _ hm]

theorem congruenceIndicator_inv (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (g : RamanujanSelberg.G k r) : congruenceIndicator Sg N g⁻¹ = congruenceIndicator Sg N g := by
  simp only [congruenceIndicator, Set.indicator, SetLike.mem_coe, inv_mem_iff]

theorem congruenceIndicator_mul_right {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {c : RamanujanSelberg.G k r} (hc : c ∈ CongruenceSubgroupAtPlaces Sg N) (g : RamanujanSelberg.G k r) :
    congruenceIndicator Sg N (g * c) = congruenceIndicator Sg N g := by
  simp only [congruenceIndicator, Set.indicator, SetLike.mem_coe, Subgroup.mul_mem_cancel_right _ hc]

theorem congruenceIndicator_mul_left {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {c : RamanujanSelberg.G k r} (hc : c ∈ CongruenceSubgroupAtPlaces Sg N) (g : RamanujanSelberg.G k r) :
    congruenceIndicator Sg N (c * g) = congruenceIndicator Sg N g := by
  simp only [congruenceIndicator, Set.indicator, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hc]

section cpt
variable [IsTotallyComplex k]

def BoundedInfiniteAdeles₂ (R : ℝ) : Set (InfiniteAdeleRing k) := Set.pi univ fun w => (eC w) ⁻¹' Metric.closedBall 0 R

variable (k) in
def IntegralFiniteAdeles₅ : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := {x | ∀ v, x v ∈ v.adicCompletionIntegers k}

theorem isCompact_boundedInfiniteAdeles (R : ℝ) : IsCompact (BoundedInfiniteAdeles₂ (k := k) R) := by
  refine isCompact_univ_pi fun w => ?_
  exact (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 R)

theorem isCompact_BF : IsCompact (IntegralFiniteAdeles₅ k) := ArtinGaloisProofs.LevelSubgroupCompactOpen.integralFiniteAdeles_isOpen_and_isCompact.2

variable (r) in
def BoundedIntegralElements (R : ℝ) : Set (RamanujanSelberg.G k r) := {g | ∀ i j, (g.val i j).1 ∈ BoundedInfiniteAdeles₂ R ∧ (g.val i j).2 ∈ IntegralFiniteAdeles₅ k ∧
  ((g⁻¹).val i j).1 ∈ BoundedInfiniteAdeles₂ R ∧ ((g⁻¹).val i j).2 ∈ IntegralFiniteAdeles₅ k}

theorem isCompact_boundedIntegralElements (R : ℝ) : IsCompact (BoundedIntegralElements r (k := k) R) := by
  let B : Set (RamanujanSelberg.Ad k) := {x | x.1 ∈ BoundedInfiniteAdeles₂ R ∧ x.2 ∈ IntegralFiniteAdeles₅ k}
  have hB : IsCompact B := (isCompact_boundedInfiniteAdeles R).prod isCompact_BF
  let CM : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := (Set.pi univ fun _ => Set.pi univ fun _ => B :
    Set (Fin r → Fin r → RamanujanSelberg.Ad k))
  have hCM : IsCompact CM := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hB
  have h := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hCM.prod (hCM.image MulOpposite.continuous_op))
  convert h using 1
  ext g
  rw [mem_preimage, Set.mem_prod]
  constructor
  · intro hg
    exact ⟨fun i _ j _ => ⟨(hg i j).1, (hg i j).2.1⟩, ⟨(g⁻¹).val, fun i _ j _ => ⟨(hg i j).2.2.1, (hg i j).2.2.2⟩, rfl⟩⟩
  · rintro ⟨h1, y, hy, hyx⟩ i j
    have hy' : (g⁻¹).val = y := (congrArg MulOpposite.unop hyx).symm
    refine ⟨(h1 i trivial j trivial).1, (h1 i trivial j trivial).2, ?_, ?_⟩
    · rw [hy']; exact (hy i trivial j trivial).1
    · rw [hy']; exact (hy i trivial j trivial).2

theorem norm_archTupleOne_le_one (w : InfinitePlace k) (i j : Fin r) : ‖archTupleOne k r w i j‖ ≤ 1 := by
  simp only [archTupleOne]; split_ifs <;> simp

theorem bd_sub (ρ : ℝ) (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) :
    {g : RamanujanSelberg.G k r | (∀ w i j, ‖ArchimedeanCoordinates g w i j - archTupleOne k r w i j‖ ≤ ρ ∧ ‖ArchimedeanCoordinates g⁻¹ w i j - archTupleOne k r w i j‖ ≤ ρ) ∧
      g ∈ CongruenceSubgroupAtPlaces Sg N} ⊆ BoundedIntegralElements r (ρ + 1) := by
  rintro g ⟨h1, h2⟩ i j
  have a1 : ∀ h : RamanujanSelberg.G k r, (∀ w, ‖ArchimedeanCoordinates h w i j - archTupleOne k r w i j‖ ≤ ρ) → (h.val i j).1 ∈ BoundedInfiniteAdeles₂ (ρ + 1) := by
    intro h hh
    refine mem_univ_pi.2 fun w => ?_
    rw [mem_preimage, mem_closedBall_zero_iff]
    have := norm_le_insert' (ArchimedeanCoordinates h w i j) (archTupleOne k r w i j)
    change ‖ArchimedeanCoordinates h w i j‖ ≤ ρ + 1
    linarith [hh w, norm_archTupleOne_le_one (k := k) (r := r) w i j, norm_sub_norm_le (ArchimedeanCoordinates h w i j) (archTupleOne k r w i j)]
  refine ⟨a1 g fun w => (h1 w i j).1, fun v => ?_, a1 g⁻¹ fun w => (h1 w i j).2, fun v => ?_⟩
  · have := ((ArtinGaloisProofs.LevelConjugation₂.mem_integralGL_iff₄ v (cpt v g)).1 (h2 v).1).1 i j
    rwa [cpt_apply] at this
  · have := ((ArtinGaloisProofs.LevelConjugation₂.mem_integralGL_iff₄ v (cpt v g)).1 (h2 v).1).2 i j
    rwa [← map_inv, cpt_apply] at this

end cpt

end ArtinGaloisProofs.SmoothL2Approximation
