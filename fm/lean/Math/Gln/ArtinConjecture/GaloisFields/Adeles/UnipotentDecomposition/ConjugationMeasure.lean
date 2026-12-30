import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnipotentDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.AdelicGroupSplitting
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.Shear
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.BlockDiagonal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def yM (N r : ℕ) (c : YCo k N r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := of fun i j : Fin N =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then c.1 ⟨(i, j), h.1, h'.1, h'.2⟩ else c.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0

theorem yfull_val (c : YCo k N r) :
    ((yfull N r c : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = yM N r c := by
  have ht : (yM N r c).IsUpperTriangular := fun i j (h : j < i) => by
    simp only [yM, of_apply]
    rw [if_neg h.ne', dif_neg fun h' => (lt_asymm h'.1 h).elim]
  have hdet : (yM N r c).det = 1 := by
    rw [Matrix.det_of_upperTriangular ht]
    exact Finset.prod_eq_one fun i _ => by simp [yM]
  have hu : IsUnit (yM N r c) := (Matrix.isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hu
  exact coe_unitOfMatrix_eq (yM N r c) (↑u⁻¹ : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (by rw [← hu, Units.mul_inv]) (by rw [← hu, Units.inv_mul])

theorem yfull_inj {c c' : YCo k N r} (h : yfull N r c = yfull N r c') : c = c' := by
  have e : yM N r c = yM N r c' := by rw [← yfull_val c, ← yfull_val c', h]
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := p
    simp only at h1 h2 h3
    have := congrFun (congrFun e i) j
    simp only [yM, of_apply, if_neg h1.ne] at this
    have hc : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := ⟨h1, by have : i.val < j.val := h1; omega, by have : i.val < j.val := h1; omega⟩
    rw [dif_pos hc, dif_pos hc, dif_pos (And.intro h2 h3), dif_pos (And.intro h2 h3)] at this
    exact this
  · obtain ⟨⟨i, j⟩, h1, h2, h3, h4⟩ := p
    have := congrFun (congrFun e i) j
    simp only [yM, of_apply, if_neg h1.ne] at this
    have hc : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := ⟨h1, h2, h3⟩
    rw [dif_pos hc, dif_pos hc, dif_neg h4, dif_neg h4] at this
    exact this

def LF (N r : ℕ) (P Q : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : QL.OffBlockIndex N r → RamanujanSelberg.Ad k :=
  fun p => ∑ q : QL.OffBlockIndex N r, Q p.1.1 q.1.1 * P q.1.2 p.1.2 * f q

def IsCornerUnitriangular (N r : ℕ) (P : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : Prop := ∀ i, P i i = 1 ∧ ∀ j, i ≠ j → P i j ≠ 0 →
  i < j ∧ ((i.val < r ∧ j.val < r) ∨ (N - r ≤ i.val ∧ N - r ≤ j.val))

theorem conj_coordinateMatrix_eq (hr : 2 * r < N) {P Q : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hP : IsCornerUnitriangular N r P) (hQ : IsCornerUnitriangular N r Q)
    (hQP : Q * P = 1) (c : YCo k N r) : Q * yM N r c * P = yM N r (c.1, LF N r P Q c.2) := by
  have e : ∀ c' : YCo k N r, yM N r c' = 1 + (yM N r c' - 1) := fun c' => by abel
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQP, e (c.1, LF N r P Q c.2)]
  congr 1
  have nz : ∀ a b : Fin N, (yM N r c - 1) a b ≠ 0 → a < b ∧ ¬ b.val < r ∧ ¬ N - r ≤ a.val := fun a b h => by
    by_contra h'
    apply h
    by_cases hab : a = b
    · subst hab; simp [yM]
    · simp only [Matrix.sub_apply, yM, of_apply, if_neg hab, dif_neg h', Matrix.one_apply_ne hab, sub_zero]
  have bb : ∀ i j a b : Fin N, Q i a * (yM N r c - 1) a b * P b j ≠ 0 →
      (a < b ∧ ¬ b.val < r ∧ ¬ N - r ≤ a.val) ∧ (i = a ∨ (i < a ∧ i.val < r ∧ a.val < r)) ∧
      (b = j ∨ (b < j ∧ N - r ≤ b.val ∧ N - r ≤ j.val)) := fun i j a b h => by
    obtain ⟨h₁, h₂, h₃⟩ := nz a b (fun z => h (by rw [z, mul_zero, zero_mul]))
    refine ⟨⟨h₁, h₂, h₃⟩, ?_, ?_⟩
    · rcases eq_or_ne i a with e | e
      · exact Or.inl e
      · obtain ⟨u, v | v⟩ := (hQ i).2 a e (fun z => h (by rw [z, zero_mul, zero_mul]))
        · exact Or.inr ⟨u, v⟩
        · exact absurd v.2 h₃
    · rcases eq_or_ne b j with e | e
      · exact Or.inl e
      · obtain ⟨u, v | v⟩ := (hP b).2 j e (fun z => h (by rw [z, mul_zero]))
        · exact absurd v.1 h₂
        · exact Or.inr ⟨u, v⟩
  ext i j
  have hs : (Q * (yM N r c - 1) * P) i j = ∑ x : Fin N × Fin N, Q i x.1 * (yM N r c - 1) x.1 x.2 * P x.2 j := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [hs]
  by_cases hc : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val
  · by_cases hm : r ≤ i.val ∧ j.val < N - r
    · rw [Fintype.sum_eq_single (i, j)]
      · rw [(hQ i).1, (hP j).1, one_mul, mul_one]
        simp only [Matrix.sub_apply, yM, of_apply, if_neg hc.1.ne, dif_pos hc, dif_pos hm]
      · rintro ⟨a, b⟩ hab
        by_contra h
        obtain ⟨-, hi, hj⟩ := bb i j a b h
        rcases hi with rfl | ⟨-, h1, -⟩
        · rcases hj with rfl | ⟨-, -, h2⟩
          · exact hab rfl
          · omega
        · omega
    · simp only [Matrix.sub_apply, yM, of_apply, if_neg hc.1.ne, dif_pos hc, dif_neg hm, Matrix.one_apply_ne hc.1.ne,
        sub_zero, LF]
      refine (Fintype.sum_of_injective (fun q : QL.OffBlockIndex N r => q.1) Subtype.val_injective _ _ (fun x hx => ?_)
        (fun q => ?_)).symm
      · by_contra h
        obtain ⟨a, b⟩ := x
        obtain ⟨⟨h1, h2, h3⟩, hi, hj⟩ := bb i j a b (by simpa [Matrix.sub_apply, yM] using h)
        refine hx ⟨⟨(a, b), h1, h2, h3, ?_⟩, rfl⟩
        rintro ⟨h4, h5⟩
        simp only at h4 h5
        rcases hi with rfl | ⟨-, -, h6⟩
        · rcases hj with rfl | ⟨-, h7, -⟩
          · exact hm ⟨h4, h5⟩
          · omega
        · omega
      · obtain ⟨⟨a, b⟩, h1, h2, h3, h4⟩ := q
        have hq : a < b ∧ ¬ b.val < r ∧ ¬ N - r ≤ a.val := ⟨h1, h2, h3⟩
        have hab : a ≠ b := hq.1.ne
        simp only [if_neg hab, dif_pos hq, dif_neg h4, Matrix.one_apply_ne hab, sub_zero]
        ring
  · rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · subst hij; simp [yM]
      · simp only [Matrix.sub_apply, yM, of_apply, if_neg hij, dif_neg hc, Matrix.one_apply_ne hij, sub_zero]
    · rintro ⟨a, b⟩ -
      by_contra h
      obtain ⟨⟨h1, h2, h3⟩, hi, hj⟩ := bb i j a b h
      apply hc
      rcases hi with rfl | ⟨h4, h5, h6⟩ <;> rcases hj with rfl | ⟨h7, h8, h9⟩
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1.trans h7, by omega, h3⟩
      · exact ⟨h4.trans h1, h2, by omega⟩
      · exact ⟨(h4.trans h1).trans h7, by omega, by omega⟩

theorem exists_bijective_ubA_eq_conj (g : GlobalChoices k) (hr : 2 * r < N) (x₁ x₃ : AdelicUpperUnipotent k r) :
    ∃ T : ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) → ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)),
    MeasurePreserving T (bM g N r) (bM g N r) ∧ Function.Bijective T ∧
    ∀ b, ubA g N r (T b) = (dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * ubA g N r b * dg N r (x₁ : RamanujanSelberg.G k r) x₃ := by
  let T : ∀ y₁ y₃ : RamanujanSelberg.G k r, ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) →
      ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :=
    fun y₁ y₃ b => (b.1, LF N r (dgM N r y₁ y₃) (dgM N r y₁⁻¹ y₃⁻¹) b.2)
  have key : ∀ y₁ y₃ : RamanujanSelberg.G k r, y₁ ∈ AdelicUpperUnipotent k r → y₃ ∈ AdelicUpperUnipotent k r → ∀ b,
      ubA g N r (T y₁ y₃ b) = (dg N r y₁ y₃)⁻¹ * ubA g N r b * dg N r y₁ y₃ := fun y₁ y₃ h₁ h₃ b => by
    rw [blockDiagonalElement_inv hr]
    refine Units.ext ?_
    simp only [Units.val_mul, ubA]
    rw [yfull_val, yfull_val, coe_blockDiagonal hr, coe_blockDiagonal hr]
    exact (conj_coordinateMatrix_eq hr (fun i => blockDiagonalMatrix_diag_and_support h₁ h₃ i) (fun i => blockDiagonalMatrix_diag_and_support (inv_mem h₁) (inv_mem h₃) i)
      (by rw [blockDiagonalMatrix_mul₂ hr]; simp [blockDiagonalMatrix_one₂]) ((fun p => (b.1 p).1), b.2)).symm
  have inj : ∀ b b', ubA g N r b = ubA g N r b' → b = b' := fun b b' h => by
    have h' := yfull_inj h
    exact Prod.ext (funext fun p => Subtype.ext (congrFun (congrArg Prod.fst h') p)) (congrArg Prod.snd h' :)
  refine ⟨T x₁ x₃, ?_, ?_, key _ _ x₁.2 x₃.2⟩
  · haveI : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
    haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
    haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
    haveI : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))
    haveI := g.hμ.1
    haveI := g.hμm.1
    have hcl : IsClosed (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) := by
      have e : (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) = {x | g.c x = -x} := by
        refine Set.Subset.antisymm (fun x hx => ?_) AddSubgroup.subset_closure
        induction hx using AddSubgroup.closure_induction with
        | mem x hx => exact hx
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [map_add, ha, hb, neg_add]
        | neg a _ ha =>
          simp only [Set.mem_setOf_eq] at ha ⊢
          rw [map_neg, ha]
      rw [e]
      exact isClosed_eq g.hc.1 continuous_neg
    haveI : LocallyCompactSpace (AntiInvariantAdeles g.c) := hcl.locallyCompactSpace
    haveI : SecondCountableTopology (AntiInvariantAdeles g.c) := TopologicalSpace.Subtype.secondCountableTopology _
    haveI : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
    haveI : BorelSpace (AntiInvariantAdeles g.c) := Subtype.borelSpace _
    haveI : SigmaFinite g.μm := inferInstance
    haveI : SigmaFinite g.μ := inferInstance
    have hmeas : Measurable (LF N r (dgM N r (x₁ : RamanujanSelberg.G k r) x₃) (dgM N r (x₁ : RamanujanSelberg.G k r)⁻¹ (x₃ : RamanujanSelberg.G k r)⁻¹)) := by
      refine measurable_pi_iff.2 fun p => ?_
      simp only [LF]
      exact Finset.measurable_sum _ fun q _ => (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply q)
    refine (MeasurePreserving.id _).prod (shear_rank g.μ (fun p : QL.OffBlockIndex N r => p.1.1.val + (N - p.1.2.val)) _ hmeas ?_)
    intro p b b' h
    rw [← sub_eq_zero]
    have hd : ∀ q : QL.OffBlockIndex N r, dgM N r (x₁ : RamanujanSelberg.G k r)⁻¹ (x₃ : RamanujanSelberg.G k r)⁻¹ p.1.1 q.1.1 *
        dgM N r (x₁ : RamanujanSelberg.G k r) x₃ q.1.2 p.1.2 * (b q - b' q) = if q = p then b p - b' p else 0 := fun q => by
      split_ifs with e
      · subst e
        rw [(blockDiagonalMatrix_diag_and_support (inv_mem x₁.2) (inv_mem x₃.2) _).1, (blockDiagonalMatrix_diag_and_support x₁.2 x₃.2 _).1, one_mul, one_mul]
      · by_contra h0
        have a1 : q.1.1 = p.1.1 ∨ p.1.1 < q.1.1 := by
          rcases eq_or_ne p.1.1 q.1.1 with u | u
          · exact Or.inl u.symm
          · exact Or.inr ((blockDiagonalMatrix_diag_and_support (inv_mem x₁.2) (inv_mem x₃.2) _).2 _ u (fun z => h0 (by rw [z]; ring))).1
        have a2 : q.1.2 = p.1.2 ∨ q.1.2 < p.1.2 := by
          rcases eq_or_ne q.1.2 p.1.2 with u | u
          · exact Or.inl u
          · exact Or.inr ((blockDiagonalMatrix_diag_and_support x₁.2 x₃.2 _).2 _ u (fun z => h0 (by rw [z]; ring))).1
        have : p.1.1.val + (N - p.1.2.val) < q.1.1.val + (N - q.1.2.val) := by
          rcases a1 with u | u <;> rcases a2 with v | v
          · exact absurd (Subtype.ext (Prod.ext u v)) e
          all_goals (first | (have := congrArg Fin.val u; omega) | (have := congrArg Fin.val v; omega) | omega)
        exact h0 (by rw [h q this, sub_self, mul_zero])
    have : ∑ q : QL.OffBlockIndex N r, dgM N r (x₁ : RamanujanSelberg.G k r)⁻¹ (x₃ : RamanujanSelberg.G k r)⁻¹ p.1.1 q.1.1 *
        dgM N r (x₁ : RamanujanSelberg.G k r) x₃ q.1.2 p.1.2 * (b q - b' q) = b p - b' p := by
      rw [Finset.sum_congr rfl fun q _ => hd q, Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ _)]
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    simp only [LF]
    linear_combination this
  · refine Function.bijective_iff_has_inverse.2 ⟨T (x₁ : RamanujanSelberg.G k r)⁻¹ (x₃ : RamanujanSelberg.G k r)⁻¹, fun b => inj _ _ ?_, fun b => inj _ _ ?_⟩
    · rw [key _ _ (inv_mem x₁.2) (inv_mem x₃.2), key _ _ x₁.2 x₃.2, ← blockDiagonalElement_inv hr]
      group
    · rw [key _ _ x₁.2 x₃.2, key _ _ (inv_mem x₁.2) (inv_mem x₃.2), ← blockDiagonalElement_inv hr]
      group

end ArtinGaloisProofs.DiagonalConjugationMeasure

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.conjPreservesSectionMeasure_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjPreservesSectionMeasure := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjPreservesSectionMeasure
  intro k _ _ g N r _ hr x₁ x₃
  exact ArtinGaloisProofs.DiagonalConjugationMeasure.exists_bijective_ubA_eq_conj g hr x₁ x₃
