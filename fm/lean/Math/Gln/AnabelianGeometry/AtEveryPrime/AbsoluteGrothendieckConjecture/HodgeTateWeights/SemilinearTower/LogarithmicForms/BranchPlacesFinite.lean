import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.BranchPlacesFinite
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.BranchPlaces

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_finset_right_coset_representatives₂_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ R : Finset X.F, (∀ r ∈ R, r ∈ T.D) ∧ ∀ d ∈ T.D, ∃ r ∈ R, d * r⁻¹ ∈ V := by
  classical
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let _ : Fintype (X.F ⧸ V) := Fintype.ofFinite _
  let f : X.F ⧸ V → X.F := fun c =>
    if h : ∃ r ∈ T.D, (r : X.F ⧸ V) = c then (Classical.choose h)⁻¹ else 1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [f]
    split_ifs with h
    · exact T.D.inv_mem (Classical.choose_spec h).1
    · exact T.D.one_mem
  · intro d hd
    have h : ∃ r ∈ T.D, (r : X.F ⧸ V) = ((d⁻¹ : X.F) : X.F ⧸ V) := ⟨d⁻¹, T.D.inv_mem hd, rfl⟩
    refine ⟨f (d⁻¹ : X.F), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [f, dif_pos h, inv_inv]
    have h2 := (Classical.choose_spec h).2
    rw [QuotientGroup.eq] at h2
    have : d * Classical.choose h = ((Classical.choose h)⁻¹ * d⁻¹)⁻¹ := by group
    rw [this]
    exact V.inv_mem h2

theorem branch_places_finite_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (deBAtEveryPrime T.toPre0AtEveryPrime V).Finite := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨R, hR1, hR2⟩ := exists_finset_right_coset_representatives₂_atEveryPrime T.toPre0AtEveryPrime V hV
  let P : X.F × Place (Qb p) T.KK → Set (Place (Qb p) (T.M V)) := fun q =>
    {b | ∀ z : T.M V, z ∈ b.1 ↔ T.a q.1⁻¹ (z : T.KK) ∈ q.2.1}
  have hsub : ∀ q, (P q).Subsingleton := by
    intro q b hb b' hb'
    apply Subtype.ext
    ext z
    rw [hb z, hb' z]
  refine ((R ×ˢ S : Finset _).finite_toSet.biUnion fun q _ => (hsub q).finite).subset ?_
  rintro b ⟨O, ν, hO, hν, hne⟩
  have hν' : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨hνV, hM⟩ := (hν.1 ν).1 hν'
  have hD : ν ∈ T.D := hM.1
  obtain ⟨O0, hO0, e, he1, he2⟩ := hS O ⟨_, hD⟩ rfl
    (fun h => hne (SemidirectProduct.inl_injective (congrArg Subtype.val h)))
    (fun z => by rw [← towerAction_eq_act_inl₃_atEveryPrime hD]; exact hM.2 z)
  have he : (e : ArithmeticSemidirectProductAtEveryPrime A) = SemidirectProduct.inl (e : ArithmeticSemidirectProductAtEveryPrime A).left := by
    refine SemidirectProduct.ext rfl ?_
    rw [he1]; rfl
  set d := (e : ArithmeticSemidirectProductAtEveryPrime A).left
  have hdD : d ∈ T.D := by
    show SemidirectProduct.inl d ∈ T.E
    rw [← he]; exact e.2
  have hact : ∀ z, T.act e z = T.a d z := by
    intro z; rw [towerAction_eq_act_inl₃_atEveryPrime hdD]; congr 2; exact Subtype.ext he
  obtain ⟨r, hr, hrV⟩ := hR2 d hdD
  have hrD := hR1 r hr
  refine Set.mem_biUnion (x := (r, O0)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr, hO0⟩)) ?_
  intro z
  have hvD : d * r⁻¹ ∈ T.D := T.D.mul_mem hdD (T.D.inv_mem hrD)
  have h1 : T.a (d * r⁻¹)⁻¹ (z : T.KK) = z := towerAction_apply_of_mem_fixed_field_atEveryPrime ⟨T.D.inv_mem hvD, V.inv_mem hrV⟩ _ z.2
  have h2 : (d⁻¹ : X.F) = r⁻¹ * (d * r⁻¹)⁻¹ := by group
  have h3 : T.a d⁻¹ (z : T.KK) = T.a r⁻¹ (z : T.KK) := by
    rw [h2, towerAction_mul₃_atEveryPrime (T.D.inv_mem hrD) (T.D.inv_mem hvD), h1]
  have h4 := he2 (T.a d⁻¹ (z : T.KK))
  rw [hact, towerAction_apply_inv_apply₂_atEveryPrime hdD] at h4
  rw [← h3, h4, ← hO]
  rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
