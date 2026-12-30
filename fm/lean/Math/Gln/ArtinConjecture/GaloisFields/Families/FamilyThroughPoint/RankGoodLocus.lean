import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.IdempotentConstant
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_21rc
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {A : Type} [CommRing A]
  (πA : bT D c →+* A) (J : Ideal A)

theorem chart_dim (h62 : SimplePointLifting) (hC : C.FamilyComplexHypotheses) (hJ : Gd C πA J) (P : Ideal A) [P.IsPrime]
    (hP : ∃ a ∈ J, algebraMap A P.ResidueField a ≠ 0) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* P.ResidueField)
      (E : A') (m : ℕ),
      ρ.comp (algebraMap A A') = algebraMap A P.ResidueField ∧ ρ E = 1 ∧
      ∀ (L : Type) [Field L] (yb : A' →+* L), (∃ a ∈ J, yb (algebraMap A A' a) ≠ 0) → yb E ≠ 0 →
        C.hdim ((yb.comp (algebraMap A A')).comp πA) D.β = m := by
  have hy : ((algebraMap A P.ResidueField).comp πA).comp (levelwiseAlgebraMap D c) =
      (algebraMap A P.ResidueField).comp (πA.comp (levelwiseAlgebraMap D c)) := rfl
  obtain ⟨A', _, _, hA', ρ, hρ, r, I, hI, θ, e, -, -, hlift, hsum, ⟨rD, dD, f, g, -, -, -, -, -, -, -, -, -, hab⟩, -⟩ :=
    h62 B D c H C hC A (πA.comp (levelwiseAlgebraMap D c)) P _ hy (hJ _ _ hP).2
  have hb := (hab 0).2
  refine ⟨A', inferInstance, inferInstance, hA', ρ, (e.map fun p => p.2 * algebraMap A A' (πA p.1)).sum, rD D.β,
    hρ, ?_, ?_⟩
  · have := congrArg (Ideal.Quotient.lift I ρ fun _ ha => RingHom.mem_ker.mp (hI ha)) hsum
    rw [map_one, map_list_sum, List.map_map] at this
    rw [map_list_sum, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_)) this
    simp only [Function.comp_apply, map_mul, Ideal.Quotient.lift_mk]
    congr 1
    exact (RingHom.congr_fun hρ _).trans (RingHom.congr_fun hlift p.1).symm
  · intro L _ yb hgood hE
    obtain ⟨-, hsimp⟩ := hJ L (yb.comp (algebraMap A A')) hgood
    obtain ⟨hiff, hfac⟩ := hb L ((yb.comp (algebraMap A A')).comp πA) yb rfl (by
      intro h0
      apply hE
      rw [map_list_sum, List.map_map, ← h0]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      exact map_mul yb _ _)
    exact (hfac (hiff.1 hsimp.2.1)).2

theorem dim_const [IsDomain A] (h62 : SimplePointLifting) (hC : C.FamilyComplexHypotheses) (hJ : Gd C πA J)
    {L : Type} [Field L] (y : A →+* L) (hy : ∃ a ∈ J, y a ≠ 0) :
    C.hdim (y.comp πA) D.β = C.hdim ((algebraMap A (⊥ : Ideal A).ResidueField).comp πA) D.β := by
  obtain ⟨a, ha, hya⟩ := hy
  have ha0 : a ≠ 0 := fun h => hya (by rw [h, map_zero])
  have hgen : algebraMap A (⊥ : Ideal A).ResidueField a ≠ 0 := fun h => ha0 (by simpa using h)
  obtain ⟨A₀, _, _, _, ρ₀, E₀, m₀, hρ₀, hE₀, h₀⟩ := chart_dim πA J h62 hC hJ ⊥ ⟨a, ha, hgen⟩
  have hρ₀a : ρ₀ (algebraMap A A₀ a) ≠ 0 := by
    rw [show ρ₀ (algebraMap A A₀ a) = _ from RingHom.congr_fun hρ₀ a]
    exact hgen
  have d₀ := h₀ _ ρ₀ ⟨a, ha, hρ₀a⟩ (by rw [hE₀]; exact one_ne_zero)
  rw [hρ₀] at d₀
  let P : Ideal A := RingHom.ker y
  haveI : P.IsPrime := RingHom.ker_isPrime y
  have hPa : algebraMap A P.ResidueField a ≠ 0 := fun h => hya (by simpa [P] using h)
  obtain ⟨A₁, _, _, _, ρ₁, E₁, m₁, hρ₁, hE₁, h₁⟩ := chart_dim πA J h62 hC hJ P ⟨a, ha, hPa⟩
  let ι : P.ResidueField →+* L := Ideal.ResidueField.lift P y le_rfl (fun x hx => isUnit_iff_ne_zero.2 fun h => hx h)
  have hι : ∀ x, ι (algebraMap A P.ResidueField x) = y x := fun x => Ideal.ResidueField.lift_algebraMap P y _ _ x
  have d₁ := h₁ L (ι.comp ρ₁) ⟨a, ha, by
    show ι (ρ₁ (algebraMap A A₁ a)) ≠ 0
    rw [show ρ₁ (algebraMap A A₁ a) = _ from RingHom.congr_fun hρ₁ a, hι]
    exact hya⟩ (by show ι (ρ₁ E₁) ≠ 0; rw [hE₁, map_one]; exact one_ne_zero)
  rw [show (ι.comp ρ₁).comp (algebraMap A A₁) = y from by
    rw [RingHom.comp_assoc, hρ₁]; exact RingHom.ext hι] at d₁
  haveI : (RingHom.ker ρ₁).IsPrime := RingHom.ker_isPrime ρ₁
  haveI : (RingHom.ker ρ₁).LiesOver P := ⟨by
    show P = (RingHom.ker ρ₁).comap (algebraMap A A₁)
    rw [RingHom.comap_ker, hρ₁]
    exact (Ideal.ker_algebraMap_residueField P).symm⟩
  obtain ⟨Q, hQle, hQp, hQl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := P) (RingHom.ker ρ₁) bot_le
  let K₁ := FractionRing (A₁ ⧸ Q)
  let yη : A₁ →+* K₁ := (algebraMap (A₁ ⧸ Q) K₁).comp (Ideal.Quotient.mk Q)
  have hker : ∀ x, yη x = 0 ↔ x ∈ Q := fun x => by
    show algebraMap (A₁ ⧸ Q) K₁ (Ideal.Quotient.mk Q x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A₁ ⧸ Q) K₁), Ideal.Quotient.eq_zero_iff_mem]
  have hinj : ∀ x : A, yη (algebraMap A A₁ x) = 0 → x = 0 := fun x hx => by
    have := (hker _).1 hx
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over] at this
    simpa using this
  have dη := h₁ K₁ yη ⟨a, ha, fun h => ha0 (hinj a h)⟩ fun h => by
    have := hQle ((hker _).1 h)
    rw [RingHom.mem_ker, hE₁] at this
    exact one_ne_zero this
  let ι₀ : (⊥ : Ideal A).ResidueField →+* K₁ := Ideal.ResidueField.lift ⊥ (yη.comp (algebraMap A A₁)) bot_le
    (fun x hx => isUnit_iff_ne_zero.2 fun h => hx (by simpa using hinj x h))
  have hι₀ : ∀ x, ι₀ (algebraMap A (⊥ : Ideal A).ResidueField x) = yη (algebraMap A A₁ x) :=
    fun x => Ideal.ResidueField.lift_algebraMap ⊥ _ _ _ x
  have d₀η := h₀ K₁ (ι₀.comp ρ₀) ⟨a, ha, by
    show ι₀ (ρ₀ (algebraMap A A₀ a)) ≠ 0
    rw [show ρ₀ (algebraMap A A₀ a) = _ from RingHom.congr_fun hρ₀ a, hι₀]
    exact fun h => ha0 (hinj a h)⟩ (by show ι₀ (ρ₀ E₀) ≠ 0; rw [hE₀, map_one]; exact one_ne_zero)
  rw [show (ι₀.comp ρ₀).comp (algebraMap A A₀) = yη.comp (algebraMap A A₁) from by
    rw [RingHom.comp_assoc, hρ₀]; exact RingHom.ext hι₀] at d₀η
  rw [d₁, d₀, ← dη, d₀η]

end ArtinGaloisProofs.f2_21rc

theorem ArtinGalois.Fam.rkConn_holds : ArtinGalois.Fam.RkConn := by
  unfold ArtinGalois.Fam.RkConn
  intro h62 _ B D c H C hC χ0 φ0 Z hA x x' hx hx' h k hh
  obtain ⟨-, -, -, -, _, -, J, -, -, hgood, -⟩ := hA
  have hJ : ArtinGaloisProofs.f7_74.Gd C Z.π J := fun L _ y hy => by
    obtain ⟨hc, hu, -⟩ := (hgood L y).2 hy
    exact ⟨hc, hu.1⟩
  have hxJ := (hgood _ x).1 hx
  have hxJ' := (hgood _ x').1 hx'
  exact ⟨(ArtinGaloisProofs.f7_74.pred_const Z.π J h62 hC hJ hh x hxJ).trans (ArtinGaloisProofs.f7_74.pred_const Z.π J h62 hC hJ hh x' hxJ').symm,
    (ArtinGaloisProofs.f2_21rc.dim_const Z.π J h62 hC hJ x hxJ).trans (ArtinGaloisProofs.f2_21rc.dim_const Z.π J h62 hC hJ x' hxJ').symm⟩

end
