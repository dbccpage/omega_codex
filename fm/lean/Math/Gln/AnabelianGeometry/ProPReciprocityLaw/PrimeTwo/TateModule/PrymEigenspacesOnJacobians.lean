import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembers
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Matrix Module ProP.Family ProP.Motives ProP.Motives.GlobalMembers Forms.Rigidity ProP.Descent.Levels
open Varieties (rosati)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {k P : Type} [Field k] [Group P] [TopologicalSpace P]

open CurveMembers in
theorem nonempty_levelJacobian [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (jacobians : JacobiansExist p) {g : ℕ} (hP : IsProSurfaceGroup p g P) (κ : k ≃+* ℂ)
    (C : Curve p k P) (U : OpenNormalSubgroup P) : Nonempty (LevelJacobian κ.toRingHom C U.toSubgroup) := by
  let := κ.symm.toRingHom.toAlgebra
  let := ((algebraMap k C.E).comp κ.symm.toRingHom).toAlgebra
  have : IsScalarTower ℂ k C.E := .of_algebraMap_eq' rfl
  have hκ (c : k) : algebraMap ℂ k (κ c) = c := κ.symm_apply_apply c
  have := isFunctionField_complex C U hκ
  obtain ⟨n, Ω, b, hJ⟩ := jacobians _ (fn ℂ (C.level U.toSubgroup))
  have hΩ := hJ.isPeriodMatrix
  obtain ⟨T, hfin, hT⟩ : ∃ T : Set P, T.Finite ∧ Dense (Subgroup.closure T : Set P) := by
    obtain ⟨T, hfin, hT⟩ := exists_generators hP (U := ⊤) isOpen_univ
    refine ⟨Subgroup.subtype ⊤ '' T, hfin.image _, ?_⟩
    rw [← MonoidHom.map_closure]
    exact Subgroup.topEquiv.surjective.denseRange.dense_image continuous_subtype_val hT
  obtain ⟨B, hB⟩ := exists_basis C U hκ hJ
  choose φ hφ hb hLie using exists_isHom_deck C U hκ hJ
  have conj (δ x : P) : coordinates B (δ * x * δ⁻¹) = (rosati (φ δ⁻¹)).map Int.cast *ᵥ coordinates B x := by
    have := hB (MulSemiringAction.toRingEquiv P C.E δ⁻¹) (δ⁻¹ * · * δ) (deck C U δ⁻¹).toRingEquiv 1 _
      (by simp [mul_smul]) (fun γ => by rw [U.isNormal'.mem_comm_iff, mul_inv_cancel_left]) (fun _ => rfl)
      ((deck C U δ⁻¹).restrictScalars ℂ).commutes (hb δ⁻¹) (δ * x * δ⁻¹)
    rw [rosati_map]
    simpa [mul_assoc] using this.symm
  have ext {A A' : Matrix _ _ ℤ} (h : ∀ x, A.map Int.cast *ᵥ coordinates B x = A'.map Int.cast *ᵥ coordinates B x) :
      A = A' := map_injective Int.cast_injective (eq_of_mulVec_coordinates B h)
  refine ⟨{
    g := n, Ω, isPeriodMatrix := hΩ, basis := B
    isDefinedOver := isDefinedOver_level C U hκ hJ hfin hT
    deck.toFun δ := rosati (φ δ⁻¹)
    deck.map_one' := ext fun x => by rw [← conj]; simp
    deck.map_mul' γ δ := ext fun x => by
      rw [← conj, Subvarieties.intCast_mul, ← mulVec_mulVec, ← conj, ← conj]
      simp [mul_assoc]
    isHom δ := Varieties.isHom_rosati hΩ hΩ (hφ _)
    coordinates_conj := conj
    isLieEigenvalue hn δ ζ hζ := isLieEigenvalue_rosati hΩ (hφ _) <| hLie _ hn _ fun m hm => by
      rw [← star_pow, hζ m (by simpa using hm), star_one]
    equivariant := ?_ }⟩
  obtain ⟨s, hs⟩ := eventually_globalGalois.1 hJ.exists_isTateMatrix
  obtain ⟨s', -, hs'⟩ := Varieties.exists_finset_tate (l := 3) (by decide) hΩ 0
  filter_upwards [C.eventually_mem_galois, C.eventually_mem_iff_aut_mem U.toOpenSubgroup,
    s.eventually_all.2 fun y _ => C.eventually_lift_eq y.1,
    s'.eventually_all.2 fun z _ => mem_iInf_of_mem (κ.symm z) (mem_principal_self _)]
    with σ hσ hU hfix hfix' σ' hσ'
  let t : RingAut (C.level U.toSubgroup) := (C.lift σ).restrict _ _ fun y => by
    rw [lift_mem_level, C.mem_level]
    simp only [← hU]
  have ht (c : ℂ) : t (algebraMap ℂ _ c) = algebraMap ℂ _ (σ' c) := Subtype.ext (lift_complex C hκ hσ hσ' c)
  obtain ⟨γ, hγ, hb⟩ := hs t (fun y hy => Subtype.ext (hfix y hy)) σ' ht
  refine ⟨γ, hγ, fun x => ?_⟩
  have key := hB (C.lift σ) (C.aut σ) t σ' _ (C.lift_smul σ) hU (fun _ => rfl) ht hb x
  have weil : (γ.map PadicInt.Coe.ringHom)ᵀ * riemannForm ℚ_[p] n * γ.map PadicInt.Coe.ringHom =
      ((cyclotomicCharacter ℂ p σ' : ℤ_[p]) : ℚ_[p]) • riemannForm ℚ_[p] n := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)).mapMatrix <| multiplier_of_isTateMatrix hΩ hΩ
      (hs' σ' fun z hz => by simpa [hfix' z hz] using hσ' (κ.symm z)).1 hγ
    simp only [map_mul, RingHom.mapMatrix_apply, transpose_map, map_smul' _ _ _ (map_mul _),
      map_riemannForm] at this
    exact this
  exact eq_mulVec_of_similitude (by simp) weil key

theorem curveMembersAreEigenspaces (jacobians : JacobiansExist p) : CurveMembersAreEigenspaces p := by
  intro g P _ _ _ _ _ _ k _ κ C t hP hg ht hne
  obtain ⟨J : LevelJacobian _ C t.ker⟩ := nonempty_levelJacobian jacobians hP κ C ⟨⟨t.ker, ht⟩, t.normal_ker⟩
  have := t.ker.quotient_finite_of_isOpen ht
  have := Fintype.ofFinite (P ⧸ t.ker)
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ γ, ∃ n : ℕ, t (δ ^ n) = t γ := by
    have := isCyclic_of_injective_ringHom ((Units.coeHom _).comp (QuotientGroup.kerLift t))
      (Units.val_injective.comp (QuotientGroup.kerLift_injective t))
    obtain ⟨δ, hδ⟩ := QuotientGroup.exists_mk.1 (IsCyclic.exists_monoid_generator (α := P ⧸ t.ker))
    exact ⟨δ, fun γ => (hδ γ).imp fun n h => congrArg (QuotientGroup.kerLift t) h⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Fact.out).1 <| orderOf_dvd_of_pow_eq_one (x := t δ) <|
    DFunLike.congr_fun (Character.exists_pow_eq_one hP.1 ht).choose_spec δ
  refine ⟨{ J with
    φ := J.deck δ, isHom := J.isHom δ, eigenvalue := t δ, incl := J.incl
    injective := J.incl_injective hP ht
    mem_range v := (J.mem_range_incl hP ht v).trans ⟨fun h => h δ, fun h γ => ?_⟩
    equivariant := ?_ }, a, 1, Nat.pos_of_ne_zero fun h => hne (MonoidHom.ext fun γ => ?_), one_pos,
    by simpa [← ha] using IsPrimitiveRoot.orderOf (t δ), fun ζ hζ => ?_⟩
  · obtain ⟨n, hn⟩ := hδ γ
    rw [← hn, ← J.deck.eq_iff.2 (J.deck_eq_one (t.eq_iff.1 hn)), map_pow, map_pow, Units.val_pow_eq_pow_val]
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Subvarieties.intCast_mul, ← mulVec_mulVec, h, mulVec_smul, ih, pow_succ', mul_smul]
  · filter_upwards [J.equivariant, C.eventually_inv_mul_aut_mem ⟨t.ker, ht⟩] with σ h hσ σ' hσ'
    obtain ⟨γ, hγ, h⟩ := h σ' hσ'
    exact ⟨γ, hγ, J.incl_memberAction hP ht ⟨C.continuous_aut σ, fun x => t.eq_iff.2 (hσ x)⟩
      fun x => J.tateClass_eq (h x)⟩
  · rw [h, pow_zero, orderOf_eq_one_iff] at ha
    simpa [ha, eq_comm] using hδ γ
  · rw [Nat.cast_one, one_mul]
    exact J.isLieEigenvalue (hg.trans (J.le_genus hP ht)) δ ζ fun n hn =>
      (hζ.pow_eq_one_iff_dvd n).2 (ha ▸ orderOf_dvd_of_pow_eq_one (by simpa using hn))

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
