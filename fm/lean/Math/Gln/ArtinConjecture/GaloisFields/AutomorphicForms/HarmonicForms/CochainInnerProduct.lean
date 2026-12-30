import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.RepresentingMaps
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
open ArtinGalois.HarmonicCochainModel (groupAlgebraAdjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HeckeAdjointForm

theorem groupAlgebraAdjoint_single₂ {G : Type} [Group G] (u : G) (s : ℂ) :
    groupAlgebraAdjoint (MonoidAlgebra.single u s) = MonoidAlgebra.single u⁻¹ (conj s) := by
  rw [groupAlgebraAdjoint, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem groupAlgebraAdjoint_add₂ {G : Type} [Group G] (a b : MonoidAlgebra ℂ G) : groupAlgebraAdjoint (a + b) = groupAlgebraAdjoint a + groupAlgebraAdjoint b := by
  rw [groupAlgebraAdjoint, MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · rfl
  · intro; simp
  · intro; simp

theorem groupAlgebraAdjoint_zero₂ {G : Type} [Group G] : groupAlgebraAdjoint (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [groupAlgebraAdjoint]

theorem sub_alg_mem {G : Type} [Group G] {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y)
    {P : Submodule ℂ Y} (hP : ∀ u, ∀ z ∈ P, π u z ∈ P) (r : MonoidAlgebra ℂ G) {y : Y} (hy : y ∈ P) :
    π.asAlgebraHom r y ∈ P := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
  | single u s => rw [Representation.asAlgebraHom_single]; exact P.smul_mem _ (hP u y hy)

theorem avg {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (π : Representation ℂ G Y) (hπ : SymplecticTransfer.Smooth π) {K : Subgroup G} (hK : IsCompact (K : Set G))
    {P : Submodule ℂ Y} (hP : ∀ u, ∀ z ∈ P, π u z ∈ P) {d : Y} (hd : d ∈ P) :
    ∃ e ∈ P, (∀ k ∈ K, π k e = e) ∧ ∀ Φ : Y →+ ℂ, (∀ s : ℂ, ∀ z, s.im = 0 → Φ (s • z) = s * Φ z) →
      (∀ k ∈ K, ∀ z, Φ (π k z) = Φ z) → Φ e = Φ d := by
  let J : Subgroup K :=
    { carrier := {k | π k.1 d = d}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show π (a.1 * b.1) d = d
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        show π a.1⁻¹ d = d
        conv_lhs => rw [← show π a.1 d = d from ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hJ : IsOpen (J : Set K) := (hπ d).preimage continuous_subtype_val
  have : Finite (K ⧸ J) := Subgroup.quotient_finite_of_isOpen _ hJ
  have : Fintype (K ⧸ J) := Fintype.ofFinite _
  have well : ∀ a b : K, (a : K ⧸ J) = b → π a.1 d = π b.1 d := fun a b e => by
    have hm : π (a⁻¹ * b : K).1 d = d := (QuotientGroup.eq.1 e : a⁻¹ * b ∈ J)
    conv_lhs => rw [← hm]
    rw [← Module.End.mul_apply, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  let m : ℂ := (Fintype.card (K ⧸ J) : ℂ)
  have m0 : m ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨m⁻¹ • ∑ q : K ⧸ J, π q.out.1 d, P.smul_mem _ (P.sum_mem fun q _ => hP _ _ hd), fun k hk => ?_, fun Φ h1 h2 => ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun q => ?_
    rw [← Module.End.mul_apply, ← map_mul]
    refine well (⟨k, hk⟩ * q.out) _ ?_
    rw [QuotientGroup.out_eq']
    show _ = (⟨k, hk⟩ : K) • q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  · rw [h1 _ _ (by simp [m]), map_sum, Finset.sum_congr rfl fun q _ => h2 _ q.out.2 d, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    show m⁻¹ * m * Φ d = Φ d
    rw [inv_mul_cancel₀ m0, one_mul]

variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : UnitaryBaseChange.Sym G A ι κ}
  {w : S.CoefficientSystem δ} {g : UnitaryBaseChange.Glob G Gf} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
  {h : M.Y →ₗ[ℂ] AutomorphicCohomology.Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : AutomorphicCohomology.Frm G Gf ι δ}

def bB (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (y z : M.Y) : ℂ := ∑ p, ⟪i y p, i z p⟫_ℂ

theorem bB_pi_pi (he : ∀ x y p, i (M.π x y) p = g.π.ρ (g.j2 x) (i y p)) (u : Gf) (y z : M.Y) :
    bB i (M.π u y) (M.π u z) = bB i y z := by
  simp only [bB, he, LinearIsometryEquiv.inner_map_map]

theorem bB_groupAlgebraAdjoint_left (he : ∀ x y p, i (M.π x y) p = g.π.ρ (g.j2 x) (i y p)) (t : MonoidAlgebra ℂ Gf) (y z : M.Y) :
    bB i (M.π.asAlgebraHom (groupAlgebraAdjoint t) y) z = bB i y (M.π.asAlgebraHom t z) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [groupAlgebraAdjoint_zero₂, bB]
  | add a b ha hb =>
    simp only [groupAlgebraAdjoint_add₂, map_add, LinearMap.add_apply, bB, Pi.add_apply, inner_add_left, inner_add_right,
      Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb]
  | single u s =>
    have key : bB i (M.π u⁻¹ y) z = bB i y (M.π u z) := by
      rw [← bB_pi_pi he u, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [bB] at key
    simp only [groupAlgebraAdjoint_single₂, Representation.asAlgebraHom_single, LinearMap.smul_apply, bB, map_smul, Pi.smul_apply,
      inner_smul_left, inner_smul_right, Complex.conj_conj, ← Finset.mul_sum, key]

theorem eq_zero_of_bB_self_eq_zero (hi : Function.Injective i) {y : M.Y} (h0 : bB i y y = 0) : y = 0 := by
  refine hi ((funext fun p => ?_).trans (map_zero i).symm)
  have h1 : ∑ q, ‖i y q‖ ^ 2 = (0 : ℝ) := by
    have : ((∑ q, ‖i y q‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h0, bB, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    exact_mod_cast this
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).1 h1 p (Finset.mem_univ _)
  simpa using h2

theorem adj_act (hi : Function.Injective i) (he : ∀ x y p, i (M.π x y) p = g.π.ρ (g.j2 x) (i y p))
    (hπ : SymplecticTransfer.Smooth M.π) (H : AutomorphicCohomology.HarmonicRepresentatives w g i h) (hL : OpenLev L) (hK : IsCompact (L.K : Set Gf)) (hχ : ∀ k, L.χ k = 1)
    (hc : AutomorphicCohomology.Form w (latticeImage g) L c) (hs : AutomorphicCohomology.HasCompactSupportModLattice (latticeImage g) c) {P : Submodule ℂ M.Y} (hP : ∀ u, ∀ z ∈ P, M.π u z ∈ P)
    {t : MonoidAlgebra ℂ Gf} {s : ℂ} (hT : ∀ z ∈ P, (∀ k ∈ L.K, M.π k z = z) → M.π.asAlgebraHom t z = s • z)
    {y : M.Y} (hy : y ∈ P) (hyK : ∀ k ∈ L.K, M.π k y = y) :
    AutomorphicCohomology.formInnerProduct g c (AutomorphicCohomology.heckeActionForm (groupAlgebraAdjoint t) (h y)) = s * AutomorphicCohomology.formInnerProduct g c (h y) := by
  rw [heck_apply_eq_asAlgebraHom H]
  obtain ⟨e, eP, eK, eΦ⟩ := avg M.π hπ hK hP (sub_alg_mem M.π hP (groupAlgebraAdjoint t) hy)
  let Λ : M.Y →+ ℂ := AddMonoidHom.mk' (fun z => AutomorphicCohomology.formInnerProduct g c (h z)) (innr_map_add_right H hL hc hs)
  have h1 : ∀ z, z ∈ P → (∀ k ∈ L.K, M.π k z = z) → bB i e z = s * bB i y z := fun z zP zK => by
    let Φ : M.Y →+ ℂ := AddMonoidHom.mk' (fun v => bB i v z) fun a b => by
      simp only [bB, map_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
    have := eΦ Φ (fun r v hr => ?_) fun k hk v => ?_
    · refine this.trans ?_
      show bB i _ z = _
      rw [bB_groupAlgebraAdjoint_left he, hT z zP zK]
      simp only [bB, map_smul, Pi.smul_apply, inner_smul_right, Finset.mul_sum]
    · show bB i (r • v) z = r * bB i v z
      simp only [bB, map_smul, Pi.smul_apply, inner_smul_left, Finset.mul_sum, Complex.conj_eq_iff_im.2 hr]
    · show bB i (M.π k v) z = bB i v z
      conv_lhs => rw [← zK k hk]
      exact bB_pi_pi he k v z
  have h2 : e = conj s • y := by
    refine sub_eq_zero.1 (eq_zero_of_bB_self_eq_zero hi ?_)
    have dP : e - conj s • y ∈ P := P.sub_mem eP (P.smul_mem _ hy)
    have dK : ∀ k ∈ L.K, M.π k (e - conj s • y) = e - conj s • y := fun k hk => by
      rw [map_sub, map_smul, eK k hk, hyK k hk]
    have hd := h1 _ dP dK
    have hl : ∀ a b z, bB i (a - conj s • b) z = bB i a z - s * bB i b z := fun a b z => by
      simp only [bB, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, inner_sub_left, inner_smul_left, Complex.conj_conj,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hl, hd, sub_self]
  have h3 := eΦ Λ (fun r v hr => ?_) fun k hk v => innr_map_pi_eq_of_character_eq_one H hc hk (hχ _) v
  · show Λ _ = _
    rw [← h3, h2]
    show AutomorphicCohomology.formInnerProduct g c (h (conj s • y)) = _
    rw [innr_map_smul_right, Complex.conj_conj]
  · show AutomorphicCohomology.formInnerProduct g c (h (r • v)) = r * AutomorphicCohomology.formInnerProduct g c (h v)
    rw [innr_map_smul_right, Complex.conj_eq_iff_im.2 hr]

end ArtinGaloisProofs.HeckeAdjointForm
