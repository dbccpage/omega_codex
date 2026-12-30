import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.IwahoriVectors.InnerProductVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.TranslateInvarianceKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.Linearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.InnerProductRightTranslates
open GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity (Uo_map_add Uo_map_smul translateSpan_le_of_mem₃)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem inv_unipotent_mul_diagonal_quotient {R : Type} [CommRing R] {n i : ℕ} (ϖ : Rˣ) (x y : Blk n i → R) : ((uni y * blockScalarDiagonal i ϖ)⁻¹ * (uni x * blockScalarDiagonal i ϖ) : GL (Fin n) R).inv = 1 - (ϖ⁻¹).val • blk (x - y) := by
  show (((uni y * blockScalarDiagonal i ϖ)⁻¹ * (uni x * blockScalarDiagonal i ϖ) : GL (Fin n) R)⁻¹).val = _
  rw [_root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (uni x)⁻¹]
  show Matrix.diagonal _ * ((1 - blk x) * (1 + blk y) * Matrix.diagonal _) = _
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, blk_mul, add_zero]
  ext a b
  rw [diagonal_mul, mul_diagonal]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, blk, of_apply, one_apply, smul_eq_mul, Pi.sub_apply]
  by_cases h : a.val < i ∧ i ≤ b.val
  · have : a ≠ b := by rintro rfl; omega
    simp only [dif_pos h, if_pos h.1, if_neg (not_lt.2 h.2), if_neg this]; ring
  · simp only [dif_neg h]
    by_cases e : a = b
    · subst e; split_ifs <;> simp_all
    · simp [e]

theorem nrm [AdeleTopologyProperties k] (B : AdelicAnalysis.AdeleComponentProperties k) (hr : St_res) (clX : ClassAdmissibility.ClassRightTranslate) (ipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} (C : AdelicAnalysis.AdelicGLComponentProperties k f.n) {ϖ : (v.adicCompletion k)ˣ} {ξ} {ψ : G k f.n → ℂ} (hϖ : Unif v ϖ) (hC : IsUnitaryCharactersOfLevel v ϖ.val ξ)
    (hD : TemperedEverywhere.DistinctOnUnits v f.n ξ) (hψ : InCuspidalClass f ψ) (hI : IwX v ϖ.val ξ ψ) {i : ℕ} (hi : i ≤ f.n) {c : ℂ} (hU : IwahoriHeckeOperator₆ v ϖ i ψ = c • ψ) : ‖c‖ = √(q v) ^ (i * (f.n - i)) := by
  obtain ⟨fin, r1, -, r3, r4⟩ := hr k v
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have e : IwahoriHeckeOperator₆ v ϖ i ψ = fun g => ∑ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, Tr f (finitePlaceEmbedding v) ψ (uni (IwahoriForms.lf v b) * blockScalarDiagonal i ϖ) g := by
    funext g; exact finsum_eq_sum_of_fintype _
  have e4 := formInner_smul_smul_self (f := f) c ψ
  rw [← hU, e, formInner_sum_translate_sum_translate (finitePlaceEmbedding v) clX ipT hψ, Finset.sum_congr rfl (g := fun _ => ip ψ ψ) fun b _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.card_b hi] at e4
  · have h1 : q v ^ (i * (f.n - i)) = ‖c‖ ^ 2 := by exact_mod_cast mul_right_cancel₀ (ipT k f ψ ψ hψ hψ).2.2 e4
    have q0 : 0 ≤ q v := Nat.cast_nonneg _
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← h1, ← pow_mul, mul_comm _ 2, pow_mul _ 2, Real.sq_sqrt q0]
  · rw [Finset.sum_eq_single b (fun b' _ hb => ?_) (by simp), ip_Tr_Tr_eq_inv_mul (finitePlaceEmbedding v) clX ipT hψ, inv_mul_cancel, Tr_one]
    rw [ip_Tr_Tr_eq_inv_mul (finitePlaceEmbedding v) clX ipT hψ]
    refine vanish B clX ipT C hC hD hψ hI (fun x => r4 ϖ x hϖ) _ _ (inv_unipotent_mul_diagonal_quotient ϖ _ _) (fun a => by simp [blk]) (fun a a' => ?_) ?_
    · simp only [blk, of_apply]
      split_ifs
      · exact norm_sub_le_of_norm_le₂ B (r1 _) (r1 _)
      · simp
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hb
      refine ⟨p.1.1, p.1.2, fun h => hp (r3 _ _ ?_).symm⟩
      simp only [blk, of_apply, dif_pos p.2] at h
      exact h

theorem fixK {n : ℕ} {t : v.adicCompletion k} {ξ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (ψ : G k n → ℂ) (hψ : IwX v t ξ ψ) : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t ψ := by
  intro κ hκ y
  have hdiag : ∀ a, ‖κ.val a a - 1‖ ≤ ‖t‖ := fun a => by
    have := hκ.2 a a
    rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
  have hne : ∀ a, κ.val a a ≠ 0 := fun a h0 => by
    have := hdiag a
    rw [h0, zero_sub, norm_neg, norm_one] at this
    linarith [hCh.2.1]
  rw [hψ κ hκ.1 (fun a => Units.mk0 _ (hne a)) (fun a => rfl) (fun a b hab => by
    have := hκ.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this) y]
  have : (∏ a : Fin n, ξ a (Units.mk0 _ (hne a)) : ℂˣ) = 1 := Finset.prod_eq_one fun a _ => hCh.2.2.1 a _ (hdiag a)
  rw [this]; simp

theorem eig [AdeleTopologyProperties k] (hj : LocalZetaFunction.CommutingJointEigenvector) (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hvPt : St_vPt) (huI1 : CharacterIwahoriOperatorPreserves) (huI2 : CharacterIwahoriOperatorsCommute) {f : Form k} {ϖ : (v.adicCompletion k)ˣ} {ξ} (hϖ : Unif v ϖ) (hCh : IsUnitaryCharactersOfLevel v ϖ.val ξ)
    (hCl : InCuspidalClass f f.φ) (hI : IwX v ϖ.val ξ f.φ) : ∃ ψ, InCuspidalClass f ψ ∧ IwX v ϖ.val ξ ψ ∧ ∃ c : ℕ → ℂ, ∀ i, 0 < i → i ≤ f.n → IwahoriHeckeOperator₆ v ϖ i ψ = c i • ψ := by
  have hfd := hvPt k v f f.φ ϖ hCl
  set V : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := {ψ | ψ ∈ spn {v} f.φ ∧ IwX v ϖ.val ξ ψ}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨(spn {v} f.φ).add_mem h1 h3, fun x hx d hd hl y => by simp only [Pi.add_apply, h2 x hx d hd hl y, h4 x hx d hd hl y, mul_add]⟩
      zero_mem' := ⟨(spn {v} f.φ).zero_mem, fun _ _ _ _ _ _ => by simp⟩
      smul_mem' := by
        rintro r a ⟨h1, h2⟩
        exact ⟨(spn {v} f.φ).smul_mem r h1, fun x hx d hd hl y => by simp only [Pi.smul_apply, h2 x hx d hd hl y, smul_eq_mul]; ring⟩ } with hV
  have hle : V ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} f.φ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) ϖ.val ψ} := by
    rintro ψ ⟨h1, h2⟩
    exact Submodule.subset_span ⟨h1, fixK hCh ψ h2⟩
  have : FiniteDimensional ℂ V := @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfd hle
  have hmem : ∀ (a : Fin f.n) (ψ : V), IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1 ∈ V := by
    intro a ψ
    obtain ⟨k1, k2⟩ := huI1 k v f.n ϖ _ ξ (a.val + 1) ψ.1 hϖ hCh a.isLt ψ.2.2
    exact ⟨translateSpan_le_of_mem₃ {v} f.φ ψ.1 ψ.2.1 k2, k1⟩
  set T : Fin f.n → Module.End ℂ V := fun a =>
    { toFun := fun ψ => ⟨IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1, hmem a ψ⟩
      map_add' := fun x y => Subtype.ext (Uo_map_add v ϖ _ _ _)
      map_smul' := fun r x => Subtype.ext (Uo_map_smul v ϖ _ r _) } with hT
  have hcomm : ∀ a b, Commute (T a) (T b) := fun a b => LinearMap.ext fun ψ => Subtype.ext
    (huI2 k v f.n ϖ _ ξ (a.val + 1) (b.val + 1) ψ.1 hϖ hCh a.isLt b.isLt ψ.2.2)
  have hψV : f.φ ∈ V := ⟨Submodule.subset_span ⟨1, ⟨map_one _, fun u _ => map_one _⟩, by simp⟩, hI⟩
  have : Nontrivial V := ⟨⟨⟨_, hψV⟩, 0, fun h => f.cusp.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨x, hx, c, hc⟩ := hj V _ T hcomm
  refine ⟨x.1, hclsp k f f.φ x.1 {v} hCl x.2.1 fun h => hx (Subtype.ext h), x.2.2, fun i => if h : i - 1 < f.n then c ⟨i - 1, h⟩ else 0, fun i hi hi' => ?_⟩
  have h := congrArg Subtype.val (hc ⟨i - 1, by omega⟩)
  simp only [dif_pos (show i - 1 < f.n by omega)]
  refine Eq.trans ?_ h
  show _ = IwahoriHeckeOperator₆ v ϖ (i - 1 + 1) x.1
  rw [show i - 1 + 1 = i by omega]

end GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
