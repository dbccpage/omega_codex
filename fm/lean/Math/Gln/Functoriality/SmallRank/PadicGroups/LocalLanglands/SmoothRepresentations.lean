import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct
open SymplecticTransfer hiding IndS
open PiTensorProduct LocalHarmonicAnalysis.Jac LB Lc Red Topology
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ} {ψ : AddChar (Fv F v) Circle}
theorem ind_adm (hπ : ∀ i, (π i).Good) : Admis (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z).rep := (glD v _).adm_iff.2 ⟨smooth_induced_rep, fun m hm => by
  show FiniteDimensional ℂ (fx _ (PrincipalCongruenceSubgroupGL v (Fin n) m))
  obtain ⟨S, hS, h⟩ := tens_adm (fun i => (π i).π) (fun i => (hπ i).1) (fun i => PrincipalCongruenceSubgroupGL v _ m)
    (fun i => principalCongruenceSubgroupGL_compact m) fun i => fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v _ (hπ i).1 (hπ i).2) (principalCongruenceSubgroupGL_open m)
  obtain ⟨T, hT, hT'⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) m) integralGLSubgroup_compact
  have inv : ∀ x : fx (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m), ∀ g, ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m,
      x.1.1 (g * j) = x.1.1 g := fun x g j hj => congrFun (congrArg Subtype.val (x.2 j hj)) g
  refine FiniteDimensional.of_injective (V₂ := T → S) (LinearMap.pi fun t =>
    (LinearMap.proj t.1 ∘ₗ (ParabolicInducedSpace β π z).subtype ∘ₗ (fx _ _).subtype).codRestrict S fun x => h _ fun l hl => ?_) ?_
  · have h1 : β.levi l ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => by
      by_cases e : β.blk b = β.blk a
      · simpa [Blocks.levi_val, Blocks.leviMatrix, e, one_apply] using (hl _).1 ⟨a, rfl⟩ ⟨b, e⟩
      · have : a ≠ b := by rintro rfl; exact e rfl
        simpa [Blocks.levi_val, Blocks.leviMatrix, e, this] using (pow_pos (inv_residueCard_pos₂ v) m).le
    have h2 := (mem_I.1 x.1.2).2 l _ t.1 (Blocks.hasLeviComponent_levi l)
    have h3 := inv x t.1 _ (principalCongruenceSubgroupGL_conj (inv_mem (hT t.1 t.2)) h1)
    simp only [act, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m (hl _)), Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one,
      one_smul] at h2
    rw [show t.1 * (t.1⁻¹ * β.levi l * t.1⁻¹⁻¹) = β.levi l * t.1 by group, h2] at h3
    exact h3
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    obtain ⟨l, p, k, hk, hp, rfl⟩ := LA.exists_parabolic_mul_integral β g
    obtain ⟨t, ht, e⟩ := hT' k hk
    have h1 : x.1.1 t = 0 := congrArg Subtype.val (congrFun hx ⟨t, ht⟩)
    have h2 := inv x t _ e
    rw [mul_inv_cancel_left, h1] at h2
    rw [(mem_I.1 x.1.2).2 l p k hp, h2]; simp⟩
theorem dual_quo (τ : Rp (GLv ι v)) (hs : Smooth τ.π) {A : Rp (GLv ι v)} (g : A.Good) (h : IsDual τ A) :
    ∃ (ρ : Rp (GLv ι v)) (p : τ.Y →ₗ[ℂ] ρ.Y), ρ.Good ∧ Function.Surjective p ∧ ∀ g f, p (τ.π g f) = ρ.π g (p f) := by
  obtain ⟨B, b0, hB⟩ := h
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v _ g.1 g.2) g.2
  have k : ∀ g x, A.π.dual g (B x) = B (τ.π g x) := fun g x => LinearMap.ext fun a =>
    (hB g x _).symm.trans (congrArg _ (pi_inv' g a))
  let T : τ.Y →ₗ[ℂ] sd A.π := B.codRestrict _ fun x => (smooth_iff.1 hs x).mono fun g e => by rw [k, e]
  have e : EqOn τ.π (sub A.π.dual _ (sd_inv A.π)) ⊤ T := fun g x _ => Subtype.ext (k g x).symm
  exact ⟨⟨_, sub A.π.dual _ (sd_inv A.π)⟩, T, ⟨sd_smooth _, i⟩, LinearMap.range_eq_top.1 ((Submodule.map_top T).symm.trans
    (e.surj i fun z => b0 (LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun z x)))), fun g f => e g f trivial⟩
theorem adm_quo (τ : Rp (GLv ι v)) (ha : Admis τ.π) [Nontrivial τ.Y] : ∃ (ρ : Rp (GLv ι v)) (p : τ.Y →ₗ[ℂ] ρ.Y),
    ρ.Good ∧ Function.Surjective p ∧ ∀ g f, p (τ.π g f) = ρ.π g (p f) := by
  let D := glD v ι
  have hd : Admis (sub τ.π.dual _ (sd_inv τ.π)) := D.adm_iff.2 ⟨sd_smooth _, fun m _ => by
    have := fd_adm ha (D.J_open m)
    refine FiniteDimensional.of_injective ((fx τ.π (D.J m)).subtype.dualMap ∘ₗ (sd τ.π).subtype ∘ₗ (fx _ _).subtype)
      ((injective_iff_map_eq_zero _).2 fun l hl => Subtype.ext (Subtype.ext (LinearMap.ext fun x => ?_)))
    rw [← dual_apply_ej_of_fixed ha.1 (D.J_cpt m) (l := l.1.1) fun j hj => congrArg Subtype.val (l.2 j hj)]
    exact LinearMap.congr_fun hl ⟨_, ej_mem_fx ha.1 (D.J_cpt m) x⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : τ.Y)
  obtain ⟨J, a, b, c⟩ := LocalHarmonicAnalysis.GelfandKazhdan.small_GL _ (smooth_iff.1 ha.1 x)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let l0 : sd τ.π := ⟨l ∘ₗ ej ha.1 b, mem_of_superset (a.mem_nhds J.one_mem) fun j hj => LinearMap.ext fun y =>
    congrArg l (ej_apply_translate ha.1 b (J.inv_mem hj) y)⟩
  have n0 : l0 ≠ 0 := fun e => by
    have := LinearMap.congr_fun (congrArg Subtype.val e) x
    simp [l0, ej_eq_self_of_mem_fx ha.1 b (show x ∈ fx τ.π J from c), hl] at this
  obtain ⟨y, -, y0, hy⟩ := D.exists_generatesIrreducible_of_admissible n0 (D.admissible_of_subquotient hd (subquotient_subrepresentation _))
  have i := hy.irr y0
  have s := smooth_sub hd.1 (gen_inv {y})
  refine dual_quo τ ha.1 (A := ⟨_, sub _ _ (gen_inv {y})⟩) ⟨s, i⟩ ⟨((sd τ.π).subtype ∘ₗ (gen _ {y}).subtype).flip,
    fun z => y0 (Subtype.ext (LinearMap.ext fun x => ?_)), fun g x a => congrArg a.1.1 (pi_inv g x)⟩
  exact LinearMap.congr_fun (LinearMap.congr_fun z x) ⟨y, mem_gen' rfl⟩
theorem ex_quo (hπ : ∀ i, (π i).Good) : ∃ ρ, Rp.Good ρ ∧ Quo (ParabolicInducedSpace β π z) ρ := by
  have : Nontrivial (AutomorphicComparison.invariantSubrepresentation _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z)).Y := Submodule.nontrivial_iff_ne_bot.2 (ind_ne hπ)
  obtain ⟨ρ, p, a, b, c⟩ := adm_quo (AutomorphicComparison.invariantSubrepresentation _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z)) (ind_adm hπ)
  exact ⟨ρ, a, AutomorphicComparison.quo_of _ p b c⟩
theorem gen_iff {ρ : Rp (GLv (Fin n) v)} : Generic ρ ψ ↔ ∃ Λ ≠ 0, WhF ρ ψ Λ :=
  ⟨fun ⟨_, ⟨Λ, h, y, e⟩, h0⟩ => ⟨Λ, by rintro rfl; exact h0 e, h⟩, fun ⟨Λ, h0, h⟩ =>
    let ⟨y, hy⟩ := DFunLike.ne_iff.1 h0
    ⟨_, ⟨Λ, h, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩⟩
theorem gen_tw {ρ : Rp (GLv (Fin n) v)} {c : GLv (Fin n) v →* ℂˣ} (h : ∀ g, ‖g.val.det‖ = 1 → c g = 1) :
    Generic (twC ρ c) ψ → Generic ρ ψ := fun a =>
  let ⟨Λ, a, b⟩ := gen_iff.1 a
  gen_iff.2 ⟨Λ, a, fun u hu y => by
    have := b u hu y
    rwa [show (twC ρ c).π u y = ρ.π u y by simp [twC, h u (by rw [hu.det, norm_one])]] at this⟩
theorem sc_unit {σ : Rp (GLv (Fin n) v)} (h : SC σ) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    Generic σ ψ ∧ IsDual σ (th σ) := by
  let D := glD v (Fin n)
  have := h.2.1.2.1
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  obtain ⟨χ, k1, k2⟩ := D.exists_tw (D.cen_scalar h.2.1.1 h.2.1.2)
  have hs := D.smooth_tw k1 h.2.1.1
  have cp := D.cusp_cpt hs (D.cusp_tw k1 (cusp_fin h.2.2))
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal hs (irr_tw h.2.1.2) cp k2
  let δ := mkSq _ hs (irr_tw h.2.1.2) hp fun y z =>
    let ⟨C, a, b⟩ := D.coef_cpt hs cp (χ := 1) (fun _ _ => rfl) (ip := ip) ⟨hp.1, hp.2.1, fun g x y => by simpa using hp.2.2 g x y⟩ y z
    ⟨C, a, fun g hg => b g (gl_G0 hg)⟩
  obtain ⟨Λ, a, b⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sqInt_generic (LocalHarmonicAnalysis.casselmanCriterionGL_holds (v := v)) δ hc h1
  refine ⟨gen_tw (c := χ) (fun g e => k1 g (gl_G0 e)) (gen_iff.2 ⟨Λ, a, b⟩), ?_⟩
  obtain ⟨Q, d, S, H⟩ := LocalHarmonicAnalysis.GelfandKazhdan.exists_gelfandKazhdanData_GL (n := n) hc h1
  obtain ⟨B, b0, hB⟩ := gelfandKazhdan_invariant_bilinForm_of_unitary ⟨LocalHarmonicAnalysis.GelfandKazhdan.small_GL, LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v _ δ.smooth δ.irr, δ.ip_pos, δ.ip_symm, δ.ip_inv⟩ H
    (fun u _ => by simp [Complex.mul_conj, Circle.normSq_coe]) MeasureTheory.Measure.haar δ.irr (l := Λ) b a
  refine ⟨B, b0, fun g y y' => ?_⟩
  have := hB g y y'
  simp only [inv_inv] at this
  change B ((χ g : ℂ) • σ.π g y) ((χ (starGL g) : ℂ) • σ.π (starGL g) y') = _ at this
  have e : χ (starGL g) * χ g = 1 := by
    rw [← map_mul]; refine k1 _ (gl_G0 ?_)
    rw [Units.val_mul, det_mul, norm_mul, show starGL g = it (rx Fin.revPerm g) from rfl, norm_det_invTranspose, det_reindexGL₂]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 g.det_ne_zero)
  show B (σ.π g y) (σ.π (starGL g) y') = B y y'
  simpa [← mul_assoc, ← Units.val_mul, e] using this
theorem gen_inv' {ρ : Rp (GLv (Fin n) v)} (a : Generic ρ ψ) : Generic ρ ψ⁻¹ :=
  let ⟨Λ, a, b⟩ := gen_iff.1 a
  gen_iff.2 ⟨Λ ∘ₗ ρ.π (dSign n _), fun e => a (LinearMap.ext fun y => by
    simpa [pi_inv'] using LinearMap.congr_fun e (ρ.π (dSign n _)⁻¹ y)), fun u hu y => by
    have := b (dSign n _ * u * (dSign n _)⁻¹) (hu.conj_diagonalGL _) (ρ.π (dSign n _) y)
    rw [superdiagonalSum_signDiagonal_conj] at this
    rw [AddChar.inv_apply', ← AddChar.map_neg_eq_inv]
    refine Eq.trans (congrArg Λ ?_) this
    rw [← pi_mul, ← pi_mul, inv_mul_cancel_right]⟩
theorem whittakerFunctional_transposeInverse_iff {ρ : Rp (GLv (Fin n) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ} : WhF (th ρ) ψ⁻¹ Λ ↔ WhF ρ ψ Λ :=
  ⟨fun h u hu y => by
    have : Λ (ρ.π (starGL (starGL u)) y) = _ * Λ y := h _ hu.star y
    simpa [starGL_starGL, superdiagonalSum_starGL hu] using this, fun h u hu y =>
    show Λ (ρ.π (starGL u) y) = _ * Λ y by simpa [superdiagonalSum_starGL hu] using h _ hu.star y⟩
theorem gen_th {ρ : Rp (GLv (Fin n) v)} (a : Generic ρ ψ) : Generic (th ρ) ψ⁻¹ :=
  let ⟨Λ, a, b⟩ := gen_iff.1 a; gen_iff.2 ⟨Λ, a, whittakerFunctional_transposeInverse_iff.2 b⟩
theorem whittakerModel_transposeInverse (ρ : Rp (GLv (Fin n) v)) : Wh (th ρ) ψ⁻¹ = tilde '' Wh ρ ψ := by
  have k : ∀ (Λ : ρ.Y →ₗ[ℂ] ℂ) y, tilde (fun g => Λ (ρ.π g (ρ.π (Jn n _) y))) = fun g => Λ (ρ.π (starGL g) y) :=
    fun Λ y => funext fun g => by
    rw [tilde, starGL_eq, ← pi_mul, show toGL (g⁻¹).valᵀ = invTranspose g from
      Units.ext (tv ((isUnit_transpose _).2 g⁻¹.isUnit))]
  ext W
  refine ⟨fun ⟨Λ, a, y, e⟩ => ⟨_, ⟨Λ, whittakerFunctional_transposeInverse_iff.1 a, _, rfl⟩, (k Λ y).trans e.symm⟩, ?_⟩
  rintro ⟨_, ⟨Λ, a, y, rfl⟩, rfl⟩
  refine ⟨Λ, whittakerFunctional_transposeInverse_iff.2 a, ρ.π (Jn n _)⁻¹ y, Eq.trans ?_ (k _ _)⟩
  rw [pi_inv']
theorem lFactor_and_dual_lFactor_of_le {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {P Pd ε} (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    LF ρ ρ' ψ P ∧ LF (th ρ) (th ρ') ψ⁻¹ Pd := by
  have e : ∀ {n m}, PsiJ (n := n) (m := m) ψ⁻¹ 0 = PsiJ ψ 0 := by
    intro n m; funext W W' s; simp [PsiJ]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨rfl, b⟩
  · exact ⟨.inl ⟨a, b.1⟩, .inl ⟨a, by simpa only [whittakerModel_transposeInverse, Set.exists_mem_image, e] using b.2.1⟩⟩
  · exact ⟨.inr (.inl ⟨a, b.1⟩), .inr (.inl ⟨a, by simpa only [whittakerModel_transposeInverse, Set.exists_mem_image, e] using b.2.1⟩)⟩
  · exact ⟨.inr (.inr ⟨rfl, b.1⟩), .inr (.inr ⟨rfl, by simpa only [whittakerModel_transposeInverse, Set.exists_mem_image] using b.2.1⟩)⟩
theorem sgn_eq {ρ : Rp (GLv ι v)} [Nontrivial ρ.Y] {c : ℂ} (h : ρ.π (GeneralLinearGroup.scalar ι (-1)) = c • 1) :
    centralCharacterNegOne ρ = c := smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ ρ.Y)) ((Classical.epsilon_spec
      (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar ι (-1)) = c • 1) ⟨c, h⟩).symm.trans h)
theorem sc_comm (a) (g : GLv ι v) : GeneralLinearGroup.scalar ι a * g = g * GeneralLinearGroup.scalar ι a :=
  Units.ext (scalar_commute _ (fun _ => Commute.all _ _) _).eq
theorem ex_cc {ρ : Rp (GLv ι v)} (g : ρ.Good) (a) : ∃ c : ℂ, ρ.π (GeneralLinearGroup.scalar ι a) = c • 1 :=
  (glD v _).schur g.1 g.2 _ fun g => by rw [← map_mul, ← map_mul, sc_comm]
def Eqv (ψ : AddChar (Fv F v) Circle) (ρ ρ' : Rp (GLv (Fin n) v)) : Prop :=
  Wh ρ ψ = Wh ρ' ψ ∧ Wh ρ ψ⁻¹ = Wh ρ' ψ⁻¹ ∧ centralCharacterNegOne ρ = centralCharacterNegOne ρ'
theorem Eqv.rfl {ρ : Rp (GLv (Fin n) v)} : Eqv ψ ρ ρ := ⟨_root_.rfl, _root_.rfl, _root_.rfl⟩
theorem Eqv.le {ρ τ : Rp (GLv (Fin n) v)} {ρ' τ' : Rp (GLv (Fin m) v)} (a : Eqv ψ ρ τ) (b : Eqv ψ ρ' τ') :
    (∀ {P Pd ε}, HasPairLAndEpsilonFactors τ τ' ψ P Pd ε → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) ∧ ∀ {P}, LF τ τ' ψ P → LF ρ ρ' ψ P := by
  by_cases h : m = n
  · subst h; simp only [HasPairLAndEpsilonFactors, LF, LEpsilonFactorsOfEq, a.1, b.2.1, b.2.2, lt_irrefl, false_and, false_or]; exact ⟨id, id⟩
  · simp only [HasPairLAndEpsilonFactors, LF, LEpsilonFactorsOfLt, a.1, b.1, a.2.1, b.2.1, a.2.2, b.2.2, h, IsEmpty.exists_iff]; exact ⟨id, id⟩
theorem whittakerModel_induced_eq_of_quotient {ρ : Rp (GLv (Fin n) v)} (q : Quo (ParabolicInducedSpace β π 0) ρ) (g : Generic ρ ψ)
    (u : ∃ Λ ≠ 0, WhF (parabolicProduct β π) ψ Λ ∧ ∀ Λ', WhF (parabolicProduct β π) ψ Λ' → ∃ c : ℂ, Λ' = c • Λ) : Wh (parabolicProduct β π) ψ = Wh ρ ψ := by
  obtain ⟨T, a, b⟩ := q
  obtain ⟨Λ, l0, hΛ⟩ := gen_iff.1 g
  obtain ⟨Λ0, -, -, u⟩ := u
  let p : (parabolicProduct β π).Y →ₗ[ℂ] ρ.Y := T ∘ₗ (ParabolicInducedSpace β π 0).subtype
  have e : ∀ g f, p ((parabolicProduct β π).π g f) = ρ.π g (p f) := fun g f => b g f.1 f.2
  have s : ∀ y, ∃ f, p f = y := fun y => let ⟨f, hf, e⟩ := a.ge (Submodule.mem_top (x := y)); ⟨⟨f, hf⟩, e⟩
  have k : ∀ Λ, WhF ρ ψ Λ → WhF (parabolicProduct β π) ψ (Λ ∘ₗ p) := fun Λ h u hu y => by simp [e, h u hu]
  obtain ⟨c, hc⟩ := u _ (k Λ hΛ)
  have c0 : c ≠ 0 := by
    rintro rfl
    exact l0 (LinearMap.ext fun y => by obtain ⟨f, rfl⟩ := s y; simpa using LinearMap.congr_fun hc f)
  ext W
  constructor
  · rintro ⟨Λ', h, y, rfl⟩
    obtain ⟨d, rfl⟩ := u _ h
    refine ⟨Λ, hΛ, p ((d / c) • y), funext fun g => ?_⟩
    have := LinearMap.congr_fun hc ((parabolicProduct β π).π g y)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, ← e, smul_eq_mul] at this ⊢
    rw [this]; field_simp
  · rintro ⟨Λ', h, y, rfl⟩
    obtain ⟨f, rfl⟩ := s y
    exact ⟨_, k _ h, f, funext fun g => by simp [e]⟩
theorem sgn_quo (hπ : ∀ i, (π i).Good) {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) (q : Quo (ParabolicInducedSpace β π 0) ρ) :
    centralCharacterNegOne (parabolicProduct β π) = centralCharacterNegOne ρ := by
  choose c hc using fun i => ex_cc (hπ i) (-1)
  have k : ∀ f ∈ ParabolicInducedSpace β π 0, rt (GeneralLinearGroup.scalar _ (-1)) f = (∏ i, c i) • f := fun f hf => funext fun g => by
    rw [rt, ← sc_comm, (mem_I.1 hf).2 (fun _ => GeneralLinearGroup.scalar _ (-1)) _ _ ⟨fun a b l => by
      have : a ≠ b := by rintro rfl; exact lt_irrefl _ l
      simp [GeneralLinearGroup.scalar, this], fun i a b => by
        simp [GeneralLinearGroup.scalar, one_apply, Subtype.ext_iff]⟩, act]
    simp only [hc, Lc.map_smul', PiTensorProduct.map_one]
    simp [GeneralLinearGroup.scalar, det_neg]
  have : Nontrivial (parabolicProduct β π).Y := Submodule.nontrivial_iff_ne_bot.2 (ind_ne hπ)
  have := g.2.1
  obtain ⟨T, a, b⟩ := q
  rw [sgn_eq (ρ := parabolicProduct β π) (LinearMap.ext fun f => Subtype.ext (k f.1 f.2)), sgn_eq (LinearMap.ext fun y => ?_)]
  obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
  rw [← b _ f hf, k f hf]; simp
def β1 (h : 0 < n) : Blocks n := ⟨1, fun _ => 0, monotone_const, fun i => ⟨⟨0, h⟩, Subsingleton.elim _ _⟩⟩
def e1 (h : 0 < n) (i) : (β1 h).B i ≃ Fin n := Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Fin 1) _ _
theorem one_iso (h : 0 < n) {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) :
    IsIsomorphicRep (parabolicProduct (β1 h) fun i => reidx (e1 h i) ρ) ρ := by
  have : Subsingleton (Fin (β1 h).r) := inferInstanceAs (Subsingleton (Fin 1))
  let o : Fin (β1 h).r := (0 : Fin 1)
  let L := subsingletonEquiv (R := ℂ) (s := fun i => (reidx (e1 h i) ρ).Y) o
  have q : ∀ g : GLv (Fin n) v, (β1 h).HasLeviComponent (fun i => rx (e1 h i).symm g) g := fun g =>
    ⟨fun a b l => absurd l (lt_irrefl _), fun _ _ _ => rfl⟩
  have a : ∀ l p y, (β1 h).HasLeviComponent l p → L (act _ _ 0 l y) = ρ.π p (L y) := fun l p y e => by
    have r : ∀ i, (β1 h).rho i = 0 := fun i => by simp [Blocks.rho, Subsingleton.elim _ i]
    have : rx (e1 h o) (l o) = p := Units.ext (Matrix.ext fun a b => (e.2 o ⟨a, rfl⟩ ⟨b, rfl⟩).symm)
    simp only [act, r, Pi.zero_apply, add_zero, Complex.cpow_zero, Finset.prod_const_one, one_smul]
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c y => simp [L, reidx_pi, this]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  let T : (parabolicProduct (β1 h) fun i => reidx (e1 h i) ρ).Y →ₗ[ℂ] ρ.Y := L.toLinearMap ∘ₗ LinearMap.proj 1 ∘ₗ (ParabolicInducedSpace _ _ 0).subtype
  have e : ∀ g f, L (f.1 g) = ρ.π g (T f) := fun g f => by
    have := (mem_I.1 f.2).2 _ _ 1 (q g)
    rw [mul_one] at this
    rw [this]; exact a _ _ _ (q g)
  refine ⟨.ofBijective T ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun g => L.injective (by
    rw [e, hf]; simp)), fun y => ⟨⟨fun g => L.symm (ρ.π g y), mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq
      ((smooth_iff.1 g.1 y).mono fun j hj => funext fun u => by simp only [rt, pi_mul, hj]), fun l p u e =>
        L.injective (by rw [a _ _ _ e]; simp only [L.apply_symm_apply, pi_mul])⟩⟩, ?_⟩⟩, fun g f => ?_⟩
  · show L (L.symm _) = _
    simp
  · exact (congrArg (fun u => L (f.1 u)) (one_mul g)).trans (e g f)
end AutomorphicRepresentationsGL.Ld
