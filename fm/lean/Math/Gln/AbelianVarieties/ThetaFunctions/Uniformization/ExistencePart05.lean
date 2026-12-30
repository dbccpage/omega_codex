import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Multiplication
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Main
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.LevelLaw
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ComplexTorus
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerLemmas

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}

theorem torsion_cj_eq_self_of_isOfFinAddOrder {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : Cx A e} (h : IsOfFinAddOrder Q) :
    cj A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := exists_of_torsion (torsionCount_of ThetaAlgebraization.mult) rfl m₀.ne' q
  exact OpenStabilizer₃.pt_map_map_eq (RingHom.ext k) _ _ rfl P

theorem Tr.tor (h : Tr A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ StandardLattice₂ g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem Tr.pro (h : Tr A Ω j) {c : ℂ} {θ : RationalVectorPair (Fin g) → Qb} (m : ComplexPlaceModel e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : cj A (fun z _ => k z) (j a) = j a') :
    ThetaParts.Pro (σ ∘ hvec 4 Ω (per Ω a)) (hvec 4 Ω (per Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, tk⟩ := exists_period_lattice_hvec_four s
  obtain ⟨P, hP⟩ := s.exists_equiv
  obtain ⟨q, hq⟩ := h.hl (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (vec 4 Ω b i)) ≠ 0 := (adn_two_ringAut (adn_two_vec_four_of_sg s) σ).ne
  have key : ∀ i l, q (P a') i * hvec 4 Ω (P a') l = q (P a') l * hvec 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (tk.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_isRat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := WAll.re_rat r
    obtain ⟨n, n1, n2⟩ := WAll.exists_den b
    obtain ⟨d, hd⟩ := w _ _ (torsion_cj_eq_self_of_isOfFinAddOrder k (h.tor n1 (nsmul_re_mem_Ln_iff.2 n2))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, vec 4 Ω (re b) i = c * e (thetaCoordinate₂ 4 ε θ b i) := fun i => by
      rw [← ThetaPolarisationLaw.vq_theta_eq_vec, ThetaAlgebraization.thetaCoordinate₂, ThetaAlgebraization.thetaCoordinate₂, map_mul, m.ex, m.th, mul_left_comm]
    have v' := s.vec_eq 4 (re b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ ThetaTorsionValues.ex_ne _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (tk.ne (P a'))
  replace hl : hvec 4 Ω (P a') l ≠ 0 := hl
  have v' := s.vec_eq 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ ThetaTorsionValues.ex_ne _)
  have E : σ ∘ hvec 4 Ω (per Ω a) =
      (d * q (P a') l / (σ x * hvec 4 Ω (P a') l)) • hvec 4 Ω (per Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination hvec 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => tk.ne (per Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem Tr.eqv (h : Tr A Ω j) (h' : Tr B Ω' j') {c : ℂ} {θ : RationalVectorPair (Fin g') → Qb} (m : ComplexPlaceModel e Ω' c ε θ)
    {f : Cx A e →+ Cx B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', per Ω' a' = N *ᵥ per Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (cj A (fun z _ => k z) Q) = cj B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, L0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_equiv
  obtain ⟨P', hP'⟩ := h'.sg.exists_equiv
  obtain ⟨Λ, l1, tk⟩ := exists_period_lattice_hvec_four h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : TorusMeromorphicFunctions.TorusEmbedding.Emb p (hvec 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, tk.diff, tk.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, scalar_ne_zero_of_tk tk e, e⟩⟩
      (tk.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, tk.embeddedTorusImmersion,
    tk.cpt.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have pz : ∀ a, p (P' a) = 0 ↔ a ∈ StandardLattice₂ g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : Cx B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.onto)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (pz a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have kz : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.onto R
    rw [← map_nsmul, hn a ((pz a).1 ((hκ a).symm.trans z))]
  have ko : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.onto y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (cj B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ko)
      ⟨κ.comp (cj B fun z _ => k z), fun R z => (congrArg κ (torsion_cj_eq_self_of_isOfFinAddOrder k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, kz R z⟩))).trans z⟩⟩
  have sp := (expLattice _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ L0.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := OpenStabilizer₃.hol_exp hu sp em em kf (ringAut_comp_embedding_eq_of_fixed fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.onto (cj B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.pro m k q.symm
    obtain ⟨y, y0, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 y0, by rw [e1, e2, smul_smul]⟩
  have z := OpenStabilizer₃.lin_zero sp em.dis (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (torsion_cj_eq_self_of_isOfFinAddOrder k w),
      ← kf, AddMonoidHom.comp_apply, hμ, torsion_cj_eq_self_of_isOfFinAddOrder k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.onto Q
  obtain ⟨x, hx⟩ := hu.surj (cj A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := kz _ this
  simp only [smul_sub, ← map_nsmul, J.nsmul_inv_natCast_smul₂ n0] at this
  exact (sub_eq_zero.1 this).symm

end ThetaUniformization.UniformizationLemmas

end
