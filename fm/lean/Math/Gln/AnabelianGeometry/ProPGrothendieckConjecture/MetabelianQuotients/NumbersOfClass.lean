import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremCompleteCurves

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith Ctx Mod Pt)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure norm_theta_eq_one₂)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
variable {p : ℕ} [Fact p.Prime]

theorem mat_d2 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (f : F →* F) (hf : Continuous f) {H H' : Subgroup F}
    (h : H ≤ H'.comap f) : ⁅H, H⁆.topologicalClosure ≤ ⁅H', H'⁆.topologicalClosure.comap f :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a ha b hb => Subgroup.le_topologicalClosure _ (by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (h ha) (h hb))) ((Subgroup.isClosed_topologicalClosure _).preimage hf)

theorem mat_z2 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (f : MulAut F) (hf : Continuous f) {z : F}
    (hz : z ∈ Z2 F) : f z ∈ Z2 F := fun y => by
  have h : f _ ∈ D2 (⊤ : Subgroup F) := mat_d2 (f : F →* F) hf (mat_d2 (f : F →* F) hf (H' := ⊤) le_top) (hz (f.symm y))
  simpa using h

theorem mat_self {CC : Type} [Field CC] (K : Subfield CC) {s : CC} (h : s ∈ K) : isAlgebraicOverSubfield K s :=
  ⟨(Polynomial.X - Polynomial.C (⟨s, h⟩ : K)).map K.subtype, ((Polynomial.monic_X_sub_C _).map _).ne_zero,
    fun n => by rw [Polynomial.coeff_map]; exact Subtype.prop _, by simp⟩

section
variable {Ω : Type} [Field Ω] [Algebra (RatFunc (Qb p)) Ω] [Algebra (Qb p) Ω] [IsScalarTower (Qb p) (RatFunc (Qb p)) Ω]
  [Algebra.IsAlgebraic (RatFunc (Qb p)) Ω] {CC : Type} [NontriviallyNormedField CC]
theorem mat_alg (io : Ω →+* CC) (K : Subfield CC) (hx : isAlgebraicOverSubfield K (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)))
    (hq : ∀ c : Qb p, isAlgebraicOverSubfield K (io (algebraMap (Qb p) Ω c))) (b : Ω) : isAlgebraicOverSubfield K (io b) := by
  let S : Set CC := insert (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)) (Set.range fun c : Qb p => io (algebraMap (Qb p) Ω c))
  let L1 : Subfield CC := Subfield.closure ((K : Set CC) ∪ S)
  let E : IntermediateField (Qb p) Ω := (L1.comap io).toIntermediateField fun s =>
    Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) Ω RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _)))
  refine pt_alg_trans K S ?_ ?_
  · rintro t (rfl | ⟨c, rfl⟩)
    exacts [hx, hq c]
  · obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) b
    refine ⟨Q.map (io.comp (algebraMap (RatFunc (Qb p)) Ω)), (hQm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hle (pt_rat _)
    · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hQ, map_zero]

theorem mat_keep [IsAlgClosed Ω] (io : Ω →+* CC) (σ : RingAut CC) (hx : σ (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)) ∈ Set.range io)
    (hq : ∀ c : Qb p, σ (io (algebraMap (Qb p) Ω c)) ∈ Set.range io) (b : Ω) : σ (io b) ∈ Set.range io :=
  pt_mem_of_alg io.fieldRange (IsAlgClosed.of_ringEquiv Ω _ io.rangeRestrictFieldEquiv)
    (mat_alg (p := p) ((σ : CC →+* CC).comp io) _ (mat_self _ hx) (fun c => mat_self _ (hq c)) b)
end

def classNumbersRelation {n : ℕ} (G : GaussField₂ p n) (E : Fin n → Fin n → G.CC) (t : (Fin n → Fin n → G.CC) × (Fin n → Fin n → Fin n → G.CC)) : Prop :=
  ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC) (d y : Fin n → G.CC)
    (r : Fin n → Fin n → G.CC), isLogDerivations (G.ext hL) D ∧
    (∀ L' x1 F' (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') D', isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s) ∧
    (∃ k, d k ≠ 0) ∧ y ≠ 0 ∧ (∀ j k, E j k * G.θ k = - (y j * d k)) ∧ (∀ a b, y a / y b ∈ L ∧ ∀ k, D k (y a / y b) = r a b * d k) ∧
    t = (fun a b => y a / y b, fun j a b => r a b / y j)

theorem classNumbersRelation_unique {n : ℕ} {G : GaussField₂ p n} {E t t'} (h : classNumbersRelation G E t) (h' : classNumbersRelation G E t') : t = t' := by
  obtain ⟨L, x0, F, hL, D, d, y, r, -, a2, ⟨k, a3⟩, a4, a5, a6, rfl⟩ := h
  obtain ⟨L', x1, F', hL', D', d', y', r', b1, -, -, -, b5, b6, rfl⟩ := h'
  have e : ∀ j, y j * d k = y' j * d' k := fun j => neg_injective ((a5 j k).symm.trans (b5 j k))
  obtain ⟨j0, h0⟩ := Function.ne_iff.1 a4
  have b3 : d' k ≠ 0 := right_ne_zero_of_mul (e j0 ▸ mul_ne_zero h0 a3)
  have e1 : ∀ a b, y a / y b = y' a / y' b := fun a b => by
    rw [← mul_div_mul_right _ _ a3, e, e, mul_div_mul_right _ _ b3]
  refine Prod.ext (funext₂ e1) (funext₃ fun j a b => ?_)
  show r a b / y j = r' a b / y' j
  rw [← mul_div_mul_right _ _ a3, e, ← (a6 a b).2 k, ← a2 _ _ _ hL' D' b1 k _ (a6 a b).1 (e1 a b ▸ (b6 a b).1), e1, (b6 a b).2 k,
    mul_div_mul_right _ _ b3]

section
variable {N : Type} [Field N] [Algebra (RatFunc (Qb p)) N] [FiniteDimensional (RatFunc (Qb p)) N] [Algebra (Qb p) N]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) N]

theorem mat_pt (h : CocycleModuloGivesClass p) (pn : PointsAndDerivationsExist p N) {X : Ctx p} {A : Arith X.toBase} {M : Mod X} (hV : M.V = ⊤) (z : Pt M) {U : Subgroup (padicInertiaSubgroup p)}
    (hGrp : z.Grp U) {Φ B} (hS : Src p (M := N) A Φ B) {P : GaM N → Fin M.h → ℤ_[p]}
    (hP0 : ∀ γ : GaM N, (∀ z ∈ B, γ z = z) → P γ = M.ab (Φ γ.toRingEquiv)) {g : Fin (M.d + 1) → N} (hg : ∀ j, HasAssociatedForm p (z.c j) P (g j))
    (hg0 : g ≠ 0) (io : AlgebraicClosure N →+* z.G.CC) (hOv : ∀ s, io (algebraMap (Qb p) _ s) = z.G.io (algebraMap (Qb p) ℂ_[p] s))
    (hθ : ∑ j, z.G.θ j * io (algebraMap N _ (g j)) = 0) (hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io (algebraMap N _ (xM p N)))) :
    ∃ x, z.Cl x ∧ classNumbersRelation z.G (z.E x) (fun a b => io (algebraMap N _ (g a / g b)),
      fun j a b => io (algebraMap N _ (dx (Qb p) N (g a / g b) / g j))) := by
  classical
  have ex : algebraMap N (AlgebraicClosure N) (xM p N) = algebraMap (RatFunc (Qb p)) _ RatFunc.X := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) (AlgebraicClosure N) := Algebra.IsAlgebraic.trans _ N _
  have hyp169 := pt_H0_le z.G U
  have hMH0 : ∀ b, isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) := mat_alg io _ (ex ▸ hx0) fun c => (hOv c).symm ▸ isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c
  have hy0 : (fun j => io (algebraMap N _ (g j))) ≠ 0 := fun e => hg0 (funext fun j => by simpa using congrFun e j)
  have hnotC : io (algebraMap N _ (xM p N)) ∉ z.G.C' := fun hx => by
    have hmem : ∀ b, io b ∈ z.G.C' := fun b => pt_mem_of_alg _ z.G.C'_alg (mat_alg io _ (mat_self _ (ex ▸ hx))
      (fun c => mat_self _ ((hOv c).symm ▸ (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)) b)
    have hz := Fintype.linearIndependent_iff.mp (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
      (fun j => ⟨io (algebraMap N _ (g j)), hmem _⟩) (by
        rw [← hθ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, mul_comm]
        rfl)
    exact hy0 (funext fun j => congrArg Subtype.val (hz j))
  let B1 := insert (algebraMap N _ (xM p N)) (B ∪ Finset.univ.image fun a : _ × _ => algebraMap N (AlgebraicClosure N) (g a.1 / g a.2))
  have hB1 : ∀ b ∈ B, b ∈ B1 := fun b hb => Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms.exists_primitive_element_gaussField z.G (fixedConstantsThetaField z.G U) hyp169 (B1.image io) (by
    intro s hs
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
    exact hMH0 b)
  let Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL) :=
    { io := z.G.io
      io_norm := z.G.io_norm
      memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding
      U := U
      U_open := hGrp.1
      H0 := fixedConstantsThetaField z.G U
      H0_eq := rfl
      x_alg := hx0a
      H := Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun a ha => hyp169 ha) }
  have hBH : ∀ b ∈ B1, io b ∈ Ar.H := fun b hb => hSin _ (Finset.mem_image_of_mem io hb)
  have hHalg : ∀ b, isAlgebraicOverSubfield Ar.H (io b) := fun b => by
    obtain ⟨q, hq0, hq, hqs⟩ := hMH0 b
    exact ⟨q, hq0, fun k => Subfield.subset_closure (Set.mem_union_left _ (hq k)), hqs⟩
  obtain ⟨⟨res, hres⟩, -⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) Ar
  have hc : ∀ (σ : isometricAutFixing Ar.H) c, σ.1 (io (algebraMap (Qb p) _ c)) =
      io (algebraMap (Qb p) _ (((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c)) := fun σ c => by
    rw [hOv, hOv]
    exact (hres σ _).trans (congrArg z.G.io (padicAbsGalois_smul_coe _ _))
  have hk : ∀ (σ : isometricAutFixing Ar.H) b, σ.1 (io b) ∈ Set.range io := fun σ => mat_keep (p := p) io σ.1
    ⟨_, (ex ▸ σ.2.2 _ (hBH _ (Finset.mem_insert_self _ _))).symm⟩ fun c => ⟨_, (hc σ c).symm⟩
  choose E hE using fun σ : isometricAutFixing Ar.H => exists_ringAut_restrict_of_mem_range_iff io σ.1 fun y => ⟨fun ⟨b, hb⟩ => by
    obtain ⟨a, ha⟩ := hk σ⁻¹ b
    exact ⟨a, ha.trans (σ.1.symm_apply_eq.2 hb)⟩, fun ⟨b, hb⟩ => hb ▸ hk σ b⟩
  have hSm : ∀ (σ : isometricAutFixing Ar.H) B', (∀ b ∈ B', σ.1 (io b) = io b) → LiesOverAndFixes₂ p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (E σ) B' := fun σ B' hb =>
    ⟨fun c => io.injective ((hE σ _).trans (hc σ c)), fun b h1 => io.injective ((hE σ b).trans (hb b h1))⟩
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then Φ (E ⟨σ, hσ⟩) else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = Φ (E σ) := fun σ => dif_pos σ.2
  have hco : ∀ (σ τ : isometricAutFixing Ar.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → ∃ n ∈ Z2 X.F, cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1) * n :=
    fun σ τ u hu => by
      have e : E (σ * τ) = E σ * E τ := RingEquiv.ext fun a => io.injective (by
        rw [hE, RingAut.mul_apply, hE, hE]
        rfl)
      rw [hcc, hcc, hcc, e, ← A.res u ⟨_, (A.mem _).1 u.2⟩ rfl]
      exact hS.1 ⟨_, (A.mem _).1 u.2⟩ _ _ _ (by
        have := hSm σ B fun b hb => σ.2.2 _ (hBH b (hB1 b hb))
        rwa [← hu] at this) (hSm τ B fun b hb => τ.2.2 _ (hBH b (hB1 b hb)))
  have hP := h X M z _ x0 F hL Ar res cc rfl hres hGrp hV hco fun W hW hZ => by
    obtain ⟨W1, o1, o2⟩ := AbsoluteGrothendieck.ClosedSurfaceTowers.N.K.pt_unif A U hGrp.1 hGrp.2.1 W hW
    let W2 : Subgroup X.F := ⨅ u : U, W.comap (X.ρ ⟨u, hGrp.2.1 u.2⟩ : X.F →* X.F)
    obtain ⟨B', hB'⟩ := hS.2 W2 (Subgroup.isOpen_mono (le_iInf fun u f hf => o2 _ u.2 f hf) o1) fun y hy =>
      Subgroup.mem_iInf.2 fun u => hZ (mat_z2 _ (by
        rw [← A.res _ ⟨_, (A.mem _).1 (hGrp.2.1 u.2)⟩ rfl]
        exact A.cont.comp (Continuous.prodMk_right _)) hy)
    refine ⟨B'.image io, fun s hs => ?_, fun σ τ e => QuotientGroup.eq.2 ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
      exact hHalg b
    · obtain ⟨n, n1, n2⟩ := hco σ (σ⁻¹ * τ) ⟨res σ, hGrp.2.1 (res σ).2⟩ rfl
      rw [mul_inv_cancel_left] at n2
      rw [n2, mul_assoc, inv_mul_cancel_left, hcc]
      exact W.mul_mem (Subgroup.mem_iInf.1 (hB' _ _ (hSm (σ⁻¹ * τ) B' fun b hb =>
        σ.1.symm_apply_eq.2 (e _ (Finset.mem_image_of_mem io hb)).symm)) (res σ)) (hZ n1)
  have hup : ∀ s, isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) s → isAlgebraicOverSubfield z.G.FF s := fun s ⟨q, a1, a2, a3⟩ => ⟨q, a1, fun k => hyp169 (a2 k), a3⟩
  obtain ⟨⟨q, T, t1, t2⟩, -, hpn⟩ := pn.2 _ z.G io hOv hnotC (hup _ hx0)
  obtain ⟨D, hD⟩ := ((AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p _ M.h z.G).2.2 _ x0 F hL).1
  have hxL := Ar.H_le (hBH _ (Finset.mem_insert_self _ _))
  obtain ⟨⟨k0, hk0⟩, d2, d3⟩ := hpn _ x0 F hL D hD hxL
  have hde := fun j => hg j _ z.G io q _ x0 F hL D hOv hnotC hxL hD ⟨T, t1, fun σ hσ => ⟨trivial, t2 σ hσ⟩⟩
  have hhy : z.G.hy (fun δ => M.ab (cc δ.1)) = z.G.hy fun δ => P (q δ) :=
    (((AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _ (hde 0).1).2.1 _ ⟨insert x0 T, fun s hs =>
      (Finset.mem_insert.1 hs).elim (fun e => e ▸ hup _ hx0a) (t1 s), fun σ hσ => by
        have h1 : σ.1 ∈ isometricAutFixing Ar.H := ⟨σ.2.1, pt_fix_closure σ.1 _ (by
          rintro a (ha | rfl)
          exacts [σ.2.2 a (hyp169 ha), hσ _ (Finset.mem_insert_self _ _)])⟩
        have h2 := t2 σ fun s hs => hσ s (Finset.mem_insert_of_mem hs)
        beta_reduce
        rw [hP0 _ fun b hb => io.injective ((h2 b).symm.trans (h1.2 _ (hBH b (hB1 b hb)))), hcc ⟨_, h1⟩,
          show E ⟨_, h1⟩ = (q σ).toRingEquiv from RingEquiv.ext fun a => io.injective ((hE _ a).trans (h2 a))]⟩).2
  have hpull : ∀ j k, z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) * z.G.θ k =
      io (algebraMap N _ (g j)) * D k (io (algebraMap N _ (xM p N))) := fun j k => by
    rw [hhy]
    simpa using (hde j).2 k
  have hθ0 : ∀ k, z.G.θ k ≠ 0 := fun k h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k
  obtain ⟨x, a1, a2⟩ := hP (fun h0 => by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
      have h1 := hpull j k0
      rw [h0] at h1
      exact mul_ne_zero hj hk0 (h1.symm.trans (mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ => mul_zero _) _)))
    fun k => by
      refine mul_right_cancel₀ (hθ0 k) ?_
      rw [Finset.sum_mul, zero_mul]
      simp only [mul_assoc, hpull]
      simp only [← mul_assoc, ← Finset.sum_mul, hθ, zero_mul]
  refine ⟨x, a1, _, x0, F, hL, D, fun k => D k (io (algebraMap N _ (xM p N))), _, fun a b => io (algebraMap N _ (dx (Qb p) N (g a / g b))),
    hD, d3, ⟨k0, hk0⟩, hy0, fun j k => ?_, fun a b => ?_, by simp only [map_div₀]⟩
  · rw [← hpull]
    simp [Pt.E, a2, GaussField₂.frm]
  · have m := Ar.H_le (hBH _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))
    rw [← map_div₀, ← map_div₀]
    exact ⟨m, d2 _ m⟩
end

theorem mat_of (h : CocycleModuloGivesClass p) (pn : ∀ (N : Type) [Field N] [Algebra (RatFunc (Qb p)) N] [FiniteDimensional (RatFunc (Qb p)) N] [Algebra (Qb p) N]
    [IsScalarTower (Qb p) (RatFunc (Qb p)) N], PointsAndDerivationsExist p N) : HodgeTateMetabelianFormsLemma p := by
  classical
  intro B A hH
  have hEx := ClosedSurfaceGroupGalois.closedSurface_existence p
  obtain ⟨X, rfl, -⟩ := hEx.2.2.1 B hH
  obtain ⟨M, hV, hM⟩ := (hEx.2.2.2 X).1 ⊤ isOpen_univ
  obtain ⟨-, -, e3, -, e5⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨z, hz⟩ := e3 A hM
  obtain ⟨-, act, c, up, U1, hP, -, -, -, hU⟩ := e5 z
  obtain ⟨-, -, -, ⟨XX, hX⟩, c5, -, c7, -⟩ := ClosedSurfaceGroupGalois.closedSurface_classesOfPoint p X M z
  let _ := gaussFieldAlgebraOverPadicAlgCl z.G
  refine ⟨_, _, M.ab, z.c, z.G.CC, inferInstance, inferInstance, inferInstance, inferInstance, z.G.θ,
    XX.image fun x => Classical.epsilon (classNumbersRelation z.G (z.E x)), hV ▸ hP.2.2.1, hV ▸ ClosedSurfaceTowers.N.algebraicFormsSpan_of_genusZero p hEx X A M z hz hM, algebraicIndependent_theta_over_algClosure z.G, ?_,
    fun N _ _ _ _ _ Φ B P g hS hP0 hg hg0 io h0 => ?_⟩
  · have h1 := c5 XX hX
    have h2 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hX.1 x hx
    have h3 := Finset.card_image_le (s := XX) (f := fun x => Classical.epsilon (classNumbersRelation z.G (z.E x)))
    have h4 := X.hyp.2.1.1
    rw [Mod.R, hV, Subgroup.index_top, one_mul] at h1
    omega
  · obtain ⟨w, hw⟩ := hs_ext (S := AlgebraicClosure N) (io : N →+* z.G.CC)
    have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) := FiniteDimensional.span_of_finite _ (Set.finite_range g)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g))
    obtain ⟨-, -, halg⟩ := TowerFormsPoints.orbitCountBound_holds₅ (Qb p) N z.G.CC _ _ g z.G.θ ((Submodule.subtype _) ∘ b) (algebraicIndependent_theta_over_algClosure z.G)
      (b.linearIndependent.map' _ (Submodule.ker_subtype _)) (Nat.pos_of_ne_zero fun e => hg0 (funext fun j =>
        Submodule.span_eq_bot.1 (Submodule.finrank_eq_zero.1 e) _ ⟨j, rfl⟩))
      (by rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top])
    obtain ⟨x, x1, x2⟩ := mat_pt h (pn N) hV z hU hS hP0 hg hg0 w (fun s => by
      rw [IsScalarTower.algebraMap_apply (Qb p) N, hw]
      exact io.commutes s) (by simp only [hw]; exact h0) (by
        rw [hw]
        exact pt_alg_trans _ (Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)) (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G _ c)
          (halg io h0 _ (fun c => Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self c)))
            (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G _ j))) _))
    obtain ⟨x', hx1, he⟩ := hX.2.2 x x1
    have hE : z.E x' = z.E x := by
      funext j k
      simp only [Pt.E, ((c7 x').2.2.2.1 x he).2]
    simp only [hw, ← hE] at x2
    exact Finset.mem_image.2 ⟨x', hx1, classNumbersRelation_unique (Classical.epsilon_spec ⟨_, x2⟩) x2⟩
end ProPGrothendieck.MetabelianQuotients
