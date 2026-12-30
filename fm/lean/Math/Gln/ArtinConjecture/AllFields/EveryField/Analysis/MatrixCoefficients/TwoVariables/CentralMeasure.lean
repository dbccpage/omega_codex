import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.DiagonalMeasure
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Vec (cen)
open _root_.ArtinAllFields.Cx (integ)
open _root_.ArtinAllFields.Kron (IsDist)
open _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.EF.Op (meas adic IsCont)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]
  [Algebra (Z2 p) R] (s : Bool) (α : Pole p (F.Idx N)) {v : Set (Z2 p)ˣ → MC.𝔸 R 𝒯.G}

theorem smooth_mk (U : OpenSubgroup 𝒯.G) : IsLocallyConstant fun x : GL (Fin N) K => (𝒯.S.π x.det : 𝒯.G ⧸ U.toSubgroup) :=
  have := QuotientGroup.discreteTopology U.isOpen
  (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (continuous_det 𝒯))

section
variable (R)

theorem spec_meas (V) : 𝒯.E.spec (algebraMap (Z2 p) R) (meas F s 𝒯.S (Z2 p) α V) = meas F s 𝒯.S R α V :=
  EF.Op.meas_map F s 𝒯.S _ 𝒯.S 𝒯.E.isHom_id _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) α

theorem dist_inf : IsDist .univ fun V => inf 𝒯 R (meas F s 𝒯.S R α V) := ((EF.Op.isMeas F s N 𝒯.S R).dist α).map (inf 𝒯 R).toAddMonoidHom
theorem isDist_dia_meas : IsDist .univ fun V => diagonalRingHom₂ 𝒯 R (meas F s 𝒯.S R α V) := ((EF.Op.isMeas F s N 𝒯.S R).dist α).map (diagonalRingHom₂ 𝒯 R).toAddMonoidHom
theorem dist_alg : IsDist .univ fun V => algebraMap _ (MC.𝔸 R 𝒯.G) (inf 𝒯 R (meas F s 𝒯.S R α V)) := (dist_inf 𝒯 F R s α).map (algebraMap _ (MC.𝔸 R 𝒯.G)).toAddMonoidHom

theorem dist_nu : IsDist .univ (nu 𝒯 F R s α) := fun U V a b d => by
  refine (congrArg (adic _ _) (funext fun x => ?_)).trans (EF.Op.adic_add (dist_alg 𝒯 F R s α) (cont_div 𝒯 (.of_isSchwartz (.ite a 1))) (cont_div 𝒯 (.of_isSchwartz (.ite b 1))))
  rw [← mul_add]; exact congrArg _ (congrFun (Set.indicator_union_of_disjoint d 1) x)

theorem proj_nu {O V} (t : Kron.IsTest O V) (U : OpenSubgroup 𝒯.G) (c g : 𝒯.G) :
    (proj U (diagonalRingHom₂ 𝒯 R (𝒯.E.univ R c) * nu 𝒯 F R s α V)).coeff g = inf 𝒯 R (𝒯.E.univ R c * meas F s 𝒯.S R α {x ∈ V | c / 𝒯.S.π x.det / g ∈ U}) := by
  rw [dia_univ_eq_algebraMap_mul_of, mul_assoc, coeff_proj_algebraMap_mul, map_mul, map_mul]
  refine congrArg _ ?_
  have k : IsSch .univ fun x : GL (Fin N) K => of (𝕆 R) (𝒯.S.π x.det : 𝒯.G ⧸ U.toSubgroup).out⁻¹ * if x ∈ V then 1 else 0 :=
    (IsSch.ite t.univ (1 : MC.𝔸 R 𝒯.G)).smul ((smooth_mk 𝒯 U).comp fun q => of (𝕆 R) q.out⁻¹)
  have d := dist_alg 𝒯 F R s α
  have f := cont_div (R := R) 𝒯 (.of_isSchwartz (.ite t 1))
  have := EF.Op.adic_mem d (f.sub (.of_isSchwartz k)) (𝔞 := RingHom.ker (proj (A := 𝕆 R) U)) fun x => by
    simp only [RingHom.mem_ker, map_sub, map_mul, proj_of, QuotientGroup.mk_inv, QuotientGroup.out_eq', sub_self]
  rw [EF.Op.adic_sub d f (.of_isSchwartz k), RingHom.sub_mem_ker_iff, EF.Op.adic_eq_integ d k] at this
  rw [nu, this, ← map_mul, ← mul_one (inf 𝒯 R _), ← smul_eq_mul (inf 𝒯 R _), ← integ_ite (μ := fun V => inf 𝒯 R (meas F s 𝒯.S R α V)) (dist_inf 𝒯 F R s α).empty, ArtinAllFields.Cx.integ]
  simp only [algebraMap_smul]
  refine (integ_map (V := 𝕆 R) (dist_inf 𝒯 F R s α) k ⟨⟨fun x => (proj U (of _ c * x)).coeff g, fun _ _ => by rw [mul_add]; rfl⟩,
    fun _ _ => by simp only [mul_smul_comm]; rfl⟩).symm.trans (congrArg _ (funext fun x => ?_))
  by_cases m : x ∈ V <;> simp [m, Finsupp.single_apply, ← OpenSubgroup.mem_toSubgroup, ← QuotientGroup.eq_iff_div_mem, ← div_eq_mul_inv, eq_inv_mul_iff_mul_eq]

theorem max_le : maximalIdeal R ≤ (maximalIdeal (MC.𝔸 R 𝒯.G)).comap (algebraMap R _) :=
  fun r i => map_nonunit (algebraMap (𝕆 R) (MC.𝔸 R 𝒯.G)) _ (map_nonunit (algebraMap R _) r i)
end

variable {𝒯 F s}

variable (R) in
theorem IsTw.centralMeasure_map_aux {v} (h : IsTw (R := Z2 p) N 𝒯 F s v) : IsTw N 𝒯 F s fun W => MC.measureRingMap (algebraMap (Z2 p) R) (v W) := by
  refine ⟨h.1.map _, fun W U q n => h.supp W U q fun z => n (by rw [MC.measureRingMap, coeff_proj_mapCoeff, z, map_zero]), fun α V t => ?_⟩
  simp only [nu, ← spec_meas 𝒯 F R, inf_apply, dia_spec_eq_amap_dia]
  refine Eq.trans ?_ ((congrArg (MC.measureRingMap (algebraMap (Z2 p) R)) (h.eq α V t)).trans (integ_mapₛₗ h.dist (EF.Op.LocalMeasure.isSch_of_isLocallyConstant
    (((smooth_preimage t).comp_continuous (Vec.CoefficientExtension₂.continuous_cen F)).comp fun V => diagonalRingHom₂ 𝒯 _ (meas F s 𝒯.S (Z2 p) α V))) (MC.measureRingMap (algebraMap (Z2 p) R)).toSemilinearMap).symm)
  rw [nu, MC.measureRingMap, EF.Op.map_adic (J := maximalIdeal _) (dist_alg 𝒯 F (Z2 p) s α) (cont_div 𝒯 (.of_isSchwartz (.ite t 1))) _ (map_nonunit (mapCoeff 𝒯.G (MC.𝕆.map (algebraMap (Z2 p) R))))]
  simp only [inf_apply, aug_mapCoeff, mapCoeff_algebraMap, map_mul, mapCoeff_of, apply_ite (mapCoeff _ _), map_one, map_zero]

variable (v) in
def unit (χ : (Z2 p)ˣ → R) : MC.𝔸 R 𝒯.G := adic (maximalIdeal _) v fun z => algebraMap R _ (χ z)

namespace IsTw
variable (h : IsTw N 𝒯 F s v)
include h

theorem integ_nu {S T M : Type} [CommRing S] [CommRing T] [AddCommGroup M] [Module S M] [Module T M] [SMulCommClass T S M] (L : MC.𝔸 R 𝒯.G →+ S) {f : GL (Fin N) K → M}
    (hf : IsSch (Vec.cpt K N) f) {Q : (Z2 p)ˣ → T} (hQ : IsSch .univ Q) (e : ∀ z x, f (cen N F z * x) = Q z • f x) :
    integ (fun V => L (nu 𝒯 F R s α V)) f = ∑ b ∈ hQ.finite.toFinset, b • integ (fun V => L (v (Q ⁻¹' {b}) * diagonalRingHom₂ 𝒯 R (meas F s 𝒯.S R α V))) f := by
  have d := isDist_dia_meas 𝒯 F R s α
  trans ∑ b ∈ hQ.finite.toFinset, ∑ w ∈ hf.finite.toFinset, L (v (Q ⁻¹' {b}) * diagonalRingHom₂ 𝒯 R (meas F s 𝒯.S R α ((b • f ·) ⁻¹' {w}))) • w
  · rw [hf.integ_eq ((dist_nu 𝒯 F R s α).map L).empty, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, ← map_sum]
    obtain rfl | n := eq_or_ne w 0
    · rw [smul_zero, smul_zero]
    rw [h.eq α _ (hf.fibre n)]
    simp only [Set.preimage_preimage, e]
    exact congrArg (L · • w) (integ_comp h.dist hQ (fun b => diagonalRingHom₂ 𝒯 R (meas F s 𝒯.S R α ((b • f ·) ⁻¹' {w}))) (by simpa [n.symm] using d.empty))
  · refine Finset.sum_congr rfl fun b m => ?_
    replace d := (d.const_mul (v (Q ⁻¹' {b}))).map L
    obtain ⟨z, k⟩ := hQ.finite.mem_toFinset.1 m
    refine (Eq.symm ?_).trans (integ_map d (hf.mono (Set.subset_univ _)) (DistribSMul.toLinearMap S M b))
    exact integ_eq_sum d.empty (f := (b • f ·)) fun x => hf.finite.mem_toFinset.2 ⟨_, k ▸ e z x⟩

variable {χ : (Z2 p)ˣ →* R} (c : IsCont (maximalIdeal R) χ)
include c

theorem isUnit : IsUnit (unit v χ) := h.isUnit_adic (χ := (algebraMap R _).toMonoidHom.comp χ) (c.map _ (max_le 𝒯 R))

theorem unit_sub {T : Type} [CommRing T] (j : T →+* R) {Q} (hQ : IsSch .univ Q) {J : Ideal R} (e : ∀ z, χ z - j (Q z) ∈ J) :
    unit v χ - ∑ b ∈ hQ.finite.toFinset, j b • v (Q ⁻¹' {b}) ∈ J.map (algebraMap R _) := by
  have k := hQ.comp ((algebraMap R (MC.𝔸 R 𝒯.G)).comp j) (map_zero _)
  replace c := c.map _ (max_le 𝒯 R)
  have := EF.Op.adic_mem h.dist (c.sub (.of_isSchwartz k)) (𝔞 := J.map (algebraMap R _)) fun z => by rw [RingHom.comp_apply, ← map_sub]; exact Ideal.mem_map_of_mem _ (e z)
  rw [EF.Op.adic_sub h.dist c (.of_isSchwartz k), EF.Op.adic_eq_integ h.dist k, integ_comp h.dist hQ _ (map_zero _)] at this
  simp only [Algebra.smul_def, Algebra.commutes]; exact this

theorem supp_unit : MC.Supp 𝒯.E.D (unit v χ) := fun U => QuotientGroup.mk_surjective.forall.2 fun g => not_imp_comm.1 fun n =>
  MC.𝕆.ext fun k => EF.Op.LocalMeasure.eq_of_sub (maximalIdeal R) fun e => by
    obtain ⟨Q, a, b, -⟩ := c.approx e
    have z (W) : (proj U (v W)).coeff g = 0 := by_contra fun k => n (h.supp W U g k)
    have := MC.mem_map_iff.1 (h.unit_sub c (.id R) (a.mono (Set.subset_univ _)) b) U g k
    rwa [MC.co, map_sub, map_sum, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sum, Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero fun b _ => by
      rw [← algebraMap_smul (𝕆 R), Algebra.smul_def, coeff_proj_algebraMap_mul, z, mul_zero], MC.BoundaryRing₂.coeff_sub] at this

theorem vec {φ : GL (Fin N) K → R} (hφ : IsCont (maximalIdeal R) φ) (su : φ.support ⊆ Vec.cpt K N) (eq : ∀ z x, φ (cen N F z * x) = χ z * φ x) :
    𝒯.atInf (maps 𝒯 R) (meas F s 𝒯.S R α) φ (·.det) = unit v χ * diagonalRingHom₂ 𝒯 R (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) := by
  have ev (x) : MC.evAt 1 ((maps 𝒯 R).mc ((maps 𝒯 R).here x)) = inf 𝒯 R x := by rw [MC.evAt, MonoidHom.comp_one, ArtinAllFields.Pt.ofChr_one]; rfl
  rw [EF.Op.mu, Function.comp_def, EF.Op.map_adic ((EF.Op.isMeas F s N 𝒯.S R).dist α) (hφ.map _ (EF.Op.Weak.max_le R 𝒯.E)) _ (le_comap_dia_maximalIdeal 𝒯 R)]
  simp only [Torus.atInf, ev, dia_algebraMap, Algebra.smul_def, Algebra.commutes]
  replace hφ := hφ.map _ (max_le 𝒯 R)
  replace c := c.map _ (max_le 𝒯 R)
  have d := dist_alg 𝒯 F R s α
  have d' := dist_nu 𝒯 F R s α
  refine EF.Op.LocalMeasure.eq_of_mk (maximalIdeal _) fun e => .trans (hφ.induction e (P := fun f => Ideal.Quotient.mk (maximalIdeal _ ^ e)
    (adic (maximalIdeal _) (fun V => algebraMap _ (MC.𝔸 R 𝒯.G) (inf 𝒯 R (meas F s 𝒯.S R α V))) fun x => of _ (𝒯.S.π x.det)⁻¹ * f x) =
    Ideal.Quotient.mk _ (adic (maximalIdeal _) (nu 𝒯 F R s α) f)) (fun g a m => ?_) (fun f g a b u v => ?_) fun V b t => ?_) ?_
  · exact Ideal.Quotient.eq.2 (sub_mem (EF.Op.adic_mem_pow d (cont_div 𝒯 a) fun x => Ideal.mul_mem_left _ _ (m x)) (EF.Op.adic_mem_pow d' a m))
  · simp only [mul_add]; rw [EF.Op.adic_add d (cont_div 𝒯 a) (cont_div 𝒯 b), EF.Op.adic_add d' a b, map_add, map_add, u, v]
  · rw [EF.Op.adic_ite d' t, nu, ← EF.Op.adic_mul_const d (cont_div 𝒯 (.of_isSchwartz (.ite t 1)))]; simp only [mul_assoc, boole_mul]
  rw [map_mul, unit, EF.Op.mk_adic d' hφ, EF.Op.mk_adic h.dist c, EF.Op.mk_adic (isDist_dia_meas 𝒯 F R s α) hφ, (c.isSchwartz_quotient_pow e).integ_eq h.dist.empty, Finset.sum_mul]
  refine (h.integ_nu α (.id _) ⟨(hφ.isSchwartz_quotient_pow e).1, (hφ.isSchwartz_quotient_pow e).2, fun x n => su fun z => n (by simp only [Function.comp, z, map_zero])⟩ (c.isSchwartz_quotient_pow e)
    fun z x => by simp only [Function.comp, eq, map_mul, smul_eq_mul]).trans (Finset.sum_congr rfl fun b _ => ?_)
  exact (congrArg (b * ·) (integ_mul_left (isDist_dia_meas 𝒯 F R s α).empty (hφ.isSchwartz_quotient_pow e) _)).trans ((mul_smul_comm ..).trans (smul_mul_assoc ..).symm)

end IsTw
end ArtinAllFields.EF.An.Diag
