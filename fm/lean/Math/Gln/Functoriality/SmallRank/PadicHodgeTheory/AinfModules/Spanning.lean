import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Statement
section
#print PeriodModulesAndTowers.σM
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.Z PadicHodge.G BreuilKisin Ideal Matrix

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem det_span {R : Type} [CommRing R] (I : Set (Fin n → R))
    (h : ∀ v : Fin n → Fin n → R, (∀ j, v j ∈ I) → det (Matrix.of v) = 0)
    (v : Fin n → Fin n → R) (hv : ∀ j, v j ∈ Submodule.span R I) : det (Matrix.of v) = 0 := by
  have := MultilinearMap.ext_of_span_eq_top (R := R) (M := fun _ : Fin n => Submodule.span R I)
    (g := fun _ (x : I) => ⟨x.1, Submodule.subset_span x.2⟩)
    (fun _ => by
      apply Submodule.map_injective_of_injective (Submodule.span R I).injective_subtype
      rw [Submodule.map_span, ← Set.range_comp]; simp [Function.comp_def])
    (φ := (detRowAlternating (n := Fin n) (R := R)).toMultilinearMap.compLinearMap
      fun _ => (Submodule.span R I).subtype) (φ' := 0) fun i => h _ fun j => (i j).2
  exact DFunLike.congr_fun this fun j => ⟨v j, hv j⟩

theorem B_dom : IsDomain (B0 p) := ιp_inj.isDomain _
theorem M_dom : IsDomain (AmaxWithCoefficients p ℤ_[p]) := have := B_dom (p := p); amax_to_bmaxPlus_injective.isDomain (mB p _)

theorem mDom : T.AmaxDomainNonvanishing p := by
  have inj : Function.Injective ((algebraMap (AinfWithCoefficients p ℤ_[p]) (AmaxWithCoefficients p ℤ_[p])).comp (iR p ℤ_[p])) :=
    fun a b h => GaloisInvariantsOfPeriods.injective_iB (congrArg (mB p _) h)
  have := M_dom (p := p)
  refine ⟨this, fun h => tBmax_ne_zero (p := p) (by rw [tB, h, map_zero]), fun h => ?_, inj, fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (amax_eq_zero_of_p_mul_eq_zero₃ (p := p) (A := ℤ_[p]) 1 (by rw [h, zero_mul]))
  · have := congrArg c0 h
    rw [mu1, map_sub, coeffZero_teichmuller, map_one, map_zero, sub_eq_zero] at this
    exact (fl1 (p := p)).ep.2 (by rw [this, map_one])
  · exact pFlat_ne_zero₇ (p := p) (by rw [← coeffZero_teichmuller (pb p), h, map_zero])

theorem pow_dvd_of_pow_dvd_zM_mul {D : AmaxWithCoefficients p ℤ_[p]} {c k : ℕ} (hc : ¬ (p : AmaxWithCoefficients p ℤ_[p]) ^ c ∣ D) {a : ℤ_[p]}
    (h : (p : AmaxWithCoefficients p ℤ_[p]) ^ (k + c) ∣ zM p a * D) : (p : ℤ_[p]) ^ k ∣ a := by
  by_contra hk
  have h0 : a ≠ 0 := by rintro rfl; simp at hk
  have e := PadicInt.unitCoeff_spec h0
  have hv : a.valuation ≤ k := by
    by_contra h1
    exact hk (by rw [e]; exact (pow_dvd_pow _ (by omega)).mul_left _)
  obtain ⟨z, hz⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [e, map_mul, map_pow, map_natCast] at hz
  refine hc (((PadicInt.unitCoeff h0).isUnit.map (zM p)).dvd_mul_left.1 ⟨p ^ m * z, amax_p_pow_mul_cancel (n := a.valuation) ?_⟩)
  rw [← e] at hz
  linear_combination hz

variable {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])}
variable (p) in
def x0 : ℤ_[p] →ₐ[ℤ_[p]] OE (⊥ : PadicCoeffField p) := Algebra.ofId _ _
theorem rep_of (ho : IsOpen (H : Set (Γ p))) (hom : BreuilKisin.Hom H ρ) (hP : ∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P)
    (h0 : det P ≠ 0) : IsRepL H (toL (psh (x0 p).toRingHom ρ)) := by
  refine isRepL_of ho (fun a ha b hb => by simp only [psh, hom a ha b hb, map_mul]) fun k => ?_
  obtain ⟨c, hc⟩ : ∃ c, ¬ (p : AmaxWithCoefficients p ℤ_[p]) ^ c ∣ det P := not_forall.1 fun h => h0 (M_haus h)
  obtain ⟨U, hU, h⟩ := open_fin (ι := Fin n × Fin n)
    (P := fun z g => (p : AmaxWithCoefficients p ℤ_[p]) ^ (k + c) ∣ (mσ _ g).M (P z.1 z.2) - P z.1 z.2)
    fun z => (PadicHodge.max _ coef_padicInt₂).cont _ _
  refine ⟨U, hU, fun g hg hH i j => ?_⟩
  have e : det P • ((ρ g).val - 1).map (zM p) =
      -((ρ g).val.map (zM p) * (P.map (mσ _ g).M - P) * adjugate P) := by
    rw [Matrix.mul_sub, hP g hH, Matrix.sub_mul, Matrix.mul_assoc, mul_adjugate,
      Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    simp [smul_sub]
  have e2 : (p : AmaxWithCoefficients p ℤ_[p]) ^ (k + c) ∣ zM p (((ρ g).val - 1) i j) * det P := by
    have := congrFun (congrFun e i) j
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, map_apply] at this
    rw [this, Matrix.neg_apply, dvd_neg, mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
    rw [mul_apply]
    exact Finset.dvd_sum fun l' _ => (h g hg (l', l)).mul_left _
  have := map_dvd (x0 p) (pow_dvd_of_pow_dvd_zM_mul hc e2)
  rw [map_pow, map_natCast] at this
  convert this using 1
  by_cases hij : i = j <;> simp [psh, hij, one_apply]

theorem eta_cont (h : IsRepL H (toQ ρ)) :
    ContinuousOn (fun g => (((GeneralLinearGroup.det (ρ g))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) H := by
  have i : Isometry (algebraMap ℤ_[p] (Qp p)) := AddMonoidHomClass.isometry_of_norm _ fun a => by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact PadicAlgCl.norm_extends p _
  rw [i.isEmbedding.isInducing.continuousOn_iff]
  refine ((continuous_id.matrix_det.comp_continuousOn h.2.2).inv₀ fun g _ => (toQ ρ g).det_ne_zero).congr
    fun g _ => eq_inv_of_mul_eq_one_left ?_
  change _ * ((algebraMap ℤ_[p] (Qp p)).mapMatrix (ρ g).val).det = 1
  rw [← RingHom.map_det, Function.comp_apply, ← map_mul, ← GeneralLinearGroup.val_det_apply, Units.inv_mul, map_one]

theorem det_dvd (hom : BreuilKisin.Hom H ρ) (hρ : IsRepL H (toQ ρ)) (hP : ∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P)
    (h0 : det P ≠ 0) : ∃ d y, mB p _ (det P) * y = tB p _ ^ d := by
  obtain ⟨K, fd, rfl⟩ := GaloisInvariantsOfPeriods.ex_K hρ.1
  have R := PeriodModulesAndTowers.regMax (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K fd
  have hu : IsUnit (bT p _ (mB p _ (det P))) := by
    refine R.line (fun g => (GeneralLinearGroup.det (ρ g))⁻¹) _
      (fun a ha b hb => by rw [hom a ha b hb, map_mul, mul_inv]) ?_
      (fun h => h0 (amax_to_bmaxPlus_injective (bT_injective coef_padicInt₂ (by rw [h, map_zero, map_zero])))) fun g hg => ?_
    · exact eta_cont hρ
    · have := congrArg det (hP g hg)
      rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        ← RingHom.map_det] at this
      rw [PeriodModulesAndTowers.σM_alg, Mor.B_alg]
      conv_rhs => rw [← this, map_mul, map_mul]
      rw [Algebra.smul_def, ← mul_assoc]
      have e : bT p _ (mB p _ (zM p (ρ g).val.det)) = algebraMap ℤ_[p] _ (ρ g).val.det :=
        congrArg (bT p _) (GaloisInvariantsOfPeriods.aB_alg (A := ℤ_[p]) _)
      rw [e, ← map_mul, ← GeneralLinearGroup.val_det_apply, Units.inv_mul, map_one, one_mul]
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨d, y, hy⟩ := T_rep w
  have e : mB p _ (det P) * y = tB p _ ^ d := bT_injective coef_padicInt₂ (by
    rw [map_mul, hy, map_pow]; linear_combination (bT p _ (tB p _)) ^ d * hw)
  exact ⟨d, y, e⟩

theorem adm_of {A : Type} [CommRing A] [Algebra ℤ_[p] A] (x : ℤ_[p] →ₐ[ℤ_[p]] A) (hP : ∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P)
    {d y} (e : mB p _ (det P) * y = tB p _ ^ d) : IsCrystallineWithBasis H (psh x.toRingHom ρ) d := by
  obtain ⟨f, h1, h2, h3⟩ : ∃ f : AmaxWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p A, (∀ a, f (zM p a) = aB A (x a)) ∧
      (∀ g z, f ((mσ _ g).M z) = gB A g (f z)) ∧ ∀ z, f z = (mx x).B (mB p _ z) :=
    ⟨(mx x).B.comp (mB p ℤ_[p]), fun a => GaloisInvariantsOfPeriods.B_a (mx x) a, fun g z => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← coeffMap_galois_comm, Mor.B_alg (mσ _ g)], fun _ => rfl⟩
  refine ⟨P.map f, (mx x).B y • (adjugate P).map f, fun g hg => ?_, ?_⟩
  · conv_rhs => rw [← hP g hg, Matrix.map_mul]
    congr 1
    · ext i j; exact (h1 _).symm
    · ext i j; exact (h2 _ _).symm
  · rw [Matrix.mul_smul, ← Matrix.map_mul, mul_adjugate, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _), smul_smul, ← coeffMap_period_t x, ← map_pow, ← e, map_mul, mul_comm, h3]

theorem span : T.Span p := by
  intro n H ρ b ho hom hb hs
  have := M_dom (p := p)
  obtain ⟨v, hv, h0⟩ : ∃ v : Fin n → Fin n → AmaxWithCoefficients p ℤ_[p], (∀ j, v j ∈ InvM H ρ) ∧ det (Matrix.of v) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine pow_ne_zero n hb (M_haus fun k => ?_)
    choose x h1 h2 using fun j => hs j k
    have e : (Matrix.of x).map (Ideal.Quotient.mk (Ideal.span {(p : AmaxWithCoefficients p ℤ_[p]) ^ k})) =
        (Matrix.diagonal fun _ => b).map (Ideal.Quotient.mk _) := by
      ext j l
      refine (Ideal.Quotient.eq.2 (mem_span_singleton.2 ?_)).symm
      have := h2 j l
      rwa [Pi.single_apply, if_congr eq_comm rfl rfl] at this
    have e2 := congrArg det e
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      det_span _ hc x h1, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at e2
    simpa using e2
  obtain ⟨P, hP, h0⟩ : ∃ P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p]),
      (∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P) ∧ det P ≠ 0 :=
    ⟨(Matrix.of v)ᵀ, fun g hg => by ext i j; exact congrFun (hv j g hg) i, by rwa [det_transpose]⟩
  have hρ := rep_of ho hom hP h0
  obtain ⟨d, y, e⟩ := det_dvd hom hρ hP h0
  have := (BreuilKisin.int' p _ n d _ _ inferInstance hρ).1 (adm_of _ hP e)
  exact ⟨this.1, fun γ i hi => (this.2 γ i hi).1⟩
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin Matrix

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n m k : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m}

theorem ex_split {K : Type} [Field K] (ι : Matrix (Fin n) (Fin m) K) (l₀ : Matrix (Fin m) (Fin n) K)
    (h : l₀ * ι = 1) : ∃ (k : ℕ) (l : Matrix (Fin m) (Fin n) K) (q : Matrix (Fin k) (Fin n) K)
      (s : Matrix (Fin n) (Fin k) K), m + k = n ∧ l * ι = 1 ∧ q * s = 1 ∧ q * ι = 0 ∧ ι * l + s * q = 1 := by
  let A := LinearMap.range (toLin' ι)
  let e := (Module.finBasis K ((Fin n → K) ⧸ A)).equivFun
  let q := e.toLinearMap ∘ₗ A.mkQ
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (e.surjective.comp A.mkQ_surjective))
  have hi : ∀ x, l₀ *ᵥ (ι *ᵥ x) = x := fun x => by rw [mulVec_mulVec, h, one_mulVec]
  have h1 : LinearMap.toMatrix' q * ι = 0 := toLin'.injective (LinearMap.ext fun x => by
    have : A.mkQ (toLin' ι x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    rw [toLin'_mul, toLin'_toMatrix']; simp only [q, LinearMap.comp_apply, this, map_zero, LinearMap.zero_apply])
  refine ⟨_, l₀ * (1 - LinearMap.toMatrix' s * LinearMap.toMatrix' q), LinearMap.toMatrix' q,
    LinearMap.toMatrix' s, ?_, ?_, by rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id], h1, ?_⟩
  · have := A.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj (f := toLin' ι) (Function.LeftInverse.injective (g := (l₀ *ᵥ ·)) hi)] at this
    simp only [Module.finrank_fin_fun] at this
    omega
  · rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc, h1]; simpa using h
  · refine toLin'.injective (LinearMap.ext fun x => ?_)
    obtain ⟨y, hy⟩ : x - s (q x) ∈ A := by
      rw [← Submodule.Quotient.mk_eq_zero, ← e.map_eq_zero_iff]
      change q _ = 0
      rw [map_sub, ← LinearMap.comp_apply q, hs, LinearMap.id_apply, sub_self]
    rw [toLin'_apply] at hy
    simp only [toLin'_apply, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hy, hi, hy, sub_add_cancel]

theorem ex_rep (h : IsRepL H ρ) (q : Matrix (Fin m) (Fin n) (Qp p)) (s : Matrix (Fin n) (Fin m) (Qp p))
    (e : q * s = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, q * (ρ a).val * s * (q * (ρ b).val * s) = q * ((ρ a).val * (ρ b).val) * s) :
    ∃ τ : LRep p m, IsRepL H τ ∧ ∀ g ∈ H, (τ g).val = q * (ρ g).val * s := by
  classical
  have i : ∀ a ∈ H, q * (ρ a).val * s * (q * (ρ a⁻¹).val * s) = 1 := fun a ha => by
    rw [hm a ha _ (inv_mem ha), ← Units.val_mul, ← h.2.1 a ha _ (inv_mem ha), mul_inv_cancel, h.one]
    simpa using e
  let τ : LRep p m := fun g => if hg : g ∈ H then ⟨_, _, i g hg, by simpa using i _ (inv_mem hg)⟩ else 1
  have t : ∀ g ∈ H, (τ g).val = q * (ρ g).val * s := fun g hg => by simp only [τ, dif_pos hg]
  refine ⟨τ, ⟨h.1, fun a ha b hb => Units.ext ?_, ContinuousOn.congr ?_ t⟩, t⟩
  · rw [Units.val_mul, t a ha, t b hb, t _ (mul_mem ha hb), hm a ha b hb, h.2.1 a ha b hb, Units.val_mul]
  · exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h.2.2

theorem rep_congr {τ' : LRep p m} (h : IsRepL H τ') (e : ∀ g ∈ H, (τ g).val = (τ' g).val) : IsRepL H τ :=
  ⟨h.1, fun a ha b hb => Units.ext (by
    rw [Units.val_mul, e a ha, e b hb, e _ (mul_mem ha hb), h.2.1 a ha b hb, Units.val_mul]), h.2.2.congr e⟩

theorem ex_sub (h : IsRepL H ρ) {ι : Matrix (Fin n) (Fin m) (Qp p)} {l : Matrix (Fin m) (Fin n) (Qp p)}
    (e : l * ι = 1) (hm : ∀ a ∈ H, ∃ X : Matrix (Fin m) (Fin m) (Qp p), (ρ a).val * ι = ι * X) :
    ∃ τ : LRep p m, IsRepL H τ ∧ ∀ g ∈ H, (ρ g).val * ι = ι * (τ g).val := by
  have : ∀ a ∈ H, ι * (l * (ρ a).val * ι) = (ρ a).val * ι := fun a ha => by
    obtain ⟨X, hX⟩ := hm a ha
    rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc l, e, Matrix.one_mul]
  obtain ⟨τ, h1, h2⟩ := ex_rep h l ι e fun a _ b hb => by
    rw [Matrix.mul_assoc, this b hb]; simp only [Matrix.mul_assoc]
  exact ⟨τ, h1, fun g hg => by rw [h2 g hg, this g hg]⟩

section
variable {B : Type} [CommRing B] [Algebra ℤ_[p] B] {σ : Γ p → B →ₐ[ℤ_[p]] B}
theorem cm_mulVec (f : Matrix (Fin m) (Fin n) (Qp p)) (g) (x : Fin n → Qp p ⊗[ℤ_[p]] B) :
    (fun l => coeffTensorMap (Qp p) (σ g) ((f.map (algebraMap _ _) *ᵥ x) l)) =
      f.map (algebraMap _ _) *ᵥ fun l => coeffTensorMap (Qp p) (σ g) (x l) := by
  ext l
  simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, AlgHom.commutes]
def mv (B : Type) [CommRing B] [Algebra ℤ_[p] B] (f : Matrix (Fin m) (Fin n) (Qp p)) :
    (Fin n → Qp p ⊗[ℤ_[p]] B) →ₗ[Qp p] (Fin m → Qp p ⊗[ℤ_[p]] B) :=
  (mulVecLin (f.map (algebraMap _ _))).restrictScalars _
theorem mv_app (f : Matrix (Fin m) (Fin n) (Qp p)) (x) : mv B f x = f.map (algebraMap _ _) *ᵥ x := rfl
theorem mv_mv (f : Matrix (Fin m) (Fin n) (Qp p)) (f' : Matrix (Fin k) (Fin m) (Qp p)) (x) :
    mv B f' (mv B f x) = mv B (f' * f) x := by
  rw [mv_app, mv_app, mv_app, mulVec_mulVec, Matrix.map_mul]
theorem mv_one (x) : mv B (1 : Matrix (Fin n) (Fin n) (Qp p)) x = x := by
  rw [mv_app, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem mv_add (f f' : Matrix (Fin m) (Fin n) (Qp p)) (x) : mv B (f + f') x = mv B f x + mv B f' x := by
  rw [mv_app, Matrix.map_add _ (map_add _), add_mulVec]; rfl
theorem mem_D {x} : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σ H ρ ↔ ∀ g ∈ H, mv B (ρ g).val (fun l => coeffTensorMap (Qp p) (σ g) (x l)) = x := Iff.rfl
theorem cm_mv (f : Matrix (Fin m) (Fin n) (Qp p)) (g) (x : Fin n → Qp p ⊗[ℤ_[p]] B) :
    (fun l => coeffTensorMap (Qp p) (σ g) (mv B f x l)) = mv B f fun l => coeffTensorMap (Qp p) (σ g) (x l) := cm_mulVec f g x

theorem adm_sub {f : ℕ} (R : PeriodModulesAndTowers.Regular σ H f) (hρ : IsRepL H ρ) (hτ : IsRepL H τ)
    {ι : Matrix (Fin n) (Fin m) (Qp p)} {l₀ : Matrix (Fin m) (Fin n) (Qp p)} (h : l₀ * ι = 1)
    (e : ∀ g ∈ H, (ρ g).val * ι = ι * (τ g).val) (a : Adm σ H ρ) : Adm σ H τ := by
  obtain ⟨k, l, q, s, h0, h1, h2, h3, h4⟩ := ex_split ι l₀ h
  have e1 : ∀ g ∈ H, q * (ρ g).val * s * q = q * (ρ g).val := fun g hg => by
    conv_rhs => rw [← Matrix.mul_one (q * _), ← h4, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_assoc q,
      e g hg, ← Matrix.mul_assoc, h3]
    simp [Matrix.mul_assoc]
  obtain ⟨υ, u1, u2⟩ := ex_rep hρ q s h2 fun a ha b _ => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1 a ha]; simp only [Matrix.mul_assoc]
  obtain ⟨f1, -, a1, -⟩ := PeriodModulesAndTowers.font p B σ H f n ρ R hρ
  obtain ⟨f2, b2, a2, -⟩ := PeriodModulesAndTowers.font p B σ H f m τ R hτ
  obtain ⟨f3, b3, -, -⟩ := PeriodModulesAndTowers.font p B σ H f k υ R u1
  let Q : PeriodModulesAndTowers.PeriodInvariants₃ σ H ρ →ₗ[Qp p] PeriodModulesAndTowers.PeriodInvariants₃ σ H υ := (mv B q).restrict fun x hx => mem_D.2 fun g hg => by
    rw [cm_mv, mv_mv, u2 g hg, e1 g hg, ← mv_mv, mem_D.1 hx g hg]
  have k1 : ∀ x : LinearMap.ker Q, mv B ι (mv B l x.1.1) = x.1.1 := fun x => by
    have : mv B q x.1.1 = 0 := congrArg Subtype.val x.2
    conv_rhs => rw [← mv_one x.1.1, ← h4, mv_add, ← mv_mv, ← mv_mv, this, map_zero, add_zero]
  let L : LinearMap.ker Q →ₗ[Qp p] PeriodModulesAndTowers.PeriodInvariants₃ σ H τ :=
    (mv B l ∘ₗ (PeriodModulesAndTowers.PeriodInvariants₃ σ H ρ).subtype ∘ₗ (LinearMap.ker Q).subtype).codRestrict _ fun x => mem_D.2 fun g hg => by
      change mv B _ (fun j => coeffTensorMap _ _ (mv B l x.1.1 j)) = mv B l x.1.1
      have := mem_D.1 x.1.2 g hg
      rw [← k1 x, cm_mv, mv_mv, e g hg, ← mv_mv] at this
      have := congrArg (mv B l) this
      rwa [mv_mv ι l, mv_mv ι l, h1, mv_one, mv_one] at this
  have k2 := LinearMap.finrank_le_finrank_of_injective (f := L) fun x y hxy => Subtype.ext (Subtype.ext (by
    rw [← k1 x, ← k1 y]; exact congrArg (fun z => mv B ι z.1) hxy))
  have k3 := Q.finrank_range_add_finrank_ker
  have k4 := (LinearMap.range Q).finrank_le
  rw [a1.1 a, show n * f = m * f + k * f by rw [← h0, add_mul]] at k3
  exact a2.2 (by omega)
end

theorem hb_sub (ho : IsOpen (H : Set (Γ p))) {δ a a'} (h : HasWeightEigenbasis₂ ρ δ a) (h' : HasWeightEigenbasis₂ τ δ a')
    {ι : Matrix (Fin n) (Fin m) (Qp p)} {l : Matrix (Fin m) (Fin n) (Qp p)} (hl : l * ι = 1)
    (e : ∀ g ∈ H, (ρ g).val * ι = ι * (τ g).val) (j) : ∃ i, a i = a' j := by
  obtain ⟨U, A, hU, h⟩ := h
  obtain ⟨U', A', hU', h'⟩ := h'
  obtain ⟨V, hV, v⟩ := open_fin (ι := Fin n × Fin m) (P := fun z (g : Γ p) =>
    g (δ⁻¹ (ι z.1 z.2)) = δ⁻¹ (ι z.1 z.2)) fun _ => open_stab _
  obtain ⟨X, hX⟩ : ∃ X, A.val * X = ι.map (cI δ) * A'.val :=
    ⟨A⁻¹.val * (ι.map (cI δ) * A'.val), by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩
  obtain ⟨i, hi⟩ : ∃ i, X i j ≠ 0 := by
    by_contra hc
    push Not at hc
    have : A'⁻¹.val * l.map (cI δ) * A.val * X = 1 := by
      rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, Matrix.mul_assoc _ (l.map _), ← Matrix.map_mul, hl]; simp
    have := congrFun (congrFun this j) j
    simp [mul_apply (N := X), hc] at this
  refine ⟨i, by_contra fun hn => hi ((tate _ (show IsOpen ((H ⊓ U ⊓ U' ⊓ V : Subgroup _) : Set (Γ p)) from
    ((ho.inter hU).inter hU').inter hV) _).2 (a i - a' j) (sub_ne_zero.2 hn) fun g hg => ?_)⟩
  have e1 : (ι.map (cI δ)).map (σC g) = ι.map (cI δ) := by
    ext x y; exact (σC_coe g _).trans (congrArg _ (v g hg.2 (x, y)))
  have e2 := congrArg (·.map (σC g)) hX
  simp only [Matrix.map_mul, e1] at e2
  have u : IsUnit ((ρ g).val.map (cI δ) * A.val.map (σC g)) :=
    ((ρ g).isUnit.map (cI δ).mapMatrix).mul (A.isUnit.map (σC g).mapMatrix)
  obtain ⟨u, hu⟩ := u
  have e3 : u.val * (X.map (σC g) * diagonal fun l => eC g ^ a' l) = u.val * (diagonal (fun l => eC g ^ a l) * X) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, h g hg.1.1.2, hX, Matrix.mul_assoc (map _ _), e2,
      ← Matrix.mul_assoc, ← Matrix.map_mul, e g hg.1.1.1, Matrix.map_mul]
    conv_rhs => rw [← h' g hg.1.2]
    simp only [Matrix.mul_assoc]
  have e4 := congrArg (u⁻¹.val * ·) e3
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at e4
  have := congrFun (congrFun e4 i) j
  rw [mul_diagonal, diagonal_mul, map_apply] at this
  rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]

theorem exists_hb_of_crys (c : Crys H ρ) (δ) : ∃ a, HasWeightEigenbasis₂ ρ δ a :=
  (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ c))).2 δ

theorem isCrystallineWithWeights_subrep {S} {ι : Matrix (Fin n) (Fin m) (Qp p)} {l : Matrix (Fin m) (Fin n) (Qp p)} (hl : l * ι = 1)
    (e : ∀ g ∈ H, (ρ g).val * ι = ι * (τ g).val) (c : IsCrystallineWithWeights H ρ S) : IsCrystallineWithWeights H τ S := by
  obtain ⟨τ', t1, t2⟩ := ex_sub c.1.1 hl fun g hg => ⟨_, e g hg⟩
  have hτ : IsRepL H τ := rep_congr t1 fun g hg => by
    have := congrArg (l * ·) ((e g hg).symm.trans (t2 g hg))
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using this
  have cτ : Crys H τ := by
    obtain ⟨K, fd, rfl⟩ := GaloisInvariantsOfPeriods.ex_K hτ.1
    exact ⟨hτ, adm_sub (PeriodModulesAndTowers.regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K fd) c.1.1 hτ hl e c.1.2⟩
  refine ⟨cτ, fun δ i hi => ?_⟩
  obtain ⟨a, ha⟩ := exists_hb_of_crys c.1 δ
  obtain ⟨a', ha'⟩ := exists_hb_of_crys cτ δ
  obtain ⟨j, rfl⟩ := (GaloisInvariantsOfPeriods.wt_ne (ha'.has hτ) i).1 hi
  exact c.2 δ _ ((GaloisInvariantsOfPeriods.wt_ne (ha.has c.1.1) _).2 (hb_sub hτ.1 ha ha' hl e j))
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin Matrix

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m}

theorem sub : T.Sub p := fun n m H ρ τ S f hf e c => by
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine isCrystallineWithWeights_subrep (ι := LinearMap.toMatrix' f) (l := LinearMap.toMatrix' l)
    (by rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]) (fun g hg => ?_) c
  refine toLin'.injective (LinearMap.ext fun x => ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e g hg]

theorem dual {S} {τ : LRep p n} (e : ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) (c : IsCrystallineWithWeights H ρ S) :
    IsCrystallineWithWeights H τ {i | -i ∈ S} := by
  obtain ⟨h1, -, h3⟩ := (local_admissibility_laws p).dual n H ρ τ e
  have ht := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ c.1)
  refine ⟨h1 c.1, fun γ i hi => c.2 γ _ ?_⟩
  obtain ⟨M, -, hM⟩ := ht.2 γ
  rw [← (h3 ht).2 γ M hM i, Multiset.count_ne_zero, Multiset.mem_map] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  rwa [← hM, neg_neg, Multiset.count_ne_zero]

theorem dTw : T.DTw p := fun n H ρ τ S c e h => by
  have := dual (τ := fun g => inverseTransposeGL (ρ g)) (fun _ _ => rfl) h
  obtain ⟨h1, -, -, h2⟩ := (local_admissibility_laws p).twist n H (fun g => inverseTransposeGL (ρ g)) τ c e
  exact ⟨h1 this.1, fun γ i hi => this.2 γ (i + c) (by rwa [← h2])⟩

theorem isCrystallineWithWeights_quotient {S} {q : Matrix (Fin m) (Fin n) (Qp p)} {s : Matrix (Fin n) (Fin m) (Qp p)} (hs : q * s = 1)
    (e : ∀ g ∈ H, q * (ρ g).val = (τ g).val * q) (c : IsCrystallineWithWeights H ρ S) : IsCrystallineWithWeights H τ S := by
  have c1 := dual (τ := fun g => inverseTransposeGL (ρ g)) (fun _ _ => rfl) c
  have c2 := isCrystallineWithWeights_subrep (τ := fun g => inverseTransposeGL (τ g)) (ι := qᵀ) (l := sᵀ) (by rw [← transpose_mul, hs, transpose_one])
    (fun g hg => by
      change (ρ g)⁻¹.valᵀ * qᵀ = qᵀ * (τ g)⁻¹.valᵀ
      rw [← transpose_mul, ← transpose_mul]
      congr 1
      have := congrArg (fun X => (τ g)⁻¹.val * X * (ρ g)⁻¹.val) (e g hg)
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
      rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]) c1
  simpa using dual (τ := τ) (fun g _ => rfl) c2

theorem crystalline_subquotient : T.SubQ p := fun n m H ρ τ S A π hπ e c => by
  let b := (Module.finBasis (Qp p) A).equivFun.symm
  let f := A.subtype ∘ₗ b.toLinearMap
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (A.injective_subtype.comp b.injective))
  obtain ⟨s, hs⟩ := (π ∘ₗ b.toLinearMap).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hπ.comp b.surjective))
  have h0 : LinearMap.toMatrix' l * LinearMap.toMatrix' f = 1 := by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  obtain ⟨υ, -, u⟩ := ex_sub c.1.1 h0 fun g hg => ⟨LinearMap.toMatrix' (b.symm.toLinearMap ∘ₗ
    (toLin' (ρ g).val ∘ₗ f).codRestrict A fun x => (e g hg (b x)).1), toLin'.injective (LinearMap.ext fun x => by
      simp only [toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      simp [f]; rfl)⟩
  refine isCrystallineWithWeights_quotient (q := LinearMap.toMatrix' (π ∘ₗ b.toLinearMap)) (s := LinearMap.toMatrix' s)
    (by rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]) (fun g hg => ?_) (isCrystallineWithWeights_subrep h0 u c)
  refine toLin'.injective (LinearMap.ext fun x => ?_)
  have := congrArg (· *ᵥ x) (u g hg)
  simp only [toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec] at this ⊢
  obtain ⟨h1, h2⟩ := e g hg (b x)
  exact (congrArg π (Subtype.ext this.symm)).trans h2

open CharactersWithLocalConditions AutomorphyLiftingStatement in
theorem end' : T.End p := fun V _ _ k P W d N r hl h ⟨A, π, hπ, e⟩ => by
  have c : ∀ j, Ind j P → IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc 0 d) := fun j hj => by
    obtain ⟨n, b, τ, t, c⟩ := h j hj
    let β := (Algebra.TensorProduct.basis (Ql p) b).equivFun
    have key : ∀ g ∈ localGaloisComap j k P, ∀ x, (τ g).val *ᵥ β x = β ((W (res j g)).baseChange (Ql p) x) := fun g hg x => by
      rw [t g hg, ← LinearMap.toMatrix_baseChange]
      exact LinearMap.toMatrix_mulVec_repr _ _ _ _
    refine crystalline_subquotient n N _ τ _ _ (A.map β.toLinearMap) (π ∘ₗ (β.submoduleMap A).symm.toLinearMap)
      (hπ.comp (β.submoduleMap A).symm.surjective) (fun g hg x => ?_) c
    obtain ⟨x, rfl⟩ := (β.submoduleMap A).surjective x
    obtain ⟨h1, h2⟩ := e (res j g) hg x
    refine ⟨by rw [LinearEquiv.submoduleMap_apply, key g hg]; exact Submodule.mem_map_of_mem h1, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine (congrArg π ?_).trans h2
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (key g hg x)
  classical
  have : ∀ j, ∃ M, (Ind j P → HasHT (localGaloisComap j k P) (localPullbackRep j r) 1 M) ∧ ∀ a ∈ M, 0 ≤ a ∧ a ≤ (d : ℤ) := fun j => by
    by_cases hj : Ind j P
    · obtain ⟨M, -, hM⟩ := ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ (c j hj).1)).2 1
      exact ⟨M, fun _ => hM, fun a ha => (c j hj).2 1 a (by rwa [← hM, Multiset.count_ne_zero])⟩
    · exact ⟨0, fun a => (hj a).elim, by simp⟩
  choose M h1 h2 using this
  exact ⟨⟨hl, fun j hj => (c j hj).1⟩, M, ⟨hl, fun j hj => ⟨(local_admissibility_laws p).cris_dR _ _ _ (c j hj).1, h1 j hj⟩⟩, h2⟩
end
end PerfectRingCohomology.PhiModuleAlgebra
end
