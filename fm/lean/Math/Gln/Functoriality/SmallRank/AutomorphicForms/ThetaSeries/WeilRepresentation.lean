import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (C M) in
def ωA (ΦR : C.S) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (x : AdelicMetaplecticGroup C M) (y : Fin n → RR F S0) (z : Fin n → Af F S0) : ℂ :=
  ((∏ w, (C.re w).ω (x.1.1 w) (ΦR.1 w) fun i => evR w (y i)) *
    ∏ v, ((C.fin v).ω (x.1.2 v) (ΦR.2 v)).1 fun i => evS v (y i)) *
    ∏ᶠ v, ((M v).ω (x.2.1.2 v) (Φ v)).1 fun i => finiteAdeleEval v (z i)
variable {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem ωH_eq (x : AdelicMetaplecticGroup C M) (r : Fin n → F) :
    ωH C M ΦR Φ x r = ωA C M ΦR Φ x (fun i => toSemilocalRing F S0 (r i)) fun i => toFiniteAdelesAway F S0 (r i) := rfl
theorem ω_pure (hΦ : IsPureSchwartzTensor Φ) (x : AdelicMetaplecticGroup C M) : ∀ᶠ v in cofinite, (M v).ω (x.2.1.2 v) (Φ v) = Φ v := by
  filter_upwards [ae_good ψ, ae_s x, hΦ] with v h1 ⟨k, h2⟩ h3
  rw [h2, ((M v).good h1).2.2.2 k _ h3]
theorem ω_ae (hΦ : IsPureSchwartzTensor Φ) (x : AdelicMetaplecticGroup C M) (z : Fin n → Af F S0) :
    ∀ᶠ v in cofinite, ((M v).ω (x.2.1.2 v) (Φ v)).1 (fun i => finiteAdeleEval v (z i)) = 1 := by
  filter_upwards [ω_pure hΦ x, hΦ, eventually_all.2 fun i => eventually_norm_finiteAdeleEval_le_one (z i)] with v h1 h2 h3
  rw [h1, h2, integralVectorIndicator, if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 h3)]
theorem eventually_component_eq_one_of_mem_ker {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) : ∀ᶠ v in cofinite, z.2.1.2 v = 1 :=
  (ae_s z).mono fun v ⟨k, h⟩ => by
    have := proj_finite_component_eq z v
    rw [hz, h, Mp.projSection] at this
    rw [h, show k = 1 from Subtype.ext (this.trans (by simp)), map_one]
theorem exists_isKernelSign {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) : ∃ e, IsKernelSign C M z e := ⟨_, hz, rfl⟩
theorem isKernelSign_mul_self {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) : e * e = 1 := by
  classical
  let p : ℂ → Prop := fun c => c * c = 1
  have h1 : p 1 := one_mul _
  have hm : ∀ a b, p a → p b → p (a * b) := fun a b ha hb => by
    simp only [p] at *; rw [mul_mul_mul_comm, ha, hb, one_mul]
  rw [h.2]
  refine hm _ _ (hm _ _ (Finset.prod_induction _ p hm h1 fun w _ => ?_)
    (Finset.prod_induction _ p hm h1 fun w _ => ?_)) (fp_ind p h1 hm fun w => ?_) <;>
  split_ifs <;> simp [p]
theorem ωA_Z (hΦ : IsPureSchwartzTensor Φ) {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) (x : AdelicMetaplecticGroup C M) (y y') :
    ωA C M ΦR Φ (z * x) y y' = e * ωA C M ΦR Φ x y y' := by
  classical
  rw [h.2, ωA, ωA, mul_mul_mul_comm, mul_mul_mul_comm (∏ w, _), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← fp_mul ((eventually_component_eq_one_of_mem_ker h.1).mono fun v h => if_pos h) (ω_ae hΦ x y')]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    change (C.re w).ω (z.1.1 w * x.1.1 w) _ _ = _
    split_ifs with h'
    · simp [h']
    · rw [(((C.re w).ker _).1 (by rw [proj_real_component_eq, h.1]; rfl)).resolve_left h', map_mul, Module.End.mul_apply,
        MpR.weilRep_central_eq_neg]; simp
  · refine Finset.prod_congr rfl fun w _ => ?_
    change ((C.fin w).ω (z.1.2 w * x.1.2 w) _).1 _ = _
    split_ifs with h'
    · simp [h']
    · rw [(((C.fin w).ker _).1 (by rw [pr_fin_eq_prH_component, h.1]; rfl)).resolve_left h', map_mul, Module.End.mul_apply,
        Mp.weilRep_central_eq_neg]; simp
  · funext w
    change ((M w).ω (z.2.1.2 w * x.2.1.2 w) _).1 _ = _
    split_ifs with h'
    · simp [h']
    · rw [(((M w).ker _).1 (by rw [proj_finite_component_eq, h.1]; simp)).resolve_left h', map_mul, Module.End.mul_apply,
        Mp.weilRep_central_eq_neg]; simp
theorem map_vecMul_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : Fin n → A) (a : Matrix (Fin n) (Fin n) A) :
    (fun i => f (y i)) ᵥ* a.map f = fun i => f ((y ᵥ* a) i) := by
  funext i; simp [vecMul, dotProduct]
theorem det_ae (a : GL (Fin n) (Af F S0)) : ∀ᶠ v in cofinite, ‖finiteAdeleEval v a.val.det‖ = 1 :=
  eventually_norm_finiteAdeleEval_unit_eq_one (GeneralLinearGroup.det a)
theorem γ_ae (a : GL (Fin n) (Af F S0)) : ∀ᶠ v in cofinite, (M v).γψ (finiteAdeleEval v a.val.det) = 1 := by
  filter_upwards [ae_good ψ, det_ae a] with v h1 h2 using ((M v).good h1).2.2.1 _ h2
theorem γH_norm (a : AdelicGL F S0 (Fin n)) : ‖γH C M a‖ = 1 := by
  have hm : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖a * b‖ = 1 := fun _ _ h h' => by rw [norm_mul, h, h', one_mul]
  refine hm _ _ (hm _ _ (Finset.prod_induction _ (‖·‖ = 1) hm norm_one fun w _ => ?_)
    (Finset.prod_induction _ (‖·‖ = 1) hm norm_one fun w _ => ?_)) (fp_ind (‖·‖ = 1) norm_one hm fun w => ?_)
  · exact (C.re w).γψ_norm _ ((gl_det_isUnit a.1).map (evR w)).ne_zero
  · exact (C.fin w).γψ_norm _ ((gl_det_isUnit a.1).map (evS w)).ne_zero
  · exact (M w).γψ_norm _ ((gl_det_isUnit a.2).map (finiteAdeleEval w)).ne_zero
theorem γH_ne (a : AdelicGL F S0 (Fin n)) : γH C M a ≠ 0 := norm_ne_zero_iff.1 (by rw [γH_norm]; exact one_ne_zero)
theorem abDet_rpow (a : AdelicGL F S0 (Fin n)) (r : ℝ) : ((abDet a ^ r : ℝ) : ℂ) =
    ((∏ w, ((|evR w a.1.val.det| ^ r : ℝ) : ℂ)) * ∏ v, ((‖evS v a.1.val.det‖ ^ r : ℝ) : ℂ)) *
    ∏ᶠ v, ((‖finiteAdeleEval v a.2.val.det‖ ^ r : ℝ) : ℂ) := by
  obtain ⟨T, hT⟩ := ae_T (det_ae a.2)
  rw [abDet, semilocalAbs, finiteAdelicAbs, fp_eqR T hT, fp_eq T fun v hv => by simp [hT v hv], Finset.prod_coe_sort T
    fun v => ((‖finiteAdeleEval v a.2.val.det‖ ^ r : ℝ) : ℂ),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.finsetProd_rpow _ _ fun _ _ => abs_nonneg _, ← Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _,
    ← Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _]
  push_cast; rfl
theorem re9 (a b c d e f g h i : ℂ) : a * b * c * (d * e * f) * (g * h * i) =
    a * d * g * (b * e * h) * (c * f * i) := by ring
theorem ωA_m (hΦ : IsPureSchwartzTensor Φ) (a : AdelicGL F S0 (Fin n)) (x : AdelicMetaplecticGroup C M) (y y') :
    ωA C M ΦR Φ (mH C M a * x) y y' =
      (γH C M a)⁻¹ * (abDet a ^ (1 / 2 : ℝ) : ℝ) * ωA C M ΦR Φ x (y ᵥ* a.1.val) (y' ᵥ* a.2.val) := by
  obtain ⟨e1, e2, -, e3⟩ := mH_components (C := C) (M := M) a
  have h2 := (det_ae a.2).mono fun v h => show ((‖finiteAdeleEval v a.2.val.det‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 by simp [h]
  have h3 := (γ_ae (M := M) a.2).mono fun v h => show ((M v).γψ (finiteAdeleEval v a.2.val.det))⁻¹ = 1 by rw [h, inv_one]
  rw [ωA, ωA, abDet_rpow, γH, mul_inv, mul_inv, re9, ← finprod_inv_distrib, ← fp_mul h3 h2,
    ← fp_mul ((h3.and h2).mono fun v h => by rw [h.1, h.2, one_mul]) (ω_ae hΦ x _)]
  simp only [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    change (C.re w).ω ((mH C M a).1.1 w * x.1.1 w) _ _ = _
    rw [map_mul, Module.End.mul_apply, e1, MpR.ω_m, RingHom.map_det, ← map_vecMul_map]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    change ((C.fin w).ω ((mH C M a).1.2 w * x.1.2 w) _).1 _ = _
    rw [map_mul, Module.End.mul_apply, e2, Mp.ω_m, RingHom.map_det, ← map_vecMul_map]; rfl
  · funext w
    change ((M w).ω ((mH C M a).2.1.2 w * x.2.1.2 w) _).1 _ = _
    rw [map_mul, Module.End.mul_apply, e3, Mp.ω_m, RingHom.map_det, ← map_vecMul_map]; rfl
def nA (b : Sym n (RR F S0)) (b' : Sym n (Af F S0)) : GA F S0 n :=
  ((fun w => nS (symMap (evR w) b), fun v => nS (symMap (evS v) b)), nS b')
theorem nA_mem_siegelRadical (b : Sym n (RR F S0)) (b' : Sym n (Af F S0)) : nA b b' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, mem_siegelRadical_iff.2 ⟨_, rfl⟩⟩
theorem exists_adelicSiegelUnipotent_eq {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : ∃ b b', u = nA b b' := by
  obtain ⟨h1, h2, b, h3⟩ := exists_siegelUnipotent_components_of_mem_radical hu
  choose b1 h1 using h1
  choose b2 h2 using h2
  refine ⟨⟨Matrix.of fun i j => ((fun w => (b1 w).1 i j, fun v => (b2 v).1 i j) : RR F S0), ?_⟩, b,
    Prod.ext (Prod.ext (funext h1) (funext h2)) h3⟩
  ext i j : 1
  exact Prod.ext (funext fun w => congrFun (congrFun (b1 w).2 i) j)
    (funext fun w => congrFun (congrFun (b2 w).2 i) j)
theorem adelicSiegelUnipotent_rational (b : Sym n F) : nA (symMap (toSemilocalRing F S0) b) (symMap (toFiniteAdelesAway F S0) b) = ιG S0 (nS b) :=
  Prod.ext (Prod.ext (funext fun w => (spMap_siegelUnipotent (re w) b).symm) (funext fun v => (spMap_siegelUnipotent (toV v.1) b).symm))
    (spMap_siegelUnipotent _ _).symm
theorem map_q {A B : Type} [CommRing A] [Field B] [CharZero B] (g : F →+* A) (f : A →+* B) (y : Fin n → A)
    (b : Sym n A) : ((fun i => f (y i)) ᵥ* (symMap f b).1) ⬝ᵥ (fun i => f (y i)) / 2 =
      f ((y ᵥ* b.1) ⬝ᵥ y * g 2⁻¹) := by
  rw [map_mul, show f (g 2⁻¹) = 2⁻¹ from (map_inv₀ (f.comp g) 2).trans (by rw [map_ofNat]), div_eq_mul_inv]
  simp [symMap, vecMul, dotProduct]
theorem ωA_n (hΦ : IsPureSchwartzTensor Φ) (b b') (x : AdelicMetaplecticGroup C M) (y y') :
    ωA C M ΦR Φ (nH C M (nA b b') * x) y y' = ψ.rr ((y ᵥ* b.1) ⬝ᵥ y * toSemilocalRing F S0 2⁻¹) *
      ψ.af ((y' ᵥ* b'.1) ⬝ᵥ y' * toFiniteAdelesAway F S0 2⁻¹) * ωA C M ΦR Φ x y y' := by
  obtain ⟨e1, e2, e3⟩ := nH_component_eq_nt (C := C) (M := M) (nA_mem_siegelRadical b b')
  rw [ωA, ωA, GlobalAddCharacter.rr, GlobalAddCharacter.af, mul_mul_mul_comm (_ * _), mul_mul_mul_comm (∏ w, _),
    ← fp_mul (ψ.finite_mulSupport_localCharacter _) (ω_ae hΦ x _)]
  simp only [← Finset.prod_mul_distrib]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    change (C.re w).ω ((nH C M _).1.1 w * x.1.1 w) _ _ = _
    rw [map_mul, Module.End.mul_apply, e1 w _ rfl, MpR.ω_n, map_q (toSemilocalRing F S0)]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    change ((C.fin w).ω ((nH C M _).1.2 w * x.1.2 w) _).1 _ = _
    rw [map_mul, Module.End.mul_apply, e2 w _ rfl, Mp.ω_n, map_q (toSemilocalRing F S0)]; rfl
  · funext w
    have e4 : (nH C M (nA b b') * x).2.1.2 w = (M w).nt (symMap (finiteAdeleEval w) b') * x.2.1.2 w :=
      congrArg (· * x.2.1.2 w) (e3 w _ (spMap_siegelUnipotent (finiteAdeleEval w) b'))
    have e5 := map_q (toFiniteAdelesAway F S0) (finiteAdeleEval w) y' b'
    rw [e4, map_mul, Module.End.mul_apply, Mp.ω_n]
    exact congrArg (fun t => ((ψ.loc w t : Circle) : ℂ) * _) e5
theorem ωH_Z (hΦ : IsPureSchwartzTensor Φ) {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) (x : AdelicMetaplecticGroup C M) (r) :
    ωH C M ΦR Φ (z * x) r = e * ωH C M ΦR Φ x r := by
  rw [ωH_eq, ωH_eq, ωA_Z hΦ h]
theorem ωH_m (hΦ : IsPureSchwartzTensor Φ) (a : GL (Fin n) F) (x : AdelicMetaplecticGroup C M) (r) :
    ωH C M ΦR Φ (mH C M (rationalToAdelicGL₃ a) * x) r = (γH C M (rationalToAdelicGL₃ a))⁻¹ * ωH C M ΦR Φ x (r ᵥ* a.val) := by
  rw [ωH_eq, ωA_m hΦ, adelicAbsDet_rationalGL, ωH_eq, ← map_vecMul_map, ← map_vecMul_map]; simp; exact .inl rfl
theorem ωH_n (hΦ : IsPureSchwartzTensor Φ) (b : Sym n F) (x : AdelicMetaplecticGroup C M) (r) :
    ωH C M ΦR Φ (nH C M (ιG S0 (nS b)) * x) r = ωH C M ΦR Φ x r := by
  have h : ∀ {A : Type} [CommRing A] (f : F →+* A), ((fun i => f (r i)) ᵥ* (symMap f b).1) ⬝ᵥ
      (fun i => f (r i)) * f 2⁻¹ = f ((r ᵥ* b.1) ⬝ᵥ r * 2⁻¹) := fun f => by
    simp [symMap, vecMul, dotProduct]
  rw [ωH_eq, ← adelicSiegelUnipotent_rational, ωA_n hΦ, h, h, ψ.semilocalChar_mul_finiteAdelicChar_eq_one, one_mul, ωH_eq]
theorem lift_eq {x y : AdelicMetaplecticGroup C M} (h : prH C M x = prH C M y) : ∃ z e, IsKernelSign C M z e ∧ x = z * y :=
  ⟨x * y⁻¹, _, ⟨by rw [metaplecticProjection_mul, metaplecticProjection_inv, h, mul_inv_cancel], rfl⟩, by group⟩
theorem cover_iwasawa_decomposition (x : AdelicMetaplecticGroup C M) : ∃ a, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∃ k, prH C M k ∈ AdelicMaximalCompactSp S0 n ∧
    x = mH C M a * nH C M u * k := by
  obtain ⟨a, u, hu, k, hk, e⟩ := adelic_iwasawa_siegel (prH C M x)
  refine ⟨a, u, hu, (mH C M a * nH C M u)⁻¹ * x, ?_, by group⟩
  rw [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hu, e, inv_mul_cancel_left]; exact hk
end SymplecticTransfer.AdelicThetaCover
