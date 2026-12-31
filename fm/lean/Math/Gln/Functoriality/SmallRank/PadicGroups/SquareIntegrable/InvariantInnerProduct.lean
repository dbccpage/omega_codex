import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin n) (Fv F v)) V}
theorem unit (n0 : 0 < n) (hs : Smooth π) (hi : Irred π) (hu : (glD v _).HasUnitaryCentralScalars π) (H : Neg π) : ∃ ip, IsInvariantInnerProduct π ip := by
  set D := glD v (Fin n)
  let μ0 : Measure (GL (Fin n) (Fv F v)) := Measure.haar
  have := hi.1
  obtain ⟨x0, hx0⟩ := exists_ne (0 : V)
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence hs x0
  obtain ⟨l0, hl0⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  let l := l0 ∘ₗ ej hs (D.J_cpt m)
  let f : V → GL (Fin n) (Fv F v) → ℂ := fun x g => l (π g x)
  have cf : ∀ x, Continuous (f x) := coef_cont hs l
  have L2 : ∀ x, MemLp (f x) 2 (μ0.restrict (G1 v n)) := fun x => by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) (cf x).aestronglyMeasurable]
    simpa using est μ0 n0 hs hi hu H l (fun j hj y => congrArg l0 (ej_apply_translate _ _ hj y)) x
  have In : ∀ x y, IntegrableOn (fun g => starRingEnd ℂ (f x g) * f y g) (G1 v n) μ0 := fun x y =>
    (L2 x).star.integrable_mul (L2 y)
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _ (fun x y => ∫ g in G1 v n, starRingEnd ℂ (f x g) * f y g ∂μ0)
    (fun x x' y => by simp only [f, map_add, add_mul]; exact integral_add (In x y) (In x' y))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, map_mul, mul_assoc]; exact integral_const_mul _ _)
    (fun x y y' => by simp only [f, map_add, mul_add]; exact integral_add (In x y) (In x y'))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, mul_left_comm _ c]; exact integral_const_mul _ _)
  have hB : ∀ x y, B x y = ∫ g in G1 v n, starRingEnd ℂ (f x g) * f y g ∂μ0 := fun _ _ => rfl
  have B1 : ∀ h ∈ G1 v n, ∀ x y, B (π h x) (π h y) = B x y := fun h hh x y => by
    rw [hB, hB, ← integral_indicator G1_open.measurableSet, ← integral_indicator G1_open.measurableSet,
      ← integral_mul_right_eq_self _ h⁻¹]
    refine congrArg _ (funext fun g => ?_)
    simp only [Set.indicator, f, ← pi_mul, inv_mul_cancel_right]
    congr 1; exact propext ((G1 v n).mul_mem_cancel_right ((G1 v n).inv_mem hh))
  have Br : ∀ x, (B x x).re = ∫ g in G1 v n, ‖f x g‖ ^ 2 ∂μ0 := fun x => by
    simp only [hB, Complex.conj_mul']; norm_cast
  let d := tG v (Pi.single ⟨0, n0⟩ 1 : Fin n → ℤ)
  have dn : ∀ k : ℤ, ‖(d ^ k).val.det‖ = qv v ^ (-k) := fun k => by
    rw [← GeneralLinearGroup.val_det_apply, map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow,
      GeneralLinearGroup.val_det_apply, norm_det_torusElement₂, ← _root_.zpow_mul]; simp
  let ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := ∑ i ∈ Finset.range n, (B.compl₂ (π (d ^ i))) ∘ₛₗ π (d ^ i)
  have hp : ∀ x y, ip x y = ∑ i ∈ Finset.range n, B (π (d ^ i) x) (π (d ^ i) y) := fun x y => by
    simp [ip, LinearMap.sum_apply, -map_pow]
  let I : Subgroup (GL (Fin n) (Fv F v)) :=
    { carrier := {g | ∀ x y, ip (π g x) (π g y) = ip x y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb x y => by rw [pi_mul, pi_mul, ha, hb]
      inv_mem' := fun {a} ha x y => by rw [← ha, pi_inv', pi_inv'] }
  have mG : ∀ a b : GL (Fin n) (Fv F v), ‖a.val.det‖ = ‖b.val.det‖ → a * b⁻¹ ∈ G1 v n := fun a b e =>
    (MonoidHom.div_mem_ker_iff (x := a) (y := b) _).2 e |> (div_eq_mul_inv a b ▸ ·)
  have I1 : ∀ h ∈ G1 v n, h ∈ I := fun h hh x y => by
    rw [hp, hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← B1 _ ((MonoidHom.normal_ker _).conj_mem h hh (d ^ i)) (π (d ^ i) x)]; simp only [← pi_mul, inv_mul_cancel_right]
  have I2 : d ∈ I := fun x y => by
    obtain ⟨c, c1, hc⟩ := hu (fun _ => 1) trivial fun _ _ _ => rfl
    have := Finset.sum_range_succ (fun i => B (π (d ^ i) x) (π (d ^ i) y)) n
    rw [Finset.sum_range_succ', ← inv_mul_cancel_right (d ^ n) (D.t fun _ => 1), pi_mul _ (D.t fun _ => 1) x, pi_mul _ (D.t fun _ => 1) y, B1 _ (mG _ _ (by
      rw [gl_t, norm_det_torusElement₂, ← zpow_natCast, dn]; simp)), hc] at this
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, RingHom.id_apply, ← mul_assoc,
      Complex.mul_conj', c1, pow_zero, map_one, Complex.ofReal_one, one_pow, one_mul, add_left_inj, pow_succ, pi_mul] at this
    rw [hp, hp, this]
  have inv : ∀ g, g ∈ I := fun g => by
    obtain ⟨k, hk⟩ := exists_norm_zpow g.det_ne_zero
    simpa using I.mul_mem (I1 _ (mG g (d ^ (-k)) (by rw [dn, hk, neg_neg]))) (I.zpow_mem I2 (-k))
  refine ⟨ip, fun x hx' => ?_, fun x y => ?_, inv⟩
  · have : ∃ g, f x g ≠ 0 := by
      by_contra h; push Not at h
      have : l x0 = 0 := gen_le' (π := π) (S := {x}) (A := LinearMap.ker l)
        (by rintro g _ rfl; simpa [f] using h g) (show x0 ∈ _ by simp [irr_gen hi hx'])
      simp [l, ej_eq_self_of_mem_fx _ _ hx, hl0] at this
    obtain ⟨g, hg⟩ := this
    rw [← inv g, hp, Complex.re_sum]
    refine Finset.sum_pos' (fun i _ => Br _ ▸ integral_nonneg fun _ => sq_nonneg _) ⟨0, by simpa using n0, ?_⟩
    rw [Br, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((L2 _).integrable_norm_pow two_ne_zero)]
    exact ((isOpen_ne_fun ((cf _).norm.pow 2) continuous_const).inter G1_open).measure_pos _ ⟨1, by simpa [f] using hg, one_mem _⟩
  · simp only [hp, map_sum, hB, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]
theorem conv {ρ : AutomorphicComparison.Rp (GL (Fin n) (Fv F v))} (n0 : 0 < n) (g : ρ.Good) (hu : (glD v _).HasUnitaryCentralScalars ρ.π) (H : Neg ρ.π) :
    ∃ δ : SqInt v (Fin n), AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ) := by
  obtain ⟨ip, h⟩ := unit n0 g.1 g.2 hu H
  refine ⟨⟨ρ.Y, ρ.π, g.1, g.2, ip, h.1, h.2.1, h.2.2, fun x y => ?_⟩, AutomorphicRepresentationsGL.Lc.RIso.refl⟩
  obtain ⟨m, -, hx⟩ := (glD v _).exists_mem_fixedVectors_congruence g.1 x
  exact est _ n0 g.1 g.2 hu H (ip x) (fun j hj y => by rw [← h.2.2 j x y, hx j hj]) y
theorem sq_reidx {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (δ : SqInt v ι) :
    ∃ δ' : SqInt v ι', AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.reidx e (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicComparison.squareIntegrableRep δ') := by
  have g := AutomorphicRepresentationsGL.Lc.good_reidx e (ρ := AutomorphicComparison.squareIntegrableRep δ) ⟨δ.smooth, δ.irr⟩
  let E : GL ι' (Fv F v) ≃ₜ* GL ι (Fv F v) :=
    { toFun := AutomorphicRepresentationsGL.Lc.rx e, invFun := AutomorphicRepresentationsGL.Lc.rx e.symm, left_inv := AutomorphicRepresentationsGL.Lc.rx_rx_symm e.symm, right_inv := AutomorphicRepresentationsGL.Lc.rx_rx_symm e
      map_mul' := map_mul _, continuous_toFun := AutomorphicRepresentationsGL.Lc.continuous_reindexGL₇ e, continuous_invFun := AutomorphicRepresentationsGL.Lc.continuous_reindexGL₇ e.symm }
  refine ⟨⟨δ.V, _, g.1, g.2, δ.ip, δ.ip_pos, δ.ip_symm, fun _ => δ.ip_inv _, fun x y => ?_⟩, AutomorphicRepresentationsGL.Lc.RIso.refl⟩
  have := E.isHaarMeasure_map (normalizedHaar _ (IntegralGLSubgroup v ι'))
  obtain ⟨c, -, hc⟩ := haar_eq_smul ((normalizedHaar _ (IntegralGLSubgroup v ι')).map E) (normalizedHaar _ (IntegralGLSubgroup v ι))
  have m := setLIntegral_map (μ := normalizedHaar _ (IntegralGLSubgroup v ι')) (g := E) (s := {g | ‖g.val.det‖ = 1})
    ((isClosed_eq gl_det_cont.norm continuous_const).measurableSet)
    ((coef_cont δ.smooth (δ.ip x) y).enorm.measurable.pow_const 2) E.continuous.measurable
  have e2 : {g : GL ι' (Fv F v) | ‖g.val.det‖ = 1} = E ⁻¹' {g | ‖g.val.det‖ = 1} :=
    Set.ext fun g => by rw [Set.mem_setOf_eq, ← AutomorphicRepresentationsGL.Lc.det_reindexGL₂ e]; rfl
  rw [e2]
  refine lt_of_eq_of_lt (m.symm.trans ?_) (ENNReal.mul_lt_top (a := c) ENNReal.coe_lt_top (δ.sq x y))
  rw [hc, Measure.restrict_smul, lintegral_smul_measure]; rfl
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin n) (Fv F v)) V} {κ x : Fin n → ℤ} {z : ℂ}
theorem HasInvariantEigenfunctional.perm (s : Equiv.Perm (Fin n)) (h : HasInvariantEigenfunctional π (unipotentRadicalGL κ _) (tG v x) z) : HasInvariantEigenfunctional π (unipotentRadicalGL (κ ∘ s) _) (tG v (x ∘ s)) z := by
  have e : tG v x = permGL _ s * tG v (x ∘ s) * (permGL _ s)⁻¹ := Units.ext (Matrix.ext fun a b => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [perm_conj_apply₂]; simp [uniformizerTorus_val, diagonal_apply])
  rw [← one_mul z]
  refine h.comp (π (permGL _ s)) (fun y => ⟨_, pi_inv' _ y⟩) (fun u hu => ⟨permGL _ s * u * (permGL _ s)⁻¹,
    mem_unipotentRadicalGL.2 fun a b e => ?_, fun y => by simp only [← pi_mul, inv_mul_cancel_right]⟩) fun y => by
      simp only [e, ← pi_mul, inv_mul_cancel_right, one_smul]
  obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
  rw [perm_conj_apply₂, mem_unipotentRadicalGL.1 hu a b e]; simp [one_apply]
theorem expo (hs : Smooth π) (hi : Irred π) (hx : ∀ a b, κ a = κ b → x a = x b) (h : HasInvariantEigenfunctional π (unipotentRadicalGL κ _) (tG v x) z) :
    ∃ (s : Equiv.Perm (Fin n)) (μ : Fin n → ℤ), Antitone μ ∧ (∀ a b, κ (s a) < κ (s b) → μ a < μ b) ∧
      ∃ (τ : Rp ((glD v (Fin n)).L μ)) (q : V →ₗ[ℂ] τ.Y), τ.Good ∧ ((glD v _).levi μ trivial).Cusp τ.π ∧
        IsParabolicModuleMap π ((glD v _).U μ) τ.π q ∧ Function.Surjective q ∧ ∀ y, q (π (tG v (x ∘ s)) y) = z • q y := by
  classical
  set D := glD v (Fin n)
  let rk := fun μ : Fin n → ℤ => (Finset.univ.filter fun p : Fin n × Fin n => μ p.1 = μ p.2).card
  have ne : ∃ N, ∃ (s : Equiv.Perm (Fin n)) (μ : Fin n → ℤ), (∀ a b, κ (s a) < κ (s b) → μ a < μ b) ∧
    HasInvariantEigenfunctional π (unipotentRadicalGL μ _) (tG v (x ∘ s)) z ∧ rk μ = N := ⟨_, 1, κ, fun _ _ => id, h, rfl⟩
  obtain ⟨s0, μ0, r0, q0, e0⟩ := Nat.find_spec ne
  let s1 := Tuple.sort (-μ0)
  set μ := μ0 ∘ s1
  set s := s0 * s1
  have r1 : ∀ a b, κ (s a) < κ (s b) → μ a < μ b := fun a b => r0 _ _
  have q1 : HasInvariantEigenfunctional π (unipotentRadicalGL μ _) (tG v (x ∘ s)) z := q0.perm s1
  have e1 : rk μ = Nat.find ne := (Finset.card_bijective (s1.prodCongr s1) (Equiv.bijective _) (by simp [μ])).trans e0
  have cx : (D.levi μ trivial).Cen (x ∘ s) := fun a b r => hx _ _ (le_antisymm (not_lt.1 fun e => (r1 _ _ e).ne' r.2)
    (not_lt.1 fun e => (r1 _ _ e).ne r.2))
  let B0 := (LinearMap.range (π (tG v (x ∘ s)) - z • 1)).map (cv π (D.U μ)).mkQ
  have hB0 : Inv (D.jac π μ) B0 := by
    rintro l _ ⟨_, ⟨y, rfl⟩, rfl⟩
    have cm := congrArg Subtype.val ((D.levi μ trivial).t_cen trivial cx l)
    simp only [Subgroup.coe_mul, D.levi_t (μ := x ∘ s) trivial trivial, D, gl_t] at cm
    refine ⟨_, ⟨π l y, rfl⟩, congrArg (cv π (D.U μ)).mkQ ?_⟩
    simp only [LinearMap.sub_apply, map_sub, ← pi_mul, cm, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      MonoidHom.comp_apply, Subgroup.coe_subtype]
  have : Nontrivial (_ ⧸ B0) := Submodule.Quotient.nontrivial_iff.2 fun e => q1.ne_sup (by
    have := congrArg (Submodule.comap (cv π (D.U μ)).mkQ) e
    rwa [Submodule.comap_map_mkQ, Submodule.comap_top] at this)
  obtain ⟨S, hS⟩ := D.jac_fg (μ := μ) trivial hs (irr_fg hi)
  obtain ⟨B, hB, hi'⟩ := exists_max (π := quo _ B0 hB0) ⟨S.image B0.mkQ, by
    rw [Finset.coe_image, ← (eqOn_mkQ hB0).gen, hS]; simp⟩
  have eq : EqOn (D.jac π μ) (quo _ B hB) ⊤ (B.mkQ ∘ₗ B0.mkQ) := fun _ _ _ => rfl
  have kz : ∀ y, (B.mkQ ∘ₗ B0.mkQ) ((cv π (D.U μ)).mkQ ((π (tG v (x ∘ s)) - z • 1 : Module.End ℂ V) y)) = 0 := fun y => by
    rw [LinearMap.comp_apply, show B0.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨_, ⟨y, rfl⟩, rfl⟩, map_zero]
  have sur : Function.Surjective ((B.mkQ ∘ₗ B0.mkQ) ∘ₗ (cv π (D.U μ)).mkQ) :=
    (B.mkQ_surjective.comp B0.mkQ_surjective).comp (Submodule.mkQ_surjective _)
  refine ⟨s, μ, fun a b e => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ0) e), r1, ⟨_, quo _ B hB⟩,
    (B.mkQ ∘ₗ B0.mkQ) ∘ₗ (cv π (D.U μ)).mkQ, ⟨smooth_quo (smooth_quo (D.jac_smooth hs) hB0) hB, hi'⟩,
    fun ν _ c => eq_top_iff.2 fun w _ => ?_, ⟨fun _ _ => rfl, fun u hu y => congrArg (B.mkQ ∘ₗ B0.mkQ) (D.jac_pmap.2 u hu y)⟩,
    sur, fun y => by simpa [sub_eq_zero] using kz y⟩
  obtain ⟨N, hN⟩ := exists_big ν
  have h2 : ∀ a b, μ a = μ b → ((N • μ + ν) a ≤ (N • μ + ν) b ↔ ν a ≤ ν b) := fun a b e => by simp [e]
  have top : cv π (unipotentRadicalGL (N • μ + ν) _) ⊔ LinearMap.range (π (tG v (x ∘ s)) - z • 1) = ⊤ := by_contra fun k =>
    Nat.find_min ne (m := rk (N • μ + ν)) (e1 ▸ Finset.card_lt_card ⟨fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact le_antisymm (not_lt.1 fun e => (hN μ _ _ e).ne' hp) (not_lt.1 fun e => (hN μ _ _ e).ne hp), fun k => c fun a b r => by
      have := @k (a, b) (by simpa using r.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact le_antisymm ((h2 _ _ r.2).1 this.le) ((h2 _ _ r.2.symm).1 this.ge)⟩)
      ⟨s, _, fun a b e => hN μ _ _ (r1 a b e), hasInvariantEigenfunctional_of_sup_ne_top k, rfl⟩
  obtain ⟨y, rfl⟩ := sur w
  obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := y)))
  rw [map_add, LinearMap.comp_apply _ _ (_ : V), LinearMap.comp_apply _ (cv π (D.U μ)).mkQ, kz, add_zero]
  exact eq.cv _ ((D.trans trivial (hN μ) h2 a).1 ha)
section
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
def HasCentralExponent (ρ : Rp (GLv ι v)) (e : ℝ) : Prop := ∀ m : ℤ, ∃ ω : ℂ, ρ.π (tG v fun _ => m) = ω • 1 ∧ ‖ω‖ = qv v ^ (-(m * e))
def HasExponentFormula (ρ : Rp (GLv ι v)) (d c : ℝ) : Prop := ∀ (κ x : ι → ℤ) z, (∀ a b, κ a = κ b → x a = x b) →
  HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG v x) z → ‖z‖ = qv v ^ (-(c * (∑ a, x a : ℤ) + (1 + 1 / d) / 2 * S κ x))
theorem rx_tG_comp (e : ι' ≃ ι) (x : ι → ℤ) : rx e (tG v (x ∘ e)) = tG v x :=
  Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅, uniformizerTorus_val, diagonal_apply])
theorem HasInvariantEigenfunctional.rx (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} {κ x} (h : HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG v x) z) :
    HasInvariantEigenfunctional (reidx e ρ).π (unipotentRadicalGL (κ ∘ e) _) (tG v (x ∘ e)) z := by
  rw [← one_mul z]
  exact h.comp LinearMap.id Function.surjective_id (fun u hu => ⟨_, (reindexGL_mem_radGL_iff e).2 hu, fun _ => rfl⟩)
    fun y => by rw [reidx_pi, rx_tG_comp, one_smul]; rfl
theorem HasExponentFormula.hasExponentFormula_of_reindex (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} {d c} (h : HasExponentFormula (reidx e ρ) d c) : HasExponentFormula ρ d c := fun κ x z hx q => by
  rw [h (κ ∘ e) (x ∘ e) z (fun a b => hx _ _) (q.rx e), S_perm, ← Equiv.sum_comp e x]; rfl
theorem HasCentralExponent.hasCentralExponent_of_reindex (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} {c} (h : HasCentralExponent (reidx e ρ) c) : HasCentralExponent ρ c := fun m => by
  rw [← rx_tG_comp e fun _ => m]; exact h m
theorem HasInvariantEigenfunctional.iso {H : Type} [Group H] {ρ ρ' : Rp H} (i : IsIsomorphicRep ρ' ρ) {U t} (h : HasInvariantEigenfunctional ρ.π U t z) : HasInvariantEigenfunctional ρ'.π U t z := by
  obtain ⟨e, he⟩ := i
  rw [← one_mul z]; exact h.comp e.toLinearMap e.surjective (fun u hu => ⟨u, hu, he u⟩) (by simpa using he t)
theorem HasExponentFormula.iso {ρ ρ' : Rp (GLv ι v)} (i : IsIsomorphicRep ρ ρ') {d c} (h : HasExponentFormula ρ d c) : HasExponentFormula ρ' d c := fun κ x z hx q => h κ x z hx (q.iso i)
theorem norm_norm_det_torus_cpow (x : ι → ℤ) (w : ℂ) : ‖(‖(tG v x).val.det‖ : ℂ) ^ w‖ = qv v ^ (-((∑ a, x a : ℤ) * w.re)) := by
  rw [norm_det_torusElement₂, Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos (residueCard_pos₃ v) _), ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le]
  simp
theorem HasExponentFormula.tw {ρ : Rp (GLv ι v)} {d c} (h : HasExponentFormula ρ d c) (t : ℝ) : HasExponentFormula (ρ.tw t) d (c + t) := fun κ x z hx q => by
  have n0 : (‖(tG v x).val.det‖ : ℂ) ^ (t : ℂ) ≠ 0 := fun e => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have := h κ x _ hx (q.comp (ρ := ρ.π) (c := ((‖(tG v x).val.det‖ : ℂ) ^ (t : ℂ))⁻¹) LinearMap.id Function.surjective_id
    (fun u hu => ⟨u, hu, fun y => by simp [Rp.tw, (mem_unipotentRadicalGL.1 hu).det]⟩) fun y => by
      simp [Rp.tw, smul_smul, inv_mul_cancel₀ n0])
  rw [norm_mul, norm_inv, norm_norm_det_torus_cpow, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne', ← Real.rpow_add (residueCard_pos₃ v)] at this
  rw [this]; congr 1; simp; ring
end
variable {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
def lt (β : Blocks n) (v : Pl F) (x : Fin n → ℤ) : ∀ i, GLv (β.B i) v := fun i => tG v fun a => x a.1
theorem lt_levi : β.levi (lt β v x) = tG v x := Units.ext (Matrix.ext fun a b => by
  by_cases e : β.blk b = β.blk a
  · exact (lev_val β _ _ ⟨a, rfl⟩ ⟨b, e⟩).trans (by simp [lt, uniformizerTorus_val, diagonal_apply])
  · rw [(tG_mem_levGL (ν := mu β) |> mem_weightLeviGL.1) a b fun k => e ((blk_eq (hmu β) _ _).1 k).symm]; exact dif_neg e)
theorem DB_t_eq_lt : (BlockJacquetDatum v β).t x = lt β v x := (BlockJacquetDatum v β).emb.injective (by rw [(BlockJacquetDatum v β).φ_t trivial, DB_phi_eq_levi, lt_levi])
theorem sum_blk (g : Fin β.r → ℝ) : ∑ i, (∑ a : β.B i, x a : ℤ) * g i = ∑ a, x a * g (β.blk a) := by
  rw [← Fintype.sum_fiberwise β.blk]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [a.2]
theorem rho_S : ∑ a, x a * (β.rho (β.blk a)).re = S (mu β) x / 2 := by
  have e1 : ∀ i, (β.rho i).re = (∑ b, (if i < β.blk b then 1 else 0) - ∑ b, if β.blk b < i then 1 else 0) / 2 := fun i => by
    simp [Blocks.rho]
  have e2 : (S (mu β) x : ℝ) = ∑ a, ∑ b, (if β.blk a < β.blk b then (x a : ℝ) else 0) -
      ∑ a, ∑ b, if β.blk b < β.blk a then (x a : ℝ) else 0 := by
    rw [Finset.sum_comm (f := fun a b => if β.blk b < β.blk a then (x a : ℝ) else 0)]
    simp only [S, mu, ← Finset.sum_sub_distrib]; push_cast
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; split_ifs <;> simp
  rw [e2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e1, mul_div_assoc', mul_sub, Finset.mul_sum, Finset.mul_sum]; simp
theorem act_t : ∃ c : ℂ, ‖c‖ = qv v ^ (-(S (mu β) x / 2 : ℝ)) ∧ act β σ 0 (lt β v x) = c • tensorBlockRep σ (lt β v x) :=
  ⟨_, by simp only [norm_prod, lt, norm_norm_det_torus_cpow, Pi.zero_apply, zero_add]
         rw [← Real.rpow_sum_of_pos (residueCard_pos₃ v), Finset.sum_neg_distrib, sum_blk fun i => (β.rho i).re, rho_S], rfl⟩
theorem exists_ten_lt_eq_smul_one {e : Fin β.r → ℝ} (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (hx : ∀ a b, β.blk a = β.blk b → x a = x b) :
    ∃ c : ℂ, ‖c‖ = qv v ^ (-∑ a, x a * e (β.blk a)) ∧ tensorBlockRep σ (lt β v x) = c • 1 := by
  choose r hr using β.surj
  have k : ∀ i (a : β.B i), x a = x (r i) := fun i a => hx _ _ (a.2.trans (hr i).symm)
  choose ω a b using fun i => h i (x (r i))
  refine ⟨∏ i, ω i, ?_, ?_⟩
  · simp only [norm_prod, b]
    rw [← Real.rpow_sum_of_pos (residueCard_pos₃ v), Finset.sum_neg_distrib, ← sum_blk]
    simp [k, mul_assoc, mul_left_comm]
  rw [tensorBlockRep_apply, ← PiTensorProduct.map_one, ← Lc.map_smul']
  exact congrArg _ (funext fun i => Eq.trans (congrArg (fun y => (σ i).π (tG v y)) (funext (k i))) (a i))
theorem exists_QE_norm_eq_of_radGL_le {q : V →ₗ[ℂ] ⨂[ℂ] i, (σ i).Y} (q0 : q ≠ 0) (hq : ∀ l p y, β.HasLeviComponent l p → q (π p y) = act β σ 0 l (q y))
    {e : Fin β.r → ℝ} (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (hx : ∀ a b, β.blk a = β.blk b → x a = x b)
    (hκ : unipotentRadicalGL κ (Fv F v) ≤ unipotentRadicalGL (mu β) _) :
    ∃ z, HasInvariantEigenfunctional π (unipotentRadicalGL κ _) (tG v x) z ∧ ‖z‖ = qv v ^ (-(∑ a, x a * e (β.blk a) + S (mu β) x / 2)) := by
  obtain ⟨c, c1, c2⟩ := act_t (σ := σ) (x := x)
  obtain ⟨d, d1, d2⟩ := exists_ten_lt_eq_smul_one h hx
  refine ⟨c * d, HasInvariantEigenfunctional.of q0 (fun u hu y => (hq _ u y (Blocks.hasLeviComponent_one_iff.2 (hκ hu))).trans (act_one _ _ _ _)) fun y => ?_, ?_⟩
  · rw [hq _ _ y (lt_levi (v := v) (β := β) ▸ β.hasLeviComponent_levi _), c2, d2]; simp [smul_smul]
  · rw [norm_mul, c1, d1, ← Real.rpow_add (residueCard_pos₃ v)]; congr 1; ring
theorem exists_QE_block_norm_eq {i0 i1 : Fin β.r} (ne : i0 ≠ i1) (two : ∀ i, i = i0 ∨ i = i1) (hc : (glD v _).Cusp (σ i1).π) {e}
    (ce : HasCentralExponent (σ i1) e) (hx : ∀ a b, κ a = κ b → x a = x b) (h : HasInvariantEigenfunctional (nT σ) ((BlockJacquetDatum v β).U κ) ((BlockJacquetDatum v β).t x) z) :
    ∃ a0, (∀ a, β.blk a = i1 → κ a = κ a0) ∧ ∃ z', HasInvariantEigenfunctional (σ i0).π (unipotentRadicalGL (fun a => κ a.1) _) (tG v fun a => x a.1) z' ∧
      ‖z‖ = qv v ^ (-(S (mu β) x / 2 + x a0 * e)) * ‖z'‖ := by
  classical
  obtain ⟨l, l0, h1, h2⟩ := h
  obtain ⟨y, hy⟩ : ∃ y, l (PiTensorProduct.tprod ℂ y) ≠ 0 := by
    by_contra! k; exact l0 (PiTensorProduct.ext (MultilinearMap.ext k))
  have inv : ∀ i, ∀ u ∈ unipotentRadicalGL (fun a : β.B i => κ a.1) (Fv F v), ∀ w, (l ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i) ((σ i).π u w) =
      (l ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i) w := fun i u hu w => by
    have m : Pi.mulSingle i u ∈ (BlockJacquetDatum v β).U κ := mem_unipotentRadicalGL.2 fun a b k => by
      rw [DB_phi_eq_levi, lev_single]; split_ifs with c
      · rw [mem_unipotentRadicalGL.1 hu ⟨a, c.1⟩ ⟨b, c.2⟩ k]; simp [one_apply]
      · rfl
    have := h1 _ m ((PiTensorProduct.tprod ℂ).toLinearMap y i w)
    rw [tw_apply, dl_inv_eq_one_of_mem_G0 ((BlockJacquetDatum v β).U_le_G0 trivial m), Units.val_one, one_smul] at this
    exact (congrArg l (emb_eq σ y i u w trivial)).trans this
  have nz : ∀ i, l ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i ≠ 0 := fun i k => hy (emb_self σ y i ▸ LinearMap.congr_fun k (y i))
  obtain ⟨a0, rfl⟩ := β.surj i1
  have cst : ∀ a, β.blk a = β.blk a0 → κ a = κ a0 := fun a ha => by_contra fun k => nz _ (LinearMap.ext fun w =>
    map_eq_zero_of_mem_coinvariantKernel (inv _) ((hc _ trivial fun c => k (c ⟨a, ha⟩ ⟨a0, rfl⟩ trivial)).ge trivial))
  obtain ⟨ω, o1, o2⟩ := ce (x a0)
  obtain ⟨c, c1, c2⟩ := act_t (σ := σ) (x := x)
  have p : 0 < qv v ^ (-(S (mu β) x / 2 + x a0 * e)) := Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  have nc : ‖c * ω‖ = qv v ^ (-(S (mu β) x / 2 + x a0 * e)) := by
    rw [norm_mul, c1, o2, ← Real.rpow_add (residueCard_pos₃ v), neg_add]
  have c0 : c * ω ≠ 0 := norm_pos_iff.1 (nc ▸ p)
  refine ⟨a0, cst, (c * ω)⁻¹ * z, ⟨_, nz i0, inv i0, fun w => ?_⟩, by rw [norm_mul, norm_inv, nc, mul_inv_cancel_left₀ p.ne']⟩
  have e1 : lt β v x = Pi.mulSingle (β.blk a0) (tG v fun _ => x a0) * Pi.mulSingle i0 (lt β v x i0) := funext fun i => by
    rcases two i with rfl | rfl
    · simp [ne]
    · simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ne.symm, mul_one, lt]
      exact congrArg _ (funext fun a => hx _ _ (cst a a.2))
  have e2 : tensorBlockRep σ (Pi.mulSingle (β.blk a0) (tG v fun _ => x a0)) = ω • 1 := PiTensorProduct.ext (MultilinearMap.ext fun y => by
    have := emb_eq σ y _ (tG v fun _ => x a0) (y (β.blk a0)) trivial
    rw [o1, LinearMap.smul_apply, map_smul, Module.End.one_apply, emb_self] at this
    exact this.symm)
  have := h2 ((PiTensorProduct.tprod ℂ).toLinearMap y i0 w)
  rw [nT_eq_act_zero, DB_t_eq_lt, c2, e1, LinearMap.smul_apply, pi_mul, e2, LinearMap.smul_apply, smul_smul, map_smul, smul_eq_mul] at this
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ c0]
  exact Eq.trans (congrArg (fun y => c * ω * l y) (emb_eq σ y i0 _ w trivial)) this
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ} {β γ : Blocks n}
def Un (β : Blocks n) (d : ℕ) : Prop := ∀ i, Fintype.card (β.B i) = d
theorem Un.card (h : Un β d) {i : ℕ} (hi : i ≤ β.r) : (Finset.univ.filter fun a => (β.blk a).val < i).card = i * d := by
  rw [Finset.card_filter, ← Fintype.sum_fiberwise β.blk,
    Finset.sum_congr rfl (g := fun k => d * if k.val < i then 1 else 0) fun k _ => by
      rw [Finset.sum_congr rfl (g := fun _ => if k.val < i then 1 else 0) fun a _ => by rw [a.2]]
      rw [Finset.sum_const, Finset.card_univ, h k, smul_eq_mul],
    ← Finset.mul_sum, ← Finset.card_filter, Fin.card_filter_val_lt, min_eq_right hi, mul_comm]
theorem Un.mul (h : Un β d) : β.r * d = n := by rw [← h.card le_rfl]; simp
theorem Un.div (h : Un β d) (a) : (β.blk a).val = a / d := by
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · rw [← h.card (β.blk a).2.le, ← Fin.card_Iio a]
    exact Finset.card_le_card fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hb ⊢
      exact not_le.1 fun e => (β.mono e).not_gt hb
  · rw [← h.card (β.blk a).2, ← Nat.add_one_le_iff, ← Fin.card_Iic a]
    exact Finset.card_le_card fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hb ⊢
      exact Nat.lt_succ_of_le (β.mono hb)
theorem Un.eq (h : Un β d) (h' : Un γ d) (d0 : 0 < d) : β = γ := by
  have e := Nat.eq_of_mul_eq_mul_right d0 (h.mul.trans h'.mul.symm)
  have e2 := fun a => (h.div a).trans (h'.div a).symm
  obtain ⟨r, b, _, _⟩ := β; obtain ⟨r', b', _, _⟩ := γ
  obtain rfl : r = r' := e
  obtain rfl : b = b' := funext fun a => Fin.ext (e2 a)
  rfl
theorem Un.rho (h : Un β d) (k) : (β.rho k).re = (((β.r : ℝ) - 1) / 2 - k) * d := by
  have e1 := h.card k.2.le
  have e2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun a => (β.blk a).val < k + 1
  rw [h.card k.2, Finset.card_univ, Fintype.card_fin] at e2
  replace e2 := e2.trans h.mul.symm
  have e3 : (Finset.univ.filter fun a => ¬ (β.blk a).val < k + 1) = Finset.univ.filter fun a => k < β.blk a :=
    Finset.filter_congr fun a _ => by rw [Fin.lt_def]; omega
  have e2 := congrArg (Nat.cast : ℕ → ℝ) (e3 ▸ e2)
  have e1 := congrArg (Nat.cast : ℕ → ℝ) (show (Finset.univ.filter fun a => β.blk a < k).card = _ from e1)
  simp only [Blocks.rho, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
  push_cast at e1 e2; linarith
theorem Un.of_block_preserving_perm (h : Un β d) {s : Equiv.Perm (Fin n)} (g : ∀ a b, β.blk (s a) = β.blk (s b) ↔ γ.blk a = γ.blk b) :
    Un γ d := fun i => by
  obtain ⟨a, rfl⟩ := γ.surj i
  rw [← h (β.blk (s a))]; exact Fintype.card_congr (s.subtypeEquiv fun b => (g b a).symm)
theorem stage' {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good) {m : Fin β.r → ℕ}
    (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) (σ : ∀ i j, Rp (GLv ((β' i).B j) v))
    (h : ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (e i).toEquiv (π i))) :
    ∃ (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r) (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2),
      (∀ k, γ.rho k = β.rho (o k).1 + (β' _).rho (o k).2) ∧
      EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ (fun k => reidx (f k) (σ _ _)) 0) := by
  obtain ⟨γ, o, h1, h2⟩ := refine β e β'
  choose f hf using ex_f h1
  choose q q0 hq using fun i => (emb_fr (good_reidx _ (hπ i))).1 (h i)
  obtain ⟨N, hN⟩ := nest (fun i j => (σ i j).Y) o
  let q' : ∀ i, (π i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y := q
  let Q := N.toLinearMap ∘ₗ PiTensorProduct.map q'
  have Q0 : Q ≠ 0 := fun e => by
    choose y hy using fun i => not_forall.1 fun e => (show q' i ≠ 0 from q0 i) (LinearMap.ext e)
    exact tprod_ne (y := fun i => q' i (y i)) hy (by rw [← map_tprod]; simpa [Q] using LinearMap.congr_fun e (PiTensorProduct.tprod ℂ y))
  refine ⟨γ, o, f, rho_split h1 h2, Q.compLeft _, fun φ hφ => mem_reidx f (fun k => σ (o k).1 (o k).2) ((mem_I.1 hφ).1.comp Q) fun l p g hp => ?_,
    fun φ hφ h0 => funext fun g => ?_, fun _ _ => rfl⟩
  · obtain ⟨M, hM⟩ := β.exists_hasLeviComponent (p := p) fun a b h => hp.1 a b (by
      obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
      rw [h2, h1, h1]; left; rwa [(e i a).2, (e j b).2] at h)
    have ev : ∀ i a b, (rx (e i).toEquiv.symm (M i)).val a b = p.val (e i a).1 (e i b).1 := fun i a b =>
      (hM.2 i _ _).symm
    choose L hL using fun i => (β' i).exists_hasLeviComponent (p := rx (e i).toEquiv.symm (M i)) fun a b h =>
      (ev i a b).trans (hp.1 _ _ (by rw [h2, h1, h1]; exact .inr ⟨rfl, h⟩))
    have lk : ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := fun k => Units.ext (Matrix.ext fun a b => by
      rw [reindexGL_val₅, ← hp.2, ← hf, ← hf, ← (hL _).2, ev]; simp)
    have e1 : ∀ i, q' i ∘ₗ ((‖(M i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) • (π i).π (M i)) =
        PiTensorProduct.map (fun j => (‖(L i j).val.det‖ : ℂ) ^ (β.rho i + (β' i).rho j) • (σ i j).π (L i j)) ∘ₗ q' i :=
        fun i => LinearMap.ext fun y => by
      have : q' i ((π i).π (rx (e i).toEquiv _) y) = act (β' i) (σ i) 0 (L i) (q' i y) := hq i _ _ y (hL i)
      rw [rx_rx_symm (e i).toEquiv] at this
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, Lc.map_smul', this, Lc.act,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, ← det_reindexGL₂ (e i).toEquiv.symm, (hL i).det, norm_prod,
        cpow_prod _ _ fun _ => norm_nonneg _, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
    show Q (φ (p * g)) = PiTensorProduct.map _ (Q (φ g))
    rw [(mem_I.1 hφ).2 M p g hM, Lc.act, ← Lc.map_smul']
    show N ((PiTensorProduct.map q' ∘ₗ PiTensorProduct.map _) (φ g)) = _
    rw [← PiTensorProduct.map_comp]
    simp only [e1]
    rw [PiTensorProduct.map_comp]
    refine (hN _ _).trans ?_
    congr 2; funext k
    rw [← lk, det_reindexGL₂, ← rho_split h1 h2]
  · refine tensor_eq_zero_of_forall_map_eq_zero (fun i => (π i).π) (fun i => (hπ i).2) (fun i T hT => ?_) Q Q0 fun l => ?_
    · obtain ⟨c, hc⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur (hπ i).1 (hπ i).2 T fun g => LinearMap.ext (hT g)
      exact ⟨c, fun x => by simp [hc]⟩
    · have : Q (φ (β.levi l * g)) = 0 := congrFun h0 _
      rw [(mem_I.1 hφ).2 l _ g (Blocks.hasLeviComponent_levi l), Lc.act, LinearMap.smul_apply, map_smul] at this
      exact (smul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ e =>
        norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1)
theorem ind_iso {π π' : ∀ i, Rp (GLv (β.B i) v)} (h : ∀ i, IsIsomorphicRep (π i) (π' i)) : EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β π' 0) := by
  choose e he using h
  let Q := PiTensorProduct.congr e
  refine ⟨Q.toLinearMap.compLeft _, fun φ hφ => mem_I.2 ⟨(mem_I.1 hφ).1.comp Q, fun l p g hp => ?_⟩,
    fun φ _ h0 => funext fun g => Q.injective ((congrFun h0 g).trans (map_zero Q).symm), fun _ _ => rfl⟩
  show Q (φ (p * g)) = act β π' 0 l (Q (φ g))
  rw [(mem_I.1 hφ).2 l p g hp, Lc.act, Lc.act, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  generalize φ g = y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x => simp [Q, he]
  | add x y a b => simp [a, b]
theorem ExponentOrderRelation.trans {H X X' X'' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X'] [AddCommGroup X'']
    [Module ℂ X''] {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} {P'' : Submodule ℂ (H → X'')} :
    EmbedsEquivariantly₂ P P' → EmbedsEquivariantly₂ P' P'' → EmbedsEquivariantly₂ P P'' := fun ⟨S, a, b, c⟩ ⟨S', a', b', c'⟩ =>
  ⟨S' ∘ₗ S, fun f h => a' _ (a f h), fun f h e => b f h (b' _ (a f h) e), fun g f => by simp [c, c']⟩
def HigherBlockSum (κ : Fin n → ℤ) (a0 : Fin n) (x : Fin n → ℤ) : ℤ := ∑ a, if κ a0 < κ a then x a - x a0 else 0
def Lo (κ : Fin n → ℤ) (a0 : Fin n) (x : Fin n → ℤ) : ℤ := ∑ a, if κ a < κ a0 then x a0 - x a else 0
theorem comb {κ x μ : Fin n → ℤ} (p : Fin n → Prop) [DecidablePred p] {a0} (h : ∀ a, ¬ p a → κ a = κ a0)
    (hx : ∀ a b, κ a = κ b → x a = x b) (hd : Fintype.card {a // ¬ p a} = d) :
    S κ x = S (fun a : {a // p a} => κ a) (fun a => x a) + d * Lo κ a0 x + d * HigherBlockSum κ a0 x ∧
    ∑ a, x a = ∑ a : {a // p a}, x a + d * x a0 ∧ n * x a0 - ∑ a, x a = Lo κ a0 x - HigherBlockSum κ a0 x ∧
    ((∀ a b, μ b ≤ μ a ↔ p b ∨ ¬ p a) → SS' 0 κ μ x = S (fun a : {a // p a} => κ a) (fun a => x a) + d * Lo κ a0 x ∧
      S μ x = d * (Lo κ a0 x - HigherBlockSum κ a0 x)) ∧
    ((∀ a b, μ b ≤ μ a ↔ p a ∨ ¬ p b) → SS' 0 κ μ x = S (fun a : {a // p a} => κ a) (fun a => x a) + d * HigherBlockSum κ a0 x ∧
      S μ x = -d * (Lo κ a0 x - HigherBlockSum κ a0 x)) := by
  have h1 : ∀ a : {a // ¬ p a}, κ a = κ a0 := fun a => h a a.2
  have h2 : ∀ a : {a // ¬ p a}, x a = x a0 := fun a => hx _ _ (h1 a)
  have h3 : ∀ a : {a // ¬ p a}, ¬ p a := fun a => a.2
  have h4 : ∀ a : {a // p a}, p a := fun a => a.2
  have eL : Lo κ a0 x = ∑ a : {a // p a}, if κ a < κ a0 then x a0 - x a else 0 := by
    simp [Lo, ← Fintype.sum_subtype_add_sum_subtype p, h1]
  have eH : HigherBlockSum κ a0 x = ∑ a : {a // p a}, if κ a0 < κ a then x a - x a0 else 0 := by
    simp [HigherBlockSum, ← Fintype.sum_subtype_add_sum_subtype p, h1]
  have e : Lo κ a0 x - HigherBlockSum κ a0 x = ∑ a : {a // p a}, (x a0 - x a) := by
    rw [eL, eH, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (κ a) (κ a0) with k | k | k
    · simp [k, k.not_gt]
    · simp [k, hx _ _ k]
    · simp [k, k.not_gt]
  refine ⟨?_, ?_, ?_, fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · simp only [S, eL, eH, ← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib, h1, h2, Finset.sum_const,
      Finset.card_univ, hd, nsmul_eq_mul, Finset.mul_sum]; simp; ring
  · simp only [← Fintype.sum_subtype_add_sum_subtype p, h2, Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul]
  · rw [e, show (n * x a0 - ∑ a, x a) = ∑ a, (x a0 - x a) by simp, ← Fintype.sum_subtype_add_sum_subtype p]; simp [h2]
  · simp [S, SS', m, eL, ← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib, h1, h2, h3, h4, hd,
      -Fintype.card_subtype_compl]
  · simp only [S, e, ← not_le, m, ← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib, h1, h2, h3, h4,
      Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul]; simp
  · simp [S, SS', m, eH, ← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib, h1, h2, h3, h4, hd,
      -Fintype.card_subtype_compl, Finset.mul_sum, mul_sub]
  · simp only [S, e, ← not_le, m, ← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib, h1, h2, h3, h4,
      Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul]; simp [← Finset.mul_sum]; ring
theorem eq_or_eq_of_higherBlockSum_eq {μ : Fin n → ℤ} {a0 a1 t} (h : ∀ y : Fin n → ℤ, (∀ a b, μ a = μ b → y a = y b) → HigherBlockSum μ a0 y = Lo μ a1 y)
    (ht : μ a0 < μ t) (m) : μ m = μ a0 ∨ μ m = μ a1 := by
  have k : ∀ m, μ m ≠ μ a0 → μ m ≠ μ a1 → μ m < μ a0 ∧ μ a1 < μ m := fun m n0 n1 => by
    have := h (fun a => if μ a = μ m then 1 else 0) fun a b e => by simp only [e]
    simp only [HigherBlockSum, Lo, n0.symm, n1.symm, if_false, sub_zero, zero_sub] at this
    have p1 : ∀ a ∈ Finset.univ, 0 ≤ (if μ a0 < μ a then if μ a = μ m then 1 else 0 else 0 : ℤ) := fun a _ => by
      split_ifs <;> simp
    have p2 : ∀ a ∈ Finset.univ, (if μ a < μ a1 then -if μ a = μ m then 1 else 0 else 0 : ℤ) ≤ 0 := fun a _ => by
      split_ifs <;> simp
    have z := le_antisymm (this.le.trans (Finset.sum_nonpos p2)) (Finset.sum_nonneg p1)
    have z1 := (Finset.sum_eq_zero_iff_of_nonneg p1).1 z m (by simp)
    have z2 := (Finset.sum_eq_zero_iff_of_nonpos p2).1 (this ▸ z) m (by simp)
    simp at z1 z2; omega
  have := k t; have := k m; omega
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
