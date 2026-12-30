import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.NewVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.CuspClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FullPrincipalSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
noncomputable section
namespace ArtinSoluble.L.Op.MirabolicTest
open Classical NumberField Filter Topology Polynomial
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
variable {N : ℕ} {H : Type} [AddCommGroup H] [Module ℂ H]

theorem coeff_prod (β : Fin N → ℂ) (j) : (∏ i, (1 - Polynomial.C (β i) * X)).coeff j = (-1) ^ j * ∑ S ∈ Finset.powersetCard j .univ, ∏ i ∈ S, β i := by
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg, Finset.prod_one_add, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.mul_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ => ite_congr (propext eq_comm) (fun e => by rw [Finset.prod_neg, e]) fun _ => rfl

open Matrix in
theorem chr_ev {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K} {c : (v.adicCompletion K)ˣ →* ℂˣ} (hc : Continuous c) : ∀ᶠ b in 𝓝 1, c b = 1 := by
  have d : Continuous (GeneralLinearGroup.scalar (Fin 1) : (v.adicCompletion K)ˣ → _) :=
    Continuous.units_map _ (continuous_pi fun i => continuous_pi fun j => by
      rw [Subsingleton.elim i j]; exact continuous_id.congr fun x => (diagonal_apply_eq (fun _ => x) j).symm)
  refine mem_of_superset (((LocalCoefficients.BaseChangeRankOne.ker_open hc).preimage d).mem_nhds (by simp)) fun b hb => ?_
  have : c (GeneralLinearGroup.scalar (Fin 1) b).det = 1 := hb
  rwa [show (GeneralLinearGroup.scalar (Fin 1) b).det = b from Units.ext (by simp [GeneralLinearGroup.scalar])] at this

section
variable {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} [NeZero N] {χ : Fin N → (w.adicCompletion K)ˣ →* ℂˣ} {x : ℝ}
  {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) (w.adicCompletion K)) W) (ρ : GL (Fin N) (w.adicCompletion K) → H →ₗ[ℂ] H)

variable (χ x) in
def root (i : Fin N) : ℂ := if ∀ u : (w.adicCompletion K)ˣ, ‖u.1‖ = 1 → χ i u = 1 then ((‖(SymplecticTransfer.unif w).1‖ ^ x : ℝ) : ℂ) * χ i (SymplecticTransfer.unif w) else 0

set_option maxHeartbeats 600000 in
theorem of_series (irr : σ.IsIrreducible) (cont : ∀ i, Continuous (χ i)) (T : W →ₗ[ℂ] GL (Fin N) (w.adicCompletion K) → ℂ) (inj : Function.Injective T)
    (act : ∀ g y z, T (σ g y) z = T y (z * g)) (im : ∀ f, Z.Form.InSeries χ f ↔ ∃ y, T y = f) (S : W →ₗ[ℂ] H) (S0 : S ≠ 0)
    (hS : ∀ g y, ρ g (S y) = ((‖g.val.det‖ ^ (x + (N - 1) / 2) : ℝ) : ℂ) • S (σ g y)) : ∃ c, (∃ y, S y ≠ 0 ∧ ∀ g ∈ K1 w N c, ρ g (S y) = S y) ∧
      ∀ y, (∀ g ∈ K1 w N c, ρ g (S y) = S y) → ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∑ g ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), ρ g (S y) =
        ((∑ s ∈ Finset.powersetCard j .univ, ∏ i ∈ s, root χ x i) / (SymplecticTransfer.qv w : ℂ) ^ j.choose 2) • S y := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin N → (w.adicCompletion K)ˣ →* ℂ, ∀ k u, ψ k u = (‖u.val‖ : ℂ) ^ ((N - 1) / 2 - k : ℂ) * χ k u :=
    ⟨fun k => ⟨⟨fun u => (‖u.val‖ : ℂ) ^ ((N - 1) / 2 - k : ℂ) * χ k u, by simp⟩, fun a b => by simp [Complex.mul_cpow_ofReal_nonneg]; ring⟩, fun _ _ => rfl⟩
  obtain ⟨c, ⟨f, v, f0⟩, sum⟩ := exists_new (χ := ψ) fun i => by
    filter_upwards [chr_ev (cont i), ((IsUltrametricDist.isOpen_sphere (0 : w.adicCompletion K) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u a b
    rw [hψ, a, mem_sphere_zero_iff_norm.1 b]; simp
  have ker := (irr.eq_bot_or_eq_top ⟨LinearMap.ker S, fun g y (m : S y = 0) => (smul_eq_zero.1 ((hS g y).symm.trans (by rw [m, map_zero]))).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 g.det_ne_zero) _).ne')⟩).resolve_right fun e => S0 (LinearMap.ext fun _ => e.ge trivial)
  have fix (y) : (∀ g ∈ K1 w N c, ρ g (S y) = S y) ↔ ∀ g ∈ K1 w N c, ∀ z, T y (z * g) = T y z := forall₂_congr fun g m => by
    rw [hS, (mem_maximalCompact_iff_integral_and_norm_det.1 (K1_le m)).2, Real.one_rpow, Complex.ofReal_one, one_smul, ((injective_iff_map_eq_zero S).2 fun _ z => ker.le z).eq_iff, ← inj.eq_iff, funext_iff]
    simp only [act]
  refine ⟨c, ?_, fun y h ϖ u j l => ?_⟩
  · obtain ⟨y, rfl⟩ := (im f).1 ⟨isOpen_iff_mem_nhds.2 fun y k => by
      rw [← map_mul_left_nhds_one, Filter.mem_map]
      exact mem_of_superset (isOpen_K1.mem_nhds (K1 w N c).one_mem) fun j m g => by rw [← k g, ← v.right (g * y) j m, mul_assoc], fun b d t e g => by
      rw [v.left ⟨b, t⟩, borelCharacter_apply]; simp only [hψ, fun i => show ent i ⟨b, t⟩ = d i from Units.ext (e i)]⟩
    exact ⟨y, fun z => f0 (by rw [show y = 0 from ker.le z, map_zero]), (fix y).2 fun g m z => v.right z g m⟩
  have e : ∑ g ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), σ g y = eig j ψ • y := inj <| funext fun z => by
    simp only [map_sum, Finset.sum_apply, act, map_smul]
    exact sum (T y) ⟨fun b g => by simp only [borelCharacter_apply, hψ]; exact ((im _).2 ⟨y, rfl⟩).left b (ent · b) b.2 (fun _ => rfl) g, fun z g m => (fix y).1 h g m z⟩ ϖ u j l z
  have d {g : GL (Fin N) _} (m : g ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ)) : ‖g.val.det‖ = ‖(SymplecticTransfer.unif w).val‖ ^ j := by
    rw [ZetaEulerProduct.norm_det, (of_mem_reps m).2, ZetaEulerProduct.detOrder_diagonal u l, SymplecticTransfer.norm_unif]; simp [SymplecticTransfer.qv]
  rw [Finset.sum_congr rfl fun g m => by rw [hS, d m], ← Finset.smul_sum, ← map_sum, e, map_smul, smul_smul, eig, ← mul_div_assoc, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun s m => ?_
  rw [← Real.rpow_pow_comm (norm_nonneg _), Complex.ofReal_pow, ← (Finset.mem_powersetCard.1 m).2, Finset.pow_card_mul_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [root, mul_ite, mul_zero]
  refine if_congr (forall₂_congr fun u a => by simp [hψ, a]) ?_ rfl
  have q := SymplecticTransfer.residueCard_pos₃ w
  have r : (i.rev.1 : ℂ) = N - 1 - i := by rw [Fin.val_rev, Nat.cast_sub i.2]; push_cast; ring
  have z := Complex.ofReal_ne_zero.2 (inv_pos.2 q).ne'
  rw [hψ, SymplecticTransfer.norm_unif, mul_left_comm, ← mul_assoc _ _ (χ i _).val, Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (by positivity), ← Complex.cpow_add _ _ z,
    show ((x + (N - 1) / 2 : ℝ) : ℂ) + ((N - 1) / 2 - i) = i.rev.1 + x by rw [r]; push_cast; ring, Complex.cpow_add _ _ z, Complex.cpow_natCast]
  simp [← mul_assoc, q.ne']
end

variable {K : IntermediateField ℚ Qb} [NumberField K] {w : RamanujanSelberg.Pl K} {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H} {c : ℕ}

variable (ρ w c) in
def Fix (x : H) : Prop := ∀ g ∈ K1 w N c, ρ (finitePlaceInclusion₂ w g) x = x

theorem spread (irr : ρ.IsIrreducible) (sm : ∀ x, IsOpen (Cl.stab ρ x : Set (FiniteAdelicGeneralLinear₂ K N))) (W : Submodule ℂ H) (st : ∀ g, ∀ x ∈ W, ρ (finitePlaceInclusion₂ w g) x ∈ W)
    {x} (m : x ∈ W) (x0 : x ≠ 0) {s : Finset (GL (Fin N) (w.adicCompletion K))} {e : ℂ} (h : ∀ y ∈ W, Fix w ρ c y → ∑ g ∈ s, ρ (finitePlaceInclusion₂ w g) y = e • y)
    {y} (hy : Fix w ρ c y) : ∑ g ∈ s, ρ (finitePlaceInclusion₂ w g) y = e • y := by
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Cl.mem_of_irr irr (.span ℂ (.range (ρ · x)))
    (fun a => (Submodule.span_le (p := .comap (ρ a) (.span ℂ (.range (ρ · x))))).2 (Set.range_subset_iff.2 fun b => Submodule.subset_span ⟨a * b, by simp⟩))
    (Submodule.subset_span ⟨1, by simp⟩) x0 y)
  obtain ⟨I, _, _, g, hg⟩ := Cl.exists_mean (V := (⨅ a : d.support, Cl.stab ρ (ρ (finitePlaceInclusion₂ w (cpt w a.1)) x)).comap (Cl.jH w)) (isCompact_K1 (c := c))
    (by rw [Subgroup.coe_comap, Subgroup.coe_iInf]; exact (isOpen_iInter_of_finite fun _ => sm _).preimage (AdelicRules.continuous_localEmbedding₅ w))
  have E (y) : y ∈ Module.End.eigenspace (∑ g ∈ s, ρ (finitePlaceInclusion₂ w g)) e ↔ ∑ g ∈ s, ρ (finitePlaceInclusion₂ w g) y = e • y := by rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply]
  rw [← E, ← Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℂ)).2 (Fintype.card_ne_zero (α := I))),
    show (Fintype.card I : ℂ) • y = (∑ i, ρ (finitePlaceInclusion₂ w (g i).1)) y by simp [fun i => hy _ (g i).2, ← Nat.cast_smul_eq_nsmul ℂ], ← hd, Finsupp.sum, map_sum]
  refine sum_mem fun a ha => ?_
  rw [LinearMap.map_smul]
  have := congrArg (ρ (a * (finitePlaceInclusion₂ w (cpt w a))⁻¹)) <| h (∑ i, ρ (finitePlaceInclusion₂ w (g i).1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x)) (sum_mem fun _ _ => st _ _ (st _ _ m)) fun k hk => by
    simpa [AdelicRules.localEmbedding_mul₅] using hg (fun k => ρ (finitePlaceInclusion₂ w k.1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x))
      (fun k b m => by rw [Subgroup.coe_mul, AdelicRules.localEmbedding_mul₅, map_mul]; exact congrArg (ρ _) (Subgroup.mem_iInf.1 m ⟨a, ha⟩)) ⟨k, hk⟩
  simp only [map_sum, LinearMap.map_smul, Cl.apply_comm ρ (Cl.commute_localEmbedding₃ (a := a * (finitePlaceInclusion₂ w (cpt w a))⁻¹) (w := w) (by simp) _)] at this
  rw [← Cl.apply_comm ρ (Cl.commute_localEmbedding₃ (a := a * (finitePlaceInclusion₂ w (cpt w a))⁻¹) (w := w) (by simp) _), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at this
  exact Submodule.smul_mem _ _ ((E _).2 (by simpa only [LinearMap.sum_apply, map_sum] using this))

variable (ρ w c) in
structure IsCond (E : ℂ[X]) : Prop where
  ne : E ≠ 0
  deg : E.natDegree ≤ N
  vec : ∃ y ≠ 0, Fix w ρ c y
  unr : (∃ y ≠ 0, Fix w ρ 0 y) → c = 0 ∧ E.natDegree = N
  eig : ∀ y, Fix w ρ c y → ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∑ g ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), ρ (finitePlaceInclusion₂ w g) y = eigen w E j • y

set_option maxHeartbeats 600000 in
theorem exists_cond {f : Z.Form} {δ : Type} [Fintype δ] [DecidableEq δ] {V : _ →* Matrix δ δ ℂ} (D : Cusp f V) {v e} (t : Fam.ToralAt f v e)
    {w} (hw : f.pl v = w) : ∃ c, IsCond w D.ρ c (f.euler w) := by
  have : NeZero f.f.n := ⟨f.odd.pos.ne'⟩
  by_cases un : ∃ y ≠ 0, Fix w D.ρ 0 y
  · have d := un.elim fun y h => (D.sph w y h.1 fun g m => h.2 g (K1_zero.ge m)).1
    refine ⟨0, ne_zero_of_natDegree_gt (f.odd.pos.trans_eq d.symm), d.le, un, fun _ => ⟨rfl, d⟩, fun y h ϖ u j l => ?_⟩
    obtain rfl | n := eq_or_ne y 0
    · simp
    rw [Fix, K1_zero] at h
    rw [← (D.sph w y n h).2 ϖ u j l, ZetaEulerProduct.coe_orb, finsum_mem_coe_finset,
      sum_reps_zero (fun g k m => by rw [AdelicRules.localEmbedding_mul₅, map_mul, Module.End.mul_apply, h k m]) (integral_dia_of_uniformizer u)]
  subst hw
  rw [Fam.ToralAt] at t
  obtain ⟨W, par, N, d, -⟩ := t
  obtain ⟨a, -, -, ha, -⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨χ, c, q⟩ := Z.Form.exists_chars ha d
  obtain ⟨σ, l⟩ := f.exists_locOf (f.pl v)
  obtain ⟨T, inj, act, im⟩ := par.full N ha c (fun u => (congrArg Matrix.trace (q u)).trans (Matrix.trace_diagonal _)) l
  obtain ⟨S, S0, hS⟩ := D.loc (f.pl v) σ l
  obtain ⟨c, ⟨y, y0, fy⟩, sum⟩ := of_series (w := f.pl v) (χ := χ) (x := f.x) σ.π (fun g => D.ρ (finitePlaceInclusion₂ (f.pl v) g)) σ.irr c T inj act im S S0 hS
  have eu : f.euler (f.pl v) = ∏ i, (1 - Polynomial.C (root (w := f.pl v) χ f.x i) * X) := by
    rw [par.euler_chars N ha q (ϖ := SymplecticTransfer.unif (f.pl v)) (by rw [SymplecticTransfer.norm_unif, Z.PartialLFunctionIdentity.q_eq]; rfl), Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · exact congrArg (fun z : ℂ => (1 - Polynomial.C z * X : ℂ[X])) (if_pos h).symm
    · rw [show root (w := f.pl v) χ f.x i = 0 from if_neg h]; simp
  rw [eu]
  generalize root (w := f.pl v) χ f.x = β at sum
  refine ⟨c, fun e => by simpa [e] using coeff_prod β 0, natDegree_le_iff_coeff_eq_zero.2 fun j l => by
    rw [coeff_prod, Finset.powersetCard_eq_empty.2 (by simpa using l)]; simp, ⟨_, y0, fy⟩, (absurd · un), fun z hz ϖ u j l =>
    spread D.irr D.smooth (LinearMap.range S) ?_ ⟨y, rfl⟩ y0 ?_ hz⟩
  · rintro g _ ⟨y, rfl⟩; rw [hS]; exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  · rintro _ ⟨y, rfl⟩ h
    rw [sum y h ϖ u j l, eigen, coeff_prod]
    obtain e | e := neg_one_pow_eq_or ℂ j <;> simp [e, SymplecticTransfer.qv, div_eq_inv_mul]

theorem exists_cuspidal_conductor_of_toral [IsTotallyComplex K] {f : Z.Form} {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) {𝒱 : Loc.Weight N} (k : E → ℤ)
    (h : ArtinGalois.Z.HasWeights₂ f K fun σ i => 𝒱.wt i + k (e.symm σ)) {n} (t : ∀ v, Fam.ToralAt f v n) :
    ∃ D : Cl.Cu (complexTwistedRep e 𝒱 k) f, ∀ w, ∃ c, IsCond w D.ρ c (eulerAt K f w) := by
  obtain rfl : f.K = K := (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField h.1).trans (InfiniteGalois.fixedField_fixingSubgroup _))
  obtain rfl : f.f.n = N := h.2.1
  obtain ⟨c⟩ := cuspClasses f E e 𝒱 k h
  refine ⟨⟨c.H, c.ρ, c.irr, c.smooth, c.adm, c.cl, ?_, ?_, ?_, (ArtinSoluble.C.Zeta.place_surjective_of_field f.K).forall.2 fun v => ⟨v, rfl, c.unr v⟩, ?_⟩,
    (?_ : ∀ w, ∃ n, IsCond w c.ρ n (eulerAt f.K f w))⟩ <;> rw [Cl.eulerAt_self]
  exacts [c.image, c.ker, c.smul, fun w x h ϖ u j l => (eq_or_ne x 0).elim (by simp +contextual) fun n =>
    (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans ((c.sph w x n h).2 ϖ u j l), fun w => (ArtinSoluble.C.Zeta.place_surjective_of_field f.K w).elim fun v => exists_cond c (t v)]

end ArtinSoluble.L.Op.MirabolicTest
