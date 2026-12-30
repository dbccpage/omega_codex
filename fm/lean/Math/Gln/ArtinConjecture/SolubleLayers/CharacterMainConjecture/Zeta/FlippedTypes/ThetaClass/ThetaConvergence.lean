import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Coordinates
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.TestTransform

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  (β : Module.Basis n k F) (b : (Af k)ˣ)
  {P : Set (Pl k)} {x : n → Af k} {m d : ℕ}

theorem schwartz_add {t} (h : t ∈ coset P 0 m) (l) : schwartz P x m (l + t) = schwartz P x m l * Z.K.psi k (-(idem P * (x ⬝ᵥ t))) := by
  classical
  have : l + t ∈ coset P x m ↔ l ∈ coset P x m := and_congr (by
    rw [mk_eq, mk_eq, QuotientAddGroup.mk_add, mk_eq.1 h.1, QuotientAddGroup.mk_zero, add_zero])
    (forall₂_congr fun u hu => by rw [dotProduct_add, mul_add, AddChar.map_add_eq_mul, h.2 u hu, mul_one])
  simp only [schwartz, Set.indicator_apply, this, dotProduct_add, mul_add, neg_add, AddChar.map_add_eq_mul, ite_zero_mul, mul_assoc]

theorem schwartz_kill {A : Type} [AddCommGroup A] {c : A →+ n → Af k} (dense : DenseRange c) (m0 : m ≠ 0) (h : 0 ∉ box P x (m : k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∀ y, ∑ i, schwartz P x m (c (y + a i)) = 0 := by
  have lc : IsLocallyConstant fun t => Z.K.psi k (-(idem P * (x ⬝ᵥ t))) := psi_const.comp_continuous (by fun_prop)
  have out : idem P • x ∉ box .univ 0 (m : k) := fun e => h <| by
    rw [mem_box] at e ⊢; intro w s i; simpa [Ad.ev_idem, s] using e w trivial i
  obtain ⟨u, hu, ne⟩ := not_forall₂.1 (mt ((perp (Ad.boxGrp n .univ (m : k)) (isCompact_box 0 _) (isClopen_box _ 0 (Nat.cast_ne_zero.2 m0)).2).2.2 _) out)
  have e (y) : idem P * (y ⬝ᵥ idem P • u) = u ⬝ᵥ idem P • y := by simp only [dotProduct_smul, smul_eq_mul, Ad.idem_idem, dotProduct_comm]
  obtain ⟨a, mem, ne⟩ := dense.exists_mem_open ((isSchwartz_schwartz P 0 m0).2.1.inter (lc {1}ᶜ)) ⟨idem P • u,
    ⟨by rw [mem_box]; simp +contextual [Ad.ev_idem], fun y hy => by
      rw [e]; refine hu _ (show _ ∈ box _ _ _ from ?_)
      rw [mem_box] at hy ⊢; intro w s i; by_cases q : w ∈ P; simpa [Ad.ev_idem, q] using hy w s i; simp [Ad.ev_idem, q]⟩,
    by rwa [Set.mem_preimage, e, AddChar.map_neg_eq_inv, Set.mem_compl_singleton_iff, inv_ne_one]⟩
  obtain ⟨N, N0, one⟩ := Ad.absorb (isCompact_singleton (x := c a)) ((lc {1}).mem_nhds (by simp))
  replace one := one _ rfl
  rw [Set.mem_preimage, dotProduct_smul, mul_smul_comm, ← smul_neg, AddChar.map_nsmul_eq_pow, Set.mem_singleton_iff] at one
  have k (y) (i : ℕ) : schwartz P x m (c (y + i • a)) = schwartz P x m (c y) * Z.K.psi k (-(idem P * (x ⬝ᵥ c a))) ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, ← add_assoc, map_add, schwartz_add mem, ih, pow_succ, mul_assoc]
  refine ⟨Fin N, inferInstance, ⟨0, by omega⟩, fun i => i.1 • a, fun y => ?_⟩
  simp only [k]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq ne, one]; simp

theorem adm_schwartz {Φ : Fin (d + 1) → F →+* ℂ} (hΦ : Function.Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i))) {γ : F} (γ0 : γ ≠ 0)
    (m0 : m ≠ 0) (h : 0 ∉ box P x (m : k)) (h' : 0 ∉ box Pᶜ x (m : k)) : KuhnCycle.Adm (KuhnCycle.em Φ) fun y => schwartz P x m (scaledAdelicCoordinates β b (γ * y)) := by
  refine ⟨fun y e => ?_, ?_, schwartz_kill (c := (scaledAdelicCoordinates β b).comp (.mulLeft γ))
    ((denseRange_coordinates β b).mono ((mul_left_surjective₀ γ0).range_comp (scaledAdelicCoordinates β b)).ge) m0 h⟩
  · rw [show y = 0 by simpa using congrFun e 0, mul_zero, map_zero]; exact Ad.schwartz_zero h'
  obtain ⟨cpt, -, sch⟩ := isSchwartz_schwartz P x m0
  obtain ⟨D, D0, hD⟩ : ∃ D : ℕ, D ≠ 0 ∧ ∀ y, schwartz P x m (scaledAdelicCoordinates β b (γ * y)) ≠ 0 → ∃ t : 𝓞 F, t = D * y := by
    obtain ⟨M, M0, small, int⟩ := (big_ne.and ((valuation_le_of_coordinate_le β b one_ne_zero).and (big_int γ⁻¹))).exists
    obtain ⟨N, N0, ab⟩ := Ad.absorb cpt ((hasBasis_box 0).mem_of_mem M0)
    refine ⟨M * N, mul_ne_zero M0 N0, fun y ne => HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ fun v => ?_⟩
    have := ab _ (by_contra fun q => ne (sch.zero _ q))
    simp only [← map_nsmul, Ad.mem_box, Pi.zero_apply, sub_zero] at this
    refine le_of_eq_of_le ?_ (mul_le_one' (int v) ((small v _ fun i => this i _ trivial).trans (by simp)))
    rw [← map_mul, ← map_mul, nsmul_eq_mul, Nat.cast_mul]; congr 1; field_simp
  let j := ((KuhnCycle.em Φ).comp (algebraMap (𝓞 F) F).toAddMonoidHom).toIntLinearMap
  have : DiscreteTopology (LinearMap.range j) := DiscreteTopology.of_forall_le_norm one_pos (by
    rintro ⟨_, x, rfl⟩ e
    by_contra! l
    have : ∀ w : InfinitePlace F, w x < 1 := (KuhnCycle.mk_surj hΦ).forall.2 fun σ => (norm_le_pi_norm (j x) σ).trans_lt l
    exact (this (.mk (Φ 0))).not_ge (InfinitePlace.one_le_of_lt_one (by rintro rfl; simp at e) fun w _ => this w))
  obtain ⟨B, hB⟩ := sch.compact.exists_bound_of_continuous sch.const.continuous
  generalize schwartz P x m = f at hB hD ⊢
  refine ⟨Module.finrank ℤ (LinearMap.range j) + 1, fun r hr => ?_⟩
  have s := (ZLattice.summable_norm_rpow (LinearMap.range j) r (by push_cast at hr; linarith)).comp_injective (i := j.rangeRestrict)
    fun a b e => RingOfIntegers.ext ((Φ 0).injective (congrArg (·.1 0) e))
  refine (Function.Injective.summable_iff (g := fun x : 𝓞 F => (x / D : F)) (fun a b => by simp [D0]) fun y hy => ?_).1
    (((s.div_const (D ^ r)).mul_left B).of_nonneg_of_le (fun _ => by dsimp; positivity) fun y => ?_)
  · rw [show f _ = 0 from by_contra fun n => hy ((hD y n).imp fun t e => by simp [e, D0])]; simp
  have : KuhnCycle.em Φ (y / D) = (D : ℂ)⁻¹ • j y := by ext; simp [j, div_eq_inv_mul]
  simp only [Function.comp, this, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  rw [Real.div_rpow (norm_nonneg _) D.cast_nonneg]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

end ArtinSoluble.C.Zeta.Flip.ThetaClass
