import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.LargeCase

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Z MvPolynomial
namespace Z

theorem conj {σ R : Type} [CommRing R] [Algebra R ℂ] (s : ℂ ≃+* ℂ) (h : ∀ r, s (algebraMap R ℂ r) = algebraMap R ℂ r) (x : σ → ℂ) (f : MP σ R) :
    aeval (s ∘ x) f = s (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem ev_io {σ : Type} {p : ℕ} [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) (x : σ → ℂ) (f : MP σ Qb) : f.eval₂ (jj io) (io ∘ x) = io (aeval x f) :=
  (eval₂_comp_left io.toRingHom _ _ _).symm

theorem alg_root {σ : Type} [Fintype σ] {k : σ → ℕ} (hk : Function.Injective k) {c : σ → ℂ} {a t : ℂ} (hc : ∀ i, c i ∈ Qb) (ha : a ∈ Qb) {b} (hb : c b ≠ 0)
    (e : a = ∑ i, t ^ (k i + 1) * c i) : IsAlgebraic ℚ t := by
  classical
  refine IsAlgebraic.restrictScalars (S := Qb) ℚ ⟨Polynomial.C ⟨a, ha⟩ - ∑ i, Polynomial.monomial (k i + 1) ⟨c i, hc i⟩, fun h => hb ?_, ?_⟩
  · have := congrArg (fun f => (Polynomial.coeff f (k b + 1)).1) h
    simpa [Polynomial.coeff_monomial, hk.eq_iff] using this
  · simp only [map_sub, map_sum, Polynomial.aeval_C, Polynomial.aeval_monomial]
    rw [sub_eq_zero]
    exact e.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
end Z

theorem oneMem_of (hU : SupRow) (hD : DepRow) (hP : ParRow) (hM : ModStmt) (hN : DimX) (hX : SmoRow) : OneMem := by
  intro g hg M₀
  choose δ hδ using (hU g _ sieg_I 0).1
  obtain ⟨l, M, h1, -, H⟩ := forms hX hD hP δ sieg_I fun β => X0_zero _ _ ▸ hδ β
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (M₀ + M + 1)
  have := Fact.mk pp
  obtain ⟨io⟩ := (fieldRow.1 p).1
  obtain ⟨t₀, tr, lt⟩ := exists_tr p
  let F := IntermediateField.adjoin ℚ {t₀}
  letI : Algebra F ℂ := (io.symm.toRingHom.comp ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap F ℚ_[p]))).toAlgebra
  have : IsScalarTower ℚ F ℂ := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  let t : ℂ := algebraMap F ℂ (IntermediateField.AdjoinSimple.gen ℚ t₀)
  have it : io t = algebraMap ℚ_[p] ℂ_[p] t₀ := io.apply_symm_apply _
  let E := algebraicClosure F ℂ
  let k := fun β => (Fintype.equivFin (CharacteristicVector₂ (g + g)) β : ℕ)
  have i₀ : Fin (dm g) := ⟨0, Nat.div_pos (by nlinarith) two_pos⟩
  let W := fun x : CharacteristicVector₂ (g + g) → ℂ => x ∈ Zs (XC g) ∧ ∀ i, aeval x (l i) = ∑ β, t ^ (k β + 1) * x β
  obtain ⟨x, hx⟩ : ∃ x, W x := by
    by_contra! h
    refine hN g ⟨fun i => map (algebraMap Qb ℂ) (l i) - ∑ β, C (t ^ (k β + 1)) * X β, fun i => ((h1 i).map _).sub
      (IsHomogeneous.sum _ _ _ fun β _ => (isHomogeneous_X _ _).C_mul _), Set.eq_empty_of_forall_notMem fun x hx =>
        h x ⟨⟨hx.1, fun f hf => hx.2 f (.inl hf)⟩, fun i => ?_⟩⟩
    simpa [sub_eq_zero, aeval_def] using hx.2 _ (.inr ⟨i, rfl⟩)
  have Ws : ∀ x, W x → ∀ κ : ℂ, κ ≠ 0 → W (κ • x) := fun x hx κ h => ⟨smul_mem_zeroSet_of_ne_zero hx.1 h, fun i => by
    simp [aeval_smul (h1 i), hx.2, Finset.mul_sum, mul_left_comm]⟩
  have bp : ∀ x, W x → ∀ β β', ‖io (x β')‖ ≤ ‖io (x (β + δ β + δ β))‖ := fun x hx => by
    obtain ⟨κ, h, -, u⟩ := scale io hx.1.1
    refine shape h u ((one_le_norm_eval_iff_coordinates_unit (jj io) δ u).1 (first (H p io (by omega) _ (smul_mem_zeroSet_of_ne_zero hx.1 h) u) fun _ i => ?_))
    rw [ev_io, (Ws x hx κ h).2, map_sum]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg t₀) fun β _ => ?_).trans_lt lt
    rw [map_mul, map_pow, it, norm_mul, norm_pow, norm_algebraMap']
    exact (mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm (io ∘ (κ • x)) β).trans u.le)).trans
      (pow_le_of_le_one (norm_nonneg _) lt.le (Nat.succ_ne_zero _))
  have ne : ∀ β, x (β + δ β + δ β) ≠ 0 := fun β e => hx.1.1 (funext fun β' => by simpa [e] using bp x hx β β')
  obtain ⟨Ω, a, s, e⟩ := hM g x (fun e f h1 h2 => by simpa [aeval_def] using hx.1.2 _ ⟨f, ⟨⟨e, h1⟩, h2⟩, rfl⟩) fun β => ⟨_, ne β⟩
  have a0 : a ≠ 0 := fun h => hx.1.1 (by simp [e, h])
  have hW : W (nul Ω) := by simpa [e, a0] using Ws x hx _ (inv_ne_zero a0)
  have ne' : nul Ω (0 + δ 0 + δ 0) ≠ 0 := fun h => ne 0 (by rw [e, Pi.smul_apply, h, smul_zero])
  have q : ∀ r : Qb, (r : ℂ) ∈ E := fun r => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 r.2).tower_top _)
  have alg : ∀ β, nul Ω β / nul Ω (0 + δ 0 + δ 0) ∈ E := fun β => by
    refine mem_algebraicClosure_iff.2 ((bdd_alg io E fun s hs => ?_).restrictScalars F)
    have c := conj (σ := CharacteristicVector₂ (g + g)) s fun r : Qb => hs ⟨_, q r⟩
    have st : s t = t := hs ⟨t, E.algebraMap_mem _⟩
    have := bp (s ∘ nul Ω) ⟨⟨fun h => ne' (by simpa using congrFun h (0 + δ 0 + δ 0)), by
      rintro _ ⟨f, hf, rfl⟩
      rw [eval_map, ← aeval_def, c, hf.2 Ω ‹_›, map_zero]⟩, fun i => by simp [c, hW.2, st]⟩ 0 β
    rw [map_div₀, map_div₀, norm_div]
    exact div_le_one_of_le₀ this (norm_nonneg _)
  have rE : rat Ω ⊆ E := by
    rintro _ ⟨β, β', rfl⟩
    rw [← div_div_div_cancel_right₀ ne']
    exact div_mem (alg β) (alg β')
  refine ⟨p, inferInstance, io, Ω, by omega, s, fun β β' => ⟨_, bp _ hW β β'⟩, ?_, le_antisymm ?_ ?_⟩
  · have : Finite (io '' rat Ω) := Set.Finite.image _ ((Set.finite_range fun s : _ × _ => nul Ω s.1 / nul Ω s.2).subset fun _ ⟨b, b', h⟩ => ⟨(b, b'), h.symm⟩)
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (mem_algebraicClosure_iff.1 (rE hr)).isIntegral.map_of_comp_eq (algebraMap F ℚ_[p]) io.toRingHom
      (RingHom.ext fun z => (io.apply_symm_apply _).symm)
  · have le : IntermediateField.adjoin ℚ (rat Ω) ≤ E.restrictScalars ℚ := IntermediateField.adjoin_le_iff.2 rE
    refine (trdeg_le_of_injective (IntermediateField.inclusion le) (IntermediateField.inclusion_injective le)).trans_eq ?_
    have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
    have := trdeg_add_eq ℚ F (A := E)
    rw [trdeg_adjoin_singleton_of_transcendental t₀ tr, trdeg_eq_zero, add_zero] at this
    exact this.symm
  · rw [Cardinal.one_le_iff_ne_zero, Ne, trdeg_eq_zero_iff]
    intro h
    have m : ∀ β, ((nul Ω (0 + δ 0 + δ 0))⁻¹ • nul Ω) β ∈ Qb := fun β => mem_algebraicClosure_iff.2
      ((h.isAlgebraic ⟨_, IntermediateField.subset_adjoin _ _ ⟨β, _, (div_eq_inv_mul _ _).symm⟩⟩).algHom (IntermediateField.val _))
    have := alg_root (Fin.val_injective.comp (Fintype.equivFin _).injective) m (aeval_mem Qb (fun r : Qb => r.2) m (l i₀)) (b := 0 + δ 0 + δ 0)
      (mul_ne_zero (inv_ne_zero ne') ne') ((Ws _ hW _ (inv_ne_zero ne')).2 i₀)
    exact tr (((isAlgebraic_algebraMap_iff (algebraMap F ℂ).injective).1 this).algHom F.val)

end MumfordTateTateForms.LG.LevelRing
