import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Carrier

open Matrix

namespace MumfordTateTateForms

noncomputable def entryFunctionSpan {L Γ : Type} [Field L] {n u : ℕ} (G : Γ → Fin u → Matrix (Fin n) (Fin n) L) (α : Fin u) :
    Submodule L (Γ → L) :=
  Submodule.span L (Set.range fun pr : Fin n × Fin n => fun γ => G γ α pr.1 pr.2)

theorem kHilb_prod_mem {L A : Type} [Field L] [CommRing A] [Algebra L A] :
    ∀ (m : ℕ) (N : Fin m → Submodule L A) (x : Fin m → A), (∀ i, x i ∈ N i) → ∏ i, x i ∈ ∏ i, N i
  | 0, N, x, _ => by rw [Fin.prod_univ_zero, Fin.prod_univ_zero]; exact Submodule.one_le.1 le_rfl
  | m + 1, N, x, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact Submodule.mul_mem_mul (h 0) (kHilb_prod_mem m _ _ fun i => h i.succ)

theorem kHilb_prod_le {L Γ : Type} [Field L] {n u : ℕ} (G : Γ → Fin u → Matrix (Fin n) (Fin n) L) :
    ∀ (k : ℕ) (a : Fin k → Fin u), ∏ i, entryFunctionSpan G (a i) ≤
      Submodule.span L (Set.range fun pr : (Fin k → Fin n) × (Fin k → Fin n) =>
        fun γ => ∏ i, G γ (a i) (pr.1 i) (pr.2 i))
  | 0, a => by
    rw [Fin.prod_univ_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨(Fin.elim0, Fin.elim0), by funext γ; simp⟩
  | k + 1, a => by
    rw [Fin.prod_univ_succ]
    refine (mul_le_mul' le_rfl (kHilb_prod_le G k (fun i => a i.succ))).trans ?_
    rw [entryFunctionSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨pr0, rfl⟩, _, ⟨pr, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨((Fin.cons pr0.1 pr.1 : Fin (k + 1) → Fin n), (Fin.cons pr0.2 pr.2 : Fin (k + 1) → Fin n)),
      by funext γ; simp [Fin.prod_univ_succ]⟩

theorem kHilb_det_mem {L Γ : Type} [Field L] {n u : ℕ} (G : Γ → Fin u → Matrix (Fin n) (Fin n) L) (α : Fin u) :
    (fun γ => (G γ α).det) ∈ entryFunctionSpan G α ^ n := by
  have h : (fun γ => (G γ α).det) =
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : L)) • ∏ i, (fun γ => G γ α (σ i) i) := by
    funext γ; simp only [Matrix.det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
  rw [h]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  have := kHilb_prod_mem n (fun _ => entryFunctionSpan G α) (fun i => fun γ => G γ α (σ i) i)
    (fun i => Submodule.subset_span ⟨(σ i, i), rfl⟩)
  simpa using this

theorem kHilb_pick {L Γ V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] {N : ℕ}
    (P : Γ → V) (w : Fin N → Module.Dual L V) (hw : LinearIndependent L fun d γ => w d (P γ)) :
    ∃ γ : Fin N → Γ, LinearIndependent L (P ∘ γ) := by
  classical
  obtain ⟨κ, ι, -, hsp, hli⟩ := exists_linearIndependent' L P
  haveI : Finite κ := hli.finite
  haveI := Fintype.ofFinite κ
  let Mx : Matrix κ (Fin N) L := fun k d => w d (P (ι k))
  have hinj : Function.Injective (Matrix.mulVecLin Mx) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : ∀ v ∈ Submodule.span L (Set.range (P ∘ ι)), (∑ d, c d • w d) v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have := congrFun hc k
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Mx] at this
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    have h2 := Fintype.linearIndependent_iff.1 hw c (by
      funext γ
      have := h1 (P γ) (hsp ▸ Submodule.subset_span ⟨γ, rfl⟩)
      simpa [Finset.sum_apply] using this)
    funext d; exact h2 d
  have hN : N ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  let e : Fin N ↪ κ := (Fin.castLEEmb hN).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨ι ∘ e, hli.comp e e.injective⟩

def interleaveWords {n k : ℕ} (p r : Fin k → Fin n) (m : Fin (2 * k)) : Fin n :=
  if m.val % 2 = 0 then p ⟨m.val / 2, by omega⟩ else r ⟨m.val / 2, by omega⟩

theorem interleaveWords_even {n k : ℕ} (p r : Fin k → Fin n) (i : Fin k) (h : 2 * i.val < 2 * k) :
    interleaveWords p r ⟨2 * i.val, h⟩ = p i := by
  unfold interleaveWords; rw [if_pos (show 2 * i.val % 2 = 0 by omega)]; congr 1; ext; show 2 * i.val / 2 = i.val; omega

theorem interleaveWords_odd {n k : ℕ} (p r : Fin k → Fin n) (i : Fin k) (h : 2 * i.val + 1 < 2 * k) :
    interleaveWords p r ⟨2 * i.val + 1, h⟩ = r i := by
  unfold interleaveWords; rw [if_neg (show ¬ (2 * i.val + 1) % 2 = 0 by omega)]; congr 1; ext; show (2 * i.val + 1) / 2 = i.val; omega

theorem exists_linearIndependent_matrixTensorProductEntry {L Γ : Type} [Field L] {n u s : ℕ} (G : Γ → Fin u → Matrix (Fin n) (Fin n) L) (c : Fin u → L)
    (hc : ∀ a, c a ≠ 0) (hG : ∀ γ a, (G γ a).det = c a) (E : Matrix (Fin n) (Fin n) L) (hE : IsUnit E)
    (q : Fin s → Fin u × Fin n × Fin n) (hq : ∀ f : MvPolynomial (Fin s) L,
      (∀ γ, MvPolynomial.eval (fun t => G γ (q t).1 (q t).2.1 (q t).2.2) f = 0) → f = 0) :
    ∃ e : ℕ, ∀ δ : ℕ, ∃ (a : Fin (e * δ) → Fin u) (γ : Fin ((δ + 1) ^ s) → Γ),
      LinearIndependent L fun t => matrixTensorProductEntry fun i => G (γ t) (a i) * E := by
  classical
  refine ⟨s * n, fun δ => ?_⟩
  have hdet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).1 hE
  let σ : Fin (s * n * δ) ≃ Fin s × Fin (n * δ) := (finCongr (Nat.mul_assoc s n δ)).trans finProdFinEquiv.symm
  let a : Fin (s * n * δ) → Fin u := fun i => (q (σ i).1).1
  let P : Γ → (Fin (2 * (s * n * δ)) → Fin n) → L := fun γ => matrixTensorProductEntry fun i => G γ (a i) * E
  let R : Module.Dual L ((Fin (2 * (s * n * δ)) → Fin n) → L) →ₗ[L] (Γ → L) :=
    LinearMap.pi fun γ => Module.Dual.eval L _ (P γ)
  have hcoord : ∀ x, (fun γ => P γ x) ∈ LinearMap.range R := fun x => ⟨LinearMap.proj x, by funext γ; rfl⟩
  have hS : ∏ i, entryFunctionSpan G (a i) ≤ LinearMap.range R := by
    refine (kHilb_prod_le G _ a).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨p, r⟩, rfl⟩
    have hfun : (fun γ => ∏ i, G γ (a i) (p i) (r i)) =
        ∑ J : Fin (s * n * δ) → Fin n, (∏ i, E⁻¹ (J i) (r i)) • (fun γ => P γ (interleaveWords p J)) := by
      funext γ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, matrixTensorProductEntry, interleaveWords_even, interleaveWords_odd]
      rw [Finset.prod_congr rfl (fun i _ => show G γ (a i) (p i) (r i) = ∑ j, (G γ (a i) * E) (p i) j * E⁻¹ j (r i) by
        rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv_cancel_right _ _ hdet])]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm]
    show (fun γ => ∏ i, G γ (a i) (p i) (r i)) ∈ LinearMap.range R
    rw [hfun]
    exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (hcoord _)
  have hprod : ∏ i, entryFunctionSpan G (a i) = ∏ t, entryFunctionSpan G (q t).1 ^ (n * δ) := by
    rw [Fintype.prod_equiv σ (fun i => entryFunctionSpan G (a i)) (fun p => entryFunctionSpan G (q p.1).1) (fun i => rfl),
      Fintype.prod_prod_type]
    simp
  let xt : Fin s → Γ → L := fun t γ => G γ (q t).1 (q t).2.1 (q t).2.2
  let F : (Fin s → Fin (δ + 1)) → Γ → L := fun d =>
    ∏ t, (xt t ^ (n * (d t : ℕ)) * (fun γ => (G γ (q t).1).det) ^ (δ - (d t : ℕ)))
  have hF : ∀ d, F d ∈ LinearMap.range R := by
    intro d
    apply hS
    rw [hprod]
    refine kHilb_prod_mem s _ _ fun t => ?_
    have hx : xt t ∈ entryFunctionSpan G (q t).1 := Submodule.subset_span ⟨((q t).2.1, (q t).2.2), rfl⟩
    have h1 := Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hx (n * (d t : ℕ)))
      (Submodule.pow_mem_pow _ (kHilb_det_mem G (q t).1) (δ - (d t : ℕ)))
    rwa [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (d t).2)] at h1
  let Kc : (Fin s → Fin (δ + 1)) → L := fun d => ∏ t, c (q t).1 ^ (δ - (d t : ℕ))
  have hFev : ∀ d γ, F d γ = Kc d * ∏ t, xt t γ ^ (n * (d t : ℕ)) := by
    intro d γ
    simp only [F, Kc, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, hG, Finset.prod_mul_distrib]
    ring
  let mexp : (Fin s → Fin (δ + 1)) → (Fin s →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm fun t => n * (d t : ℕ)
  have hmexp : ∀ d d', mexp d = mexp d' → d = d' := by
    intro d d' h
    funext t
    have hn : 0 < n := Fin.pos (q t).2.1
    have h' := DFunLike.congr_fun h t
    simp only [mexp, Finsupp.coe_equivFunOnFinite_symm] at h'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn h')
  have hLI : LinearIndependent L F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg d0
    let pol : MvPolynomial (Fin s) L := ∑ d, MvPolynomial.monomial (mexp d) (g d * Kc d)
    have polarization_condition : pol = 0 := by
      apply hq
      intro γ
      have h0 := congrFun hg γ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hFev] at h0
      simp only [pol, map_sum, MvPolynomial.eval_monomial]
      rw [← h0]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [mexp, Finsupp.coe_equivFunOnFinite_symm, xt, mul_assoc]
    have h3 : pol.coeff (mexp d0) = 0 := by rw [polarization_condition]; simp
    simp only [pol, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h3
    rw [Finset.sum_eq_single d0 (fun d _ hd => if_neg (fun h => hd (hmexp _ _ h))) (by simp), if_pos rfl] at h3
    exact (mul_eq_zero.1 h3).resolve_right (Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hc _))
  have hW : ∀ d, ∃ w, R w = F d := fun d => hF d
  choose W hW using hW
  let eqv : (Fin s → Fin (δ + 1)) ≃ Fin ((δ + 1) ^ s) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨γ, hγ⟩ := kHilb_pick P (fun i => W (eqv.symm i)) (by
    have h4 : (fun i γ => W (eqv.symm i) (P γ)) = F ∘ eqv.symm := by
      funext i γ
      show R (W (eqv.symm i)) γ = _
      rw [hW]; rfl
    rw [h4]; exact hLI.comp _ eqv.symm.injective)
  exact ⟨a, γ, hγ⟩

theorem tensor_le_finrank_span_monomials {K F E : Type} [Field K] [Field F] [Field E] [CharZero K] [CharZero F] [CharZero E] (f : K →+* F)
    (j : F →+* E) {n u k : ℕ} (T : Fin u → Matrix (Fin n) (Fin n) F) (J : Matrix (Fin n) (Fin n) K) (a : Fin k → Fin u) :
    ∃ U : Submodule K ((Fin (2 * k) → Fin n) → K),
      (matrixTensorProductEntry fun i => T (a i) * J.map f) ∈ Submodule.span F ((f ∘ ·) '' (U : Set (_ → K))) ∧
      Module.finrank K U ≤ Module.finrank ℚ (Submodule.span ℚ {y : E | ∃ d : Fin u × Fin n × Fin n → ℕ,
        ∑ i, d i ≤ k ∧ y = ∏ i, j (T i.1 i.2.1 i.2.2) ^ d i}) := by
  classical
  let SF : Set F := {y | ∃ d : Fin u × Fin n × Fin n → ℕ, ∑ i, d i ≤ k ∧ y = ∏ i, T i.1 i.2.1 i.2.2 ^ d i}
  let V : Submodule ℚ F := Submodule.span ℚ SF
  have hfin : SF.Finite := by
    apply (Set.finite_range (fun e : Fin u × Fin n × Fin n → Fin (k + 1) =>
      ∏ i, T i.1 i.2.1 i.2.2 ^ (e i : ℕ))).subset
    rintro y ⟨d, hd, rfl⟩
    exact ⟨fun i => ⟨d i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hd)⟩, rfl⟩
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ hfin
  let jq : F →ₗ[ℚ] E := j.toRatAlgHom.toLinearMap
  have hjq : Function.Injective jq := j.injective
  have hVE : V.map jq = Submodule.span ℚ {y : E | ∃ d : Fin u × Fin n × Fin n → ℕ,
      ∑ i, d i ≤ k ∧ y = ∏ i, j (T i.1 i.2.1 i.2.2) ^ d i} := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨z, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, by simp [jq, map_prod, map_pow]⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨d, hd, rfl⟩, by simp [jq, map_prod, map_pow]⟩
  rw [← hVE, ← (Submodule.equivMapOfInjective jq hjq V).finrank_eq]
  let b := Module.finBasis ℚ V
  let α : (Fin (2 * k) → Fin n) → (Fin k → Fin n) → F := fun x m => ∏ i, T (a i) (x ⟨2 * i, by omega⟩) (m i)
  let κ : (Fin (2 * k) → Fin n) → (Fin k → Fin n) → K := fun x m => ∏ i, J (m i) (x ⟨2 * i + 1, by omega⟩)
  have hα : ∀ x m, α x m ∈ V := by
    intro x m
    let gg : Fin k → Fin u × Fin n × Fin n := fun i => (a i, x ⟨2 * i, by omega⟩, m i)
    refine Submodule.subset_span ⟨fun y => (Finset.univ.filter fun i => gg i = y).card, ?_, ?_⟩
    · have h5 : ∑ y, (Finset.univ.filter fun i => gg i = y).card = k := by
        simp only [Finset.card_eq_sum_ones]
        rw [Finset.sum_fiberwise]
        simp
      exact h5.le
    · show ∏ i, T (gg i).1 (gg i).2.1 (gg i).2.2 = _
      rw [← Finset.prod_fiberwise Finset.univ gg (fun i => T (gg i).1 (gg i).2.1 (gg i).2.2)]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]
  let cf : (Fin (2 * k) → Fin n) → (Fin k → Fin n) → Fin (Module.finrank ℚ V) → ℚ :=
    fun x m ρ => b.repr ⟨α x m, hα x m⟩ ρ
  let w : Fin (Module.finrank ℚ V) → (Fin (2 * k) → Fin n) → K := fun ρ x => ∑ m, (cf x m ρ : K) * κ x m
  have key : ∀ x m, ∑ ρ, (cf x m ρ : F) * ((b ρ : V) : F) = α x m := by
    intro x m
    have h6 : ∑ ρ, ((b.repr ⟨α x m, hα x m⟩ ρ • b ρ : V) : F) = α x m := by
      rw [← Submodule.coe_sum, b.sum_repr]
    rw [← h6]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Submodule.coe_smul, Rat.smul_def]
  refine ⟨Submodule.span K (Set.range w), ?_, ?_⟩
  · have hv : (matrixTensorProductEntry fun i => T (a i) * J.map f) = ∑ ρ, ((b ρ : V) : F) • (f ∘ w ρ) := by
      funext x
      have lhs : (matrixTensorProductEntry fun i => T (a i) * J.map f) x = ∑ m, α x m * f (κ x m) := by
        simp only [matrixTensorProductEntry, Matrix.mul_apply, Matrix.map_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [α, κ, map_prod, ← Finset.prod_mul_distrib]
      rw [lhs]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, w, map_sum, map_mul,
        map_ratCast]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← key x m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      ring
    rw [hv]
    exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨w ρ, Submodule.subset_span ⟨ρ, rfl⟩, rfl⟩)
  · exact (finrank_range_le_card (R := K) w).trans (Fintype.card_fin _).le

theorem rel_lift {Γ : Type} {l s : ℕ} [Fact l.Prime] (x : Γ → Fin s → ℤ_[l]) (h : ∀ f : MvPolynomial (Fin s) ℤ_[l],
      (∀ a γ, MvPolynomial.eval₂ (PadicInt.toZModPow a) (fun t => PadicInt.toZModPow a (x γ t)) f = 0) → f = 0)
    (f : MvPolynomial (Fin s) ℚ_[l]) (hf : ∀ γ, MvPolynomial.eval (fun t => (x γ t : ℚ_[l])) f = 0) : f = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ_[l]) f.coeffs
  set B : ℚ_[l] := algebraMap ℤ_[l] ℚ_[l] (b : ℤ_[l]) with hB
  have hsub : ((MvPolynomial.C B * f).coeffs : Set ℚ_[l]) ⊆ Set.range (algebraMap ℤ_[l] ℚ_[l]) := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hy
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : f.coeff m = 0
    · exact ⟨0, by rw [h0, mul_zero, map_zero]⟩
    · obtain ⟨z, hz⟩ := hb _ (MvPolynomial.coeff_mem_coeffs m h0)
      exact ⟨z, by rw [hz, Algebra.smul_def]⟩
  obtain ⟨g, hg⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.2 hsub
  have hev : ∀ γ, MvPolynomial.eval (x γ) g = 0 := by
    intro γ
    apply IsFractionRing.injective ℤ_[l] ℚ_[l]
    rw [map_zero, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
      RingHom.comp_id, ← MvPolynomial.eval_map, hg, map_mul, MvPolynomial.eval_C]
    have h7 := hf γ
    simp only [Function.comp_def, PadicInt.algebraMap_apply]
    rw [h7, mul_zero]
  have hg0 : g = 0 := by
    apply h
    intro a γ
    have h8 := congrArg (PadicInt.toZModPow a) (hev γ)
    rw [map_zero, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
      RingHom.comp_id] at h8
    exact h8
  rw [hg0, map_zero] at hg
  have hB0 : B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  exact (mul_eq_zero.1 hg.symm).resolve_left (fun h0 => hB0 (MvPolynomial.C_eq_zero.1 h0))

end MumfordTateTateForms
