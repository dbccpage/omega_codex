import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeilDeligneDictionary.LaurentMultipleSeries
open WeilDeligneDictionary.GenericNewVector (Tor Uni SymL esym)
section quo
open Filter Polynomial SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero lR quot_iff)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (ser_zero)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem sum_ser {D : ℂ[X]} {M : ℕ} (hM : D.natDegree < M) {b : ℤ → ℂ} {s : ℂ} {S : ℂ}
    (h : HasSum (fun N : ℤ => b N * Xs v s ^ N) S) :
    HasSum (fun N : ℤ => (∑ i ∈ Finset.range M, D.coeff i * b (N - i)) * Xs v s ^ N) (S * D.eval (Xs v s)) := by
  rw [eval_eq_sum_range' hM, Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  have := ((Equiv.subRight (i : ℤ)).hasSum_iff.2 h).mul_right (D.coeff i * Xs v s ^ i)
  refine (congrArg (HasSum · _) (funext fun N => ?_)).mp this
  have := residueCardNegPow_ne_zero (v := v) s
  simp only [Function.comp, Equiv.subRight_apply, zpow_sub₀ this, zpow_natCast]; field_simp
theorem hasSum_coeff_mul_Xs_zpow (P : ℂ[X]) (m : ℕ) {e : ℂ → ℂ} (a : ∀ s, e s * Xs v s ^ m = P.eval (Xs v s)) (s : ℂ) :
    HasSum (fun N : ℤ => (∑ i ∈ Finset.range (P.natDegree + 1), if N = i - m then P.coeff i else 0) * Xs v s ^ N) (e s) := by
  rw [(eq_div_iff (pow_ne_zero _ (residueCardNegPow_ne_zero s))).2 (a s), eval_eq_sum_range, Finset.sum_div]
  simp only [Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  convert hasSum_ite_eq ((i : ℤ) - m) _ using 2 with N
  split_ifs with e
  · rw [e, zpow_sub₀ (residueCardNegPow_ne_zero s), mul_div_assoc, zpow_natCast, zpow_natCast]
  · exact zero_mul _
theorem quo_core {b : ℤ → ℂ} {L : ℤ} {D : ℂ[X]} {M : ℕ} {Ψ e : ℂ → ℂ} (hb : ∀ N < L, b N = 0) (hD : D.natDegree < M)
    (hs : ∀ᶠ s in lR, HasSum (fun N : ℤ => b N * Xs v s ^ N) (Ψ s)) (hq : Quot v D Ψ e) :
    (Function.support fun N : ℤ => ∑ i ∈ Finset.range M, D.coeff i * b (N - i)).Finite ∧
      ∀ s, e s = ∑ᶠ N : ℤ, (∑ i ∈ Finset.range M, D.coeff i * b (N - i)) * Xs v s ^ N := by
  obtain ⟨⟨P, m, a⟩, y⟩ := quot_iff.1 hq
  let d : ℤ → ℂ := fun N => ∑ i ∈ Finset.range M, D.coeff i * b (N - i)
  let c : ℤ → ℂ := fun N => ∑ i ∈ Finset.range (P.natDegree + 1), if N = i - m then P.coeff i else 0
  have hc : ∀ s, HasSum (fun N => c N * Xs v s ^ N) (e s) := hasSum_coeff_mul_Xs_zpow P m a
  have z := ser_zero (v := v) (b := d - c) (L := min L (-(m : ℤ))) (fun N l => by
    have l1 : N < L := lt_of_lt_of_le l (min_le_left _ _)
    have l2 : N < -(m : ℤ) := lt_of_lt_of_le l (min_le_right _ _)
    have h1 : d N = 0 := Finset.sum_eq_zero fun i _ => by rw [hb _ (by omega), mul_zero]
    have h2 : c N = 0 := Finset.sum_eq_zero fun i _ => if_neg (by omega)
    simp [h1, h2]) (by
    filter_upwards [hs, y] with s x w
    have := (sum_ser hD x).sub (hc s)
    rw [← w, sub_self] at this
    simpa [sub_mul] using this)
  have dc : d = c := sub_eq_zero.1 z
  have fin : (Function.support c).Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (P.natDegree - m)).subset fun N h => ?_
    by_contra o
    refine h (Finset.sum_eq_zero fun i hi => if_neg ?_)
    have := Finset.mem_range.1 hi
    intro e
    exact o ⟨by omega, by omega⟩
  refine ⟨by change (Function.support d).Finite; rwa [dc], fun s => ?_⟩
  change e s = ∑ᶠ N : ℤ, d N * Xs v s ^ N
  rw [dc, ← (hc s).tsum_eq]
  exact tsum_eq_finsum (fin.subset (Function.support_mul_subset_left _ _))
end quo
section van
open MvPolynomial
theorem sphere_inf : (Metric.sphere (0 : ℂ) 1).Infinite := by
  refine (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).infinite_of_nontrivial ⟨1, by simp, -1, by simp, by norm_num⟩
theorem van_core {m : ℕ} {G : (Fin m → ℂ) → ℂ} (h : ∃ (p : MvPolynomial (Fin m) ℂ) (N : ℕ), ∀ t, Tor t →
    G t * (∏ i, t i) ^ N = MvPolynomial.eval t p) (z : ∀ t, Uni t → G t = 0) (t : Fin m → ℂ) (ht : Tor t) : G t = 0 := by
  obtain ⟨p, N, e⟩ := h
  have p0 : p = 0 := funext_set (fun _ => Metric.sphere (0 : ℂ) 1) (fun _ => sphere_inf) fun x hx => by
    have u : Uni x := fun i => by simpa using hx i (Set.mem_univ i)
    have : Tor x := fun i c => by have := u i; simp [c] at this
    rw [← e x this, z x u, zero_mul, map_zero]
  have := e t ht
  rw [p0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ht i))
variable {m : ℕ} {I : Submodule ℂ ((Fin m → ℂ) → ℂ)}
def MulPreservesOnTorus (I : Submodule ℂ ((Fin m → ℂ) → ℂ)) (h : (Fin m → ℂ) → ℂ) : Prop :=
  ∀ G ∈ I, ∃ G' ∈ I, ∀ t, Tor t → G' t = h t * G t
theorem MulPreservesOnTorus.add {h k} (a : MulPreservesOnTorus I h) (b : MulPreservesOnTorus I k) : MulPreservesOnTorus I fun t => h t + k t := fun G g => by
  obtain ⟨A, ha, ea⟩ := a G g
  obtain ⟨B, hb, eb⟩ := b G g
  exact ⟨A + B, I.add_mem ha hb, fun t ht => by simp [ea t ht, eb t ht, add_mul]⟩
theorem MulPreservesOnTorus.mul {h k} (a : MulPreservesOnTorus I h) (b : MulPreservesOnTorus I k) : MulPreservesOnTorus I fun t => h t * k t := fun G g => by
  obtain ⟨B, hb, eb⟩ := b G g
  obtain ⟨A, ha, ea⟩ := a B hb
  exact ⟨A, ha, fun t ht => by rw [ea t ht, eb t ht, mul_assoc]⟩
theorem MulPreservesOnTorus.const (c : ℂ) : MulPreservesOnTorus I fun _ => c := fun G g => ⟨c • G, I.smul_mem c g, fun t _ => by simp⟩
theorem MulPreservesOnTorus.pow {h} (a : MulPreservesOnTorus I h) (N : ℕ) : MulPreservesOnTorus I fun t => h t ^ N := by
  induction N with
  | zero => simpa using MulPreservesOnTorus.const (I := I) 1
  | succ N ih => simpa [pow_succ] using ih.mul a
theorem eval_esymm (i : ℕ) (t : Fin m → ℂ) : eval t (esymm (Fin m) ℂ i) = esym i t := by
  have := aeval_esymm_eq_multiset_esymm (R := ℂ) (σ := Fin m) (S := ℂ) i t
  rw [esym, ← this, aeval_eq_eval]
theorem esym_top (t : Fin m → ℂ) : esym m t = ∏ i, t i := by
  have := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [esym, Finset.esymm_map_val, this]; simp
theorem mu_poly (he : ∀ i ≤ m, MulPreservesOnTorus I (esym i)) (r : MvPolynomial (Fin m) ℂ) :
    MulPreservesOnTorus I fun t => eval t (esymmAlgHom (Fin m) ℂ m r : MvPolynomial (Fin m) ℂ) := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa [esymmAlgHom] using MulPreservesOnTorus.const (I := I) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have := hp.mul (he (i + 1) (by omega))
    simpa [esymmAlgHom, eval_esymm] using this
def sy (g : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℂ := ∑ σ : Equiv.Perm (Fin m), rename σ g
theorem isSymmetric_symmetrization (g : MvPolynomial (Fin m) ℂ) : (sy g).IsSymmetric := fun e => by
  rw [sy, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun σ => by simp [rename_rename]
theorem eval_sy_eq_sum_perm (g : MvPolynomial (Fin m) ℂ) (t : Fin m → ℂ) : eval t (sy g) = ∑ σ : Equiv.Perm (Fin m), eval (t ∘ σ) g := by
  simp [sy, map_sum, eval_rename]
theorem mulPreservesOnTorus_symmetrization (he : ∀ i ≤ m, MulPreservesOnTorus I (esym i)) (g : MvPolynomial (Fin m) ℂ) : MulPreservesOnTorus I fun t => eval t (sy g) := by
  obtain ⟨r, hr⟩ := esymmAlgHom_surjective ℂ (σ := Fin m) (n := m) (by simp) ⟨sy g, isSymmetric_symmetrization g⟩
  have := mu_poly he r
  rw [hr] at this
  exact this
def gens (I : Submodule ℂ ((Fin m → ℂ) → ℂ)) : Set (MvPolynomial (Fin m) ℂ) :=
  {p | ∃ G ∈ I, ∃ N : ℕ, ∀ t, Tor t → G t * (∏ i, t i) ^ N = eval t p}
theorem exists_eval_symmetrization_of_mem_span (hs : ∀ G ∈ I, SymL G) (he : ∀ i ≤ m, MulPreservesOnTorus I (esym i)) {q : MvPolynomial (Fin m) ℂ}
    (hq : q ∈ Ideal.span (gens I)) : ∀ g, ∃ G ∈ I, ∀ t, Tor t → eval t (sy (g * q)) = G t := by
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨G, hG, N, e⟩ := hp
    intro g
    have pr : MulPreservesOnTorus I fun t => (∏ i, t i) ^ N := by simpa [esym_top] using (he m le_rfl).pow N
    obtain ⟨G', h', e'⟩ := ((mulPreservesOnTorus_symmetrization he g).mul pr) G hG
    refine ⟨G', h', fun t ht => ?_⟩
    rw [e' t ht]
    beta_reduce
    rw [eval_sy_eq_sum_perm, eval_sy_eq_sum_perm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hσ : Tor (t ∘ σ) := fun i => ht _
    rw [map_mul, ← e _ hσ, (hs G hG).2 σ t ht, show ∏ i, (t ∘ σ) i = ∏ i, t i from Equiv.prod_comp σ t]
    ring
  | zero => exact fun g => ⟨0, I.zero_mem, fun t _ => by simp [sy]⟩
  | add a b _ _ ha hb =>
    intro g
    obtain ⟨A, hA, eA⟩ := ha g
    obtain ⟨B, hB, eB⟩ := hb g
    refine ⟨A + B, I.add_mem hA hB, fun t ht => ?_⟩
    simp only [Pi.add_apply, ← eA t ht, ← eB t ht, eval_sy_eq_sum_perm, mul_add, map_add, Finset.sum_add_distrib]
  | smul a x _ hx =>
    intro g
    obtain ⟨G, h, e⟩ := hx (g * a)
    exact ⟨G, h, fun t ht => by rw [← e t ht, smul_eq_mul, mul_assoc]⟩
theorem null_core (hs : ∀ G ∈ I, SymL G) (he : ∀ i ≤ m, MulPreservesOnTorus I (esym i))
    (hd : ∀ G ∈ I, ∃ G' ∈ I, ∀ t, Tor t → G' t * ∏ i, t i = G t)
    (hn : ∀ t, Tor t → ∃ G ∈ I, G t ≠ 0) : ∃ G ∈ I, ∀ t, Tor t → G t = 1 := by
  have hz : (∏ i, X i : MvPolynomial (Fin m) ℂ) ∈ (Ideal.span (gens I)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    by_contra c
    have ht : Tor x := fun i e => c (by simp [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) e])
    obtain ⟨G, hG, ne⟩ := hn x ht
    obtain ⟨⟨p, N, e⟩, _⟩ := hs G hG
    have h0 := hx p (Ideal.subset_span ⟨G, hG, N, e⟩)
    rw [aeval_eq_eval, ← e x ht] at h0
    exact (mul_ne_zero ne (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ht i))) h0
  obtain ⟨M, hM⟩ := hz
  obtain ⟨G, hG, e⟩ := exists_eval_symmetrization_of_mem_span hs he hM 1
  have dv : ∀ (M : ℕ), ∀ G ∈ I, ∃ G' ∈ I, ∀ t, Tor t → G' t * (∏ i, t i) ^ M = G t := by
    intro M
    induction M with
    | zero => exact fun G g => ⟨G, g, fun t _ => by simp⟩
    | succ M ih =>
      intro G g
      obtain ⟨A, hA, eA⟩ := hd G g
      obtain ⟨B, hB, eB⟩ := ih A hA
      exact ⟨B, hB, fun t ht => by rw [pow_succ, ← mul_assoc, eB t ht, eA t ht]⟩
  obtain ⟨H, hH, eH⟩ := dv M G hG
  have c0 : ((Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨((Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℂ)⁻¹ • H, I.smul_mem _ hH, fun t ht => ?_⟩
  have p0 : (∏ i, t i) ^ M ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ht i)
  have h1 : H t * (∏ i, t i) ^ M = ((Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℂ) * (∏ i, t i) ^ M := by
    rw [eH t ht, ← e t ht, eval_sy_eq_sum_perm]
    have : ∀ σ : Equiv.Perm (Fin m), eval (t ∘ σ) (1 * (∏ i, X i) ^ M : MvPolynomial (Fin m) ℂ) = (∏ i, t i) ^ M := fun σ => by
      simp only [one_mul, map_pow, map_prod, eval_X]
      rw [show ∏ i, (t ∘ σ) i = ∏ i, t i from Equiv.prod_comp σ t]
    rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := mul_right_cancel₀ p0 h1
  simp [h2, c0]
end van
end WeilDeligneDictionary.LaurentMultipleSeries
namespace WeilDeligneDictionary.GenericNewVector
theorem laurentMultipleCoefficients_holds : LaurentMultipleCoefficients := fun x _ _ _ _ _ _ hb hD hs hq => WeilDeligneDictionary.LaurentMultipleSeries.quo_core hb hD hs hq
theorem vanish : Vanish := fun _ _ h z t ht => WeilDeligneDictionary.LaurentMultipleSeries.van_core h z t ht
theorem null : Null := fun _ _ hs he hd hn => WeilDeligneDictionary.LaurentMultipleSeries.null_core hs
  (fun i hi G g => by
    obtain ⟨G', h', e⟩ := he G g i hi
    exact ⟨G', h', e⟩) hd hn
end WeilDeligneDictionary.GenericNewVector
