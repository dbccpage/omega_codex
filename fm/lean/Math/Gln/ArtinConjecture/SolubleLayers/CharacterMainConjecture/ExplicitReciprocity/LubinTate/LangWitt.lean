import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
open PadicHodge Filter Topology Finset
namespace ArtinSoluble.C.Rec.Leg.Lang

section
variable {A : Type} [CommRing A] (q : A) [IsAdicComplete (Ideal.span {q}) A]

theorem smod {x y : A} {n : ℕ} : x ≡ y [SMOD (Ideal.span {q} ^ n • ⊤ : Ideal A)] ↔ q ^ n ∣ y - x := by
  simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_sub_comm]

theorem sep {x y : A} (h : ∀ n : ℕ, q ^ n ∣ x - y) : x = y :=
  ((IsHausdorff.eq_iff_smodEq (I := Ideal.span {q})).mpr fun n => (smod q).mpr (h n)).symm

theorem exists_sum {a : ℕ → A} (h : ∀ m : ℕ, ∀ᶠ n in atTop, q ^ m ∣ a n) : ∃ s, ∀ m : ℕ, ∀ᶠ N in atTop, q ^ m ∣ s - ∑ n ∈ range N, a n := by
  obtain ⟨N, mono, hN⟩ := extraction_forall_of_eventually fun m => eventually_forall_ge_atTop.mpr (h m)
  have c : ∀ m, ∀ M ≥ N m, q ^ m ∣ ∑ n ∈ range M, a n - ∑ n ∈ range (N m), a n := fun m M l => by
    rw [← sum_Ico_eq_sub _ l]; exact dvd_sum fun n h => hN m n (mem_Ico.mp h).1
  obtain ⟨s, hs⟩ := IsPrecomplete.prec' (I := Ideal.span {q}) (fun m => ∑ n ∈ range (N m), a n) fun l => (smod q).mpr (c _ _ (mono.monotone l))
  exact ⟨s, fun m => eventually_atTop.mpr ⟨N m, fun M l => by simpa using ((smod q).mp (hs m)).sub (c m M l)⟩⟩

theorem lang (φ : A →+* A) (hq : φ q = q) (h : ∀ a, ∃ b, q ∣ a - (φ b - b)) (a) : ∃ b, φ b = b + a := by
  choose b r e using h
  obtain ⟨s, hs⟩ := exists_sum q (a := fun n => q ^ n * b (r^[n] a)) fun m => (eventually_ge_atTop m).mono fun n l => (pow_dvd_pow q l).mul_right _
  have : ∀ N, φ (∑ n ∈ range N, q ^ n * b (r^[n] a)) = ∑ n ∈ range N, q ^ n * b (r^[n] a) + a - q ^ N * r^[N] a := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, map_add, ih, map_mul, map_pow, hq, Function.iterate_succ_apply']; linear_combination -q ^ N * e (r^[N] a)
  refine ⟨s, sep q fun m => ?_⟩
  obtain ⟨N, ⟨x, hx⟩, l⟩ := ((hs m).and (eventually_ge_atTop m)).exists
  obtain ⟨y, hy⟩ := pow_dvd_pow q l
  rw [eq_add_of_sub_eq hx, map_add, this, map_mul, map_pow, hq, hy]
  exact ⟨φ x - x - y * r^[N] a, by ring⟩

end

variable {p : ℕ} [hp : Fact p.Prime] (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {f : ℕ}

theorem dvd_of_coeff {k : Type} [CommRing k] [CharP k p] [PerfectRing k p] {x y : WittVector p k} {m : ℕ} (h : ∀ i < m, x.coeff i = y.coeff i) :
    (p : WittVector p k) ^ m ∣ x - y :=
  Ideal.mem_span_singleton.mp ((WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ _).mpr (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mp h))

theorem dvd_of_coeff_zero {k : Type} [CommRing k] [CharP k p] [PerfectRing k p] {x y : WittVector p k} (h : x.constantCoeff = y.constantCoeff) :
    (p : WittVector p k) ∣ x - y := by simpa using dvd_of_coeff (x := x) (y := y) (m := 1) (by simpa using h)

theorem untilt_mem {y : Fl p} {n : ℕ} (hn : 0 < n) (h : y ^ p ^ n = y) : (y.untilt : ℂ_[p]) ∈ CompletedUnramifiedIntegers p K :=
  ⟨Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨n, hn, by
    conv_rhs => rw [← h, map_pow]
    rfl⟩)), nOC _⟩

open Polynomial in
theorem exists_seq (hf : 0 < f) : ∃ c : ℕ → Ainf p, c 0 = 1 ∧ ∀ n, WittVector.map (iterateFrobenius (Fl p) p f) (c (n + 1)) = c (n + 1) + c n ∧
    (θ p (c n) : ℂ_[p]) ∈ CompletedUnramifiedIntegers p K ∧ ∀ i, ∃ m, 0 < m ∧ (c n).coeff i ^ p ^ m = (c n).coeff i := by
  obtain ⟨k, _, _, ι, fin⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (ι : k →+* Fl p), ∀ x : k, ∃ m, 0 < m ∧ x ^ p ^ m = x := by
    let _ := ZMod.algebra (Fl p) p
    let k := integralClosure (ZMod p) (Fl p)
    let _ : Field k := (isField_of_isIntegral_of_isField' (Field.toIsField (ZMod p))).toField
    refine ⟨k, inferInstance, .of_exists_root _ fun P m i => ?_, algebraMap k _, fun x => ?_⟩
    · obtain ⟨x, hx⟩ := fl1.root (P.map (algebraMap k (Fl p))) (m.map _) (by rw [m.natDegree_map]; exact i.natDegree_pos)
      rw [IsRoot, eval_map] at hx
      exact ⟨⟨x, isIntegral_trans (A := k) x ⟨P, m, hx⟩⟩, Subtype.ext ((eval₂_at_apply (algebraMap k (Fl p)) _).symm.trans hx)⟩
    · let F := IntermediateField.adjoin (ZMod p) {x}
      have : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional (integralClosure.isIntegral x)
      have := @Fintype.ofFinite F (Module.finite_of_finite (ZMod p))
      have e := FiniteField.pow_card (K := F) ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at e
      exact ⟨_, Module.finrank_pos, congrArg Subtype.val e⟩
  have : CharP k p := ι.charP ι.injective p
  replace fin : ∀ x, ∃ m, 0 < m ∧ ι x ^ p ^ m = ι x := fun x => (fin x).imp fun m h => ⟨h.1, by rw [← map_pow, h.2]⟩
  choose b hb using lang (p : WittVector p k) (WittVector.map (iterateFrobenius k p f)) (map_natCast _ _) fun a => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ p ^ f - X - .C (a.coeff 0) : k[X]) (degree_ne_of_natDegree_ne (n := 0) (by
      rw [natDegree_sub_C, FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hf.ne' hp.out.one_lt]; exact pow_ne_zero _ hp.out.ne_zero))
    exact ⟨WittVector.teichmuller p x, dvd_of_coeff_zero (by rw [map_sub]; symm; exact (by simpa [sub_eq_zero] using hx : x ^ p ^ f - x = a.coeff 0))⟩
  refine ⟨fun n => WittVector.map ι (b^[n] 1), map_one _, fun n => ⟨?_, ?_, fun i => fin _⟩⟩
  · simp only [Function.iterate_succ_apply']
    rw [← map_add, ← hb]
    exact WittVector.ext fun i => (map_pow ι _ _).symm
  obtain ⟨t, ht⟩ : ∃ t : WittVector p k →+* ℂ_[p], ∀ x, t x = θ p (WittVector.map ι x) :=
    ⟨((thD p).comp (aD p)).comp (WittVector.map ι), fun _ => PadicHodge.G.thetaBdR_ainfToBdRPlus _⟩
  have ap : ∀ x (m : ℕ), ∃ y, t x - p ^ m * t y ∈ CompletedUnramifiedIntegers p K := fun x m => by
    induction m with
    | zero => exact ⟨x, by simp⟩
    | succ m ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := dvd_of_coeff_zero (x := y) (y := WittVector.teichmuller p (y.coeff 0)) rfl
      obtain ⟨n, hn, e⟩ := fin (y.coeff 0)
      replace hz := congrArg t hz
      rw [map_sub, ht (WittVector.teichmuller _ _), WittVector.map_teichmuller, theta_teichmuller_eq_untilt₂, map_mul, map_natCast] at hz
      refine ⟨z, ?_⟩
      convert add_mem hy (mul_mem (pow_mem (natCast_mem _ p) m) (untilt_mem K hn e)) using 1
      linear_combination (p : ℂ_[p]) ^ m * hz
  rw [← ht]
  refine (IsRingOfIntegersOfClosed.closed (R := CompletedUnramifiedIntegers p K)).closure_subset (Metric.mem_closure_iff.mpr fun ε h => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h ((LF.norm_p p ℂ_[p]).trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)))
  obtain ⟨y, hy⟩ := ap (b^[n] 1) m
  refine ⟨_, hy, lt_of_le_of_lt ?_ hm⟩
  rw [dist_eq_norm, sub_sub_cancel, norm_mul, norm_pow, ht]
  exact mul_le_of_le_one_right (by positivity) (nOC _)

open scoped TensorProduct

theorem exists_series {O : Type} [CommRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O] {z : O} {d : ℕ} (hz : (p : O) ∣ z ^ d)
    {c : ℕ → Ainf p} (φ : Ainf p →ₐ[ℤ_[p]] Ainf p) (c0 : c 0 = 1) (hc : ∀ n, φ (c (n + 1)) = c (n + 1) + c n) :
    ∃ s : Ainf p ⊗[ℤ_[p]] O, (∀ m : ℕ, ∀ᶠ N in atTop, ↑(p ^ m) ∣ s - ∑ n ∈ range N, c n ⊗ₜ[ℤ_[p]] (z ^ n)) ∧
      ∀ (β : Ainf p →ₐ[ℤ_[p]] Ainf p) (a : O), (∀ m N : ℕ, ∃ j : ℕ, ↑(p ^ m) ∣ (1 + z) ^ j - a ∧ ∀ n ∈ range N, ↑(p ^ m) ∣ β (c n) - (φ ^ j) (c n)) →
        Algebra.TensorProduct.map β (.id ℤ_[p] O) s = 1 ⊗ₜ[ℤ_[p]] a * s := by
  let b := (Module.finBasis ℤ_[p] O).baseChange (Ainf p) |>.equivFun
  have dv : ∀ (m : ℕ) (x : Ainf p ⊗[ℤ_[p]] O), ↑(p ^ m) ∣ x ↔ ∀ i, (p : Ainf p) ^ m ∣ b x i := fun m x => by
    simp only [dvd_def, ← Nat.cast_pow, ← nsmul_eq_mul, Classical.skolem, b.surjective.exists, ← b.injective.eq_iff, map_nsmul, funext_iff, Pi.smul_apply]
  have sp : ∀ {x y : Ainf p ⊗[ℤ_[p]] O}, (∀ m : ℕ, ↑(p ^ m) ∣ x - y) → x = y := fun h =>
    b.injective (funext fun i => sep (p : Ainf p) fun m => by simpa using (dv m _).mp (h m) i)
  have dl : ∀ {n : ℕ} {x : Ainf p} (y : O), ↑n ∣ x → ↑n ∣ x ⊗ₜ[ℤ_[p]] y := fun y ⟨w, e⟩ => ⟨w ⊗ₜ[ℤ_[p]] y, by simp [e, Algebra.TensorProduct.natCast_def]⟩
  have dr : ∀ {n : ℕ} (x : Ainf p) {y : O}, ↑n ∣ y → ↑n ∣ x ⊗ₜ[ℤ_[p]] y := fun x _ ⟨w, e⟩ => ⟨x ⊗ₜ[ℤ_[p]] w, by simp [e, Algebra.TensorProduct.natCast_def']⟩
  have small : ∀ m : ℕ, ∀ᶠ n in atTop, ↑(p ^ m) ∣ c n ⊗ₜ[ℤ_[p]] (z ^ n) := fun m => (eventually_ge_atTop (d * m)).mono fun n l =>
    dr _ (dvd_trans (by rw [Nat.cast_pow, pow_mul]; exact pow_dvd_pow_of_dvd hz m) (pow_dvd_pow z l))
  obtain ⟨s, hs⟩ : ∃ s : Ainf p ⊗[ℤ_[p]] O, ∀ m : ℕ, ∀ᶠ N in atTop, ↑(p ^ m) ∣ s - ∑ n ∈ range N, c n ⊗ₜ[ℤ_[p]] (z ^ n) := by
    choose s hs using fun i => exists_sum (p : Ainf p) fun m => (small m).mono fun n h => (dv m _).mp h i
    exact ⟨b.symm s, fun m => (eventually_all.mpr (hs · m)).mono fun N h => (dv m _).mpr (by simpa using h)⟩
  have mp : ∀ (β : Ainf p →ₐ[ℤ_[p]] Ainf p) {m N : ℕ}, ↑m ∣ s - ∑ n ∈ range N, c n ⊗ₜ[ℤ_[p]] (z ^ n) →
      ↑m ∣ Algebra.TensorProduct.map β (.id ℤ_[p] O) s - ∑ n ∈ range N, β (c n) ⊗ₜ[ℤ_[p]] (z ^ n) :=
    fun β _ _ h => by simpa using map_dvd (Algebra.TensorProduct.map β (.id ℤ_[p] O)) h
  have h1 : Algebra.TensorProduct.map φ (.id ℤ_[p] O) s = 1 ⊗ₜ[ℤ_[p]] (1 + z) * s := sp fun m => by
    obtain ⟨N, x, y⟩ := ((hs m).and ((tendsto_add_atTop_nat 1).eventually (hs m))).exists
    convert ((mp φ y).sub y).sub (x.mul_left (1 ⊗ₜ[ℤ_[p]] z)) using 1
    simp only [sum_range_succ', hc, c0, map_one, TensorProduct.add_tmul, TensorProduct.tmul_add, sum_add_distrib, mul_sub, mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ', ← Algebra.TensorProduct.one_def]
    ring
  have hj : ∀ j : ℕ, Algebra.TensorProduct.map (φ ^ j) (.id ℤ_[p] O) s = 1 ⊗ₜ[ℤ_[p]] ((1 + z) ^ j) * s := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero]; exact (AlgHom.congr_fun Algebra.TensorProduct.map_id s).trans (one_mul s).symm
    | succ j ih =>
      rw [pow_succ']
      refine (AlgHom.congr_fun (Algebra.TensorProduct.map_comp φ (φ ^ j) (.id ℤ_[p] O) (.id ℤ_[p] O)) s).trans ?_
      rw [AlgHom.comp_apply, ih, map_mul, h1, ← mul_assoc]
      simp [pow_succ]
  refine ⟨s, hs, fun β a h => sp fun m => ?_⟩
  obtain ⟨N, x⟩ := (hs m).exists
  obtain ⟨j, ja, jc⟩ := h m N
  convert (((mp β x).sub (mp (φ ^ j) x)).add (dvd_sum fun n h => dl (z ^ n) (jc n h))).add ((dr 1 ja).mul_right s) using 1
  simp only [hj, TensorProduct.sub_tmul, TensorProduct.tmul_sub, sum_sub_distrib]; ring

end ArtinSoluble.C.Rec.Leg.Lang
