import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ProductTrace
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ArtinHasse
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.FiniteFieldTori
noncomputable section
open Classical MvPolynomial Fintype
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkCharacterSumTrace
open DworkRamifiedWittVectors TorusFixedPointSum
theorem exists_series_eq_of_dvd_sub_one {R : Type} [CommRing R] (l : R) [IsAdicComplete (Ideal.span {l}) R] (e : ℕ → R) (h0 : e 0 = 1) (h1 : e 1 = 1) (ζ : R) (h : l ∣ ζ - 1) :
    ∃ π, ζ - 1 ∣ π ∧ ∀ c, l ^ c ∣ ∑ n ∈ Finset.range c, e n * π ^ n - ζ := by
  obtain ⟨u, hu⟩ := exists_approx_solution_series_eq_one_add e h0 h1 (ζ - 1)
  obtain ⟨L, hL⟩ := exists_adic_limit_of_pow_dvd_sub l u fun n => (pow_dvd_pow_of_dvd h n).trans (hu n).1
  refine ⟨_, Dvd.intro L rfl, fun c => ?_⟩
  have : l ^ c ∣ ∑ n ∈ Finset.range c, e n * ((ζ - 1) * u c) ^ n - ∑ n ∈ Finset.range c, e n * ((ζ - 1) * L) ^ n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun n _ => ?_
    rw [← mul_sub]
    exact (Dvd.dvd.trans (by rw [← mul_sub]; exact (hL c).mul_left _) (sub_dvd_pow_sub_pow ..)).mul_left _
  simpa using dvd_sub ((pow_dvd_pow_of_dvd h c).trans (hu c).2.2) this
theorem dvd_prod_sub_prod₂ {R ι : Type} [CommRing R] (π : R) (s : Finset ι) (f g : ι → R) (h : ∀ i ∈ s, π ∣ f i - g i) : π ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i hi => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i hi))
theorem pmul {R : Type} [CommRing R] (G : ℕ → R) (r n : ℕ) : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range r, G (r * i + j) = ∏ m ∈ Finset.range (r * n), G m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.prod_range_add]
variable {p : ℕ} [hp : Fact p.Prime] {E : Polynomial ℤ}
abbrev ct (E : Polynomial ℤ) (A : Type) [CommRing A] [CharP A p] : RamifiedWittVector₂ p E (ZMod p) →+* RamifiedWittVector₂ p E A := mp E (ZMod.castHom dvd_rfl A)
theorem ramifiedWittMap_constant {A B : Type} [CommRing A] [CharP A p] [CommRing B] [CharP B p] (f : A →+* B) (x : RamifiedWittVector₂ p E (ZMod p)) : mp E f (ct E A x) = ct E B x := by
  rw [mp_mp, RingHom.ext_zmod (f.comp _)]
theorem la_dvd_prime (hE : Eis p E) : la p E (ZMod p) ∣ p := (dvd_pow_self _ (by have := hE.2.1; omega)).trans (d1_holds p E hE (ZMod p)).2.2.2.2.1.dvd
theorem core (hE : Eis p E) {A Ω κ : Type} [CommRing A] [CharP A p] [Field Ω] [IsAlgClosed Ω] [CharP Ω p] [Fintype κ] (gA : Dg p E A) {M r J : ℕ} (hr : 1 ≤ r)
    (c : κ → A) (v : κ → Fin M → ℕ) (ζ : κ → RamifiedWittVector₂ p E (ZMod p)) (h1 : ∀ k, ζ k ^ p ^ J = 1) (h2 : ∀ k, la p E _ ^ (2 * (∑ a, v k a) * p ^ r + 1) ∣ ζ k - 1) :
    ∃ Φ, Dec (la p E A) Φ ∧ ∀ N, ∃ h₀, ∀ h, h₀ ≤ h → ∀ [DecidableEq (Fin h)] (f : ℕ → A →+* Ω) (n : ℕ), 1 ≤ n → (∀ i x, f i x = f 0 x ^ p ^ (r * i)) →
      (∀ x, f 0 x ^ p ^ (r * n) = f 0 x) → ∀ t : Ω → ℕ, (∀ x, x ^ p ^ (r * n) = x →
        (p : WittVector p Ω) ^ J ∣ ∑ i ∈ Finset.range (r * n), WittVector.teichmuller p (x ^ p ^ i) - t x) →
      la p E Ω ^ N ∣ ((p ^ (r * n) - 1 : ℕ) : RamifiedWittVector₂ p E Ω) ^ M * ((List.range n).map fun i => (cut Φ h).map (mp E (f i))).prod.trace -
        ct E Ω (∑ z ∈ piFinset (fun _ : Fin M => (ff p Ω (r * n)).erase 0), ∏ k, ζ k ^ t (f 0 (c k) * ∏ a, z a ^ v k a)) := by
  obtain ⟨B, hB, hA⟩ := artinHasseSplitting_holds p
  have := (dg _ d1_holds hE (ZMod p) PerfectRing.bijective_frobenius).isAdicComplete₃
  have gC := dg _ d1_holds hE Ω PerfectRing.bijective_frobenius
  have := gA.isAdicComplete₃
  have := gC.dom
  let ι : ℤ_[p] →+* RamifiedWittVector₂ p E (ZMod p) := (AdjoinRoot.of _).comp (WittVectorStructureMap p _)
  choose π p1 p2 using fun k => exists_series_eq_of_dvd_sub_one (la p E _) (fun n => ι (PowerSeries.coeff n B)) (by simp only [(isArtinHasseSeries_coeff_zero_and_coeff_one hB).1, map_one])
    (by simp only [(isArtinHasseSeries_coeff_zero_and_coeff_one hB).2, map_one]) (ζ k) ((dvd_pow_self _ (by omega)).trans (h2 k))
  have : ∀ k j, ∃ y, j < r → π k = la p E _ ^ (2 * ∑ a, v k a * p ^ j + 1) * y := fun k j => by
    by_cases hj : j < r
    · refine (((pow_dvd_pow _ ?_).trans (h2 k)).trans (p1 k)).imp fun _ h _ => h
      rw [← Finset.sum_mul, mul_assoc]
      have := Nat.mul_le_mul_left (∑ a, v k a) (Nat.pow_le_pow_right hp.out.pos hj.le)
      omega
    · simp [hj]
  choose y hy using this
  obtain ⟨Φ, hΦ, H⟩ := DworkMatrixTruncation.core (R' := RamifiedWittVector₂ p E Ω) (la p E A) (Nat.one_lt_pow (by omega : r ≠ 0) hp.out.one_lt)
    (fun N => ∏ k, ∏ j ∈ Finset.range r, ∑ m ∈ Finset.range N, C (ct E A (ι (PowerSeries.coeff m B))) *
      (C (la p E A) * (C (ct E A (y k j) * te p E (c k ^ p ^ j)) * ∏ a, X a ^ (v k a * p ^ j))) ^ m) fun N => dvd_prod_sub_prod₂ _ _ _ _ fun k _ => dvd_prod_sub_prod₂ _ _ _ _ fun j _ => by
    rw [Finset.sum_range_succ, add_sub_cancel_left, mul_pow, C_pow]
    exact (Dvd.intro _ rfl).mul_left _
  refine ⟨Φ, hΦ, fun N => (H N).imp fun h₀ H h hh _ f n hn f1 f2 t ht => ?_⟩
  have hrn := Nat.mul_pos hr hn
  have ti : Function.Injective (te p E : Ω → _) := fun a b e => gC.inj a b (by rw [e, sub_self]; exact dvd_zero _)
  have := H h hh (fun i => mp E (f i)) _ n gC.ne (fun i => ramifiedWittMap_root ..) hn _ _ ti fun m => by
    rw [← pow_mul]; exact sum_pow_finiteField_units_eq_ite hrn ((AdjoinRoot.of _ : _ →+* RamifiedWittVector₂ p E Ω).toMonoidHom.comp (WittVector.teichmuller p)) ti m
  rw [← pow_mul] at this
  refine (sub_add_sub_cancel _ _ _).subst (dvd_add this ?_)
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun z hz => ?_
  simp only [map_prod]
  rw [Finset.prod_comm]
  refine dvd_prod_sub_prod₂ _ _ _ _ fun k _ => ?_
  set x := f 0 (c k) * ∏ a, z a ^ v k a with hx
  have x1 : x ^ p ^ (r * n) = x := by
    rw [hx, mul_pow, f2, ← Finset.prod_pow]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => by rw [pow_right_comm, (mem_finiteSubfieldFinset_iff hrn).1 (Finset.mem_of_mem_erase (mem_piFinset.1 hz a))])
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_,
    pmul fun j => ∑ m ∈ Finset.range N, ct E Ω (ι (PowerSeries.coeff m B)) * (ct E Ω (π k) * te p E (x ^ p ^ j)) ^ m]
  · let q := Ideal.Quotient.mk (Ideal.span {la p E Ω ^ N})
    have q0 : ∀ w, la p E _ ^ N ∣ w → q (ct E Ω w) = 0 := fun w hw => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (by
      have := _root_.map_dvd (ct E Ω) hw
      rwa [map_pow, ramifiedWittMap_root] at this))
    let _ := (q.comp ((ct E Ω).comp ι)).toAlgebra
    have e : ∑ m ∈ Finset.range N, algebraMap ℤ_[p] _ (PowerSeries.coeff m B) * q (ct E Ω (π k)) ^ m = q (ct E Ω (ζ k)) := by
      have := q0 _ (p2 k N)
      simp only [map_sub, map_sum, map_mul, map_pow, sub_eq_zero] at this
      exact this
    have := (hA _ N).2 Ω (q.comp (AdjoinRoot.of _)) x _ J (t x) (q (ct E Ω (π k)))
      (by rw [← map_pow, ← map_pow]; exact q0 _ (pow_dvd_pow_of_dvd (((dvd_pow_self _ (by omega)).trans (h2 k)).trans (p1 k)) N))
      (by dsimp only; rw [e, ← map_pow, ← map_pow, h1, map_one, map_one]) hrn x1 (ht x x1)
      ⟨N, by have := q0 _ (pow_dvd_pow_of_dvd (la_dvd_prime hE) N); rwa [map_pow, map_pow, map_natCast, map_natCast] at this⟩
    dsimp only at this
    rw [e] at this
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, map_pow, map_prod]
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) this
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_pow, map_mul]; rfl
  · rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, eval₂Hom_C, ramifiedWittMap_constant]
    congr 2
    rw [hy k j (Finset.mem_range.1 hj), hx]
    simp only [map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', ramifiedWittMap_constant, ramifiedWittMap_root, mp_of, WittVector.map_teichmuller, f1 i, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← pow_mul, ← Finset.mul_sum, pow_add, te, mul_left_comm (p ^ (r * i))]
    ring
end PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkCharacterSumTrace
