import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.CoefficientRing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.TraceFormula
noncomputable section
open Classical MvPolynomial Fintype
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkMatrixTruncation
variable {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ}
def pr (B : ℕ → ℕ → ℕ → R) (s : Finset ℕ) : ℕ → ℕ → ℕ → R
  | 0 => B 0
  | n + 1 => fun a b => ∑ v ∈ s, pr B s n a v * B (n + 1) v b
theorem trace_prod_range_eq_sum_diag (B : ℕ → ℕ → ℕ → R) (s : Finset ℕ) (h : ∀ i, ∀ a ∉ s, ∀ b, B i a b = 0) {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) (hg : Function.Injective g)
    (hs : ∀ a ∈ s, ∃ u, g u = a) (n : ℕ) : ((List.range (n + 1)).map fun i => Matrix.of fun u w => B i (g u) (g w)).prod.trace = ∑ a ∈ s, pr B s n a a := by
  have e : ∀ f : ℕ → R, (∀ a ∉ s, f a = 0) → ∑ u, f (g u) = ∑ a ∈ s, f a := fun f hf => by
    rw [← Finset.sum_image (s := Finset.univ) (f := f) hg.injOn]
    exact (Finset.sum_subset (fun a ha => by simpa using hs a ha) fun a _ ha => hf a ha).symm
  have a : ∀ u w, ((List.range (n + 1)).map fun i => Matrix.of fun u w => B i (g u) (g w)).prod u w = pr B s n (g u) (g w) := by
    induction n with
    | zero => simp [pr]
    | succ n ih =>
      intro u w
      rw [List.prod_range_succ, Matrix.mul_apply]
      simp only [ih]
      exact e (fun v => pr B s n (g u) v * B (n + 1) v (g w)) fun v hv => by rw [h _ v hv, mul_zero]
  have b : ∀ a ∉ s, ∀ b, pr B s n a b = 0 := fun x hx => by
    clear a
    induction n with
    | zero => exact h 0 x hx
    | succ n ih => simp [pr, ih]
  simp only [Matrix.trace, Matrix.diag, a]
  exact e (fun v => pr B s n v v) fun v hv => b v hv v
theorem dvd_trace_prod_sub_trace_prod (π : R) (B B' : ℕ → ℕ → ℕ → R) (s : Finset ℕ) (h : ∀ i, ∀ a ∉ s, ∀ b, π ∣ B i a b) (h' : ∀ i a b, π ∣ B' i a b - B i a b)
    {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (g : ι → ℕ) (hg : Function.Injective g) (hs : ∀ a ∈ s, ∃ u, g u = a)
    (g' : ι' → ℕ) (hg' : Function.Injective g') (hs' : ∀ a ∈ s, ∃ u, g' u = a) {n : ℕ} (hn : 1 ≤ n) :
    π ∣ ((List.range n).map fun i => Matrix.of fun u w => B i (g u) (g w)).prod.trace - ((List.range n).map fun i => Matrix.of fun u w => B' i (g' u) (g' w)).prod.trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 := fun i a ha b => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i a ha b))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine ((trace_prod_range_eq_sum_diag _ s h0 g hg hs n).trans (trace_prod_range_eq_sum_diag _ s h0 g' hg' hs' n).symm).trans ?_
  congr 3
  ext i u w
  exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h' ..))).symm
def ent (l : R) (q : ℕ) (b : (Fin M →₀ ℕ) → R) (u w : Fin M → ℕ) : R :=
  l ^ (∑ a, u a + (2 * q - 3) * ∑ a, w a) * if ∀ a, u a ≤ q * w a then b (Finsupp.equivFunOnFinite.symm fun a => q * w a - u a) else 0
theorem scale (s : R) (P : MvPolynomial (Fin M) R) : ∃ Q : MvPolynomial (Fin M) R, (∀ d, coeff d Q = s ^ (∑ a, d a) * coeff d P) ∧ ∀ x, eval x Q = eval (fun a => s * x a) P := by
  induction P using induction_on' with
  | monomial u c =>
    refine ⟨monomial u (s ^ (∑ a, u a) * c), fun d => ?_, fun x => ?_⟩
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]; split_ifs with h <;> simp [h]
    · simp [eval_monomial, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  | add P Q a b =>
    obtain ⟨P', a, a'⟩ := a
    obtain ⟨Q', b, b'⟩ := b
    exact ⟨P' + Q', fun d => by simp [a, b, mul_add], fun x => by simp [a', b']⟩
theorem dw [IsDomain R] {l : R} (hl : l ≠ 0) {q n H : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (P : ℕ → MvPolynomial (Fin M) R) (hP : ∀ i a, (P i).degreeOf a < H)
    {α : Type} (s : Finset α) (τ : α → R) (hτ : Function.Injective τ) (hμ : ∀ m : ℕ, ∑ z ∈ s, τ z ^ m = if (q ^ n - 1) ∣ m then ((q ^ n - 1 : ℕ) : R) else 0) :
    ∑ z ∈ piFinset (fun _ : Fin M => s), ∏ i ∈ Finset.range n, eval (fun a => l ^ 2 * τ (z a) ^ q ^ i) (P i) =
      ((q ^ n - 1 : ℕ) : R) ^ M * ((List.range n).map fun i => Matrix.of fun u w : Fin M → Fin H => ent l q (coeff · (P i)) (fun a => u a) fun a => w a).prod.trace := by
  choose Q h1 h2 using fun i => scale (l ^ 2) (P i)
  have := tr_holds R M q n H Q (s.image τ) hq hn (fun m => by rw [Finset.sum_image hτ.injOn, hμ]) fun i a =>
    (degreeOf_le_iff.2 fun d hd => monomial_le_degreeOf a (CompatibilityTheory.MvPolynomial.mem_support_iff.2 fun e => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd (by rw [h1, e, mul_zero]))).trans_lt (hP i a)
  rw [piFinset_image (fun _ => τ) fun _ => s, Finset.sum_image fun x _ y _ e => funext fun a => hτ (congrFun e a)] at this
  simp only [h2] at this
  rw [this]
  congr 1
  have t := prod_range_mul_telescope (fun i => Matrix.of fun u w : Fin M → Fin H => ent l q (coeff · (P i)) (fun a => u a) fun a => w a)
    (fun i => Matrix.of fun u w : Fin M → Fin H => if ∀ a, (u a : ℕ) ≤ q * w a then (Q i).coeff (Finsupp.equivFunOnFinite.symm fun a => q * w a - u a) else 0)
    (fun _ => Matrix.diagonal fun u => l ^ (3 * ∑ a, (u a : ℕ))) (fun i => by
      ext u w
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, ent]
      split_ifs with h
      · rw [h1, mul_right_comm, ← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
        congr 2
        have : ∑ a, (q * w a - u a : ℕ) + ∑ a, (u a : ℕ) = q * ∑ a, (w a : ℕ) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (h a)
        rw [add_assoc, ← add_mul, Nat.sub_add_cancel (by omega), mul_assoc, ← this]
        simp only [Finsupp.coe_equivFunOnFinite_symm]; ring
      · simp) n
  refine Finset.sum_congr rfl fun u _ => mul_left_cancel₀ (pow_ne_zero (3 * ∑ a, (u a : ℕ)) hl) ?_
  have := congrFun (congrFun t u) u
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at this
  exact this.symm
def big (l : R) (q : ℕ) (b : (Fin M →₀ ℕ) → R) (x y : ℕ) : R :=
  if h : ∃ z : (Fin M → ℕ) × (Fin M → ℕ), Encodable.encode z.1 = x ∧ Encodable.encode z.2 = y then ent l q b h.choose.1 h.choose.2 else 0
theorem encodedMatrix_encode_eq_entry (l : R) (q : ℕ) (b : (Fin M →₀ ℕ) → R) (u w : Fin M → ℕ) : big l q b (Encodable.encode u) (Encodable.encode w) = ent l q b u w := by
  have h : ∃ z : (Fin M → ℕ) × (Fin M → ℕ), Encodable.encode z.1 = Encodable.encode u ∧ Encodable.encode z.2 = Encodable.encode w := ⟨(u, w), rfl, rfl⟩
  rw [big, dif_pos h, Encodable.encode_injective h.choose_spec.1, Encodable.encode_injective h.choose_spec.2]
theorem big_dvd (l : R) {q : ℕ} (hq : 2 ≤ q) (b : (Fin M →₀ ℕ) → R) (c x y : ℕ) (h : x ∉ (piFinset fun _ : Fin M => Finset.range c).image Encodable.encode) :
    l ^ c ∣ big l q b x y ∧ l ^ c ∣ big l q b y x := by
  have : ∀ u : Fin M → ℕ, Encodable.encode u = x → c ≤ ∑ a, u a := fun u e => not_lt.1 fun hc => h (Finset.mem_image.2 ⟨u, mem_piFinset.2 fun a =>
    Finset.mem_range.2 ((Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_lt hc), e⟩)
  unfold big
  constructor <;> split_ifs with g
  exacts [(pow_dvd_pow _ ((this _ g.choose_spec.1).trans le_self_add)).mul_right _, dvd_zero _,
    (pow_dvd_pow _ (((this _ g.choose_spec.2).trans (Nat.le_mul_of_pos_left _ (by omega))).trans le_add_self)).mul_right _, dvd_zero _]
theorem big_sub (F : R →+* R') (π : R') (l : R) (q : ℕ) (b : (Fin M →₀ ℕ) → R) (b' : (Fin M →₀ ℕ) → R') (h : ∀ d, π ∣ b' d - F (b d)) (x y : ℕ) :
    π ∣ big (F l) q b' x y - F (big l q b x y) := by
  unfold big ent
  split_ifs
  · rw [map_mul, map_pow, ← mul_sub]; exact (h _).mul_left _
  · simp
  · simp
theorem core (l : R) [IsAdicComplete (Ideal.span {l}) R] {q : ℕ} (hq : 2 ≤ q) (P : ℕ → MvPolynomial (Fin M) R) (hP : ∀ c, C (l ^ c) ∣ P (c + 1) - P c) :
    ∃ Φ, Dec l Φ ∧ ∀ c, ∃ h₀, ∀ h, h₀ ≤ h → ∀ [DecidableEq (Fin h)] [IsDomain R'] (F : ℕ → R →+* R') (l' : R') (n : ℕ), l' ≠ 0 → (∀ i, F i l = l') → 1 ≤ n →
      ∀ {α : Type} (s : Finset α) (τ : α → R'), Function.Injective τ → (∀ m : ℕ, ∑ z ∈ s, τ z ^ m = if (q ^ n - 1) ∣ m then ((q ^ n - 1 : ℕ) : R') else 0) →
      l' ^ c ∣ ((q ^ n - 1 : ℕ) : R') ^ M * ((List.range n).map fun i => (cut Φ h).map (F i)).prod.trace -
        ∑ z ∈ piFinset (fun _ : Fin M => s), ∏ i ∈ Finset.range n, eval₂Hom (F i) (fun a => l' ^ 2 * τ (z a) ^ q ^ i) (P c) := by
  choose b hb using fun d => exists_adic_limit_of_pow_dvd_sub l (fun c => coeff d (P c)) fun c => by simpa using (CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff _ _).1 (hP c) d
  choose H hH using fun c => ((piFinset fun _ : Fin M => Finset.range c).image Encodable.encode).exists_nat_subset_range
  refine ⟨big l q b, fun c => ⟨H c, fun u hu w => big_dvd l hq b c u w fun h => (Finset.mem_range.1 (hH c h)).not_ge hu⟩,
    fun c => ⟨H c, fun h hh _ _ F l' n h0 h1 hn α s τ hτ hμ => ?_⟩⟩
  have := dw (H := (P c).totalDegree + 1 + c) h0 hq hn (fun i => map (F i) (P c)) (fun i a => by
    have := (degreeOf_le_iff.2 fun d hd => monomial_le_degreeOf a (support_map_subset (F i) (P c) hd)).trans (degreeOf_le_totalDegree _ a)
    omega) s τ hτ hμ
  simp only [eval_map, ← encodedMatrix_encode_eq_entry] at this
  simp only [coe_eval₂Hom]
  rw [this, ← mul_sub]
  have m : ∀ i x, l ^ c ∣ x → l' ^ c ∣ F i x := fun i x hx => by rw [← h1 i, ← map_pow]; exact _root_.map_dvd _ hx
  refine Dvd.dvd.mul_left (dvd_trace_prod_sub_trace_prod (l' ^ c) (fun i x y => F i (big l q b x y)) (fun i => big l' q (coeff · (map (F i) (P c)))) _ (fun i x hx y => m _ _ (big_dvd l hq b c x y hx).1)
    (fun i x y => ?_) Fin.val Fin.val_injective (fun x hx => ⟨⟨x, (Finset.mem_range.1 (hH c hx)).trans_le hh⟩, rfl⟩)
    (fun u : Fin M → Fin _ => Encodable.encode fun a => (u a : ℕ)) (fun u w e => funext fun a => Fin.ext (congrFun (Encodable.encode_injective e) a)) (fun x hx => ?_) hn) _
  · have := big_sub (F i) (l' ^ c) l q b (coeff · (map (F i) (P c))) (fun d => by rw [CompatibilityTheory.MvPolynomial.coeff_map, ← map_sub]; exact m _ _ (hb d c)) x y
    rwa [h1] at this
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨fun a => ⟨u a, by have := Finset.mem_range.1 (mem_piFinset.1 hu a); omega⟩, rfl⟩
end PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkMatrixTruncation
