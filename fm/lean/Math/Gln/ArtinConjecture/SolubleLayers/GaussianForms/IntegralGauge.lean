import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms
namespace ArtinSoluble.Lin
open Matrix Filter
set_option linter.unusedSectionVars false
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {ι m n σ : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem eventually_val {τ : σ → K} (h1 : ∀ i, v (τ i) ≤ 1) (h : Pairwise fun i j => v (τ i - τ j) = 1) (a b : K) :
    ∀ᶠ i in cofinite, v a ≤ v (a + τ i * b) ∧ v b ≤ v (a + τ i * b) := by
  have : ∀ᶠ i in cofinite, v b ≤ v (a + τ i * b) := Set.Subsingleton.finite fun i hi j hj => by
    by_contra e
    have := v.map_sub_lt (not_le.1 hi) (not_le.1 hj)
    rw [add_sub_add_left_eq_sub, ← sub_mul, map_mul, h e, one_mul] at this
    exact this.false
  refine this.mono fun i hi => ⟨?_, hi⟩
  simpa using v.map_sub_le (x := a + τ i * b) (y := τ i * b) le_rfl (by rw [map_mul]; exact (mul_le_of_le_one_left' (h1 i)).trans hi)

theorem exists_between {α β : Type} (A : Finset α) (B : Finset β) (f : α → K) (g : β → K) (h : ∀ a ∈ A, ∀ b ∈ B, v (f a * g b) ≤ 1) :
    ∃ d : K, d ≠ 0 ∧ (∀ a ∈ A, v (f a / d) ≤ 1) ∧ ∀ b ∈ B, v (d * g b) ≤ 1 := by
  have mx : ∀ {α : Type} (A : Finset α) (f : α → K), (∀ a ∈ A, f a = 0) ∨ ∃ a ∈ A, f a ≠ 0 ∧ ∀ b ∈ A, v (f b / f a) ≤ 1 := by
    intro α A f
    refine or_iff_not_imp_left.2 fun e => ?_
    push Not at e; obtain ⟨c, hc, e⟩ := e
    obtain ⟨a, ha, H⟩ := A.exists_max_image (fun a => v (f a)) ⟨c, hc⟩
    exact ⟨a, ha, fun z => e (by simpa [z] using H c hc), fun b hb => by rw [map_div₀]; exact div_le_one_of_le₀ (H b hb) zero_le⟩
  rcases mx A f with z | ⟨a, ha, e, H⟩
  · rcases mx B g with z' | ⟨b, hb, e, H⟩
    · exact ⟨1, one_ne_zero, fun a ha => by simp [z a ha], fun a ha => by simp [z' a ha]⟩
    · exact ⟨(g b)⁻¹, inv_ne_zero e, fun a ha => by simp [z a ha], fun a ha => by rw [inv_mul_eq_div]; exact H a ha⟩
  · exact ⟨f a, e, H, h a ha⟩

theorem det_one_add_single (G : Matrix n m K) (i : m) (j : n) (t : K) : (1 + single i j t * G).det = 1 + t * G j i := by
  rw [show single i j t = t • single i j (1 : K) by simp, single_eq_single_vecMulVec_single, ← smul_vecMulVec, vecMulVec_mul,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp

theorem exists_gauge [Fintype ι] [Infinite σ] {τ : σ → K} (h1 : ∀ i, v (τ i) ≤ 1) (hτ : Pairwise fun i j => v (τ i - τ j) = 1)
    (A : Subring K) (hA : ∀ i, τ i ∈ A) (r : m → ι) (s : n → ι) (G : Matrix n m K)
    (hG : ∀ w, Blk r s w → (∀ i j, w i j ∈ A) → v (1 + w * G).det ≤ 1) :
    ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ ∀ a b, v (d (s a) * G a b / d (r b)) ≤ 1 := by
  classical
  let Good := fun G : Matrix n m K => ∀ w, Blk r s w → (∀ i j, w i j ∈ A) → v (1 + w * G).det ≤ 1
  have bl : ∀ {i j} (t : K), r i = s j → Blk r s (single i j t) := fun t h a b e => by
    rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact e h
  have me : ∀ (i : m) (j : n) {t}, t ∈ A → ∀ a b, single i j t a b ∈ A := fun i j t h a b => by
    rw [Matrix.single_apply]; split_ifs; exacts [h, A.zero_mem]
  have dg : ∀ G, Good G → ∀ i j, r i = s j → v (G j i) ≤ 1 := fun G h i j e => by
    simpa [det_one_add_single] using v.map_sub_le (h _ (bl 1 e) (me i j A.one_mem)) v.map_one.le
  have step : ∀ G, Good G → ∀ i j, r i = s j → ∃ G', Good G' ∧ ∀ a b, v (G a b) ≤ v (G' a b) ∧ v (G a i * G j b) ≤ v (G' a b) := by
    intro G h i j e
    obtain ⟨k, ⟨u, -⟩, H⟩ := ((eventually_val v h1 hτ 1 (G j i)).and (eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_val v h1 hτ (G a b) (G a b * G j i - G a i * G j b))).exists
    have u : v (1 + τ k * G j i) = 1 := le_antisymm (v.map_add_le v.map_one.le (by rw [map_mul]; exact mul_le_one' (h1 k) (dg G h i j e))) (by simpa using u)
    have u0 : 1 + τ k * G j i ≠ 0 := fun z => by simp [z] at u
    let G' : Matrix n m K := of fun a b => (G a b + τ k * (G a b * G j i - G a i * G j b)) / (1 + τ k * G j i)
    have : G' * (1 + single i j (τ k) * G) = G := by
      rw [Matrix.mul_add, Matrix.mul_one]; ext a b
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and, G']; field_simp; ring
    refine ⟨G', fun w b hw => ?_, fun a b => ?_⟩
    · have p := h _ ((bl (τ k) e).add b) fun a b => A.add_mem (me i j (hA k) a b) (hw a b)
      rwa [show 1 + (single i j (τ k) + w) * G = (1 + w * G') * (1 + single i j (τ k) * G) by
        rw [add_mul (1 : Matrix m m K), Matrix.mul_assoc, this, one_mul, Matrix.add_mul, add_assoc], det_mul, map_mul, det_one_add_single, u, mul_one] at p
    · simp only [G', of_apply, map_div₀, u, div_one]
      refine ⟨(H a b).1, ?_⟩
      simpa only [sub_sub_cancel] using v.map_sub_le (x := G a b * G j i)
        (by rw [map_mul]; exact (mul_le_of_le_one_right' (dg G h i j e)).trans (H a b).1) (H a b).2
  have sq : ∀ G, Good G → ∀ S : Finset (m × n), ∃ G', Good G' ∧ ∀ a b, v (G a b) ≤ v (G' a b) ∧
      ∀ x ∈ S, r x.1 = s x.2 → v (G a x.1 * G x.2 b) ≤ v (G' a b) := by
    intro G h S
    induction S using Finset.induction with
    | empty => exact ⟨G, h, by simp⟩
    | insert x S _ ih =>
      obtain ⟨G', h', H⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases e : r x.1 = s x.2
      · obtain ⟨G'', h'', H'⟩ := step G' h' _ _ e
        exact ⟨G'', h'', fun a b => ⟨(H a b).1.trans (H' a b).1, fun _ => le_trans (by rw [map_mul, map_mul]; exact mul_le_mul' (H _ _).1 (H _ _).1) (H' a b).2,
          fun y hy e => ((H a b).2 y hy e).trans (H' a b).1⟩⟩
      · exact ⟨G', h', fun a b => ⟨(H a b).1, fun h => (e h).elim, (H a b).2⟩⟩
  suffices ∀ (S : Finset ι) G, Good G → ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ ∀ a b, s a ∈ S → r b ∈ S → v (d (s a) * G a b / d (r b)) ≤ 1 by
    simpa only [Finset.mem_univ, true_imp_iff] using this .univ G hG
  intro S
  induction S using Finset.induction with
  | empty => exact fun _ _ => ⟨1, by simp⟩
  | insert z S hz ih =>
    intro G h
    obtain ⟨G', h', H⟩ := sq G h .univ
    obtain ⟨d, d0, hd⟩ := ih G' h'
    have mono : ∀ a b x, s a ∈ S → r b ∈ S → v x ≤ v (G' a b) → v (d (s a) * x / d (r b)) ≤ 1 := fun a b x ha hb e =>
      le_trans (by simp only [div_eq_mul_inv, map_mul]; gcongr) (hd a b ha hb)
    obtain ⟨e, e0, e1, e2⟩ := exists_between v {x : n × m | s x.1 ∈ S ∧ r x.2 = z} {x : n × m | s x.1 = z ∧ r x.2 ∈ S}
      (fun x => d (s x.1) * G x.1 x.2) (fun x => G x.1 x.2 / d (r x.2)) (by
        rintro ⟨a, i⟩ ha ⟨j, b⟩ hb
        simp only [Finset.mem_filter_univ] at ha hb
        convert mono a b _ ha.1 hb.2 ((H a b).2 (i, j) (by simp) (ha.2.trans hb.1.symm)) using 2; ring)
    have ne : ∀ {i}, i ∈ S → i ≠ z := fun h e => hz (e ▸ h)
    refine ⟨fun i => if i = z then e else d i, fun i => by dsimp only; split_ifs; exacts [e0, d0 i], fun a b ha hb => ?_⟩
    dsimp only
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · rw [if_pos ha, if_pos hb, mul_div_cancel_left₀ _ e0]; exact dg G h _ _ (hb.trans ha.symm)
    · rw [if_pos ha, if_neg (ne hb), mul_div_assoc]; exact e2 (a, b) (by simp [ha, hb])
    · rw [if_neg (ne ha), if_pos hb]; exact e1 (a, b) (by simp [ha, hb])
    · rw [if_neg (ne ha), if_neg (ne hb)]; exact mono a b _ ha hb (H a b).1

theorem exists_center {R : Type} [CommRing R] (f : R →+* K) (P : Ideal R) [P.IsPrime] (h : ∀ x, f x = 0 → x ∈ P) :
    ∃ (O : ValuationSubring K) (g : R →+* O), (∀ x, (g x : K) = f x) ∧ ∀ x, IsUnit (g x) ↔ x ∉ P := by
  let f' : Localization.AtPrime P →+* K := IsLocalization.lift (M := P.primeCompl) (g := f) fun y => Ne.isUnit fun e => y.2 (h _ e)
  obtain ⟨O, hO, _⟩ := IsLocalRing.exists_factor_valuationRing f'
  exact ⟨O, (f'.codRestrict O.toSubring hO).comp (algebraMap _ _), fun x => IsLocalization.lift_eq _ _, fun x =>
    (isUnit_map_iff (f'.codRestrict O.toSubring hO) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P x)⟩

end ArtinSoluble.Lin
