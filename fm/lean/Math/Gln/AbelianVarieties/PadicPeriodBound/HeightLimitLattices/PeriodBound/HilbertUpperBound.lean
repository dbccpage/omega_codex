import Mathlib

open Cardinal Pointwise

namespace HeightLimitLattices.Hi

section
variable (K : Type) {E : Type} [Field K] [Field E] [Algebra K E]

def lmP5_box {J : Type} [Fintype J] (y : J → E) (m : ℕ) : Set E :=
  {z | ∃ e : J → ℕ, (∀ j, e j ≤ m) ∧ z = ∏ j, y j ^ e j}

lemma lmP5_box_mul {J : Type} [Fintype J] (y : J → E) (m m' : ℕ) :
    Submodule.span K (lmP5_box y m) * Submodule.span K (lmP5_box y m') ≤
      Submodule.span K (lmP5_box y (m + m')) := by
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨e', he', rfl⟩, rfl⟩
  exact ⟨e + e', fun j => Nat.add_le_add (he j) (he' j), by simp [pow_add, Finset.prod_mul_distrib]⟩

lemma lmP5_box_mono {J : Type} [Fintype J] (y : J → E) {m m' : ℕ} (h : m ≤ m') :
    Submodule.span K (lmP5_box y m) ≤ Submodule.span K (lmP5_box y m') :=
  Submodule.span_mono fun _ ⟨e, he, hz⟩ => ⟨e, fun j => (he j).trans h, hz⟩

lemma lmP5_one_mem {J : Type} [Fintype J] (y : J → E) (m : ℕ) :
    (1 : E) ∈ Submodule.span K (lmP5_box y m) :=
  Submodule.subset_span ⟨0, fun _ => Nat.zero_le _, by simp⟩

lemma lmP5_gen_mem {J : Type} [Fintype J] [DecidableEq J] (y : J → E) (j : J) :
    y j ∈ Submodule.span K (lmP5_box y 1) := by
  refine Submodule.subset_span ⟨Pi.single j 1, fun k => ?_, ?_⟩
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  · rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_apply, hk]
    · simp

lemma lmP5_adjoin_mem {J : Type} [Fintype J] [DecidableEq J] (y : J → E) {r : E}
    (hr : r ∈ Algebra.adjoin K (Set.range y)) : ∃ m, r ∈ Submodule.span K (lmP5_box y m) := by
  induction hr using Algebra.adjoin_induction with
  | mem z hz => obtain ⟨j, rfl⟩ := hz; exact ⟨1, lmP5_gen_mem K y j⟩
  | algebraMap c =>
    exact ⟨0, by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (lmP5_one_mem K y 0)⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha; obtain ⟨m', hm'⟩ := hb
    exact ⟨max m m', add_mem (lmP5_box_mono K y (le_max_left _ _) hm) (lmP5_box_mono K y (le_max_right _ _) hm')⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha; obtain ⟨m', hm'⟩ := hb
    exact ⟨m + m', lmP5_box_mul K y m m' (Submodule.mul_mem_mul hm hm')⟩

lemma lmP5_bound {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] (y : J → E) (f : T → E)
    (hf : ∀ t, f t ∈ Algebra.adjoin K (Set.range y)) :
    ∃ M, ∀ t, f t ∈ Submodule.span K (lmP5_box y M) := by
  choose m hm using fun t => lmP5_adjoin_mem K y (hf t)
  exact ⟨∑ t, m t, fun t => lmP5_box_mono K y
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)) (hm t)⟩

lemma lmP5_box_le {J : Type} [Fintype J] (y : J → E) (m : ℕ) (G : Finset E) :
    ∃ F : Finset E, F.card ≤ (m + 1) ^ Fintype.card J * G.card ∧
      Submodule.span K (lmP5_box y m) * Submodule.span K (G : Set E) ≤ Submodule.span K (F : Set E) := by
  classical
  let Bx : Finset E := (Fintype.piFinset fun _ : J => Finset.range (m + 1)).image (fun e => ∏ j, y j ^ e j)
  refine ⟨Bx * G, ?_, ?_⟩
  · refine Finset.card_mul_le.trans (Nat.mul_le_mul_right _ ?_)
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_piFinset]
  · rw [Finset.coe_mul, ← Submodule.span_mul_span]
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl
    rintro _ ⟨e, he, rfl⟩
    simp only [Bx, Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨e, fun j => Nat.lt_succ_of_le (he j), rfl⟩

lemma lmP5_prod_span {T : Type} [DecidableEq E] (s : Finset T) (G : T → Finset E) :
    ∏ t ∈ s, Submodule.span K (G t : Set E) = Submodule.span K ((∏ t ∈ s, G t : Finset E) : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.coe_one, Submodule.one_eq_span, Set.singleton_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Submodule.span_mul_span, Finset.coe_mul]

lemma lmP5_one_mem_prod {T : Type} (s : Finset T) (V : T → Submodule K E) (h : ∀ t, (1 : E) ∈ V t) :
    (1 : E) ∈ ∏ t ∈ s, V t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Submodule.one_le.mp le_rfl
  | insert a s ha ih => rw [Finset.prod_insert ha]; simpa using Submodule.mul_mem_mul (h a) ih

end

theorem hilb_le {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I] (x : I → E) (t : ℕ)
    (h : Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ t) : ∃ C : ℕ, ∀ δ : ℕ,
    Module.finrank K (Submodule.span K {y | ∃ d : I → ℕ, ∑ i, d i ≤ δ ∧ y = ∏ i, x i ^ d i}) ≤ C * (δ + 1) ^ t := by
  classical
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image
    (Finset.univ.powerset.filter fun J : Finset I => AlgebraicIndepOn K x (J : Set I)) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
      haveI : IsEmpty ((∅ : Finset I) : Set I) := ⟨fun a => by simpa using a.2⟩
      exact algebraicIndependent_empty_type⟩⟩
  have hJgood : AlgebraicIndepOn K x (J : Set I) := (Finset.mem_filter.mp hJmem).2
  set R := Algebra.adjoin K (x '' (J : Set I)) with hR
  have halg : ∀ i, IsAlgebraic R (x i) := by
    intro i
    by_cases hi : i ∈ J
    · have hmem : x i ∈ R := Algebra.subset_adjoin ⟨i, hi, rfl⟩
      exact isAlgebraic_algebraMap (⟨x i, hmem⟩ : R)
    · have hnot : ¬ AlgebraicIndepOn K x ((insert i J : Finset I) : Set I) := by
        intro hg
        have := hJmax (insert i J)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hg⟩)
        rw [Finset.card_insert_of_notMem hi] at this
        omega
      rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi)] at hnot
      have : ¬ Transcendental R (x i) := fun htr => hnot ⟨hJgood, htr⟩
      simpa [Transcendental] using this
  have hcard : J.card ≤ t := by
    let z : ↥(J : Set I) → IntermediateField.adjoin K (Set.range x) :=
      fun j => ⟨x j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have hz : AlgebraicIndependent K z :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin K (Set.range x)).val hJgood
    have h2 := hz.cardinalMk_le_trdeg.trans h
    simpa using h2
  choose a ha0 hai using fun i => (halg i).exists_integral_multiple
  let z : I → E := fun i => (a i : E) * x i
  have hzi : ∀ i, IsIntegral R (z i) := by
    intro i
    have e : a i • x i = z i := by rw [Algebra.smul_def]; rfl
    exact e ▸ hai i
  choose P hPm hPz using fun i =>
    (hzi i : ∃ p : Polynomial R, p.Monic ∧ Polynomial.eval₂ (algebraMap R E) (z i) p = 0)
  have hrel : ∀ i, z i * z i ^ (P i).natDegree =
      - ∑ g ∈ Finset.range (P i).natDegree, algebraMap R E ((P i).coeff g) * z i ^ (g + 1) := by
    intro i
    have h0 := hPz i
    rw [(hPm i).as_sum] at h0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at h0
    have h1 := congrArg (fun w => z i * w) h0
    simp only [mul_add, mul_zero, Finset.mul_sum] at h1
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ h1
    congr 1
    apply Finset.sum_congr rfl; intro g _; ring
  let yJ : J → E := fun j => x j
  have hRange : x '' (J : Set I) = Set.range yJ :=
    Set.ext fun e => ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨⟨i, hi⟩, he⟩ => ⟨i, hi, he⟩⟩
  have hRmem : ∀ r : R, (r : E) ∈ Algebra.adjoin K (Set.range yJ) := by
    intro r; rw [← hRange]; exact r.2
  let W : ℕ → Submodule K E := fun m => Submodule.span K (lmP5_box yJ m)
  have hWmono : ∀ {m m' : ℕ}, m ≤ m' → W m ≤ W m' := fun hm => lmP5_box_mono K yJ hm
  let aR : R := ∏ j, a j
  let bR : I → R := fun i => ∏ j ∈ Finset.univ.erase i, a j
  have hab : ∀ i, (aR : E) = (a i : E) * (bR i : E) := by
    intro i
    show ((∏ j, a j : R) : E) = _
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
    rfl
  obtain ⟨M1, hM1⟩ := lmP5_bound K yJ
    (fun g : (Σ i, Fin (P i).natDegree) => ((P g.1).coeff g.2 : E)) (fun g => hRmem _)
  obtain ⟨M2, hM2⟩ := lmP5_bound K yJ (fun i : I => (bR i : E)) (fun i => hRmem _)
  obtain ⟨M3, hM3⟩ := lmP5_bound K yJ (fun _ : Unit => (aR : E)) (fun _ => hRmem _)
  obtain ⟨M, hM1', hM2', hM3'⟩ : ∃ M, M1 ≤ M ∧ M2 ≤ M ∧ M3 ≤ M :=
    ⟨M1 + M2 + M3, by omega, by omega, by omega⟩
  have hc : ∀ i (g : ℕ), g < (P i).natDegree → algebraMap R E ((P i).coeff g) ∈ W M :=
    fun i g hg => hWmono hM1' (hM1 ⟨i, ⟨g, hg⟩⟩)
  have hb : ∀ i, (bR i : E) ∈ W M := fun i => hWmono hM2' (hM2 i)
  have haM : (aR : E) ∈ W M := hWmono hM3' (hM3 ())
  let Gi : I → Finset E := fun i => (Finset.range ((P i).natDegree + 1)).image (fun f => z i ^ f)
  let Ui : I → Submodule K E := fun i => Submodule.span K (Gi i : Set E)
  let U : Submodule K E := ∏ i, Ui i
  have hZ : ∀ i, ∀ u ∈ Ui i, z i * u ∈ W M * Ui i := by
    intro i u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      simp only [Gi, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hw
      obtain ⟨f, hf, rfl⟩ := hw
      rcases Nat.lt_or_ge f (P i).natDegree with hlt | hge
      · have hmem : z i * z i ^ f ∈ Ui i := Submodule.subset_span (by
          simp only [Gi, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          exact ⟨f + 1, by omega, by ring⟩)
        simpa using Submodule.mul_mem_mul (lmP5_one_mem K yJ M) hmem
      · have hfe : f = (P i).natDegree := by omega
        rw [hfe, hrel i]
        refine neg_mem (Submodule.sum_mem _ fun g hg => ?_)
        have hg' := Finset.mem_range.mp hg
        refine Submodule.mul_mem_mul (hc i g hg') (Submodule.subset_span ?_)
        simp only [Gi, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        exact ⟨g + 1, by omega, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  have hZU : ∀ i, ∀ u ∈ U, z i * u ∈ W M * U := by
    intro i u hu
    have hsplit : U = Ui i * ∏ j ∈ Finset.univ.erase i, Ui j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit] at hu ⊢
    refine Submodule.mul_induction_on hu (fun p hp q hq => ?_) (fun u v hu hv => ?_)
    · rw [← mul_assoc (z i) p q, ← mul_assoc (W M) (Ui i)]
      exact Submodule.mul_mem_mul (hZ i p hp) hq
    · rw [mul_add]; exact add_mem hu hv
  have hWF : ∀ (m m' : ℕ) (p f : E), p ∈ W m → f ∈ W m' * U → p * f ∈ W (m + m') * U := by
    intro m m' p f hp hf
    have := Submodule.mul_mem_mul hp hf
    rw [← mul_assoc] at this
    exact mul_le_mul' (lmP5_box_mul K yJ m m') le_rfl this
  have hzF : ∀ i m f, f ∈ W m * U → z i * f ∈ W (m + M) * U := by
    intro i m f hf
    refine Submodule.mul_induction_on hf (fun p hp u hu => ?_) (fun u v hu hv => ?_)
    · rw [show z i * (p * u) = p * (z i * u) by ring]
      exact hWF m M p _ hp (hZU i u hu)
    · rw [mul_add]; exact add_mem hu hv
  have hG : ∀ i m f, f ∈ W m * U → (aR : E) * x i * f ∈ W (m + 2 * M) * U := by
    intro i m f hf
    have e1 : (aR : E) * x i * f = (bR i : E) * (z i * f) := by rw [hab i]; simp only [z]; ring
    rw [e1]
    have := hWF M (m + M) _ _ (hb i) (hzF i m f hf)
    rwa [show M + (m + M) = m + 2 * M by ring] at this
  have hG0 : ∀ m f, f ∈ W m * U → (aR : E) * f ∈ W (m + 2 * M) * U := by
    intro m f hf
    have := hWF M m _ _ haM hf
    exact (mul_le_mul' (hWmono (show M + m ≤ m + 2 * M by omega)) (le_refl U)) this
  have hGk : ∀ i (k m : ℕ) (f : E), f ∈ W m * U → ((aR : E) * x i) ^ k * f ∈ W (m + 2 * M * k) * U := by
    intro i k
    induction k with
    | zero => intro m f hf; simpa using hf
    | succ k ih =>
      intro m f hf
      rw [pow_succ', mul_assoc ((aR : E) * x i)]
      have := hG i _ _ (ih m f hf)
      rwa [show m + 2 * M * k + 2 * M = m + 2 * M * (k + 1) by ring] at this
  have hGk0 : ∀ (k m : ℕ) (f : E), f ∈ W m * U → (aR : E) ^ k * f ∈ W (m + 2 * M * k) * U := by
    intro k
    induction k with
    | zero => intro m f hf; simpa using hf
    | succ k ih =>
      intro m f hf
      rw [pow_succ', mul_assoc (aR : E)]
      have := hG0 _ _ (ih m f hf)
      rwa [show m + 2 * M * k + 2 * M = m + 2 * M * (k + 1) by ring] at this
  have hU1 : (1 : E) ∈ U := lmP5_one_mem_prod K _ Ui (fun i => Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), pow_zero _⟩)))
  have hmon : ∀ (d : I → ℕ) (s : Finset I),
      (∏ i ∈ s, ((aR : E) * x i) ^ d i) ∈ W (2 * M * ∑ i ∈ s, d i) * U := by
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using Submodule.mul_mem_mul (lmP5_one_mem K yJ 0) hU1
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      have := hGk j (d j) _ _ ih
      rwa [show 2 * M * ∑ i ∈ s, d i + 2 * M * d j = 2 * M * (d j + ∑ i ∈ s, d i) by ring] at this
  have hfinal : ∀ (δ : ℕ) (d : I → ℕ), ∑ i, d i ≤ δ →
      (aR : E) ^ δ * ∏ i, x i ^ d i ∈ W (2 * M * δ) * U := by
    intro δ d hd
    have e : (aR : E) ^ δ * ∏ i, x i ^ d i =
        (aR : E) ^ (δ - ∑ i, d i) * ∏ i, ((aR : E) * x i) ^ d i := by
      symm
      rw [Finset.prod_congr rfl (fun i _ => mul_pow (aR : E) (x i) (d i)), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    rw [e]
    have := hGk0 (δ - ∑ i, d i) _ _ (hmon d Finset.univ)
    refine (mul_le_mul' (hWmono ?_) le_rfl) this
    have h3 : ∑ i, d i + (δ - ∑ i, d i) = δ := by omega
    rw [← mul_add, h3]
  have haR : (aR : E) ≠ 0 := by
    intro h0
    have : aR = 0 := Subtype.ext h0
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => ha0 j) this
  let G : Finset E := ∏ i, Gi i
  have hUG : U = Submodule.span K (G : Set E) := lmP5_prod_span K Finset.univ Gi
  obtain ⟨M4, hM4⟩ : ∃ M4, M4 = 2 * M := ⟨_, rfl⟩
  refine ⟨(2 * M + 1) ^ t * G.card, fun δ => ?_⟩
  obtain ⟨F, hFc, hF⟩ := lmP5_box_le K yJ (2 * M * δ) G
  let f := LinearMap.mulLeft K ((aR : E) ^ δ)
  have hf : Function.Injective f := fun u v huv => mul_left_cancel₀ (pow_ne_zero _ haR) huv
  have hmap : (Submodule.span K {y | ∃ d : I → ℕ, ∑ i, d i ≤ δ ∧ y = ∏ i, x i ^ d i}).map f ≤
      Submodule.span K (F : Set E) := by
    refine le_trans ?_ (hUG ▸ hF)
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨y, ⟨d, hd, rfl⟩, rfl⟩
    exact hfinal δ d hd
  have h1 : (2 * M * δ + 1) ^ Fintype.card J ≤ (2 * M * δ + 1) ^ t :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [Fintype.card_coe]; exact hcard)
  have h2 : (2 * M * δ + 1) ^ t ≤ ((2 * M + 1) * (δ + 1)) ^ t := Nat.pow_le_pow_left (by nlinarith) t
  rw [mul_pow] at h2
  calc Module.finrank K (Submodule.span K {y | ∃ d : I → ℕ, ∑ i, d i ≤ δ ∧ y = ∏ i, x i ^ d i})
      = Module.finrank K ((Submodule.span K {y | ∃ d : I → ℕ, ∑ i, d i ≤ δ ∧ y = ∏ i, x i ^ d i}).map f) :=
        (Submodule.equivMapOfInjective f hf _).finrank_eq
    _ ≤ Module.finrank K (Submodule.span K (F : Set E)) := Submodule.finrank_mono hmap
    _ ≤ F.card := finrank_span_finset_le_card F
    _ ≤ (2 * M * δ + 1) ^ Fintype.card J * G.card := hFc
    _ ≤ (2 * M + 1) ^ t * (δ + 1) ^ t * G.card := Nat.mul_le_mul_right _ (h1.trans h2)
    _ = (2 * M + 1) ^ t * G.card * (δ + 1) ^ t := by ring

end HeightLimitLattices.Hi
