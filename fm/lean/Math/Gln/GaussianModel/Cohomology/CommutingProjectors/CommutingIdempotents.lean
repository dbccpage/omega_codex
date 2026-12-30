import Gln.GaussianModel.Cohomology.CommutingProjectors.CommutingIdempotents02
noncomputable section
namespace GaussianCohomology.Spin
open Set Function MeasureTheory GaussianFoundations.Laurent Submodule
variable {R : Type} [OpField R] {ι κ Ω : Type} [MeasurableSpace Ω] {T : ι → R} {Z : R}

structure Splits (P : Label R Ω) (A : ι → Set Ω) (T : ι → R) : Prop where
  meas (i) : MeasurableSet (A i)
  commute (i j) : Commute (T i) (T j)
  mul (i) : T i * P (A i) = T i
  dvd {l : List ι} : l.Nodup → ∃ y, y * (l.map T).prod = P {ω | ∀ i ∈ l, ω ∈ A i}

def Splittable (T : ι → R) : Prop := ∀ Z, Z * Z = Z → (∀ i, Commute Z (T i)) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Label R Ω) (A : ι → Set Ω), Splits P A T ∧ ∃ B, MeasurableSet B ∧ P B = Z

private theorem span_mul {U : Ideal R} {a x : R} {f : κ → R} {s} (m : x ∈ span R (f '' s)) (h : ∀ i ∈ s, f i * a ∈ U) : x * a ∈ U :=
  span_le (p := comap (.mulRight R a) U).2 (image_subset_iff.2 h) m

private theorem exists_quasi {x : R} (i : Z * Z = Z) (c : Commute Z x) : ∃ q, x * q * x = x ∧ Commute Z q := by
  obtain ⟨q, e⟩ := OpField.regular x
  have h {Z} (c : Commute Z x) : x * (Z * q * Z) * x = Z * Z * x := by
    rw [mul_assoc Z Z, c.eq]; conv_rhs => rw [← e]
    simp only [mul_assoc, c.left_comm, c.eq]
  refine ⟨Z * q * Z + (1 - Z) * q * (1 - Z), ?_, ?_⟩
  · rw [mul_add, add_mul, h c, h (.sub_left (.one_left _) c)]; simp [mul_sub, sub_mul, i]
  · simp [commute_iff_eq, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, i, mul_assoc _ Z Z]

private theorem exists_unit (iZ : Z * Z = Z) (cZ : ∀ i, Commute Z (T i)) (s : Finset ι) :
    ∃ u ∈ span R (T '' s), Commute Z (1 - u) ∧ ∀ t ∈ s, T t * (1 - u) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert t s _ h =>
    obtain ⟨u, m, c, h⟩ := h
    obtain ⟨q, e, d⟩ := exists_quasi iZ ((cZ t).mul_right c)
    replace m := span_mono (image_mono (Finset.coe_subset.2 (s.subset_insert t))) m
    refine ⟨u + (1 - u) * q * (T t * (1 - u)), add_mem m (Ideal.mul_mem_left _ _ ?_),
      sub_sub (1 : R) u _ ▸ c.sub_right ((c.mul_right d).mul_right ((cZ t).mul_right c)), fun i k => ?_⟩
    · rw [mul_one_sub]; exact sub_mem (subset_span ⟨t, by simp, rfl⟩) (Ideal.mul_mem_left _ _ m)
    · rw [← sub_sub, mul_sub, ← mul_assoc, ← mul_assoc _ (1 - u)]
      rcases Finset.mem_insert.1 k with rfl | k <;> simp [*]

private theorem exists_cells [Fintype ι] [DecidableEq ι] (iZ : Z * Z = Z) (cZ : ∀ i, Commute Z (T i))
    (N : Finset ι → R) (one : N ∅ = 1) (ins : ∀ S, ∀ t ∉ S, N (insert t S) = T t * N S) (dvd : ∀ S, ∀ t ∈ S, N S ∈ R ∙ T t)
    (pure : ∀ (S : Finset ι) x, x * N S ∈ span R (T '' ↑Sᶜ) → ∃ y ∈ span R (T '' ↑Sᶜ), y * N S = x * N S) : ∃ p : Finset ι → R,
    (∀ S, Commute Z (p S)) ∧ ∑ S, p S = 1 ∧ (∀ S S', p S * p S' = if S = S' then p S else 0) ∧ (∀ S, p S ∈ R ∙ N S) ∧ ∀ S, ∀ t ∉ S, T t * p S = 0 := by
  have ex S : ∃ c, Commute Z c ∧ c * c = c ∧ c ∈ R ∙ N S ∧ (∀ t ∉ S, T t * c = 0) ∧ ∃ y ∈ span R (T '' ↑Sᶜ), N S = N S * c + y * N S := by
    have cN : Commute Z (N S) := by induction S using Finset.induction <;> simp [*]
    obtain ⟨u, m, c, h⟩ := exists_unit iZ cZ Sᶜ
    obtain ⟨q, e, d⟩ := exists_quasi iZ (cN.mul_right c)
    generalize hv : 1 - u = v at h e c
    have e' x : x * N S * v * q * N S * v = x * N S * v := by simpa [mul_assoc] using congr(x * $e)
    simp only [← mul_assoc] at e
    obtain ⟨y, k, f⟩ := pure S (1 - N S * v * q) <| by
      have : (1 - N S * v * q) * N S * (1 - u) = 0 := by simp [hv, sub_mul, e]
      rw [mul_one_sub, sub_eq_zero] at this; exact this ▸ Ideal.mul_mem_left _ _ m
    exact ⟨v * q * N S * v * q * N S, ((((c.mul_right d).mul_right cN).mul_right c).mul_right d).mul_right cN, by simp [← mul_assoc, e'],
      mem_span_singleton.2 ⟨_, rfl⟩, fun t n => by simp [← mul_assoc, h, n], y, k, by simp [f, ← mul_assoc, e, sub_mul]⟩
  choose c com idem d z y m e using ex
  have free (x : Finset ι → R) (h : ∑ S, x S * c S = 0) S : x S * c S = 0 := by
    induction S using WellFoundedLT.induction with | _ S ih
    have := congr($h * c S)
    rwa [Finset.sum_mul, Fintype.sum_eq_single S, mul_assoc, idem, zero_mul] at this
    intro S' n
    by_cases l : S' ⊆ S; · simp [ih S' (lt_of_le_of_ne l n)]
    obtain ⟨t, a, b⟩ := Finset.not_subset.1 l
    obtain ⟨w, f⟩ := mem_span_singleton.1 (mem_span_singleton_trans (d S') (dvd _ t a))
    simp [← f, mul_assoc, z S t b]
  have spans S : N S ∈ span R (c '' Ici S) := by
    induction S using WellFoundedGT.induction with | _ S ih
    rw [e S]
    refine add_mem (Ideal.mul_mem_left _ _ (subset_span (mem_image_of_mem c self_mem_Ici))) (span_mul (m S) fun t n => ?_)
    have n : t ∉ S := by simpa using n
    exact ins S t n ▸ span_mono (image_mono (Ici_subset_Ici.2 (S.subset_insert t))) (ih _ (Finset.ssubset_insert n))
  obtain ⟨x, h⟩ := (mem_span_range_iff_exists_fun _).1 (span_mono (image_subset_range ..) (spans ∅))
  replace h : ∑ S, x S * c S = 1 := h.trans one
  have key S S' : c S' * (x S * c S) = if S' = S then c S else 0 := by
    simpa [sub_mul, sub_eq_zero, mul_assoc] using free (fun S => c S' * x S - if S' = S then 1 else 0) (by simp [sub_mul, mul_assoc, ← Finset.mul_sum, h]) S
  have cp S : Commute Z (x S * c S) := by
    rw [commute_iff_eq, ← one_mul (Z * _), ← one_mul (_ * Z), ← h, Finset.sum_mul, Finset.sum_mul]
    congr! 1 with S'
    rw [mul_assoc _ (c S'), mul_assoc _ (c S'), ← mul_assoc _ _ Z, (com S').symm.left_comm, key]
    split_ifs <;> simp [(com S).eq]
  refine ⟨_, cp, h, fun S S' => by rw [mul_assoc, key]; split_ifs with e <;> simp [*], fun S => Ideal.mul_mem_left _ _ (d S), fun S t n => ?_⟩
  have := ins ∅ t (by simp)
  rw [one, mul_one] at this
  exact span_mul (U := ⊥) (this ▸ spans _) fun S' l => by rw [key, ite_eq_right (by rintro rfl; exact n (l (by simp)))]; rfl

theorem splittable [Finite ι] (c : ∀ i j, Commute (T i) (T j)) (Reg : ι → Submodule R R → Prop) (bot : ∀ t, Reg t ⊥) (top : ∀ t, Reg t ⊤)
    (pure : ∀ t U V, U ≤ V → Reg t U → Reg t V → ∀ x ∈ V, x * T t ∈ U → ∃ y ∈ U, y * T t = x * T t)
    (step : ∀ s t U V, s ≠ t → U ≤ V → Reg t U → Reg t V → Reg s U → Reg s V → Reg s (U ⊔ V.map (.mulRight R (T t)))) : Splittable T := by
  intro Z iZ cZ
  classical
  have := Fintype.ofFinite ι
  have k t (l : List ι) := Commute.list_prod_right (l.map T) (T t) (by simp [c])
  have sums (S : Finset ι) : ∀ s ∉ S, Reg s (span R (T '' S)) := by
    induction S using Finset.induction with
    | empty => simpa
    | insert t S n h =>
      intro s m
      convert step s t _ ⊤ (by grind) le_top (h t n) (top t) (h s (by grind)) (top s)
      rw [Finset.coe_insert, image_insert_eq, span_insert, sup_comm]
      congr 1; ext; simp [Ideal.mem_span_singleton']
  have prods U (l : List ι) (n : l.Nodup) (r : ∀ t ∈ l, Reg t U) : ∀ s ∉ l, Reg s U → Reg s (U.map (.mulRight R (l.map T).prod)) := by
    induction l with
    | nil => simp
    | cons t l h =>
      intro s m q
      have h := h n.of_cons (by grind)
      simpa [(k t l).eq, map_comp] using step s t ⊥ _ (by grind) bot_le (bot t) (h t (by grind) (by grind)) (bot s) (h s (by grind) q)
  have meet U (l : List ι) (n : l.Nodup) (r : ∀ t ∈ l, Reg t U) x (m : x * (l.map T).prod ∈ U) : ∃ y ∈ U, y * (l.map T).prod = x * (l.map T).prod := by
    induction l generalizing x with
    | nil => simpa using m
    | cons t l h =>
      simp only [List.map_cons, List.prod_cons] at m ⊢
      obtain ⟨y, a, b⟩ := h n.of_cons (by grind) (x * T t) (by rwa [mul_assoc])
      obtain ⟨_, ⟨z, a, rfl⟩, b⟩ := pure t _ _ (map_mono le_top) (prods U l n.of_cons (by grind) t (by grind) (by grind))
        (prods ⊤ l n.of_cons (by grind) t (by grind) (top t)) (x * (l.map T).prod) ⟨x, trivial, rfl⟩ ⟨y, a, b.trans ((k t l).right_comm x)⟩
      exact ⟨z, a, by simpa [(k t l).eq, mul_assoc] using b⟩
  let N (S : Finset ι) := S.noncommProd T fun _ _ _ _ _ => c _ _
  have list {l : List ι} (n : l.Nodup) : N l.toFinset = (l.map T).prod := Finset.noncommProd_toFinset _ _ _ n
  have dvd {S S'} (l : S ⊆ S') : N S' ∈ R ∙ N S := mem_span_singleton.2
    ⟨N (S' \ S), (Finset.noncommProd_union_of_disjoint Finset.sdiff_disjoint ..).symm.trans (congrArg N (Finset.sdiff_union_of_subset l))⟩
  obtain ⟨p, cp, one, orth, d, z⟩ := exists_cells iZ cZ N rfl (fun S t n => Finset.noncommProd_insert_of_notMem _ _ _ _ n)
    (fun S t m => by simpa [N] using dvd (Finset.singleton_subset_iff.2 m)) fun S => by
      simpa only [← list S.nodup_toList, Finset.toList_toFinset] using meet _ _ S.nodup_toList fun t m => sums Sᶜ t (by simpa using m)
  let _ : MeasurableSpace (Finset ι) := ⊤
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have a : Label.IsAdditive univ fun V : Set (Finset ι) => ∑ S with S ∈ V, p S := by
    refine ⟨⟨trivial, by simp, by simp⟩, fun _ _ => ?_, fun _ => ?_⟩
    · simp only [Finset.sum_mul_sum, orth, Finset.sum_ite_eq, Finset.sum_ite_mem]; congr 1; grind
    · simp only [← one, Finset.sum_filter, ← Finset.sum_sub_distrib]; congr! 1; simp; split_ifs <;> simp
  obtain ⟨P, e⟩ := a.exists_of_compact (mT := ⊤) (le_antisymm (fun _ _ => .basic _ trivial) le_top)
    fun V _ ε p => ⟨V, trivial, V.toFinite.isCompact, subset_rfl, by simpa using p.le⟩
  obtain ⟨Q, q⟩ := exists_events (fun _ : Unit => Z) (fun _ => iZ) fun _ _ => rfl
  obtain ⟨W, w, w'⟩ := Label.Commute.exists_pair (u := P) (v := Q.map (· ())) fun V B => by
    have k : Commute (P V) Z := e V trivial ▸ .sum_left _ _ _ fun S _ => (cp S).symm
    have : B = ∅ ∨ B = univ ∨ B = {true} ∨ B = {true}ᶜ := by simp [Set.ext_iff]; tauto
    have t : Q.map (· ()) (measurable_pi_apply _) {true} = Z := (Label.map_apply _ .of_discrete).trans (q ())
    rcases this with rfl | rfl | rfl | rfl <;> simp only [Label.compl _ (.singleton true), t, Label.empty, Label.univ] <;> simp [k]
  have l V : W (Prod.fst ⁻¹' V) = ∑ S with S ∈ V, p S := by rw [← e V trivial, ← w, Label.map_apply]; trivial
  refine ⟨_, _, W, fun t => Prod.fst ⁻¹' {S | t ∈ S}, ⟨fun _ => .of_discrete, c, fun t => ?_, fun {s} n => ?_⟩, Prod.snd ⁻¹' {true}, .of_discrete,
    .trans (by simpa using! congr($w' {true})) (q ())⟩
  · rw [l, Finset.mul_sum, @Finset.sum_filter_of_ne _ _ _ _ _ _ (_), ← Finset.mul_sum, one, mul_one]
    exact fun S _ => not_imp_comm.1 (z S t)
  · erw [l {S | ∀ i ∈ s, i ∈ S}, ← list n, ← Ideal.mem_span_singleton']
    exact sum_mem fun S m => mem_span_singleton_trans (d S) (dvd (by simpa [Finset.subset_iff] using m))

end GaussianCohomology.Spin
