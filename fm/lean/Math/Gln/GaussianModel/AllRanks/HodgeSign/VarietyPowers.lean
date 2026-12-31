import Gln.GaussianModel.AllRanks.HodgeSign.Nullity
import Gln.GaussianModel.AllRanks.Complexes.NullClasses
import Gln.GaussianModel.AllRanks.Families.FilteredAlgebra

noncomputable section
namespace Grand.Sign
open Chow (of ch)
open Finset GaussianFoundations.Laurent QuaternionForms
variable {E E' U : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup U] {d r : ℕ}

theorem fibre_mul_max (a : U) {Q : Val U → ℝ} (q : IsToric Q) :
    (of fun G : Val U => max (G a) (Q G)) * fibre a = (of fun G : Val U => max (Q G) 0) * fibre a := by
  refine (Chow.of_mul_congr (D' := fun G => max (poles a G) (Q G)) (by fun_prop) (by fun_prop) fun G => by simp only [poles]; grind).trans ?_
  rw [← fibre, ← fibre_neg]
  exact Chow.of_mul_congr (by fun_prop) (by fun_prop) fun G => by simp only [poles, map_neg]; grind

theorem line_mul_fibres (a b c : U) :
    (1 - ch (-fun G : Val U => max (G a) (max (G b) (G c)))) * fibre a * fibre (b - a) = fibre a * fibre b * fibre c := by
  have e₁ : fibre (b - a) * fibre a = fibre b * fibre a := by
    refine .trans ?_ (fibre_mul_max a (isToric_unit b))
    rw [← Chow.of_sub_unit ((isToric_unit a).max (isToric_unit b)) a, fibre]
    congr 2 with G
    simp only [poles, map_sub]
    grind
  have e₂ := fibre_mul_max a ((isToric_unit b).max (isToric_unit c))
  have e₃ := fibre_mul_max b (isToric_poles c)
  simp only [poles, max_assoc, max_self] at e₂ e₃
  have e₄ : ch (-poles c) = 1 - fibre c := by
    rw [Chow.chernCharacter_eq_sum (n := 2) (by rw [Chow.of_neg, neg_sq]; exact Chow.of_posPart_sq c)]
    simp [sum_range_succ, fibre, sub_eq_add_neg]
  obtain ⟨w, e₅⟩ := Chow.dvd_chernCharacter_sub (-fun G : Val U => max (G a) (max (G b) (G c))) (-poles c)
  rw [Chow.of_neg, Chow.of_neg, e₄, ← fibre] at e₅
  change _ = fibre c * _ at e₃
  rw [mul_assoc, mul_comm (fibre a), e₁]
  linear_combination w * (fibre b * e₂ + fibre a * e₃) - fibre a * fibre b * e₅

abbrev lines (r : ℕ) : Blocks where
  ι := Fin (r + 1) ⊕ Fin r
  β := Fin r
  block j := {.inl j.succ, .inr j}
  nonempty _ := by simp
  eq_of_mem := by aesop

section
variable (V : Blocks)

theorem exists_vertex {b : V.β} {φ : E × V.Lat} (h : ∀ G : Val (E × V.Lat), G φ ≤ V.simplex E b G) :
    ∃ j ∈ V.terms b, ∀ G : Val (E × V.Lat), G φ ≤ G (0, Pi.single j 1) := by
  let c (j) : Val (E × V.Lat) := .mk' (fun φ => φ.2 j) (by simp)
  have val (G : Val (E × V.Lat)) := (le_sup'_iff _).1 (h G)
  obtain ⟨j, m, p⟩ : ∃ j ∈ V.terms b, (0 : ℝ) < φ.2 j := exists_lt_of_sum_lt <| by
    obtain ⟨i, m, l⟩ := val (-∑ j ∈ V.terms b, c j)
    exact (by simp : _ < (1 : ℝ)).trans_le (by simpa [c, Pi.single_apply, m] using l)
  refine ⟨j, m, fun G => ?_⟩
  obtain ⟨t, l, l'⟩ : ∃ t > 0, V.simplex E b G < G φ + t := ⟨V.simplex E b G - G φ + 1, by linarith [h G], by linarith⟩
  have one : t ≤ t * φ.2 j := le_mul_of_one_le_right l.le (mod_cast Int.cast_pos.1 p)
  obtain ⟨i, n, k⟩ := val (G + t • c j)
  have := Blocks.le_simplex n G
  obtain rfl | e := eq_or_ne i j
  · linarith [show G φ + t * φ.2 i ≤ G (0, Pi.single i 1) + t by simpa [c] using k]
  · linarith [show G φ + t * φ.2 j ≤ G (0, Pi.single i 1) by simpa [c, e] using k]

variable [Module ℚ E] (𝒜 : ToricAlg E)

theorem one_mem_nullOn {b : V.β} {i j k} (e : V.terms b = {k, i, j}) (s t : ℤ) (rel : V.gen k = s • V.gen i + t • V.gen j) :
    1 ∈ (V.alg 𝒜).nullOn fun G => max (G (0, Pi.single k 1) - max (G (0, Pi.single i 1)) (G (0, Pi.single j 1))) 0 := by
  have q : (V.simplex E b - fun G : Val (E × V.Lat) => max (G (0, Pi.single k 1) - max (G (0, Pi.single i 1)) (G (0, Pi.single j 1))) 0) =
      fun G : Val (E × V.Lat) => max (G (0, Pi.single i 1)) (G (0, Pi.single j 1)) := by
    ext G
    simp only [Pi.sub_apply, Blocks.simplex, e, insert_nonempty, singleton_nonempty, sup'_insert, sup'_singleton]
    grind
  have sum : (V.alg 𝒜).unit (0, Pi.single k 1) = s • (V.alg 𝒜).unit (0, Pi.single i 1) + t • (V.alg 𝒜).unit (0, Pi.single j 1) := by
    rw [V.alg_unit, V.alg_unit, V.alg_unit]
    simp only [V.unit_single, rel, map_add, map_zsmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  let ℬ := V.alg 𝒜
  refine ToricAlg.one_mem_nullOn ⟨by fun_prop, fun _ => le_max_right ..⟩ (V.isPolytope_simplex b) fun φ l => ?_
  obtain ⟨v, m, l⟩ := exists_vertex V l
  have p := (isPolytope_unit ((0, Pi.single i 1) : E × V.Lat)).max (isPolytope_unit (0, Pi.single j 1))
  obtain ⟨_, ex⟩ := ℬ.exact
  have x := ex.mono (isPolytope_unit _) p (fun _ => le_max_left ..) (ℬ.unit_mem _)
  have y := ex.mono (isPolytope_unit _) p (fun _ => le_max_right ..) (ℬ.unit_mem _)
  rw [q, ← sub_add_cancel φ (0, Pi.single v 1), AddChar.map_add_eq_mul]
  refine Toric.le_full (N := ℬ.sec) ((isPolytope_unit (φ - (0, Pi.single v 1))).add p) (fun G => add_le_of_nonpos_left (by simpa using l G))
    (ℬ.mul_mem (isPolytope_unit _) p (ℬ.unit_mem _) ?_)
  simp only [e, mem_insert, mem_singleton] at m
  obtain rfl | rfl | rfl := m
  exacts [sum ▸ add_mem (zsmul_mem x s) (zsmul_mem y t), x, y]

end

def fibreModel {𝒜 : ToricAlg U} {χ} (h : 𝒜.Lefschetz χ) (u : Fin (r + 1) → U) : Model U :=
  𝒜.model (χ ∘ₗ .mulLeft ℝ (∏ i, fibre (u i))) (fun ζ m => by
    have := h (fun i : Fin r => u i.succ) (φ := ζ) (q := 1) (isEffective_poles (u 0)) ⟨.zero, le_rfl⟩ (add_zero _)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ m)) (Ideal.mul_mem_left _ _ (by
        rw [inf_of_le_right (poles_nonneg _)]; exact (𝒜.model 0 (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ => rfl).empty))
    refine (congrArg χ ?_).trans this
    rw [LinearMap.mulLeft_apply, Fin.prod_univ_succ, fibre]
    ring) fun {s} τ ϖ D D' φ q x y e a b => by
    have := h (Fin.append u τ) (φ := φ) (q := q) x y e
    simp only [Fin.prod_univ_add (a := r + 1), Fin.append_left, Fin.append_right, mul_assoc (∏ i, fibre (u i))] at this
    exact this (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_left _ _ b)

theorem nonempty_power [Module ℚ E'] {Y : Numbers E d} {𝒜 : ToricAlg E'} {χ p} (f : Fin p → E →+ E')
    (h : ((lines r).alg 𝒜).Lefschetz ((lines r).chi χ)) (top : ∀ i, ∀ z ∈ degree E d, Y.num z = 0 → Chow.map (f i) z ∈ 𝒜.null)
    (ne : ∀ z, Y.num z ≠ 0 → χ (∏ i, Chow.map (f i) z) ≠ 0) : Nonempty (Power Y p r) := by
  let e (i) : E' × (lines r).Lat := (0, Pi.single i 1)
  refine ⟨{ U := E' × (lines r).Lat, model := fibreModel h fun i => e (.inl (.inl i))
            factor i := (AddMonoidHom.inl _ _).comp (f i)
            y j := e (.inl (.inr j)) - e (.inl (.inl j.succ))
            g j := e (.inr j) - e (.inl (.inl j.succ))
            line j := ?_, top i z m q := ?_, num_ne {z} _ n := ?_ }⟩
  · have spans {a b c} (q : (lines r).terms j = {c, a, b}) (s t : ℤ) (rel : (lines r).gen c = s • (lines r).gen a + t • (lines r).gen b) (o) :
        (fibreModel h fun i => e (.inl (.inl i))).Spans (e a - o) (e b - o) (e c - o) := by
      simp only [Model.Spans, map_sub, max_sub_sub_right, sub_sub_sub_cancel_right]
      exact one_mem_nullOn (lines r) 𝒜 q s t rel
    rw [← sub_self (e (.inl (.inl j.succ)))]
    refine ⟨spans ?_ 1 1 ?_ _, spans ?_ (-1) 1 ?_ _, spans ?_ (-1) 1 ?_ _⟩ <;>
      first | (refine Finset.ext fun i => ?_; cases i <;> simp [Blocks.terms, or_comm]) | simp [Blocks.gen]
  · rw [Chow.map_comp]
    exact ((lines r).hom 𝒜).map_mem_null (top i z m q)
  · refine fun q => ne z n ((ParametrisedFamilies.torusChi_fibre (σ := (lines r).ι ⊕ (lines r).β) χ 0 _).symm.trans (.trans (congrArg (Toric.torusChi (lines r).Lat χ) ?_) q))
    have simplex (j : Fin r) : (lines r).simplex E' j = fun G : Val _ => max (G (e (.inl (.inl j.succ)))) (max (G (e (.inl (.inr j)))) (G (e (.inr j)))) := by
      have : (lines r).terms j = {.inl (.inl j.succ), .inl (.inr j), .inr j} := by ext (i | i) <;> simp [Blocks.terms]
      ext G
      simp only [Blocks.simplex, this, insert_nonempty, singleton_nonempty, sup'_insert, sup'_singleton, e]
    have all := prod_congr (s₁ := univ) rfl fun (j : Fin r) _ => line_mul_fibres (e (.inl (.inl j.succ))) (e (.inl (.inr j))) (e (.inr j))
    simp only [← simplex, prod_mul_distrib] at all
    simp only [LinearMap.mulLeft_apply, Chow.map_comp, AlgHom.comp_apply, map_prod, Pi.zero_apply, neg_zero, Fintype.prod_sum_type, Fin.prod_univ_succ,
      show ∀ i, Chow.fibre (0, Pi.single i 1) = fibre (e i) from fun _ => rfl]
    linear_combination -fibre (e (.inl (.inl 0))) * (∏ i, Chow.map (.inl E' (lines r).Lat) (Chow.map (f i) z)) * all

variable {K : Type} [OpField K] [Algebra ℚ K] [Module ℚ E]

theorem exists_pow (X : Variety K E d) (p : ℕ) : ∃ (E' : Type) (_ : AddCommGroup E') (_ : Module ℚ E') (d' : ℕ) (Y : Variety K E' d')
    (f : Fin (p + 1) → E →+ E'), d ≤ d' ∧ (∀ i, ∀ z ∈ X.alg.null, Chow.map (f i) z ∈ Y.alg.null) ∧
      ∀ z, Y.numbers.num (∏ i, Chow.map (f i) z) = X.numbers.num z ^ (p + 1) := by
  induction p with
  | zero => exact ⟨E, _, _, d, X, fun _ => .id E, le_rfl, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨E', _, _, d', X', f, -, null, num⟩ := ih
    obtain ⟨Y, ⟨a⟩, ⟨b⟩, vol⟩ := X.exists_prod X'
    have half {D} (p : IsPolytope D) : Y.numbers.num ∘ₗ .mulLeft ℝ (Chow.map (.inl E E') (ch D)) ∘ₗ (Chow.map (.inr E E')).toLinearMap =
        X.numbers.num (ch D) • X'.numbers.num := Chow.chernCharacter_ext .zero fun D' q => by
      have := vol D D' p q
      rw [X.vol_eq p, X'.vol_eq q, Y.vol_eq ((p.comp _).fun_add (q.comp _))] at this
      simpa [Chow.map_chernCharacter _ p.toric, Chow.map_chernCharacter _ q.toric, ← Chow.chernCharacter_add (p.toric.comp _) (q.toric.comp _), Numbers.num_chernCharacter, Pi.add_def] using this
    have mul (w) : Y.numbers.num ∘ₗ .mulRight ℝ (Chow.map (.inr E E') w) ∘ₗ (Chow.map (.inl E E')).toLinearMap = X.numbers.num.smulRight (X'.numbers.num w) :=
      Chow.chernCharacter_ext .zero fun D p => by simpa using congr($(half p) w)
    refine ⟨E × E', _, _, d + d', Y, Fin.cons (.inl E E') fun i => (AddMonoidHom.inr E E').comp (f i), by simp,
      Fin.cases (fun z => a.alg.map_mem_null) fun i z m => by simpa only [Fin.cons_succ, Chow.map_comp, AlgHom.comp_apply] using b.alg.map_mem_null (null i z m),
      fun z => ?_⟩
    rw [Fin.prod_univ_succ, pow_succ', ← num]
    simpa [Chow.map_comp] using congr($(mul (∏ i, Chow.map (f i) z)) z)

theorem nonempty_power_of_variety (X : Variety K E d) {Y : Numbers E d} (same : ∀ z, Y.num z = 0 ↔ X.numbers.num z = 0)
    (top : ∀ z ∈ degree E d, X.numbers.num z = 0 → z ∈ X.alg.null)
    (lefschetz : ∀ (E' : Type) [AddCommGroup E'] [Module ℚ E'], ∀ d' ≥ d, ∀ (X' : Variety K E' d') (V : Blocks),
      (V.alg X'.alg).Lefschetz (V.chi X'.numbers.num)) (p r : ℕ) (pos : 0 < p) : Nonempty (Power Y p r) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨E', _, _, d', X', f, le, null, num⟩ := exists_pow X p
  exact nonempty_power f (lefschetz E' d' le X' _) (fun i z m e => null i z (top z m ((same z).1 e))) fun z n => num z ▸ pow_ne_zero _ (mt (same z).2 n)

theorem hasPowers_of_range {Y : Numbers E d} (h : ∀ s : Finset E, ∃ (E₀ : Type) (_ : AddCommGroup E₀) (_ : Module ℚ E₀) (f : E₀ →+ E),
    ↑s ⊆ Set.range f ∧ ∀ p r, 0 < p → Nonempty (Power (Y.comap f) p r)) : HasPowers Y := fun s => by
  obtain ⟨E₀, _, _, f, sub, h⟩ := h s
  obtain ⟨g, e⟩ := f.toRatLinearMap.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := g.exists_extend
  exact ⟨E₀, _, f, g.toAddMonoidHom, fun φ m => congr(($e ⟨φ, sub m⟩).1), h⟩

end Grand.Sign
