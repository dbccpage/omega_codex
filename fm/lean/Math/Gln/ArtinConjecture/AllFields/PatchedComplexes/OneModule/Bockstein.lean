import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.TopDegree
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
namespace ArtinAllFields.CyclicPatchedModules.OneModule₂
open Ideal IsLocalRing
variable {A : Type} [CommRing A] {r p q : ℕ} {X : Cx A} {u dL : Fin (r + 1) → A}
  {σ a₀ a : Fin (r + 1)} {i j k m n : ℤ} {𝔰 I : Ideal A} {κ : Cap r → Mat X X} {l : List (Fin (r + 1))}

theorem decomp {x : X.X i} (h : x ∈ sm (spanPSupIU p u) _) : ∃ w : _ → X.X i, x - ∑ a, u a • w a ∈ sm (span {(p : A)}) _ := by
  refine Submodule.smul_induction_on h (fun c hc0 x _ => ?_) fun x y ⟨w, h⟩ ⟨w', h'⟩ => ⟨w + w', ?_⟩
  · obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hc0
    obtain ⟨f, rfl⟩ := mem_span_range_iff_exists_fun.1 hd
    exact ⟨fun a => f a • x, by simpa [add_smul, Finset.sum_smul, smul_smul, mul_comm] using smul_mem_idealSmulTop hc x⟩
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; by_mem add_mem h h'

noncomputable def G (κ : Cap r → Mat X X) (I : Ideal A) (m : ℤ) : List (Fin (r + 1)) → ∀ i, Submodule A (X.X i)
  | [], i => if i = m then cyc X I i else boundary₂ X I i
  | a :: l, i => G κ I m l i ⊔ (G κ I m l (i - 1)).map (κ (some a) (i - 1) i)
theorem mem_bocksteinSpan_cons_iff (e : i + 1 = j) {x} : x ∈ G κ I m (a :: l) j ↔ ∃ y ∈ G κ I m l j, ∃ z ∈ G κ I m l i, y + κ (some a) i j z = x := by
  obtain rfl : i = j - 1 := by omega
  simp [G, Submodule.mem_sup]
theorem boundary_le_span : boundary₂ X I i ≤ G κ I m l i := by
  induction l with
  | nil => rw [G]; split_ifs; exacts [boundary_le_cycle, le_rfl]
  | cons a l ih => exact ih.trans le_sup_left

structure Adm (κ : Cap r → Mat X X) (I 𝔰 : Ideal A) (m : ℤ) (l : List (Fin (r + 1))) (N : ∀ i, Submodule A (X.X i)) : Prop where
  le : ∀ i, boundary₂ X I i ≤ N i
  st : ∀ a i, ∀ x ∈ cyc X I i, x ∈ N i → κ (some a) i (i + 1) x ∈ N (i + 1)
  top : ∀ c : A, (∀ n, m + l.length = n → ∀ x ∈ G κ I m l n, c • x ∈ N n) → c ∈ 𝔰

variable (h : IsExterior p u κ k 𝔰 dL)
include h
local notation "𝐙" => cyc X (spanPSupIU p u)
local notation "𝐁" => boundary₂ X (spanPSupIU p u)

theorem bockstein_anticomm_differential (a) (e : i + 1 = j) (e' : j + 1 = n) (x) :
    κ (some a) j n (dif X i j x) + dif X j n (κ (some a) i j x) ∈ sm (spanPSupIU p u) _ := by
  subst e
  simpa [comm, comp] using map_mem_idealSmulTop (LinearMap.applyₗ x) (h.ch a i n e')
theorem bockstein_mem_cycles (a) (e : i + 1 = j) {x} (hx : x ∈ 𝐙 i) : κ (some a) i j x ∈ 𝐙 j :=
  (mem_cycles_iff rfl).2 (by by_mem sub_mem (bockstein_anticomm_differential h a e rfl x) (map_mem_idealSmulTop (κ (some a) j _) ((mem_cycles_iff e).1 hx)))
theorem bockstein_mem_boundaries (a) (e : i + 1 = j) {x} (hx : x ∈ 𝐁 i) : κ (some a) i j x ∈ 𝐁 j := by
  obtain ⟨w, H⟩ := mem_boundaries_iff_pred.1 hx
  exact (mem_boundaries_iff₂ e).2 ⟨-κ (some a) _ _ w, by by_mem sub_mem (map_mem_idealSmulTop (κ (some a) i j) H) (bockstein_anticomm_differential h a (by omega) e w)⟩

theorem bockstein_sub_mem_boundaries {J} (ha : a ∉ J) (e : i + 1 = j) {y z} (H : dif X i j y - u a • z ∈ sm (PrimeParameterIdeal p u J) _) :
    κ (some a) i j y - z ∈ 𝐁 j := by
  obtain ⟨D, hD, c, c1, c2⟩ := h.deriv a
  have k0 : ∀ t ∈ spanPSupIU p u, ∀ x, t • c j x = 0 := fun t ht x => by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (c j x)
    rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact smul_mem_idealSmulTop ht w
  have k1 : ∀ t ∈ PrimeParameterIdeal p u J, ∀ x, c j (t • x) = 0 := fun t ht => by
    rw [PrimeParameterIdeal, ← span_union] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      intro x
      rcases ht with rfl | ⟨b, hb, rfl⟩
      · rw [c1 j _ 0 x (by simp), k0 _ (mem_sup_left (mem_span_singleton_self _))]; simp
      · rw [c1 j _ 0 x (by simp [hD, (ne_of_mem_of_not_mem hb ha).symm]), k0 _ (primeParameterIdeal_le_span_sup_span (mem_primeParameterIdeal hb))]; simp
    | zero => simp
    | add s t _ _ h1 h2 => simp [add_smul, h1, h2]
    | smul s t _ h1 => intro x; rw [smul_eq_mul, mul_comm, mul_smul, h1]
  have k2 := Submodule.smul_induction_on (p := fun x => c j x = 0) H (fun t ht x _ => k1 t ht x) fun x y h1 h2 => by simp [h1, h2]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (c i y)
  rw [map_sub, c2 i j y w e hw.symm, c1 j _ 1 z (by simp [hD]), k0 _ (primeParameterIdeal_le_span_sup_span (mem_primeParameterIdeal (Set.mem_univ a))), zero_add, sub_eq_zero,
    Submodule.Quotient.eq] at k2
  exact (mem_boundaries_iff₂ e).2 ⟨-w, by by_mem neg_mem k2⟩

theorem exists_bockstein_lifts_of_cycle (e : i + 1 = j) {y} (hy : y ∈ 𝐙 i) : ∃ w : _ → X.X j,
    dif X i j y - ∑ a, u a • w a ∈ sm (span {(p : A)}) _ ∧ ∀ a, κ (some a) i j y - w a ∈ 𝐁 j := by
  obtain ⟨w, H⟩ := decomp ((mem_cycles_iff e).1 hy)
  refine ⟨w, H, fun a => bockstein_sub_mem_boundaries h (J := {a}ᶜ) (by simp) e ?_⟩
  rw [Fintype.sum_eq_add_sum_compl a] at H
  have : ∑ b ∈ {a}ᶜ, u b • w b ∈ sm (PrimeParameterIdeal p u {a}ᶜ) _ := Submodule.sum_mem _ fun b hb => smul_mem_idealSmulTop (mem_primeParameterIdeal (by simpa using hb)) _
  by_mem add_mem this (idealSmulTop_mono le_sup_left H)

theorem base : ∃ y ∈ 𝐙 (k - r), (∀ x ∈ 𝐙 (k - r), ∃ c : A, x - c • y ∈ 𝐁 (k - r)) ∧ (∀ a ∈ 𝔰, a • y ∈ 𝐁 (k - r)) ∧
    ∑ a, dL a • κ (some a) (k - r) (k - r + 1) y ∈ 𝐁 (k - r + 1) ∧
    ∀ N : ∀ i, Submodule A (X.X i), (∀ i, 𝐁 i ≤ N i) → y ∈ N _ →
      (∀ a i, ∀ x ∈ 𝐙 i, x ∈ N i → κ (some a) i (i + 1) x ∈ N (i + 1)) → ∀ i, 𝐙 i ≤ N i := by
  obtain ⟨y, hy, h1, h2, g⟩ := h.gen
  refine ⟨y, hy, fun x hx => ?_, h1, h2, fun N le y0 st i => (g i).trans (sup_le (le i) (Submodule.span_le.2 ?_))⟩
  · obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (g _ hx)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono (t := {y}) (by
      rintro _ ⟨η, e, rfl⟩
      obtain rfl : η = [] := by simpa using e
      simp [word]) hz)
    exact ⟨c, by simpa using hw⟩
  rintro _ ⟨η, e, rfl⟩
  suffices word κ (η.map some) (k - r) i y ∈ 𝐙 i ∧ word κ (η.map some) (k - r) i y ∈ N i from this.2
  induction η generalizing i with
  | nil =>
    obtain rfl : k - r = i := by simpa using e
    simp [word, hy, y0]
  | cons a η ih =>
    have d : deg (η.map some) = η.length := by simp [deg, Function.comp_def, capDeg]
    obtain rfl : k - r + deg (η.map some) + 1 = i := by simp at e; omega
    have := ih (k - r + deg (η.map some)) (by rw [d])
    exact ⟨bockstein_mem_cycles h a rfl this.1, st a _ _ this.1 this.2⟩

theorem low (hi : i < k - r) : 𝐙 i ≤ 𝐁 i := by
  obtain ⟨y, -, -, -, g⟩ := h.gen
  exact (g i).trans (sup_le le_rfl (Submodule.span_le.2 (by rintro _ ⟨η, e, -⟩; omega)))

theorem span_le_cycles : G κ (spanPSupIU p u) m l i ≤ 𝐙 i := by
  induction l generalizing i with
  | nil => rw [G]; split_ifs; exacts [le_rfl, boundary_le_cycle]
  | cons a l ih => exact sup_le ih (by rintro _ ⟨x, hx, rfl⟩; exact bockstein_mem_cycles h a (by omega) (ih hx))
theorem span_le_boundaries (hi : m + l.length < i) : G κ (spanPSupIU p u) m l i ≤ 𝐁 i := by
  induction l generalizing i with
  | nil => rw [G, if_neg (by omega)]
  | cons a l ih =>
    rw [List.length_cons] at hi
    exact sup_le (ih (by omega)) (by rintro _ ⟨x, hx, rfl⟩; exact bockstein_mem_boundaries h a (by omega) (ih (by omega) hx))

variable [IsLocalRing A] (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X)
include hu ff

theorem anti (e : i + 1 = j) (e' : j + 1 = n) {y} (hy : y ∈ 𝐙 i) : (∀ a, κ (some a) j n (κ (some a) i j y) ∈ 𝐁 n) ∧
    ∀ a b, κ (some a) j n (κ (some b) i j y) + κ (some b) j n (κ (some a) i j y) ∈ 𝐁 n := by
  have := (ff n).2
  obtain ⟨w, w1, w2⟩ := exists_bockstein_lifts_of_cycle h e hy
  choose v v1 v2 using fun a => exists_bockstein_lifts_of_cycle h e' (y := w a) (by by_mem sub_mem (bockstein_mem_cycles h a e hy) (boundary_le_cycle (w2 a)))
  have s : ∑ a, u a • ∑ b, u b • v a b ∈ sm (span {(p : A)}) _ := by
    have := add_mem (map_mem_idealSmulTop (dif X j n) w1) (Submodule.sum_mem _ (t := .univ) fun a _ => sc (u a) (v1 a))
    simp only [map_sub, dd, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib] at this
    by_mem neg_mem this
  have Q := fun f : X.X n →ₗ[A] A => quadratic hu (fun a b => f (v a b)) (by simpa using mem_idealSmulTop_iff_forall_dual.1 s f)
  rw [PJ_univ_eq_sup_span_range] at Q
  have E := fun a b => add_mem (bockstein_mem_boundaries h b e' (w2 a)) (v2 a b)
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · by_mem add_mem (E a a) (smB (mem_idealSmulTop_iff_forall_dual.2 fun f => (Q f).1 a))
  · have : v a b + v b a ∈ 𝐁 n := smB (mem_idealSmulTop_iff_forall_dual.2 fun f => by rw [map_add]; exact (Q f).2 a b)
    by_mem add_mem (add_mem (E a b) (E b a)) this

theorem rel (e : i + 1 = j) {x} (hx : x ∈ 𝐙 i) : ∑ a, dL a • κ (some a) i j x ∈ 𝐁 j := by
  subst e
  obtain ⟨y, -, -, -, hy, ind⟩ := base h
  have := ind (fun i => (𝐁 (i + 1)).comap (∑ a, dL a • κ (some a) i (i + 1)))
  simp only [SetLike.le_def, Submodule.mem_comap, LinearMap.sum_apply, LinearMap.smul_apply] at this
  refine this (fun i x hx => Submodule.sum_mem _ fun a _ => sc _ (bockstein_mem_boundaries h a rfl hx)) hy (fun b i x hx H => ?_) i hx
  have := sub_mem (Submodule.sum_mem _ (t := .univ) fun a _ => sc (dL a) ((anti h hu ff rfl rfl hx).2 a b)) (bockstein_mem_boundaries h b rfl H)
  simpa [Finset.sum_add_distrib] using this

theorem G_st (ha : a ∈ l) (e : i + 1 = j) {x} (hx : x ∈ G κ (spanPSupIU p u) m l i) : κ (some a) i j x ∈ G κ (spanPSupIU p u) m l j := by
  induction l generalizing i j with
  | nil => simp at ha
  | cons b l ih =>
    have e0 : i - 1 + 1 = i := by omega
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_bocksteinSpan_cons_iff e0).1 hx
    have an := anti h hu ff e0 e (span_le_cycles h hz)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (mem_bocksteinSpan_cons_iff e).2 ⟨_, boundary_le_span (an.1 a), y, hy, by rw [map_add, add_comm]⟩
    · exact (mem_bocksteinSpan_cons_iff e).2 ⟨_, add_mem (ih ha e hy) (boundary_le_span (an.2 a b)), _, neg_mem (ih ha e0 hz), by rw [map_add, map_neg]; abel⟩

theorem adm_step {N} (H : Adm κ (spanPSupIU p u) 𝔰 m (a :: l) N) :
    Adm κ (spanPSupIU p u) 𝔰 m l fun i => (N (i + 1)).comap (κ (some a) i (i + 1)) where
  le i x hx := H.le _ (bockstein_mem_boundaries h a rfl hx)
  st b i x hx hN := by
    rw [Submodule.mem_comap]
    by_mem sub_mem (H.le _ ((anti h hu ff rfl rfl hx).2 a b)) (H.st b _ _ (bockstein_mem_cycles h a rfl hx) hN)
  top c hc := H.top c fun n e x hx => by
    obtain rfl : m + l.length + 1 = n := by simp at e; omega
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_bocksteinSpan_cons_iff rfl).1 hx
    by_mem add_mem (H.le _ (sc c (span_le_boundaries h (by omega) hy))) (Submodule.mem_comap.1 (hc _ rfl z hz))

theorem adm_inj {N} (H : Adm κ (spanPSupIU p u) 𝔰 (k - r) l N) {x} (hx : x ∈ G κ (spanPSupIU p u) (k - r) l i) (hN : x ∈ N i) : x ∈ 𝐁 i := by
  induction l generalizing N i with
  | nil =>
    rw [G] at hx; split_ifs at hx with e; swap; · exact hx
    subst e
    obtain ⟨y, -, g, hy, -⟩ := base h
    obtain ⟨c, hc⟩ := g x hx
    have : c ∈ 𝔰 := H.top c fun n e z hz => by
      obtain rfl : k - r = n := by simpa using e
      obtain ⟨d, hd⟩ := g z (span_le_cycles h hz)
      by_mem add_mem (sc d hN) (H.le _ (sub_mem (sc c hd) (sc d hc)))
    by_mem add_mem hc (hy c this)
  | cons a l ih =>
    obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by omega⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_bocksteinSpan_cons_iff rfl).1 hx
    have y0 := ih (adm_step h hu ff H) hy (Submodule.mem_comap.2 (by
      by_mem sub_mem (H.st a _ _ (span_le_cycles h hx) hN) (H.le _ ((anti h hu ff rfl rfl (span_le_cycles h hz)).1 a))))
    exact add_mem y0 (bockstein_mem_boundaries h a rfl (ih (adm_step h hu ff H) hz (Submodule.mem_comap.2 (by by_mem sub_mem hN (H.le _ y0)))))

variable (un : IsUnit (dL a₀))
include un

theorem exact {T : Finset _} (ha : a ∉ T) (h0 : a₀ ∉ insert a T) {x} (hx : x ∈ 𝐙 (i + 1))
    (H : ∀ b ∈ insert a T, κ (some b) (i + 1) (i + 1 + 1) x ∈ 𝐁 _) :
    ∃ z ∈ 𝐙 i, (∀ b ∈ T, κ (some b) i (i + 1) z ∈ 𝐁 _) ∧ x - κ (some a) i (i + 1) z ∈ 𝐁 _ := by
  rw [Finset.mem_insert, not_or] at h0
  obtain ⟨l, ml, ll⟩ : ∃ l : List (Fin (r + 1)), (∀ b, b ≠ a₀ → b ≠ a → b ∈ l) ∧ l.length + 2 = r + 1 :=
    ⟨({a₀, a}ᶜ : Finset _).toList, by simp +contextual, by
      rw [Finset.length_toList, ← Finset.card_pair h0.1, Finset.card_compl_add_card, Fintype.card_fin]⟩
  have all : ∀ i, 𝐙 i ≤ G κ (spanPSupIU p u) (k - r) (a :: l) i := by
    obtain ⟨y, yZ, -, -, -, ind⟩ := base h
    refine ind _ (fun _ => boundary_le_span) ?_ fun b i x hx hG => ?_
    · generalize a :: l = l
      induction l with
      | nil => simpa [G] using yZ
      | cons _ _ ih => exact Submodule.mem_sup_left ih
    have st := fun b (hb : b ≠ a₀) => G_st h hu ff (a := b) (List.mem_cons.2 (or_iff_not_imp_left.2 (ml b hb))) rfl hG
    by_cases hb : b = a₀; swap; · exact st b hb
    have := rel h hu ff rfl hx
    rw [Fintype.sum_eq_add_sum_compl a₀] at this
    rw [hb, ← Submodule.smul_mem_iff_of_isUnit _ un]
    exact (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun b hb => sc _ (st b (by simpa using hb)))).1 (boundary_le_span this)
  have ad := adm_step h hu ff (m := k - r) (a := a) (l := l) (N := 𝐁) ⟨fun _ => le_rfl, fun b _ _ _ => bockstein_mem_boundaries h b rfl, fun c hc => by
    obtain ⟨v, hv, -, e⟩ := h.top.gen
    exact (e c).1 (hc k (by rw [List.length_cons]; omega) v (all _ hv))⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_bocksteinSpan_cons_iff rfl).1 (all _ hx)
  have an := anti h hu ff rfl rfl (span_le_cycles h hz)
  have y0 := adm_inj h hu ff ad hy (Submodule.mem_comap.2 (by by_mem sub_mem (H a (by simp)) (an.1 a)))
  refine ⟨z, span_le_cycles h hz, fun b hb => ?_, by simpa using y0⟩
  refine adm_inj h hu ff ad (G_st h hu ff (ml b (ne_of_mem_of_not_mem hb h0.2) (ne_of_mem_of_not_mem hb ha)) rfl hz)
    (Submodule.mem_comap.2 ?_)
  by_mem add_mem (sub_mem (an.2 a b) (H b (by simp [hb]))) (bockstein_mem_boundaries h b rfl y0)

theorem vanish {T : Finset _} (h0 : a₀ ∉ T) (hi : i < k - r + T.card) {x} (hx : x ∈ 𝐙 i)
    (H : ∀ b ∈ T, κ (some b) i (i + 1) x ∈ 𝐁 _) : x ∈ 𝐁 i := by
  induction T using Finset.induction generalizing i with
  | empty => exact low h (by simpa using hi) hx
  | insert a T ha ih =>
    obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by omega⟩
    obtain ⟨z, hz, z1, z2⟩ := exact h hu ff un ha h0 hx H
    rw [Finset.card_insert_of_notMem ha] at hi
    by_mem add_mem z2 (bockstein_mem_boundaries h a rfl (ih (fun t => h0 (by simp [t])) (by omega) hz z1))

theorem remove [IsNoetherianRing A] {T : Finset _} (h0 : a₀ ∉ T) (hσ : σ ∉ T) (i) :
    (∀ x ∈ cyc X (PrimeParameterIdeal p u (↑T)ᶜ) i, x ∈ 𝐁 i → x ∈ boundary₂ X (PrimeParameterIdeal p u (↑T)ᶜ) i) ∧
    ∀ x ∈ 𝐙 i, (∀ b ∈ T, κ (some b) i (i + 1) x ∈ 𝐁 _) → ∃ z ∈ cyc X (PrimeParameterIdeal p u (↑T)ᶜ) i, x - z ∈ 𝐁 i := by
  induction T using Finset.induction generalizing i with
  | empty => rw [Finset.coe_empty, Set.compl_empty, PJ_univ_eq_sup_span_range]; exact ⟨fun _ _ => id, fun x hx _ => ⟨x, hx, by simp⟩⟩
  | insert a T ha ih =>
    have := (ff i).1
    obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by omega⟩
    rw [Finset.mem_insert, not_or] at hσ
    have ih := ih (fun t => h0 (by simp [t])) hσ.2
    rw [PJ_compl_eq_sup_span (a := a) (J := ↑T) ha, ← Finset.coe_insert] at ih
    have nJ : ∀ b ∈ insert a T, b ∉ (↑(insert a T) : Set (Fin (r + 1)))ᶜ := fun b hb t => t hb
    generalize (↑(insert a T) : Set (Fin (r + 1)))ᶜ = J at ih nJ ⊢
    have aJ := nJ a (by simp)
    have C : Col (PrimeParameterIdeal p u J) (u a) (PrimeParameterIdeal p u J) := col_reg (hu.reg J a (Ne.symm hσ.1) aJ)
    have S : ∀ x ∈ 𝐙 (i + 1), (∀ b ∈ insert a T, κ (some b) (i + 1) (i + 1 + 1) x ∈ 𝐁 _) →
        ∃ z ∈ cyc X (PrimeParameterIdeal p u J) (i + 1), x - z ∈ 𝐁 _ ∧ u a • z ∈ boundary₂ X (PrimeParameterIdeal p u J) _ := fun x hx H => by
      obtain ⟨y, hy, y1, y2⟩ := exact h hu ff un ha h0 hx H
      obtain ⟨w, hw, w1⟩ := (ih i).2 y hy y1
      obtain ⟨z, hz⟩ := conn rfl hw
      exact ⟨z, connecting_mem_cycles ff C rfl hz, by by_mem add_mem (add_mem y2 (bockstein_mem_boundaries h a rfl w1)) (bockstein_sub_mem_boundaries h aJ rfl hz), (mem_boundaries_iff₂ rfl).2 ⟨w, hz⟩⟩
    have M := fun x hx H => mid ff C hx ((ih (i + 1)).1 x (Zmono le_sup_left hx) H)
    have N : (cyc X (PrimeParameterIdeal p u J) (i + 1)).map (LinearMap.lsmul A _ (u a)) ≤ boundary₂ X (PrimeParameterIdeal p u J) _ := le_of_nakayama (hu.u_mem a) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, z1, z2⟩ := S x (Zmono primeParameterIdeal_le_span_sup_span hx) fun b hb => by
        simpa using bockstein_sub_mem_boundaries h (nJ b hb) rfl (y := x) (z := 0) (by simpa using (mem_cycles_iff rfl).1 hx)
      obtain ⟨w, hw, w1⟩ := M _ (sub_mem hx hz) z1
      refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
      simp only [LinearMap.lsmul_apply]
      by_mem add_mem z2 (sc (u a) w1))
    refine ⟨fun x hx H => ?_, fun x hx H => (S x hx H).imp fun _ t => ⟨t.1, t.2.1⟩⟩
    obtain ⟨w, hw, w1⟩ := M x hx H
    simpa using add_mem w1 (N ⟨w, hw, rfl⟩)
end ArtinAllFields.CyclicPatchedModules.OneModule₂
