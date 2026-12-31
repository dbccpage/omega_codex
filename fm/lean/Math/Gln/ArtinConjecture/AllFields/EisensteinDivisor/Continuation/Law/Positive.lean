import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Hartogs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Adjugate
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule Matrix Eis
variable {Λ D U n : Type} [CommRing Λ] [CommRing D] [Fintype n] [DecidableEq n] {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ}
  {γ : U → D} {B B' : Matrix n n Λ} {C C' : Matrix (Fin 2) (Fin 2) Λ}

section hom
variable {ψ : Λ →+* D}

theorem exists_adj (h : S.Presents 𝔶 B B') (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) : ∃ i j, B.adjugate i j ∉ 𝔤 :=
  have := g.prime; (h.mono le g.le).good_iff.1 g

theorem two (h : S.PositiveFor 𝔶 ψ B B' γ) (bad : ¬ S.Good 𝔶) :
    ∃ C C' : Matrix (Fin 2) (Fin 2) Λ, S.PositiveFor 𝔶 ψ C C' γ ∧ ∀ i j, C i j ∈ 𝔶 := by
  have h𝔶 := h.presents.smooth.1
  obtain ⟨C, C', E, F, s, pres, mem, hs, H⟩ := h.presents.two bad
  replace H (D : Type) [CommRing D] (ψ : Λ →+* D) (b c : n → D) (hb : B.map ψ *ᵥ b = 0)
      (hc : c ᵥ* (B + S.q • B').map ψ = 0) : ∃ b' c', C.map ψ *ᵥ b' = 0 ∧ c' ᵥ* (C + S.q • C').map ψ = 0 ∧
      ∀ P : Matrix n n Λ, c' ⬝ᵥ ((F * P * E).map ψ *ᵥ b') = ψ s * ψ s * (c ⬝ᵥ (P.map ψ *ᵥ b)) := by
    obtain ⟨b', hb', eb⟩ := (H D ψ).1 b hb
    obtain ⟨c', hc', ec⟩ := (H D ψ).2 c hc
    refine ⟨b', c', hb', hc', fun P => ?_⟩
    rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, eb, ec, mulVec_smul]
    simp [mul_assoc]
  obtain ⟨b, c, P, hb, hc, hγ, hP⟩ := h.form
  obtain ⟨b', c', hb', hc', e⟩ := H D ψ b c hb hc
  refine ⟨C, C', ⟨h.toModP, pres, b', c', fun a => F * P a * E, hb', hc', fun a => ?_, fun 𝔤 le g => ?_⟩, mem⟩
  · obtain ⟨t, ht, e'⟩ := hγ a
    exact ⟨_, h𝔶.mul_notMem (h𝔶.mul_notMem hs hs) ht, by rw [e, ← e']; simp [mul_assoc]⟩
  have := g.prime
  obtain ⟨a, ha⟩ := hP 𝔤 le g
  obtain ⟨i, j, hij⟩ := exists_adj h.presents le g
  obtain ⟨i', j', hij'⟩ := exists_adj pres le g
  have hs' : s ∉ 𝔤 := fun e => hs (le e)
  have hp := p_mem g.le
  have det : B.det ∈ 𝔤 := by
    obtain ⟨t, ht, t', -, e⟩ := h.presents.det₂
    exact (this.mem_or_mem (e ▸ 𝔤.mul_mem_left t' (g.le (Ideal.subset_span (by simp))))).resolve_left
      fun e => ht (le e)
  refine ⟨a, fun bad => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at ha hij hij' hs' hp det bad
  generalize Ideal.Quotient.mk 𝔤 = π at ha hij hij' hs' hp det bad
  have hb : B.map π *ᵥ (fun k => π (B.adjugate k j)) = 0 := funext fun l => by
    simpa [mul_apply, det, mulVec, dotProduct] using congrArg π (congrFun₂ (mul_adjugate B) l j)
  have hc : (fun k => π (B.adjugate i k)) ᵥ* B.map π = 0 := funext fun l => by
    simpa [mul_apply, det, vecMul, dotProduct] using congrArg π (congrFun₂ (adjugate_mul B) i l)
  obtain ⟨b', c', hb', hc', e⟩ := H _ π _ _ hb ((congrArg _ (map_twist hp)).trans hc)
  rw [map_twist hp] at hc'
  have e₁ := adj_form hb hc (P a) i j
  have e₂ := adj_form hb' hc' (F * P a * E) i' j'
  rw [bad, mul_zero, e] at e₂
  exact mul_ne_zero hij' (mul_ne_zero (mul_ne_zero hs' hs')
    (right_ne_zero_of_mul (e₁.trans_ne (mul_ne_zero (mul_ne_zero hij hij) ha)))) e₂

theorem exists_of_dvd (site : S.Site 𝔶 ψ) (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶) {x : Λ}
    (e : (S.p : D) ∣ ψ x) : ∃ s ∉ 𝔶, ∃ a b c : Λ, s * x = a * S.p + b * C.det + c * trace (C.adjugate * C') := by
  obtain ⟨t, ht, hJ⟩ := site.generic x e
  obtain ⟨a, y, hy, e⟩ := Ideal.mem_span_insert.1 hJ
  obtain ⟨s, hs, hy⟩ := (h.memAt_eis mem y).1 ⟨1, site.isPrime.one_notMem, by rwa [one_mul]⟩
  obtain ⟨b, c, e'⟩ := Ideal.mem_span_pair.1 hy
  obtain ⟨k, hk⟩ := S.pow
  rw [hk, Nat.cast_pow] at e'
  exact ⟨_, site.isPrime.mul_notMem hs ht, s * a + c * S.p ^ k * C'.det, b, c, by linear_combination s * e - e'⟩

theorem coord_rel {ι : Type} [Fintype ι] {τ : ι → Λ} (h : CoordAt 𝔶 τ) (c : ι → Λ) (e : ∑ i, c i * τ i = 0)
    (i : ι) : c i ∈ 𝔶 := by
  obtain ⟨_, _, -, h⟩ := h
  refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔶) 𝔶 _).1
    (h (fun i => algebraMap _ _ (c i)) ?_ i)
  simp only [← map_mul, ← map_sum, e, _root_.map_zero, zero_mem]

theorem trace_adj (C X : Matrix (Fin 2) (Fin 2) Λ) :
    trace (C.adjugate * X) = C 1 1 * X 0 0 - C 0 1 * X 1 0 - C 1 0 * X 0 1 + C 0 0 * X 1 1 := by
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]; simp [adjugate_fin_two]; ring

theorem linear_eq (site : S.Site 𝔶 ψ) (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶)
    {X : Matrix (Fin 2) (Fin 2) Λ} (e : (S.p : D) ∣ ψ (trace (X * C.adjugate))) :
    ∃ s ∉ 𝔶, ∃ c : Λ, ∀ i j, (s • X - c • C') i j ∈ 𝔶 := by
  obtain ⟨s, hs, a, b, c, e⟩ := exists_of_dvd site h mem e
  rw [trace_mul_comm, trace_adj, trace_adj, det_fin_two] at e
  have := coord_rel (h.coord mem) ![-a, s * X 1 1 - c * C' 1 1 - b * C 1 1, b * C 1 0 - (s * X 1 0 - c * C' 1 0),
    -(s * X 0 1 - c * C' 0 1), s * X 0 0 - c * C' 0 0] (by simp [Fin.sum_univ_five]; linear_combination e)
  refine ⟨s, hs, c, ?_⟩
  simp only [Fin.forall_fin_two]
  exact ⟨⟨this 4, neg_mem_iff.1 (this 3)⟩, (𝔶.sub_mem_iff_right (𝔶.mul_mem_left b (mem 1 0))).1 (this 2),
    (𝔶.sub_mem_iff_left (𝔶.mul_mem_left b (mem 1 1))).1 (this 1)⟩

end hom

variable [Algebra Λ D]
local notation "ψ" => algebraMap Λ D

def form (b c : n → D) : Matrix n n Λ →ₗ[Λ] D where
  toFun P := ∑ l, ∑ k, P l k • (b k * c l)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

omit [DecidableEq n] in
theorem form_eq (b c : n → D) (P : Matrix n n Λ) : c ⬝ᵥ (P.map ψ *ᵥ b) = form b c P := by
  simp only [dotProduct, mulVec, Finset.mul_sum, map_apply]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; ring

omit [DecidableEq n] in
theorem form_mem {b c : n → D} {P : Matrix n n Λ} {N : Submodule Λ D} (h : ∀ k l, P l k • (b k * c l) ∈ N) :
    form b c P ∈ N := N.sum_mem fun l _ => N.sum_mem fun k _ => h k l

theorem exists_gen [𝔤.IsPrime] (site : S.Site 𝔶 ψ) (h : S.PositiveFor 𝔶 ψ B B' γ) {b c : n → D}
    {P : U → Matrix n n Λ} (hb : B.map ψ *ᵥ b = 0) (hc : c ᵥ* (B + S.q • B').map ψ = 0)
    (hγ : ∀ a, ∃ s ∉ 𝔶, ψ s * γ a = c ⬝ᵥ ((P a).map ψ *ᵥ b)) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) :
    ∃ i j, ¬ (S.p : D) ∣ b i * c j ∧ ∀ a, γ a ∈ loc 𝔤 0 (Λ ∙ (b i * c j)) := by
  obtain ⟨i, j, hij⟩ := exists_adj h.presents le g
  have hij' : (B + S.q • B').adjugate i j ∉ 𝔤 := by
    rwa [← Ideal.Quotient.eq_zero_iff_mem, ← adj_map, map_twist (Ideal.Quotient.eq_zero_iff_mem.2 (p_mem g.le)),
      adj_map, Ideal.Quotient.eq_zero_iff_mem]
  have H (a : U) : γ a ∈ loc 𝔤 0 (Λ ∙ (b i * c j)) := by
    obtain ⟨s, hs, e⟩ := hγ a
    refine mem_of_congr (fun e => hs (le e)) (g := form b c (P a)) (form_mem fun k l => smul_mem _ _ ?_)
      (by rw [e, form_eq, sub_self])
    refine mem_single.2 ⟨_, g.prime.mul_notMem hij hij', B.adjugate k j * (B + S.q • B').adjugate i l, ?_⟩
    rw [map_mul, map_mul, mul_mul_mul_comm, adj_right hb, adj_left hc, mul_mul_mul_comm, sub_self]
  refine ⟨i, j, fun d => ?_, H⟩
  obtain ⟨a, ha⟩ := h.ne
  obtain ⟨s, hs, r, e⟩ := mem_single.1 (loc_weak le_rfl (dvd_zero (S.p : D)) (H a))
  exact site.prime.not_dvd_mul (not_dvd (site_good site le g) hs) ha (by dvd_by e.add (d.mul_left (ψ r)))

theorem isLaw (site : S.Site 𝔶 ψ) (h : S.PositiveFor 𝔶 ψ B B' γ) : S.IsLaw 𝔶 ψ γ := by
  refine ⟨h.toModP, fun k a 𝔤 le g o ho => ?_⟩
  have := g.prime
  have st := site_good site le g
  obtain ⟨b, c, P, hb, hc, hγ, hP⟩ := h.form
  obtain ⟨i, j, -, H⟩ := exists_gen site h hb hc hγ le g
  obtain ⟨a', ha'⟩ := hP 𝔤 le g
  obtain ⟨s, -, e⟩ := hγ a'
  have d := adj_form_mod hb hc (P a') i j
  rw [← e] at d
  refine mem_single.1 (loc_weak le_rfl (dvd_zero _) (mem_trans (H a)
    (asc_of_mem st (dvd_zero _) (ne st h.toModP ho) (H o) ?_).symm.mem))
  exact mem_trans (x := γ a') (mem_single.2 ⟨_, ha', B.adjugate i j * s, by dvd_by d.neg_right⟩)
    (mem_single.2 ⟨_, ho, S.dL a', by dvd_by h.prop a' o⟩)

theorem exists_span [𝔶.IsPrime] (site : S.Site 𝔶 ψ) (h : S.PositiveFor 𝔶 ψ C C' γ) (mem : ∀ i j, C i j ∈ 𝔶) :
    ∃ b c : Fin 2 → D, C.map ψ *ᵥ b = 0 ∧ c ᵥ* (C + S.q • C').map ψ = 0 ∧
      (∀ a, ∃ s ∉ 𝔶, ∃ P : Matrix (Fin 2) (Fin 2) Λ, ψ s * γ a = c ⬝ᵥ (P.map ψ *ᵥ b)) ∧
      ∀ i j, b i * c j ∈ loc 𝔶 0 (span Λ (Set.range γ)) := by
  obtain ⟨b, c, P, hb, hc, hγ, hP⟩ := h.form
  refine ⟨b, c, hb, hc, fun a => let ⟨s, hs, e⟩ := hγ a; ⟨s, hs, _, e⟩, ?_⟩
  have nodal := h.presents.nodal
  obtain ⟨𝔢, le₀, g₀, -⟩ := nodal.exists_good
  have := g₀.prime
  obtain ⟨i, j, hij, -⟩ := exists_gen site h hb hc hγ le₀ g₀
  choose s hs e using hγ
  obtain ⟨τ, hτ⟩ : ∃ τ : Matrix (Fin 2) (Fin 2) Λ →ₗ[Λ] D, ∀ X, ψ (trace (X * C.adjugate)) = τ X :=
    ⟨Algebra.linearMap Λ D ∘ₗ traceLinearMap _ Λ Λ ∘ₗ LinearMap.mulRight Λ C.adjugate, fun _ => rfl⟩
  have d (a : U) := adj_form_mod hb hc (P a) i j
  simp only [← e, hτ] at d
  have prop (a o : U) : (S.p : D) ∣ τ (P a) * ψ (s o * S.dL o) - ψ (s a * S.dL a) * τ (P o) := by
    refine (site.prime.dvd_or_dvd ?_).resolve_left hij
    dvd_by (((d o).mul_left (ψ (s a * S.dL a))).sub ((d a).mul_left (ψ (s o * S.dL o)))).add
      ((h.prop a o).mul_left (ψ (C.adjugate i j * s a * s o)))
  obtain ⟨o, ho⟩ := hP 𝔢 le₀ g₀
  have ho' : ¬ (S.p : D) ∣ τ (P o) := hτ _ ▸ not_dvd (site_good site le₀ g₀) ho
  obtain ⟨t, ht, r, et⟩ := mem_single.1 (hartogs_one site nodal (f := ψ (s o * S.dL o)) ho' fun 𝔤 _ le g =>
    let ⟨a, ha⟩ := hP 𝔤 le g; mem_single.2 ⟨_, ha, s a * S.dL a, by rw [hτ]; exact prop a o⟩)
  have sing : S.sing ≤ (loc 𝔶 (S.p : D) ((span Λ (Set.range P)).map τ)).comap (Algebra.linearMap Λ D) := by
    refine sup_le (fun x hx => ⟨1, site.isPrime.one_notMem, 0, zero_mem _, by simpa using dvd_of_mem site hx⟩)
      (span_le.2 (Set.range_subset_iff.2 fun a => ⟨_, site.isPrime.mul_notMem ht (hs a), _,
        map_mul_mem r (mem_map_of_mem (subset_span ⟨a, rfl⟩)), (site.prime.dvd_or_dvd ?_).resolve_left ho'⟩))
    rw [Algebra.linearMap_apply]
    dvd_by (et.mul_left (τ (P a))).sub ((prop a o).mul_left (ψ t))
  have hT (k l : Fin 2) : b k * c l ∈ LinearMap.range (form (Λ := Λ) b c) :=
    ⟨Matrix.single l k 1, by fin_cases k <;> fin_cases l <;> simp [form]⟩
  refine fun k l => nakayama (fg_range _) ?_ (hT k l)
  rintro _ ⟨X, rfl⟩
  obtain ⟨u, hu, hX⟩ := (h.presents.memAt_sing mem (trace (X * C.adjugate))).2 ⟨1, site.isPrime.one_notMem,
    Ideal.mem_span_range_iff_exists_fun.2 ⟨![0, X 1 1, -X 1 0, -X 0 1, X 0 0], by
      rw [trace_mul_comm, trace_adj]; simp [Fin.sum_univ_five]; ring⟩⟩
  obtain ⟨v, hv, _, ⟨Q, hQ, rfl⟩, dv⟩ := mem_of_congr (f := τ X) hu (sing hX) (by simp [hτ])
  obtain ⟨w, hw, x, H⟩ := linear_eq site h.presents mem (X := v • X - Q)
    (by rwa [hτ, map_sub, τ.map_smul, Algebra.smul_def])
  have hQ' : Q ∈ (loc 𝔶 0 (span Λ (Set.range γ))).comap (form b c) :=
    span_le.2 (Set.range_subset_iff.2 fun a => mem_comap.2 (by
      rw [← form_eq, ← e]; exact map_mul_mem _ (le_loc (subset_span ⟨a, rfl⟩)))) hQ
  refine mem_of_congr (site.isPrime.mul_notMem hw hv) (add_mem (map_mul_mem w (loc_mono le_sup_left hQ'))
    (le_loc (mem_sup_right (form_mem (P := w • (v • X - Q) - x • C') fun k l => smul_mem_smul (H l k) (hT k l))))) ?_
  simp only [map_sub, LinearMap.map_smul, ← form_eq b c C', form_eq_zero site hb hc]
  dvd_by dvd_refl (0 : D)

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
