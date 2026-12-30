import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.NormalForm
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open IsLocalRing Matrix
variable {B Λ : Type} [CommRing B] [CommRing Λ]

section
variable {N 𝔞 : Ideal B} {U : Fin 3 → B} {x : B}

theorem exists_coef (h : x ∈ N ⊔ 𝔞 * ideal U) : ∃ μ : Fin 3 → B, (∀ i, μ i ∈ 𝔞) ∧ x - μ ⬝ᵥ U ∈ N := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨μ, hμ, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ U _).1 hb
  exact ⟨μ, hμ, by simpa [Finsupp.sum_fintype, dotProduct]⟩

theorem exists_lin (h : x ∈ N ⊔ ideal U) : ∃ μ : Fin 3 → B, x - μ ⬝ᵥ U ∈ N :=
  let ⟨μ, _, e⟩ := exists_coef (N := N) (𝔞 := ⊤) (U := U) (x := x) (by rwa [Ideal.top_mul]); ⟨μ, e⟩

theorem exists_quad (h : x ∈ N ⊔ ideal U * ideal U) : ∃ ν : Fin 3 → Fin 3 → B, x - (fun i => ν i ⬝ᵥ U) ⬝ᵥ U ∈ N := by
  obtain ⟨μ, hμ, e⟩ := exists_coef h
  choose ν hν using fun i => Ideal.mem_span_range_iff_exists_fun.1 (hμ i)
  exact ⟨ν, by simpa only [dotProduct, hν] using e⟩
end

theorem exists_local [IsNoetherianRing B] {𝔠 𝔮 : Ideal B} [𝔠.IsPrime] [𝔮.IsPrime] (le : 𝔠 ≤ 𝔮) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsLocalRing O) (_ : IsNoetherianRing O) (f : B →+* O),
      RingHom.ker f = 𝔠 ∧ (maximalIdeal O).comap f = 𝔮 := by
  let Q := 𝔮.map (Ideal.Quotient.mk 𝔠)
  have : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa)
  refine ⟨Localization.AtPrime Q, _, inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔠), ?_, ?_⟩
  · rw [RingHom.ker_comp_of_injective _ (FaithfulSMul.algebraMap_injective _ _), Ideal.mk_ker]
  · ext x
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).trans (Ideal.mem_quotient_iff_mem le)

theorem exists_between [IsNoetherianRing B] {a b c : Ideal B} [a.IsPrime] [b.IsPrime] [c.IsPrime] (h : a < b) (h' : b < c) {x : B}
    (hx : x ∈ c) : ∃ d : Ideal B, d.IsPrime ∧ x ∈ d ∧ a < d ∧ d < c :=
  let ⟨d, e⟩ := PrimeSpectrum.exist_mem_one_of_mem_two (p₀ := ⟨a, ‹_›⟩) (p₁ := ⟨b, ‹_›⟩) (p₂ := ⟨c, ‹_›⟩) h h' hx
  ⟨d.1, d.2, e⟩

open Polynomial in
theorem exists_curve [IsNoetherianRing B] {K : Ideal B[X]} {𝔬 : Ideal B} [hK : K.IsPrime] [ho : 𝔬.IsPrime] (le : K ≤ 𝔬.map C) {a b : B}
    (hb : b ∈ 𝔬) (ne : C b ∉ K) (rel : X * C b - C a ∈ K) : ∃ 𝔮 : Ideal B, 𝔮.IsPrime ∧ b ∈ 𝔮 ∧ K.comap C < 𝔮 ∧ 𝔮 < 𝔬 := by
  have hX : X ∉ 𝔬.map C := fun h => ho.one_notMem (by simpa using Ideal.mem_map_C_iff.1 h 1)
  have : (𝔬.map C).IsPrime := (Ideal.isPrime_map_C_iff_isPrime 𝔬).2 ho
  obtain ⟨Q, _, hQ, h1, h2⟩ := exists_between (c := 𝔬.comap constantCoeff) (x := X)
    (SetLike.lt_iff_le_and_exists.2 ⟨le, _, Ideal.mem_map_of_mem _ hb, ne⟩)
    (SetLike.lt_iff_le_and_exists.2 ⟨fun f h => Ideal.mem_map_C_iff.1 h 0, X, by simp, hX⟩) (by simp)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt h2
  refine exists_between (b := Q.comap C) (SetLike.lt_iff_le_and_exists.2 ⟨Ideal.comap_mono h1.le, a, ?_, fun h => ?_⟩)
    (SetLike.lt_iff_le_and_exists.2 ⟨fun x hx => by simpa using h2.le hx, f.coeff 0, hf, fun h => hf' ?_⟩) hb
  · exact (Submodule.sub_mem_iff_right _ (Q.mul_mem_right _ hQ)).1 (h1.le rel)
  · exact hK.mul_notMem (fun h => hX (le h)) ne ((Submodule.sub_mem_iff_left K h).1 rel)
  · rw [← divX_mul_X_add f]; exact Q.add_mem (Q.mul_mem_left _ hQ) h

theorem exists_point {𝔮 𝔬 : Ideal B} [hq : 𝔮.IsPrime] [ho : 𝔬.IsPrime] {r p : B} (le : 𝔮 ≤ 𝔬) (hr : r ∈ 𝔬) (hr' : r ∉ 𝔮) (hp : p ∉ 𝔬)
    (gen : 𝔬 ≤ Ideal.span {r} ⊔ 𝔮) (ne : Ideal.span {p} ⊔ 𝔮 ≠ ⊤) : ∃ 𝔤 : Ideal B, 𝔤.IsPrime ∧ 𝔮 ≤ 𝔤 ∧ p ∈ 𝔤 ∧ r ∉ 𝔤 := by
  have : r ∉ (Ideal.span {p} ⊔ 𝔮).radical := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact ne ((Ideal.eq_top_iff_one _).2 (by simpa using hk))
    | succ k ih =>
      obtain ⟨a, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 hk
      have : a * p ∈ 𝔬 := (𝔬.add_mem_iff_left (le hb)).1 (e ▸ 𝔬.pow_mem_of_mem hr _ k.succ_pos)
      obtain ⟨c, d, hd, rfl⟩ := Ideal.mem_span_singleton_sup.1 (gen ((ho.mem_or_mem this).resolve_right hp))
      refine ih (Ideal.mem_span_singleton_sup.2 ⟨c, r ^ k - c * p, (hq.mem_or_mem ?_).resolve_left hr', by ring⟩)
      convert add_mem (𝔮.mul_mem_right p hd) hb using 1
      linear_combination -e
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at this
  push Not at this
  obtain ⟨𝔤, ⟨h1, h2⟩, h3⟩ := this
  exact ⟨𝔤, h2, le_sup_right.trans h1, h1 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)), h3⟩

namespace Form
variable [IsLocalRing B] {h : ℕ} {π : B →+* Λ} {N : Ideal B} {y : Fin h → B} {p : B} (n : Form π N y p)

theorem exists_ev : ∃ (V : Type) (_ : CommRing V) (v : B →+* V), Function.Surjective v ∧ RingHom.ker v = n.ev ∧
    Three (v p) (v n.r₁) (v n.ω) := by
  let τ := π ∘ Sum.elim y ![n.r₂ + n.q * n.ω]
  let v := (Ideal.Quotient.mk (ideal τ)).comp π
  have c : IsCoord (Sum.elim τ ![π p, π n.r₁, π n.ω]) := coord_congr n.coord (by simp) fun R _ g => by
    simp [τ, Fin.forall_fin_succ]; grind
  have hy {x} : x ∈ ideal y → v x = 0 := map_zero_of_mem v fun i => Ideal.Quotient.eq_zero_iff_mem.2 (mem_ideal τ (.inl i))
  have hr : v (n.r₂ + n.q * n.ω) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (mem_ideal τ (.inr 0))
  refine ⟨_, _, v, Ideal.Quotient.mk_surjective.comp n.onto, le_antisymm ?_ (sup_le (fun b hb => ?_) fun _ => hy), three ?_⟩
  · rw [← RingHom.comap_ker, Ideal.mk_ker, ← map_ideal, Ideal.comap_map_of_surjective' _ n.onto]
    refine sup_le (ideal_le.2 ?_) (n.ker_le.trans le_sup_left)
    simpa [n.r₂_mem] using ideal_le.1 n.y_le
  · obtain ⟨c, d, e⟩ := Ideal.mem_span_pair.1 ((n.eis b).1 hb)
    have h1 : v (n.y₁ * n.r₂ - n.y₂ * n.r₁) = 0 := by simp [hy n.y₁_mem, hy n.y₂_mem]
    have h2 : v (n.r₂ + n.ω * (n.y₁ + n.q)) = 0 := by simpa [hy n.y₁_mem, mul_comm] using hr
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [← e]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.1 h1)) (Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.1 h2))
  · convert coord_quot c _ Ideal.Quotient.mk_surjective Ideal.mk_ker using 1
    ext i; fin_cases i <;> rfl

structure Meets (𝔠 𝔮 : Ideal B) : Prop where
  prime : 𝔠.IsPrime
  prime' : 𝔮.IsPrime
  le : N ≤ 𝔠
  le' : 𝔠 ≤ 𝔮
  not_le : ¬ ideal n.U ≤ 𝔠
  ev : n.ev ≤ 𝔮
  q : n.q ∉ 𝔮
  r : n.r₁ ∉ 𝔮 ∨ n.r₂ ∉ 𝔮

theorem meets : n.Meets n.𝔢 n.ev := by
  obtain ⟨V, _, v, -, ker, T⟩ := n.exists_ev
  obtain ⟨e, he⟩ := n.pow
  have := T.dom
  have pr : n.ev.IsPrime := ker ▸ RingHom.ker_isPrime v
  have hq : n.q ∉ n.ev := by simp [← ker, he, T.prime_p.ne_zero]
  exact ⟨n.prime, pr, n.le, fun b hb => (pr.mem_or_mem (n.contains b hb)).resolve_left hq, n.not_le, le_rfl, hq,
    .inl fun h => T.prime_r.ne_zero (ker.ge h)⟩

variable [IsNoetherianRing B] {n} {𝔠 𝔮 : Ideal B}

theorem Meets.quad (M : n.Meets 𝔠 𝔮) (ν : Fin 3 → Fin 3 → B) (hν : (fun i => ν i ⬝ᵥ n.U) ⬝ᵥ n.U ∈ 𝔠) : ν 0 0 ∈ 𝔮 := by
  have := M.prime; have := M.prime'
  obtain ⟨O, _, _, _, _, f, rfl, hq⟩ := exists_local M.le'
  let J := (ideal n.U).map f
  have key {a b : B} {i j} (ha : a ∈ ideal y) (hb : b ∉ 𝔮) (e : a * n.U i + b * n.U j ∈ N ⊔ ideal n.U * ideal n.U) :
      f (n.U j) ∈ maximalIdeal O * J := by
    subst hq
    have e := Ideal.mem_map_of_mem f e
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker f).2 M.le, bot_sup_eq, Ideal.map_mul, map_add, map_mul, map_mul] at e
    have e := Ideal.mul_mono_left (Ideal.map_le_iff_le_comap.2 (n.U_le.trans M.ev)) e
    exact (Ideal.unit_mul_mem_iff_mem _ (not_not.1 hb : IsUnit (f b))).1 ((Ideal.add_mem_iff_right _
      (Ideal.mul_mem_mul (I := maximalIdeal O) (M.ev (n.y_le ha)) (Ideal.mem_map_of_mem f (mem_ideal n.U i)))).1 e)
  have h1 := M.r.elim (key n.y₁_mem · n.rel₁) (key n.y₂_mem · n.rel₂)
  have h2 := key (neg_mem n.y₂_mem) (fun e => M.q ((𝔮.add_mem_iff_right (M.ev (n.y_le n.y₁_mem))).1 e)) n.rel₃
  have hJ : J ≤ Ideal.span {f (n.U 0)} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      (Ideal.map_le_iff_le_comap.2 (ideal_le.2 fun i => Ideal.mem_comap.2 ?_))
    fin_cases i
    exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), Ideal.mem_sup_right h1, Ideal.mem_sup_right h2]
  have ne : f (n.U 0) ≠ 0 := fun e => M.not_le ((Ideal.map_eq_bot_iff_le_ker f).1 (by simpa [e] using hJ))
  obtain ⟨a, ha, ea⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right hJ h1)
  obtain ⟨b, hb, eb⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right hJ h2)
  have e : (fun i => (f ∘ ν i) ⬝ᵥ ![1, a, b]) ⬝ᵥ ![1, a, b] = 0 := mul_left_cancel₀ (pow_ne_zero 2 ne) (by
    simp [dotProduct, Fin.sum_univ_three, ← ea, ← eb, -mul_eq_zero] at hν ⊢
    linear_combination hν)
  refine hq.le ((residue_eq_zero_iff _).1 ?_)
  simpa [dotProduct, Fin.sum_univ_three, (residue_eq_zero_iff _).2 ha, (residue_eq_zero_iff _).2 hb] using congrArg (residue O) e

theorem Meets.lin (M : n.Meets 𝔠 𝔮) (μ : Fin 3 → B) (hμ : μ ⬝ᵥ n.U ∈ 𝔠) : μ 0 ∈ 𝔮 :=
  M.quad (fun _ => μ) (𝔠.sum_mem fun _ _ => 𝔠.mul_mem_right _ hμ)

theorem Meets.lin' (M : n.Meets 𝔠 𝔮) {𝔞 : Ideal B} (μ : Fin 3 → B) (hμ : μ ⬝ᵥ n.U ∈ 𝔠 ⊔ 𝔞 * ideal n.U) : μ 0 ∈ 𝔮 ⊔ 𝔞 := by
  obtain ⟨a, ha, e⟩ := exists_coef hμ
  exact Submodule.mem_sup.2 ⟨_, M.lin (μ - a) (by rwa [sub_dotProduct]), _, ha 0, by simp⟩

variable (n)

theorem tip {ϱ : Fin 3 → B} (hϱ : n.y₁ * n.r₂ - n.y₂ * n.r₁ - ϱ ⬝ᵥ n.U ∈ N) {ν : Fin 3 → Fin 3 → B}
    (hν : n.y₁ * n.U 0 + n.r₁ * n.U 1 - (fun i => ν i ⬝ᵥ n.U) ⬝ᵥ n.U ∈ N) :
    IsUnit (ν 0 0) ∧ ∃ a b, IsUnit a ∧ ϱ 0 + n.q * (a * n.ω + b * n.r₁) ∈ n.ev := by
  obtain ⟨V, _, v, onto, ker, T⟩ := n.exists_ev
  obtain ⟨e, he⟩ := n.pow
  have := T.dom
  have : IsLocalRing V := .of_surjective' v onto
  have M := n.meets
  obtain ⟨a, ha⟩ := exists_lin (n.coll n.y₁_mem)
  obtain ⟨b, hb⟩ := exists_lin (n.coll n.y₂_mem)
  obtain ⟨l, hl, det⟩ := n.det
  obtain ⟨m, hm⟩ := exists_lin hl
  obtain ⟨κ, hκ⟩ := exists_quad n.rel₂
  obtain ⟨x, hx, z, hz, gen⟩ := Submodule.mem_sup.1 n.gen
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hx
  have e0 := ker.ge n.r₂_mem
  have e1 := ker.ge <| M.lin (fun i => ϱ i - n.r₂ * a i + n.r₁ * b i) (by
    convert sub_mem (sub_mem (n.𝔢.mul_mem_left n.r₂ ha) (n.𝔢.mul_mem_left n.r₁ hb)) (n.le hϱ) using 1
    simp only [dotProduct, Fin.sum_univ_three]; ring)
  have e2 := ker.ge <| sup_le le_rfl n.U_le <| M.lin' (fun i => ϱ i - n.q * m i) (by
    convert add_mem det (Ideal.mem_sup_left (sub_mem (n.𝔢.mul_mem_left n.q hm) (n.le hϱ))) using 1
    simp only [dotProduct, Fin.sum_univ_three]; ring)
  have e3 := ker.ge <| M.quad (fun i j => ![1, 0, 0] i * ϱ j - n.r₂ * ν i j + n.r₁ * κ i j) (n.le (by
    convert sub_mem (sub_mem (N.mul_mem_left n.r₂ hν) (N.mul_mem_left n.r₁ hκ)) (N.mul_mem_left (n.U 0) hϱ) using 1
    simp only [dotProduct, Fin.sum_univ_three, cons_val]; ring))
  have e4 := (residue_eq_zero_iff _).2 <| (map_mem_max onto).2 <| sup_le (le_maximalIdeal M.prime'.ne_top) le_rfl <|
    M.lin' (fun i => ![1, 0, 0] i - c * a i - d * b i) (by
      convert add_mem hz (Ideal.mem_sup_left (add_mem (n.𝔢.mul_mem_left c ha) (n.𝔢.mul_mem_left d hb))) using 1
      simp only [dotProduct, Fin.sum_univ_three, cons_val]; linear_combination -gen)
  simp only [RingHom.mem_ker, map_add, map_sub, map_mul, map_one, cons_val] at e0 e1 e2 e3 e4
  have hq : v n.q = v p ^ (e + 1) := by rw [he, map_pow]
  obtain ⟨w, hw⟩ : v n.q ∣ v (b 0) := by
    have : v n.q ∣ v n.r₁ * v (b 0) := ⟨-v (m 0) - v n.ω * v (a 0), by linear_combination e1 - e2 + v (a 0) * e0⟩
    rw [hq] at this ⊢
    exact T.prime_p.pow_dvd_of_dvd_mul_left _ T.pr this
  obtain ⟨w, rfl⟩ := onto w
  have ua : v (a 0) ∉ maximalIdeal V := fun h => by
    simp [(residue_eq_zero_iff _).2 h, hw, hq, (residue_eq_zero_iff (v p)).2 T.prime_p.2.1] at e4
  have dvd : v n.r₁ ∣ v n.q * v n.ω * (v (a 0) - v (ν 0 0)) :=
    ⟨v (κ 0 0) - v (b 0), by linear_combination e1 - e3 + (v (a 0) - v (ν 0 0)) * e0⟩
  have dvd := (T.prime_r.dvd_or_dvd dvd).resolve_left (T.prime_r.not_dvd_mul (hq ▸ fun h => T.rp (T.prime_r.dvd_of_dvd_pow h)) T.rω)
  refine ⟨not_not.1 fun h => ua ?_, a 0, w, not_not.1 fun h => ua ((map_mem_max onto).2 h), ker.le ?_⟩
  · exact (Submodule.sub_mem_iff_left _ ((map_mem_max onto).2 h)).1 ((maximalIdeal V).mem_of_dvd dvd T.prime_r.2.1)
  · simp only [RingHom.mem_ker, map_add, map_mul]
    linear_combination e1 + v (a 0) * e0 - v n.r₁ * hw

omit [IsNoetherianRing B] in
theorem vertex_prime : n.vertex.IsPrime ∧ p ∉ n.vertex ∧ ¬ IsUnit p := by
  obtain ⟨V, _, v, onto, ker, T⟩ := n.exists_ev
  rw [vertex, ← ker, ← Ideal.comap_map_of_surjective' v onto, Ideal.map_span, Set.image_pair]
  exact ⟨T.prime.comap v, T.notMem, fun h => T.prime_p.2.1 (h.map v)⟩

theorem exists_good [𝔠.IsPrime] [h𝔮 : 𝔮.IsPrime] (hN : N ≤ 𝔠) (hy : ideal y ≤ 𝔠) (ne : n.U 1 ∉ 𝔠) (le : 𝔠 ≤ 𝔮) (h1 : n.U 1 ∈ 𝔮)
    (lt : 𝔮 < n.vertex) : ∃ 𝔤 : Ideal B, 𝔤.IsPrime ∧ 𝔠 ⊔ n.ev ≤ 𝔤 ∧ p ∈ 𝔤 ∧ n.r₁ ∉ 𝔤 := by
  obtain ⟨ho, hp, nu⟩ := n.vertex_prime
  have hq : n.q ∉ n.vertex := by obtain ⟨e, he⟩ := n.pow; rw [he]; exact fun h => hp (ho.mem_of_pow_mem _ h)
  have hq' : n.q ∉ 𝔮 := fun h => hq (lt.le h)
  obtain ⟨ϱ, hϱ⟩ := exists_lin n.L_mem
  obtain ⟨ν, hν⟩ := exists_quad n.rel₁
  obtain ⟨κ, hκ⟩ := exists_quad n.rel₃
  obtain ⟨uν, a, b, ua, e⟩ := n.tip hϱ hν
  have hU : ideal n.U ≤ 𝔮 := by
    obtain ⟨O, _, _, _, _, f, rfl, hf⟩ := exists_local lt.le
    have e1 := le (hN hν)
    have e2 := le (hN hκ)
    have y1 : f n.y₁ = 0 := le (hy n.y₁_mem)
    have y2 : f n.y₂ = 0 := le (hy n.y₂_mem)
    have h1 : f (n.U 1) = 0 := h1
    simp only [RingHom.mem_ker, dotProduct, Fin.sum_univ_three, map_add, map_sub, map_mul, map_neg, y1, y2, h1] at e1 e2
    have : f (n.U 2) * f (ν 0 0 * (n.q - (κ 0 2 + κ 2 0) * n.U 0 - κ 2 2 * n.U 2) + κ 0 0 * ((ν 0 2 + ν 2 0) * n.U 0 + ν 2 2 * n.U 2)) = 0 := by
      simp only [map_add, map_sub, map_mul]
      linear_combination f (ν 0 0) * e2 - f (κ 0 0) * e1
    have h2 := (mul_eq_zero.1 this).resolve_right fun e => hq (hf.le (by
      have r (i) : residue O (f (n.U i)) = 0 := (residue_eq_zero_iff _).2 (hf.ge (Ideal.mem_sup_right (n.U_le (mem_ideal _ i))))
      simpa [r, uν.map f] using congrArg (residue O) e))
    have h0 : f (n.U 0) = 0 := by simpa [h2, (uν.map f).ne_zero] using e1
    refine ideal_le.2 fun i => ?_
    fin_cases i <;> assumption
  have ev : n.ev ≤ 𝔮 := sup_le (sup_le (hN.trans le) hU) (hy.trans le)
  have gen {K : Ideal B} (le : 𝔮 ≤ K) (h : n.r₁ ∈ K) (h' : n.ω ∈ K) : n.vertex ≤ K :=
    sup_le (Ideal.span_le.2 (Set.pair_subset h h')) (ev.trans le)
  have M : n.Meets 𝔠 𝔮 := ⟨‹_›, ‹_›, hN, le, fun h => ne (h (mem_ideal _ _)), ev, hq', not_and_or.1 fun h =>
    lt.not_ge (gen le_rfl h.1 ((h𝔮.mem_or_mem ((𝔮.add_mem_iff_right h.2).1 (ev n.r₂_mem))).resolve_left hq'))⟩
  have h0 := M.lin ϱ ((Submodule.sub_mem_iff_right _
    (sub_mem (𝔠.mul_mem_right _ (hy n.y₁_mem)) (𝔠.mul_mem_right _ (hy n.y₂_mem)))).1 (hN hϱ))
  have rel := (h𝔮.mem_or_mem ((𝔮.add_mem_iff_right h0).1 (ev e))).resolve_left hq'
  have gen {K : Ideal B} (le : 𝔮 ≤ K) (h : n.r₁ ∈ K) : n.vertex ≤ K :=
    gen le h ((K.unit_mul_mem_iff_mem ua).1 ((K.add_mem_iff_left (K.mul_mem_left b h)).1 (le rel)))
  obtain ⟨𝔤, h1, h2, h3⟩ := exists_point (r := n.r₁) lt.le (Ideal.mem_sup_left (Ideal.subset_span (.inl rfl))) (fun h => lt.not_ge (gen le_rfl h)) hp
    (gen le_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (sup_le ((Ideal.span_singleton_le_iff_mem _).2 nu) (le_maximalIdeal h𝔮.ne_top)))
  exact ⟨𝔤, h1, (sup_le le ev).trans h2, h3⟩
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart.Form
