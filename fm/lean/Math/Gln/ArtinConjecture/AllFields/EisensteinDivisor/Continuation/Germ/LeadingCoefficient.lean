import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix Box
namespace Box
variable {X ι κ : Type} [CommRing X] [Fintype ι] {τ : ι → X} {I J : Ideal X}

def IsMon (τ : ι → X) (I : Ideal X) : Prop := ∃ M, I = Ideal.span (mon τ '' M)

theorem IsMon.sup (h : IsMon τ I) (k : IsMon τ J) : IsMon τ (I ⊔ J) := by
  obtain ⟨M, rfl⟩ := h
  obtain ⟨N, rfl⟩ := k
  exact ⟨M ∪ N, by rw [Set.image_union, Ideal.span_union]⟩

theorem isMon_box (f : κ → ι) (d : κ → ℕ) : IsMon τ (box (τ ∘ f) d) := by
  classical
  exact ⟨Set.range fun i => Pi.single (f i) (d i + 1), by
    simp [box, ← Set.range_comp, Function.comp_def, mon_single]⟩

theorem mem_sup_iff {x a : X} : x ∈ Ideal.span {a} ⊔ I ↔ ∃ c, x - a * c ∈ I := by
  rw [Ideal.mem_span_singleton_sup]
  exact ⟨fun ⟨c, b, h, e⟩ => ⟨c, by simpa [← e, mul_comm]⟩, fun ⟨c, h⟩ => ⟨c, _, h, by ring⟩⟩

theorem pow_sub_mem {x y : X} (h : x - y ∈ I) (n : ℕ) : x ^ n - y ^ n ∈ I :=
  I.mem_of_dvd (sub_dvd_pow_sub_pow x y n) h

end Box
namespace Eis.Germ
variable {Λ D U B X : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] {r : ℕ}
  {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ} {ψ : Λ →+* D} {φ : B →+* X} (G : S.Germ r 𝔶 ψ φ) {F x : X}

theorem p_mem_𝔪 : (S.p : X) ∈ G.𝔪 := Ideal.subset_span ⟨0, rfl⟩
theorem t_mem_𝔪 : G.t ∈ G.𝔪 := Ideal.subset_span ⟨1, rfl⟩
theorem w_le_𝔪 : ideal (φ ∘ G.w) ≤ G.𝔪 := ideal_le.2 fun j => Ideal.subset_span ⟨j.succ.succ, rfl⟩

theorem u_mem_𝔪 (a : U) : φ (G.u a) ∈ G.𝔪 :=
  (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ G.t_mem_𝔪)).1 (G.w_le_𝔪 (G.lead a))

theorem exists_of_dvd_ρ {k : ℕ} (h : (S.p : D) ^ k ∣ G.ρ x) :
    ∃ c c', x - S.p ^ k * c - G.t * c' ∈ ideal (φ ∘ G.w) := by
  obtain ⟨c, e⟩ := h
  obtain ⟨c, rfl⟩ := G.ρ_onto c
  exact ⟨c, mem_sup_iff.1 <| by rw [← ideal_cons, ← G.ker]; simp [e]⟩

theorem mem_𝔪_iff : x ∈ G.𝔪 ↔ (S.p : D) ∣ G.ρ x := by
  rw [𝔪, ideal_cons, ← G.ker, ← Ideal.comap_map_of_surjective' _ G.ρ_onto]
  simp [Ideal.map_span, Ideal.mem_span_singleton]

theorem comap_𝔪_le [h : 𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) : G.𝔪.comap φ ≤ 𝔤.comap G.π := fun b hb =>
  let ⟨_, hs, m⟩ := G.site.generic _ (G.comm b ▸ G.mem_𝔪_iff.1 hb)
  (h.mem_or_mem (hJ m)).resolve_left fun k => hs (le k)

theorem dvd_of_mul_mon {j N : ℕ} {μ : Fin r → ℕ}
    (h : x * (G.t ^ j * mon (φ ∘ G.w) μ) ∈ box (φ ∘ G.w) μ ⊔ G.𝔪 ^ N) (k : ℕ) (hk : k + j + ∑ i, μ i ≤ N) :
    (S.p : D) ^ k ∣ G.ρ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, e⟩ := ih (by omega)
    obtain ⟨c, rfl⟩ := G.ρ_onto c
    rw [e, pow_succ]
    refine mul_dvd_mul_left _ (G.mem_𝔪_iff.1 (mem_of_mul_mon G.frame (d := vecCons k (vecCons j μ)) ?_))
    have h1 : x - S.p ^ k * c ∈ ideal (vecCons G.t (φ ∘ G.w)) := by rw [← G.ker]; simp [e]
    have h2 := mul_mon_mem_box h1 (d := vecCons j μ)
    have h3 : x * (G.t ^ j * mon (φ ∘ G.w) μ) ∈
        box (vecCons (S.p : X) (vecCons G.t (φ ∘ G.w))) (vecCons k (vecCons j μ)) := by
      refine SetLike.le_def.1 (sup_le ?_ (pow_le_box ?_)) h
      · rw [box_cons, box_cons]; exact le_sup_right.trans le_sup_right
      · simp only [Fin.sum_univ_succ, cons_val_zero, cons_val_succ]; omega
    rw [box_cons] at h3 ⊢
    convert sub_mem h3 (Ideal.mem_sup_right h2) using 1
    simp only [mon_cons]; ring

abbrev params (a : U) : Fin (r + 2) → B := vecCons (S.p : B) (vecCons (G.u a) G.w)

theorem params_le (a : U) : (ideal (G.params a)).map φ ≤ G.𝔪 := by
  rw [map_ideal, ideal_le]
  exact Fin.cases (by simpa using G.p_mem_𝔪) (Fin.cases (G.u_mem_𝔪 a) fun j => G.w_le_𝔪 (mem_ideal _ j))

section good
variable (le : 𝔤 ≤ 𝔶) (good : S.Good 𝔤) {a : U} (ha : S.dL a ∉ 𝔤)
include le good ha

include G in
theorem not_dvd_derivative_L : ¬ (S.p : D) ∣ ψ (S.dL a) := fun h =>
  let ⟨_, hs, m⟩ := G.site.generic _ h
  (good.prime.mem_or_mem (good.le m)).elim (fun k => hs (le k)) ha

theorem not_dvd_ρ_γ : ¬ (S.p : D) ∣ G.ρ (G.γ a) := fun h =>
  let ⟨b, hb⟩ := G.modp.ne
  (G.site.prime.dvd_or_dvd ((dvd_sub_right (h.mul_right _)).1 (G.modp.prop a b))).elim hb
    (G.not_dvd_derivative_L le good ha)

theorem exists_frame : ∃ (X' : Type) (_ : CommRing X') (g : X →+* X'), IsFrame (g.comp φ ∘ G.params a) ∧
    (ideal (g.comp φ ∘ G.params a)).comap (g.comp φ) ≤ 𝔤.comap G.π ∧
    (∀ b, g.comp φ b ∈ ideal (g.comp φ ∘ G.params a) →
      InAt (g.comp φ) (ideal (g.comp φ ∘ G.params a)) (𝔤.comap G.π) (ideal (G.params a)) (g.comp φ b)) ∧
    (∀ I x, InAt (g.comp φ) (ideal (g.comp φ ∘ G.params a)) (𝔤.comap G.π) I (g x) ↔
      InAt φ G.𝔪 (𝔤.comap G.π) I x) ∧
    ideal (g.comp φ ∘ G.params a) = G.𝔪.map g ∧ IsUnit (g (G.γ a)) := by
  have : G.𝔪.IsPrime := G.frame.prime
  have := good.prime
  let g := algebraMap X (Localization.AtPrime G.𝔪)
  have unit : IsUnit (g (G.γ a)) := IsLocalization.map_units (M := G.𝔪.primeCompl) _
    ⟨_, fun h => G.not_dvd_ρ_γ le good ha (G.mem_𝔪_iff.1 h)⟩
  have eq : ideal (g.comp φ ∘ G.params a) = G.𝔪.map g := by
    refine le_antisymm ?_ ?_
    · rw [← map_ideal, ← Ideal.map_map]; exact Ideal.map_mono (G.params_le a)
    have m := mem_ideal (g.comp φ ∘ G.params a)
    rw [map_ideal, ideal_le]
    refine Fin.cases (by simpa using m 0) (Fin.cases ?_ fun j => m j.succ.succ)
    have := (ideal_le (τ := g ∘ φ ∘ G.w)).2 (fun j => m j.succ.succ) (Box.map_mem g (G.lead a))
    rw [map_sub, map_mul] at this
    exact (Ideal.mul_unit_mem_iff_mem _ unit).1 ((Submodule.sub_mem_iff_right _ (m 1)).1 this)
  have pow (n : ℕ) (x) : g x ∈ ideal (g.comp φ ∘ G.params a) ^ n ↔ x ∈ G.𝔪 ^ n := by
    rw [eq, ← Ideal.map_pow]
    refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
    obtain ⟨s, hs, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff G.𝔪.primeCompl _ _ _).1 h
    exact G.frame.mem_of_mul_mem hs m
  have iff (I x) : InAt (g.comp φ) (ideal (g.comp φ ∘ G.params a)) (𝔤.comap G.π) I (g x) ↔
      InAt φ G.𝔪 (𝔤.comap G.π) I x := by
    simp only [InAt, RingHom.comp_apply, ← g.map_mul, ← g.map_sub, pow]
  have one (x) := (pow 1 x).1
  simp only [pow_one] at one
  refine ⟨_, _, g, frame_of_eq (frame_loc G.frame) (eq.trans (map_ideal _ _)),
    fun b hb => G.comap_𝔪_le le good.le (one _ hb), fun b hb => (iff _ (φ b)).2 fun n => ?_, iff, eq, unit⟩
  obtain ⟨s, hs, m⟩ := G.site.generic _ (G.comm b ▸ G.mem_𝔪_iff.1 (one _ hb))
  obtain ⟨s, rfl⟩ := G.π_onto s
  obtain ⟨s', hs', c, hc, e⟩ := G.smooth 𝔤 le good a ha (s * b) (by rwa [map_mul]) n
  exact ⟨s' * s, Ideal.IsPrime.mul_notMem inferInstance hs' fun k => hs (le k), c, hc, by
    simpa only [map_mul, mul_assoc] using e⟩

theorem strict (h : RegAt φ G.𝔪 (𝔤.comap G.π) F) {j N : ℕ} {μ : Fin r → ℕ}
    (mem : F ∈ Ideal.span {G.t ^ j * mon (φ ∘ G.w) μ} ⊔ (box (φ ∘ G.w) μ ⊔ G.𝔪 ^ N)) :
    InAt φ G.𝔪 (𝔤.comap G.π) (Ideal.span {G.u a ^ j * mon G.w μ} ⊔ (box G.w μ ⊔ ideal (G.params a) ^ N)) F := by
  have := good.prime
  obtain ⟨X', _, g, fr, l, sm, iff, eq, unit⟩ := G.exists_frame le good ha
  obtain ⟨M, hM⟩ : IsMon (G.params a)
      (Ideal.span {G.u a ^ j * mon G.w μ} ⊔ (box G.w μ ⊔ ideal (G.params a) ^ N)) :=
    .sup ⟨{vecCons 0 (vecCons j μ)}, by simp [mon_cons]⟩
      (.sup (isMon_box (τ := G.params a) (fun i : Fin r => i.succ.succ) μ) ⟨_, pow_eq _ _⟩)
  rw [← iff, hM]
  refine RegAt.inAt_monomials fr l sm (regAt_iff_inAt.2 ((iff _ _).2 (regAt_iff_inAt.1 h))) M ?_
  change _ ∈ (Ideal.span (mon (G.params a) '' M)).map _
  rw [← hM, Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, map_ideal, eq, ← Ideal.map_pow, ← Ideal.map_map,
    ← Ideal.map_map, map_box, ← Ideal.map_sup, ← Ideal.map_sup, ← Ideal.mul_unit_mem_iff_mem _ (unit.pow j),
    ← map_pow, ← map_mul]
  refine Ideal.mem_map_of_mem _ ?_
  obtain ⟨f, hf⟩ := mem_sup_iff.1 mem
  rw [Ideal.map_span, Set.image_singleton]
  refine mem_sup_iff.2 ⟨f, ?_⟩
  convert sub_mem (Ideal.mul_mem_left _ (G.γ a ^ j) hf) (Ideal.mem_sup_left
    (Ideal.mul_mem_left _ f (mul_mon_mem_box (pow_sub_mem (G.lead a) j)))) using 1
  simp only [map_mul, map_pow, map_mon]; ring

end good

theorem exists_derivative_L_notMem (good : S.Good 𝔤) : ∃ a, S.dL a ∉ 𝔤 := by
  by_contra! h
  obtain ⟨a, b, k⟩ := good.indep
  exact k (sub_mem (Ideal.mul_mem_right _ _ (h a)) (Ideal.mul_mem_right _ _ (h b)))

variable {G}

theorem IsFun.sec_mon (h : G.IsFun F) {j N k : ℕ} {μ : Fin r → ℕ} {f : X}
    (mem : F - G.t ^ j * mon (φ ∘ G.w) μ * f ∈ box (φ ∘ G.w) μ ⊔ G.𝔪 ^ N) (hk : k + j + ∑ i, μ i ≤ N) :
    S.Sec 𝔶 ψ k (fun a => G.ρ (G.γ a) ^ j) (G.ρ f) := by
  intro 𝔤 le good a ha
  obtain ⟨s, hs, b, hb, e⟩ := G.strict le good ha (h 𝔤 le good) (mem_sup_iff.2 ⟨f, mem⟩) N
  obtain ⟨c, hc⟩ := mem_sup_iff.1 hb
  have h1 : (box G.w μ ⊔ ideal (G.params a) ^ N).map φ ≤ box (φ ∘ G.w) μ ⊔ G.𝔪 ^ N := by
    rw [Ideal.map_sup, map_box, Ideal.map_pow]
    exact sup_le_sup_left (Ideal.pow_right_mono (G.params_le a) _) _
  refine ⟨G.π s, hs, G.π c, ?_⟩
  have := G.dvd_of_mul_mon (x := φ s * f - φ c * G.γ a ^ j) ?_ k hk
  · simpa [G.comm] using this
  convert add_mem (add_mem (sub_mem (Ideal.mem_sup_right e) (Ideal.mul_mem_left _ (φ s) mem))
    (h1 (Ideal.mem_map_of_mem φ hc))) (Ideal.mem_sup_left
    (Ideal.mul_mem_left _ (φ c) (mul_mon_mem_box (pow_sub_mem (G.lead a) j)))) using 1
  simp only [map_sub, map_mul, map_pow, map_mon]; ring

theorem IsFun.sec_lead (h : G.IsFun F) {j : ℕ} {f : X} (mem : F - G.t ^ j * f ∈ ideal (φ ∘ G.w)) (k : ℕ) :
    S.Sec 𝔶 ψ k (fun a => G.ρ (G.γ a) ^ j) (G.ρ f) :=
  h.sec_mon (μ := 0) (Ideal.mem_sup_left (by simpa [box, Function.comp_def] using mem)) le_rfl

variable (G) in
theorem isFun_map (b : B) : G.IsFun (φ b) := fun _ _ good => have := good.prime; regAt_map b

theorem IsFun.mul_sub (h : G.IsFun F) (s b : B) : G.IsFun (φ s * F - φ b) := fun 𝔤 le good n =>
  let ⟨c, hc, x, m⟩ := h 𝔤 le good n
  ⟨c, hc, s * x - c * b, by convert Ideal.mul_mem_left _ (φ s) m using 1; simp only [map_sub, map_mul]; ring⟩

variable (G)

theorem exists_form {Q : MvPolynomial U Λ} {j : ℕ} (hQ : Q.IsHomogeneous j) :
    ∃ b ∈ ideal G.u ^ j, ∃ x, φ b - G.t ^ j * x ∈ ideal (φ ∘ G.w) ∧ G.ρ x = Q.eval₂ ψ (G.ρ ∘ G.γ) := by
  choose l hl using G.π_onto
  have deg (d) (hd : d ∈ Q.support) : ∑ i ∈ d.support, d i = j :=
    by_contra fun k => MvPolynomial.mem_support_iff.1 hd (hQ.coeff_eq_zero k)
  refine ⟨∑ d ∈ Q.support, l (Q.coeff d) * ∏ i ∈ d.support, G.u i ^ d i,
    Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_,
    ∑ d ∈ Q.support, φ (l (Q.coeff d)) * ∏ i ∈ d.support, G.γ i ^ d i, ?_, ?_⟩
  · rw [← deg d hd, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (mem_ideal _ i) _
  · rw [← Ideal.Quotient.eq]
    simp only [Finset.mul_sum, map_sum, map_mul, map_prod, map_pow, fun a => Ideal.Quotient.eq.2 (G.lead a)]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deg d hd]; ring
  · simp [MvPolynomial.eval₂_eq, G.comm, hl]

def InMod (I : Ideal B) (M : Ideal X) (F : X) : Prop :=
  ∀ n : ℕ, ∃ s ∉ 𝔶.comap G.π, ∃ b ∈ I, φ s * F - φ b ∈ M ⊔ G.𝔪 ^ n

variable {G} {I : Ideal B} {M M' : Ideal X}

theorem InMod.mono (h : G.InMod I M F) (le : M ≤ M') : G.InMod I M' F := fun n =>
  let ⟨s, hs, b, hb, m⟩ := h n; ⟨s, hs, b, hb, sup_le_sup_right le _ m⟩

theorem inMod_of_mem (h : F ∈ M) : G.InMod I M F := fun _ =>
  ⟨1, by simpa using G.site.isPrime.one_notMem, 0, zero_mem _, Ideal.mem_sup_left (by simpa)⟩

section
variable (h : G.IsFun F) (ample : S.Ample 𝔶 ψ (G.ρ ∘ G.γ))
include h ample

theorem InMod.step {j : ℕ} {μ : Fin r → ℕ} (hM : M ≤ box (φ ∘ G.w) μ)
    (hM' : ∀ x ∈ ideal (φ ∘ G.w), x * mon (φ ∘ G.w) μ ∈ M) (hI : ∀ b ∈ ideal G.u ^ j, b * mon G.w μ ∈ I)
    (P : G.InMod I (Ideal.span {G.t ^ j * mon (φ ∘ G.w) μ} ⊔ M) F) :
    G.InMod I (Ideal.span {G.t ^ (j + 1) * mon (φ ∘ G.w) μ} ⊔ M) F := by
  intro n
  have := G.site.isPrime
  obtain ⟨k, hk⟩ := ample j n
  obtain ⟨s, hs, b, hb, m⟩ := P (k + j + ∑ i, μ i + n)
  rw [sup_assoc] at m ⊢
  obtain ⟨f, m⟩ := mem_sup_iff.1 m
  obtain ⟨s', hs', Q, hQ, e⟩ := hk 1 (G.ρ f) G.site.prime.not_dvd_one (by
    simpa using (h.mul_sub s b).sec_mon (sup_le_sup_right hM _ m) (Nat.le_add_right _ n))
  obtain ⟨s', rfl⟩ := G.π_onto s'
  obtain ⟨b', hb', x, hx, ex⟩ := G.exists_form hQ
  obtain ⟨c, c', hc⟩ := G.exists_of_dvd_ρ (x := φ s' * f - x) (k := n) (by simpa [G.comm, ex] using e)
  refine ⟨s' * s, Ideal.IsPrime.mul_notMem (I := 𝔶.comap G.π) inferInstance hs' hs, s' * b + b' * mon G.w μ,
    add_mem (I.mul_mem_left _ hb) (hI _ hb'), mem_sup_iff.2 ⟨c', ?_⟩⟩
  have m := sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_left n _)) M m
  convert add_mem (add_mem (Ideal.mul_mem_left _ (φ s') m)
    (Ideal.mem_sup_left (hM' _ (sub_mem (Ideal.mul_mem_left _ (G.t ^ j) hc) hx))))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ (c * G.t ^ j * mon (φ ∘ G.w) μ)
      (Ideal.pow_mem_pow G.p_mem_𝔪 n))) using 1
  simp only [map_add, map_mul, map_mon]; ring

theorem InMod.steps {j : ℕ} {μ : Fin r → ℕ} (hM : M ≤ box (φ ∘ G.w) μ)
    (hM' : ∀ x ∈ ideal (φ ∘ G.w), x * mon (φ ∘ G.w) μ ∈ M) (hI : ∀ b ∈ ideal G.u ^ j, b * mon G.w μ ∈ I)
    (P : G.InMod I (Ideal.span {G.t ^ j * mon (φ ∘ G.w) μ} ⊔ M) F) : G.InMod I M F := by
  have key (i : ℕ) : G.InMod I (Ideal.span {G.t ^ (j + i) * mon (φ ∘ G.w) μ} ⊔ M) F := by
    induction i with
    | zero => exact P
    | succ i ih => exact ih.step h ample hM hM' fun b hb => hI b (Ideal.pow_le_pow_right (j.le_add_right i) hb)
  intro n
  obtain ⟨s, hs, b, hb, m⟩ := key n n
  refine ⟨s, hs, b, hb, ?_⟩
  rwa [sup_assoc, sup_eq_right.2] at m
  exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
    (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow G.t_mem_𝔪 _))))

theorem InMod.inAt_w (hI : ideal G.w ≤ I) (P : G.InMod I (ideal (φ ∘ G.w)) F) :
    InAt φ G.𝔪 (𝔶.comap G.π) I F := by
  have key (d : ℕ) : G.InMod I (ideal (φ ∘ G.w) ^ (d + 1)) F := by
    induction d with
    | zero => simpa using P
    | succ d ih =>
      have (V : Finset (Fin r → ℕ)) (hV : ∀ μ ∈ V, ∑ i, μ i = d + 1)
          (P : G.InMod I (Ideal.span (mon (φ ∘ G.w) '' V) ⊔ ideal (φ ∘ G.w) ^ (d + 1 + 1)) F) :
          G.InMod I (ideal (φ ∘ G.w) ^ (d + 1 + 1)) F := by
        induction V using Finset.induction with
        | empty => simpa using P
        | insert μ V hμ ih =>
          rw [Finset.forall_mem_insert] at hV
          rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_assoc] at P
          refine ih hV.2 (InMod.steps h ample (j := 0) (μ := μ) (sup_le (Ideal.span_le.2 ?_)
            (pow_le_box (by omega))) (fun x hx => Ideal.mem_sup_right ?_)
            (fun b _ => I.mul_mem_left _ (hI (Ideal.pow_le_self d.succ_ne_zero (mon_mem_pow hV.1.ge))))
            (by simpa using P))
          · rintro _ ⟨e, he, rfl⟩
            exact mon_mem_box_of_ne ((hV.2 e he).trans hV.1.symm) fun k => hμ (k ▸ he)
          · rw [pow_succ']; exact Ideal.mul_mem_mul hx (mon_mem_pow hV.1.ge)
      refine this (Finset.Nat.antidiagonalTuple r (d + 1)) (fun _ => Finset.Nat.mem_antidiagonalTuple.1)
        (ih.mono (le_sup_of_le_left ?_))
      rw [pow_eq]
      exact Ideal.span_mono (Set.image_mono fun _ => Finset.Nat.mem_antidiagonalTuple.2)
  intro n
  obtain ⟨s, hs, b, hb, m⟩ := key n n
  refine ⟨s, hs, b, hb, ?_⟩
  rwa [sup_eq_right.2 ((Ideal.pow_le_pow_right n.le_succ).trans (Ideal.pow_right_mono G.w_le_𝔪 n))] at m

theorem InMod.inAt {m : ℕ} (hI : ideal G.u ^ m ⊔ ideal G.w ≤ I)
    (P : G.InMod I (Ideal.span {G.t ^ m} ⊔ ideal (φ ∘ G.w)) F) : InAt φ G.𝔪 (𝔶.comap G.π) I F :=
  InMod.inAt_w h ample (le_sup_right.trans hI) <| InMod.steps h ample (j := m) (μ := 0)
    (by simp [box, Function.comp_def]) (by simp) (fun b hb => by simpa using hI (Ideal.mem_sup_left hb))
    (by simpa using P)

theorem IsFun.inAt_of_dvd (lead : F - G.t * x ∈ ideal (φ ∘ G.w)) (dvd : (S.p : D) ∣ G.ρ x) :
    InAt φ G.𝔪 (𝔶.comap G.π) (Ideal.span {(S.p : B)} * ideal G.u ⊔ (ideal G.u ^ 2 ⊔ ideal G.w)) F := by
  have := G.site.dom
  obtain ⟨f, hf⟩ := dvd
  refine InMod.inAt h ample le_sup_right fun n => ?_
  obtain ⟨k, hk⟩ := ample 1 n
  obtain ⟨s, hs, Q, hQ, e⟩ := hk 1 f G.site.prime.not_dvd_one fun 𝔤 le good a ha => by
    obtain ⟨s, hs, c, e⟩ := h.sec_lead (j := 1) (f := x) (by simpa using lead) (k + 1) 𝔤 le good a ha
    simp only [pow_one, hf] at e
    obtain ⟨s', hs', m⟩ := G.site.generic c ((G.site.prime.dvd_or_dvd ((dvd_sub_right
      ((dvd_mul_right _ f).mul_left (ψ s))).1 ((dvd_pow_self _ k.succ_ne_zero).trans e))).resolve_right
      (G.not_dvd_ρ_γ le good ha))
    obtain ⟨c', _, _, m⟩ := Submodule.mem_span_triple.1 m
    have m := congrArg ψ m
    simp only [smul_eq_mul, map_add, map_mul, G.site.mapL, G.site.mapL', map_natCast] at m
    obtain ⟨z, e⟩ := e
    refine ⟨s' * s, good.prime.mul_notMem (fun k => hs' (le k)) hs, c', ψ s' * z,
      mul_left_cancel₀ G.site.prime.ne_zero ?_⟩
    simp only [map_mul, Function.comp]
    linear_combination ψ s' * e - G.ρ (G.γ a) * m
  obtain ⟨s, rfl⟩ := G.π_onto s
  obtain ⟨b, hb, z, hz, ez⟩ := G.exists_form hQ
  obtain ⟨c, c', hc⟩ := G.exists_of_dvd_ρ (x := φ s * x - S.p * z) (k := n) (by
    convert e.mul_left S.p using 1
    simp only [map_sub, map_mul, G.comm, hf, ez, map_natCast]; ring)
  refine ⟨s, hs, S.p * b, Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (by simpa using hb)), ?_⟩
  rw [sup_assoc]
  refine mem_sup_iff.2 ⟨c', ?_⟩
  convert Submodule.add_mem_sup (add_mem (sub_mem (Ideal.mul_mem_left _ (φ s) lead)
    (Ideal.mul_mem_left _ (S.p : X) hz)) (Ideal.mul_mem_left _ G.t hc))
    (Ideal.mul_mem_left _ (c * G.t) (Ideal.pow_mem_pow G.p_mem_𝔪 n)) using 1
  simp only [map_mul, map_natCast]; ring

end
end Eis.Germ
end ArtinAllFields.EisensteinContinuation₃
