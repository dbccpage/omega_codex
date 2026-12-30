import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.ChangeOfGenerator
namespace ArtinAllFields.CyclicPatchedModules
open IsLocalRing Ideal ArtinAllFields.CyclicPatchedModules.OneModule₂ ArtinAllFields.CyclicPatchedModules.LocalRingTheory
variable {A ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {p q : ℕ} {u dL : ι → A} {σ a : ι} {𝔯 𝔞 : Ideal A} {L L' γ : A}

theorem IsSimple.cm_quot (d : IsSimple p σ 𝔯 L L' dL) : IsCM (A ⧸ 𝔯 ⊔ span {(p : A), L}) := by
  rw [sup_span_insert]; exact cm_down d.reg_L (cm_down d.reg_p d.cm)

theorem IsFirst.of_one (hp : (p : A) ∈ maximalIdeal A) (d : IsSimple p σ 𝔯 L L' dL) (mem : ∀ b, u b ∈ 𝔯) (un : IsUnit (dL a))
    (le : 𝔞 ≤ 𝔯 ⊔ span {L}) (eq : 𝔞 ⊔ span {(p : A), u a} = 𝔯 ⊔ span {(p : A), L})
    (law : ∀ b γ, u b - u a * γ ∈ 𝔞 ⊔ span {(p : A)} → dL b - dL a * γ ∈ 𝔯 ⊔ span {(p : A), L}) : IsFirst p u 𝔯 𝔞 L dL := by
  obtain ⟨V, v1, -, v2⟩ := exists_law (fun b => sup_span_insert.le (eq.ge (mem_sup_left (mem b)))) law
  have l := sup_le' le (mem_sup_left (mem a))
  rw [sup_span_pair_eq_sup_sup, sup_span_pair_eq_sup_sup] at eq
  have e := l.antisymm (le_of_nakayama hp fun z hz => (OneModule₂.mem_sup.1 (eq.ge (mem_sup_left hz))).imp fun w hw =>
    ⟨(reg_swap hp d.reg_p d.reg_L).2 w (by by_mem sub_mem hz (l hw)), hw⟩)
  refine ⟨mem, fun b ub => ?_, fun a b => v2 _ (v1 b) _ (v1 a)⟩
  obtain ⟨c, hc⟩ := OneModule₂.mem_sup.1 (e.ge (mem_sup_left (mem b)))
  exact (sup_unit (unit_of (simple_ne d) (law b c (mem_sup_left hc)) ub) hc).trans e

theorem IsFirst.thin (h : IsFirst p u 𝔯 𝔞 L dL) (hr : IsRoot p q (u σ)) (d : IsSimple p σ 𝔯 L L' dL)
    (reg : Reg (𝔯 ⊔ span {(p : A), L}) L') : IsThin p 𝔯 𝔞 L := fun P hP => by
  obtain ⟨a, -, un⟩ := d.unit
  obtain ⟨γ, hγ⟩ := first_gen h un (h.u_mem σ)
  have e := first_mod h un
  refine ⟨⟨hP.1.1, le_sup_left.trans (e.le.trans hP.1.2)⟩, fun Q hQ le => hP.2 ⟨hQ.1, e.ge.trans (sup_le' hQ.2 ?_)⟩ le⟩
  obtain ⟨k, rfl⟩ := hr.pow
  have s := hQ.1.mem_of_pow_mem _ (root_mem hr.prime (hQ.2 self_mem) hr.order)
  refine (hQ.1.mem_or_mem (x := u a) (y := γ) (by by_mem sub_mem s (hQ.2 (mem_sup_left hγ)))).resolve_right fun m => ?_
  obtain ⟨z, n, m⟩ := exists_mul_mem_of_mem_minimalPrimes hP (sup_le' hP.1.2 (le m) ((first_gamma h un d hγ).le self_mem))
  exact n (reg z m)

theorem IsFirst.step (h : IsFirst p u 𝔯 𝔞 L dL) (hr : IsRoot p q (u σ)) (d : IsSimple p σ 𝔯 L L' dL) (un : IsUnit (dL a))
    (cm : IsCM (A ⧸ 𝔞)) (reg : Reg 𝔞 (p : A)) (free : Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1)))
    (pair : ∀ γ, u σ - u a * γ ∈ 𝔞 ⊔ span {(p : A)} → Ann (𝔞 ⊔ span {(p : A), u σ}) (u a) γ ∧ Ann (𝔞 ⊔ span {(p : A), u σ}) γ (u a))
    (ex : ∃ x, (∀ b, u b * x ∈ 𝔞) ∧ x - q * L' ∈ 𝔯 ⊔ span {L}) : IsStep p q u σ 𝔯 𝔞 L L' dL := by
  refine step_of_good h cm reg free fun b ub => ?_
  obtain ⟨c, hc⟩ := first_gen h un (h.u_mem b)
  refine Good.unit (fun γ hγ => ?_) (unit_of (simple_ne d) (h.law a b c (mem_sup_left hc)) ub) hc
  have N := nu_pair hr reg free
  have z : u a * γ ∈ 𝔞 ⊔ span {u σ} := (sup_congr hγ).ge self_mem
  have P := pair γ (mem_sup_left hγ)
  rw [sup_span_pair_eq_sup_sup] at P
  replace P := And.intro (OneModule₂.swap hr.p_mem (reg_col N.2 reg) z P.1).1 (OneModule₂.swap hr.p_mem (reg_col N.2 reg) (mul_comm _ γ ▸ z) P.2).1
  obtain ⟨x, x1, x2⟩ := ex
  obtain ⟨w, hw⟩ := ann_ex (pair_mul N P hγ).1 (x1 a)
  have e : L' - γ * w ∈ 𝔯 ⊔ span {L} := by
    have n : nu q (u σ) - q ∈ 𝔯 := by simp [← Ideal.Quotient.eq, Quotient.eq_zero_iff_mem.2 (h.u_mem σ)]
    have := add_mem (sub_mem ((h.quot a un).le (mem_sup_left hw)) x2) (mem_sup_left (𝔯.mul_mem_left (γ * w) n))
    obtain ⟨k, hk⟩ := hr.pow
    refine reg_pow (reg_swap hr.p_mem d.reg_p d.reg_L).2 (k + 1) _ ?_
    rw [← Nat.cast_pow, ← hk]
    by_mem this
  refine ⟨P, ?_⟩
  rw [sup_span_insert, sup_span_insert]
  refine (sup_unit (by_contra fun n => d.ne ?_) e).symm
  obtain ⟨v, hv⟩ := OneModule₂.mem_sup.1 ((first_gamma h un d hγ).ge self_mem)
  rw [← unit_mul_mem_iff_mem _ (isUnit_one_sub_self_of_mem_nonunits (v * w) ((maximalIdeal A).mul_mem_left v n))]
  by_mem add_mem (mul_mem_left _ w hv) (sup_span_pair_eq_sup_sup.ge (mem_sup_left e))

namespace IsStep
variable (h : IsStep p q u σ 𝔯 𝔞 L L' dL) (hr : IsRoot p q (u σ)) (d : IsSimple p σ 𝔯 L L' dL)
include h hr d

theorem reindex {ι' : Type} {u' dL' : ι' → A} {σ' : ι'} (hσ : u' σ' = u σ)
    (lin : ∀ b, ∃ c : ι →₀ A, u' b = c.sum (fun i x => x * u i) ∧ dL' b - c.sum (fun i x => x * dL i) ∈ 𝔯 ⊔ span {(p : A), L}) :
    IsStep p q u' σ' 𝔯 𝔞 L L' dL' := by
  obtain ⟨a, -, un⟩ := d.unit
  obtain ⟨V, v1, v0, v2⟩ := exists_law (fun b => (first_mod h.1 un).ge (mem_sup_left (h.u_mem b))) (h.law a)
  have H (b) : u' b ∈ 𝔯 ∧ (u' b, dL' b) ∈ V := by
    obtain ⟨c, e, m⟩ := lin b
    rw [e]
    exact ⟨Ideal.sum_mem _ fun i _ => mul_mem_left _ _ (h.u_mem i), mem_eq (add_mem (v0 _ m) (V.sum_mem (t := c.support) fun i _ => V.smul_mem (c i) (v1 i)))
      (by simp [Prod.ext_iff, Finsupp.sum, Prod.fst_sum, Prod.snd_sum])⟩
  choose c hc using fun b => first_gen h.1 un (H b).1
  have U (b) := unit_of (simple_ne d) (v2 _ (H b).2 _ (v1 a) _ (mem_sup_left (hc b)))
  refine step_of_good ⟨fun b => (H b).1, fun b k => (sup_unit (U b k) (hc b)).trans (h.quot a un), fun a b => v2 _ (H b).2 _ (H a).2⟩
    h.cm h.reg_p (hσ ▸ h.free) fun b k => ?_
  rw [hσ]
  exact Good.unit (fun γ e => ⟨h.pair a γ un e, h.gamma a γ un e⟩) (U b k) (hc b)

theorem ann (un : IsUnit (dL a)) (hγ : u σ - u a * γ ∈ 𝔞) : Ann 𝔞 (u a) (γ * ∑ i ∈ Finset.range q, (1 + u σ) ^ i) ∧
    Ann 𝔞 (γ * ∑ i ∈ Finset.range q, (1 + u σ) ^ i) (u a) := pair_mul (nu_pair hr h.reg_p h.free) (h.pair a γ un hγ) hγ

theorem dim : ringKrullDim (A ⧸ 𝔞) + 1 = ringKrullDim (A ⧸ 𝔯) := by
  obtain ⟨a, -, un⟩ := d.unit
  obtain ⟨γ, hγ⟩ := first_gen h.1 un (h.u_mem σ)
  have ne := simple_ne' d
  have := loc_quot (ne_top_of_le_ne_top ne le_sup_left)
  rw [(cm_half (h.ann hr d un hγ) h.cm).2 (h.quot a un ▸ ne), h.quot a un, dim_sup]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (reg_quot.1 (reg_swap hr.p_mem d.reg_p d.reg_L).1)
    ((map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).le (mem_map_of_mem _ (le_maximalIdeal ne self_mem)))

theorem coinv : IsCM (A ⧸ 𝔞 ⊔ span {u σ}) ∧ Reg (𝔞 ⊔ span {u σ}) (p : A) := 
  have N := nu_pair hr h.reg_p h.free
  ⟨(cm_half N h.cm).1, reg_col N.2 h.reg_p⟩

theorem cusp (un : IsUnit (dL a)) (hγ : u σ - u a * γ ∈ 𝔞) : IsCM (A ⧸ 𝔞 ⊔ span {γ}) ∧ Reg (𝔞 ⊔ span {γ}) (p : A) ∧
    (Reg (𝔯 ⊔ span {(p : A), L}) L' → Reg (𝔞 ⊔ span {γ, (p : A)}) (u a)) := by
  obtain ⟨cm, reg⟩ := h.coinv hr d
  have P := h.pair a γ un hγ
  have e : 𝔞 ⊔ span {u σ} ⊔ span {γ} = 𝔞 ⊔ span {γ} := by rw [sup_right_comm, sup_of_mem (OneModule₂.mem_sup.2 ⟨u a, by by_mem hγ⟩)]
  refine ⟨e ▸ (cm_half P.symm cm).1, e ▸ reg_col P.1 reg, fun r => ?_⟩
  rw [sup_span_insert, ← e, sup_right_comm]
  intro z hz
  obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 hz
  have k : 𝔞 ⊔ span {u σ} ⊔ span {(p : A)} ⊔ span {u a} = 𝔯 ⊔ span {(p : A), L} := by rw [sup_right_comm, first_sup h.1 un, sup_span_pair_eq_sup_sup]
  have := (ann_mod P.2 (reg_col P.1 reg) w).2 (k.ge (r w (mul_mem_of_sup ((first_gamma h.1 un d hγ).le self_mem)
    (k.le (OneModule₂.mem_sup.2 ⟨z, by by_mem neg_mem hw⟩)))))
  exact (ann_mod P.1 (reg_col P.2 reg) z).1 (by by_mem add_mem hw this)

theorem flat {G : Type} [CommGroup G] [Finite G] (pg : IsPGroup p G) (χ : G × Multiplicative (ZMod q) →* A)
    (hχ : χ (1, .ofAdd 1) = 1 + u σ) (fl : FlatOver 𝔯 (χ.comp (.inl _ _))) : FlatOver 𝔞 χ := by
  have := Fintype.ofFinite G
  obtain ⟨k, hk⟩ := hr.pow
  have : NeZero q := ⟨hk ▸ pow_ne_zero _ hr.prime.ne_zero⟩
  obtain ⟨a, -, un⟩ := d.unit
  obtain ⟨γ, hγ⟩ := first_gen h.1 un (h.u_mem σ)
  have f := flatOver_sup_span_of_regular hr.prime hr.p_mem pg fl d.reg_L
  rw [← first_sup h.1 un σ] at f
  replace f := (flatOver_of_exactPair hr.prime hr.p_mem pg f (le_maximalIdeal (simple_ne d) (mem_sup_left (h.u_mem a))) (h.pair a γ un hγ) (h.coinv hr d).2).1
  have := Fact.mk hr.prime
  obtain ⟨n, hn⟩ := pg.exists_card_eq
  refine flatOver_of_colon_norm hr.prime hr.p_mem (.of_card (n := n + (k + 1)) (by rw [pow_add, ← hk, ← hn]; simp)) h.reg_p fun z hz => ?_
  have e : nm χ = nu q (u σ) * nm (χ.comp (.inl _ _)) := by
    rw [nm, nm, Fintype.sum_prod_type_right, Finset.sum_mul_sum]
    refine Finset.sum_nbij' (fun g => g.toAdd.val) (fun k => .ofAdd (k : ZMod q)) (by simp [ZMod.val_lt]) (by simp) (by simp)
      (fun k hk => ZMod.val_cast_of_lt (by simpa using hk)) fun c _ => Finset.sum_congr rfl fun g _ => ?_
    rw [← hχ, ← χ.map_pow, MonoidHom.comp_apply, ← χ.map_mul]
    simp [← ofAdd_nsmul]
  rw [e, mul_assoc, ann_congr (ann_symm h.free) (sup_congr (nu_sub hr self_mem)) rfl, sup_right_comm, colon_norm_sup_span_natCast f p, sup_right_comm 𝔞] at hz
  exact sup_le (sup_le' le_sup_left (mem_sup_right (by simpa [hχ] using sub_one_mem_augmentationIdeal χ (1, .ofAdd 1)))) (AI_le_iff_sub_one_mem.2 fun g => mem_sup_right (sub_one_mem_augmentationIdeal χ _)) hz

theorem quotient {G : Type} [CommGroup G] [Finite G] (pg : IsPGroup p G) (χ : G →* A) (fl : FlatOver 𝔯 χ) {𝔣 : Ideal A}
    (h𝔣 : 𝔣 = span (Set.range fun x => χ x - 1)) : IsStep p q u σ (𝔯 ⊔ 𝔣) (𝔞 ⊔ 𝔣) L L' dL ∧
      (Reg (𝔯 ⊔ span {(p : A), L}) L' → IsSimple p σ (𝔯 ⊔ 𝔣) L L' dL ∧ Reg (𝔯 ⊔ 𝔣 ⊔ span {(p : A), L}) L') := by
  have := Fintype.ofFinite G
  obtain rfl : 𝔣 = AugmentationIdeal₃ χ := h𝔣
  have mx (b) := le_maximalIdeal (simple_ne d) (mem_sup_left (h.u_mem b))
  have f := flatOver_sup_span_of_regular hr.prime hr.p_mem pg fl d.reg_L
  have ft {a} (un : IsUnit (dL a)) : FlatOver (𝔞 ⊔ span {u σ} ⊔ span {u a}) χ := by rwa [first_sup h.1 un]
  have fs {a γ} (un hγ) := flatOver_of_exactPair hr.prime hr.p_mem pg (ft un) (mx a) (h.pair a γ un hγ) (h.coinv hr d).2
  obtain ⟨a, -, un⟩ := d.unit
  obtain ⟨γ, hγ⟩ := first_gen h.1 un (h.u_mem σ)
  obtain ⟨fa, fn⟩ := flatOver_of_exactPair hr.prime hr.p_mem pg (fs un hγ).1 (mx σ) (nu_pair hr h.reg_p h.free) h.reg_p
  obtain ⟨V, v1, -, v2⟩ := exists_law (fun b => (first_mod h.1 un).ge (mem_sup_left (h.u_mem b))) (h.law a)
  have cs := colon_norm_sup_span_natCast f p
  rw [← sup_span_pair_eq_sup_sup] at cs
  have C (I J : Ideal A) := sup_right_comm I (AugmentationIdeal₃ χ) J
  refine ⟨step_of_good ⟨fun b => mem_sup_left (h.u_mem b), fun a un => by rw [C, C, h.quot a un], fun a b γ k => ?_⟩ (isCohenMacaulay_quotient_sup_augmentationIdeal fa h.cm)
    (reg_col (colon_norm_eq_sup_augmentationIdeal fa) h.reg_p) ?_ fun a un γ' k => ?_, fun r => ?_⟩
  · rw [C, ← colon_norm_sup_span_natCast fa p] at k
    rw [C, ← cs]
    exact mem_eq (v2 _ (V.smul_mem (nm χ) (v1 b)) _ (v1 a) (nm χ * γ) (mem_eq k (by dsimp; ring))) (by dsimp; ring)
  · have c := colon_norm_sup_span_natCast fn p
    rw [sup_right_comm 𝔞, sup_congr (nu_sub hr self_mem)] at c
    rw [C]
    exact ann_col h.free (colon_norm_sup_span_natCast fa p) c
  · obtain ⟨γ, hγ, e⟩ : ∃ γ, u σ - u a * γ ∈ 𝔞 ∧ γ' - γ ∈ AugmentationIdeal₃ χ := by
      obtain ⟨γ, hγ⟩ := first_gen h.1 un (h.u_mem σ)
      have P := h.ann hr d un hγ
      have m := (ann_col P.1 (colon_norm_eq_sup_augmentationIdeal fa) (colon_norm_eq_sup_augmentationIdeal (flatOver_of_exactPair hr.prime hr.p_mem pg (h.quot a un ▸ f) (mx a) P h.reg_p).2) (γ' - γ)).1
        (by by_mem Ideal.sub_mem _ (mem_sup_left hγ) k)
      obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 ((C _ _).le m)
      exact ⟨γ + x, by by_mem sub_mem hγ ((P.1 x).2 hx), mem_eq hy (by linear_combination -e)⟩
    have P := h.pair a γ un hγ
    have c := colon_norm_eq_sup_augmentationIdeal (fs un hγ).1
    constructor
    · rw [C]
      exact pair_congr ⟨ann_col P.1 c (colon_norm_eq_sup_augmentationIdeal (fs un hγ).2), ann_col P.2 c (colon_norm_eq_sup_augmentationIdeal (ft un))⟩ rfl (sup_congr (mem_sup_right e))
    · rw [sup_span_insert, sup_congr (mem_sup_left (mem_sup_right e)), ← sup_span_insert, C, C, h.gamma a γ un hγ]
  · have r := reg_col cs r
    refine ⟨⟨isCohenMacaulay_quotient_sup_augmentationIdeal fl d.cm, reg_col (colon_norm_eq_sup_augmentationIdeal fl) d.reg_p, ?_, d.unit, ?_, by rw [C, C, d.dσ]⟩, by rwa [C]⟩ <;> rw [C]
    · exact reg_col (colon_norm_sup_span_natCast fl p) d.reg_L
    · exact fun m => sup_le (le_maximalIdeal (simple_ne d)) (AI_le_maximalIdeal hr.prime hr.p_mem pg) (r 1 (by rwa [mul_one])) isUnit_one
end IsStep

section map
variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsCM B] {f : A →+* B} [IsLocalHom f]

theorem isStep_map (fl : f.Flat) : IsStep p q (f ∘ u) σ (𝔯.map f) (𝔞.map f) (f L) (f L') (f ∘ dL) ↔ IsStep p q u σ 𝔯 𝔞 L L' dL := by
  have hp := (map_natCast f p).symm
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩
    replace h3 (a b γ) := h3 a b (f γ)
    replace h7 (a γ) := h7 a (f γ)
    replace h8 (a γ) := h8 a (f γ)
    simp only [Function.comp_apply, hp, sup_span_insert, map_sup', ← f.map_mul, ← f.map_sub, ← f.map_pow, mem_map_iff_of_faithfullyFlat fl, map_eq_map_iff_of_faithfullyFlat fl, ann_map_iff fl, reg_map_iff fl,
      isUnit_map_iff] at h1 h2 h3 h5 h6 h7 h8
    exact ⟨⟨h1, h2, by simpa only [sup_span_insert]⟩, (isCohenMacaulay_quotient_map_iff_of_faithfullyFlat fl).1 h4, h5, h6, h7, by simpa only [sup_span_insert]⟩
  refine fun h => step_of_good ⟨fun a => mem_map_of_mem f (h.u_mem a), ?_, ?_⟩ ((isCohenMacaulay_quotient_map_iff_of_faithfullyFlat fl).2 h.cm) ?_ ?_ ?_ <;>
    simp only [Good, Function.comp_apply, hp, sup_span_insert, map_sup', ← f.map_pow, map_eq_map_iff_of_faithfullyFlat fl, ann_map_iff fl, reg_map_iff fl, isUnit_map_iff]
  · exact h.quot
  · intro a b γ k
    obtain ⟨c, hc, H⟩ := exists_solution_of_sub_mul_mem_map fl k
    have l := h.law a b c hc
    rw [← sup_span_insert]
    have m := H (Submodule.comap (LinearMap.mulLeft A (dL a)) (𝔯 ⊔ span {(p : A), L})) fun z hz =>
      show dL a * z ∈ 𝔯 ⊔ span {(p : A), L} by by_mem sub_mem l (h.law a b (c + z) (by by_mem sub_mem hc hz))
    replace m := map_mono (J := 𝔯 ⊔ span {(p : A), L}) (span_singleton_mul_le_iff.2 (by exact fun _ => id))
      ((Ideal.map_mul ..).ge (mul_mem_mul (mem_map_of_mem f (mem_span_singleton_self (dL a))) m))
    exact mem_eq (sub_mem (mem_map_of_mem f l) m) (by simp; ring)
  · exact h.reg_p
  · exact h.free
  · intro a un γ k
    obtain ⟨c, hc, H⟩ := exists_solution_of_sub_mul_mem_map fl k
    have m := H _ (gamma_small h un hc)
    rw [Ideal.map_sup, Ideal.map_mul, map_span, Set.image_singleton] at m
    obtain ⟨x, hx, _, hy, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨w, hw, rfl⟩ := mem_span_singleton_mul.1 hy
    have U := isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal B).neg_mem (map_maximalIdeal_le f hw))
    obtain rfl : x = γ - f c * (1 - -w) := by linear_combination e
    refine ⟨pair_congr ((h.pair a c un hc).imp (ann_map_iff fl).2 (ann_map_iff fl).2) rfl (sup_unit U hx), ?_⟩
    rw [sup_unit U (map_mono (le_sup_left.trans (first_sup h.1 un σ).le) hx), map_sup', ← sup_span_insert, h.gamma a c un hc, sup_span_insert]
theorem isSimple_map (fl : f.Flat) : IsSimple p σ (𝔯.map f) (f L) (f L') (f ∘ dL) ↔ IsSimple p σ 𝔯 L L' dL := by
  have hp := (map_natCast f p).symm
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> constructor <;>
    simp only [Function.comp_apply, hp, sup_span_insert, map_sup', mem_map_iff_of_faithfullyFlat fl, map_eq_map_iff_of_faithfullyFlat fl, reg_map_iff fl, isCohenMacaulay_quotient_map_iff_of_faithfullyFlat fl, isUnit_map_iff] at h1 h2 h3 h4 h5 h6 ⊢ <;> assumption
omit [IsCM B] in
theorem reg_map (fl : f.Flat) : Reg (𝔯.map f) (f L) ↔ Reg 𝔯 L := reg_map_iff fl
omit [IsCM B] in
theorem flatOver_map (fl : f.Flat) {G : Type} [CommGroup G] (χ : G →* A) :
    FlatOver (𝔞.map f) (f.toMonoidHom.comp χ) ↔ FlatOver 𝔞 χ := by
  rw [FlatOver, FlatOver, RelPerf.lift_comp, ← flat_quotientMap_comp_iff fl]; rfl
end map

end ArtinAllFields.CyclicPatchedModules
