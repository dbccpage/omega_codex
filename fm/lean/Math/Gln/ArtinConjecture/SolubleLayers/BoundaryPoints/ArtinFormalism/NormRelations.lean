import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SplitLineStep
noncomputable section
namespace ArtinSoluble.D.Artin
open Lines
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K K' : LimitField p} {T : Set (Place p)} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {P F B B' : Finset (Marked p)} {q z : Marked p} {l : K.toSubgroup → ℤ_[p]} {γ : 𝔾 p}

theorem mem_lev {v} : v ∈ lev K T P ↔ v ∈ T ∨ ∃ q ∈ P, ∃ γ ∈ K, γ • v = q.w := by
  simp only [lev, Set.mem_union, Set.mem_iUnion, exists_prop]
  refine or_congr_right (exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩) <;>
    exact fun ⟨g, hg, e⟩ => ⟨g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩

theorem down (e : ∀ T, lev K' T B' = lev K T B) (hz : z ∈ B') : ∃ q ∈ B, ∃ γ ∈ K, γ • z.w = q.w :=
  (mem_lev.1 ((e ∅).le (mem_lev.2 (.inr ⟨z, hz, 1, one_mem _, one_smul _ _⟩)))).resolve_left id

theorem move (e : ∀ T, lev K' T B' = lev K T B) (hz : z ∈ B') (hγ : γ ∈ K) : ∃ q ∈ B', ∃ k ∈ K', k • γ • z.w = q.w :=
  let ⟨q, hq, g, hg, h⟩ := down e hz
  (mem_lev.1 ((e ∅).ge (mem_lev.2 (.inr ⟨q, hq, g * γ⁻¹, mul_mem hg (inv_mem hγ), by simpa [mul_smul]⟩)))).resolve_left id

theorem on_inertia (hl : l ∈ Homs K T) (hq : IsStd K q) {g : K.toSubgroup} (hg : ↑g ∈ q.w.I) :
    l g = q.w.tame g * l (inK _ q.τ) := by
  have t1 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  let H : Subgroup K.toSubgroup :=
    { carrier := {g | eps p g = 1 ∧ l g = q.w.tame g * l (inK _ q.τ)}
      one_mem' := by simp [t1, Homs.one hl]
      mul_mem' a b := by simp [hl.1, a.1, a.2, b.1, b.2, Place.tame_mul, add_mul]
      inv_mem' {g} a := ⟨by simp [a.1], by
        have := q.w.tame_mul g (g : 𝔾 p)⁻¹
        rw [mul_inv_cancel, t1, a.1, Units.val_one] at this
        rw [Homs.inv hl, a.2, Subgroup.coe_inv]; linear_combination l (inK _ q.τ) * this⟩ }
  have cl : IsClosed (H : Set K.toSubgroup) :=
    (isClosed_eq ((eps p).continuous.comp continuous_subtype_val) continuous_const).inter
      (isClosed_eq hl.2.1 ((q.w.continuous_tame.comp continuous_subtype_val).mul continuous_const))
  obtain ⟨g', h, e⟩ := hq.isTau.I_le hq.moving (isClosed_map_subtype cl) ⟨inK _ q.τ,
    ⟨by rw [hq.coe_τ]; exact Place.eps_eq_one_of_mem_I hq.moving.not_mem_pPlaces hq.isTau.1.1,
      by rw [hq.coe_τ, hq.tame, one_mul]⟩, hq.coe_τ⟩ ⟨hg, g.2⟩
  obtain rfl : g' = g := Subtype.ext e
  exact h.2

section Conj
variable {c : K'.toSubgroup → K.toSubgroup} (hc : ∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹)
include hc

theorem tame_comp (hl : l ∈ Tame K T) (hT : ∀ w, γ • w ∈ T → w ∈ T) : l ∘ c ∈ Tame K' T := by
  refine ⟨⟨fun a b => (congrArg l (Subtype.ext (by simp [hc]))).trans (hl.1.1 (c a) (c b)),
    hl.1.2.1.comp (continuous_induced_rng.2 (by simp only [Function.comp_def, hc]; fun_prop)),
    fun w hw g hg => hl.1.2.2 _ (mt (hT w) hw) _ (by simpa [hc])⟩, fun w hw g hg => hl.2 (γ • w) (by simpa) _ ?_⟩
  change (c g : 𝔾 p) • γ • w = γ • w
  rw [hc, mul_smul, mul_smul, inv_smul_smul, show (g : 𝔾 p) • w = w from hg]

theorem values_comp (hl : l ∈ Homs K T) (hq : IsStd K q) (hz : IsStd K' z) {k : 𝔾 p} (hk : k ∈ K) (e : k • γ • z.w = q.w)
    (hφ : ∀ δ : 𝔾 p, δ • z.w = q.w → δ * z.φ * δ⁻¹ = q.φ) :
    l (c (inK _ z.τ)) = eps p (k * γ) * l (inK _ q.τ) ∧ l (c (inK _ z.φ)) = l (inK _ q.φ) := by
  rw [smul_smul] at e
  have h (g) : ((⟨k, hk⟩ * c g * ⟨k, hk⟩⁻¹ : K.toSubgroup) : 𝔾 p) = k * γ * g * (k * γ)⁻¹ := by simp [hc, mul_assoc]
  constructor <;> rw [← Homs.conj hl ⟨k, hk⟩]
  · rw [on_inertia hl hq (by rw [h, ← e, hz.coe_τ]; exact Place.conj_mem_I_smul.2 hz.isTau.1.1), h, hz.coe_τ, ← e,
      Place.tame_smul, Place.tame_conj _ _ (Place.eps_eq_one_of_mem_I hz.moving.not_mem_pPlaces hz.isTau.1.1), hz.tame, mul_one]
  · exact congrArg l (Subtype.ext (by rw [h, hz.coe_φ, hq.coe_φ, hφ _ e]))

end Conj

structure Ready (θ : Sys K A) (T : Set (Place p)) (P : Finset (Marked p)) (c : A) : Prop where
  norm : θ.NormRel T
  new : New K T P
  chart : HasChart K T P
  zero : ∀ q ∈ P, (θ.H q.w).eval 1 = 0
  cof : ∀ q ∈ P, θ.cof q = c

theorem exists_values (n : New K T P) (h : HasChart K T P) (a b : Marked p → ℤ_[p]) :
    ∃ l ∈ Tame K (lev K T P), ∀ q ∈ P, l (inK _ q.τ) = a q ∧ l (inK _ q.φ) = b q := by
  obtain ⟨x, hx⟩ := h.x
  choose! y hy y1 y0 using h.y
  refine ⟨∑ q ∈ P, (a q • x q + b q • y q), sum_mem fun q m => add_mem (Submodule.smul_mem _ _
    (Tame.mono (add_subset_lev m) (hx.tame q m))) (Submodule.smul_mem _ _ (Tame.mono subset_lev (hy q m))), fun q m => ?_⟩
  have yτ (z) (k : z ∈ P) := Homs.τ (hy z k).1 (n.std q m) (n.not_mem q m)
  constructor <;> rw [Finset.sum_apply, Finset.sum_eq_single_of_mem q m]
  · simp [hx.τ q m, yτ q m]
  · intro z k ne
    simp [yτ z k, Homs.τ (hx.tame z k).1 (n.std q m) (not_or.2 ⟨n.not_mem q m, fun ⟨g, hg, e⟩ => ne (n.distinct z k q m g hg e)⟩)]
  · simp [hx.φ q m q m, y1 q m]
  · intro z k ne
    simp [hx.φ z k q m, y0 z k q m ne.symm]

variable (A) in
def zA : ℤ_[p] →+* A := (algebraMap (Qp p) A).comp zq

def term (θ : Sys K A) (T : Set (Place p)) (F B : Finset (Marked p)) (c : A) (a : Marked p → ℤ_[p]) (J : Finset (Marked p)) : A :=
  zA A (∏ q ∈ J ∪ B, a q) * c ^ (F.card - J.card) * θ.raw T (J ∪ B)

structure Vals (l : K.toSubgroup → ℤ_[p]) (F B : Finset (Marked p)) (a s : Marked p → ℤ_[p]) : Prop where
  onF : ∀ q ∈ F, l (inK _ q.τ) = s q * a q ∧ l (inK _ q.φ) = -1
  onB : ∀ q ∈ B, l (inK _ q.τ) = a q ∧ l (inK _ q.φ) = 0

namespace Ready
variable {θ : Sys K A} {c : A} (h : Ready θ T (F ∪ B) c) (d : Disjoint F B) {a s : Marked p → ℤ_[p]}
include h d

theorem exists_vals (a s) : ∃ l ∈ Tame K (lev K T (F ∪ B)), Vals l F B a s := by
  obtain ⟨l, hl, e⟩ := exists_values h.new h.chart (fun q => if q ∈ F then s q * a q else a q) fun q => if q ∈ F then -1 else 0
  exact ⟨l, hl, fun q m => by simpa [m] using e q, fun q m => by simpa [m, Finset.disjoint_right.1 d m] using e q⟩

theorem moment (hl : l ∈ Tame K (lev K T (F ∪ B))) (v : Vals l F B a s) (j) (hj : j ≤ (F ∪ B).card) :
    θ.m (lev K T (F ∪ B)) (1 * up l ^ j) =
      if j = (F ∪ B).card then j.factorial • ∑ J ∈ F.powerset, zA A (∏ q ∈ J, s q) * term θ T F B c a J else 0 := by
  obtain ⟨x, hx⟩ := h.chart.x
  rw [h.norm.moment h.new h.zero (one_mem _) hx h.chart hl (fun _ _ => ⟨rfl, rfl⟩) hj]
  refine if_congr .rfl (congrArg _ (Finset.sum_of_injOn (· ∪ B) (fun I hI J hJ e => ?_) (fun J hJ => ?_) (fun I hI n => ?_)
    fun J hJ => ?_).symm) rfl
  · simpa only [Finset.union_sdiff_cancel_right (d.mono_left (Finset.mem_powerset.1 hI)),
      Finset.union_sdiff_cancel_right (d.mono_left (Finset.mem_powerset.1 hJ))] using congrArg (· \ B) e
  · exact Finset.mem_powerset.2 (Finset.union_subset_union_left (Finset.mem_powerset.1 hJ))
  · obtain ⟨q, m, k⟩ := Finset.not_subset.1 fun k : B ⊆ I =>
      n ⟨I \ B, Finset.mem_powerset.2 (sdiff_le_iff'.2 (Finset.mem_powerset.1 hI)), Finset.sdiff_union_of_subset k⟩
    rw [Finset.prod_eq_zero (i := q) (s := _ \ I) (by simp [m, k]) (by simp [v.onB q m])]; simp
  rw [Finset.mem_powerset] at hJ
  have k := Finset.union_subset_union_left (t := B) hJ
  have e : (F ∪ B) \ (J ∪ B) = F \ J := by have := Finset.disjoint_left.1 d; clear * - this; grind
  rw [one_mul, ← h.norm.kuriharaNumber_eq_moment (h.new.mono k subset_rfl) (fun q m => h.zero q (k m)) (hx.mono k subset_rfl), e,
    Finset.prod_eq_pow_card (s := F \ J) (b := c) fun q m => by
      have m := Finset.sdiff_subset m; simp [v.onF q m, h.cof q (Finset.mem_union_left _ m)],
    Finset.card_sdiff_of_subset hJ, ← map_prod zq, term]
  simp only [Finset.prod_union (d.mono_left hJ)]
  rw [Finset.prod_congr rfl fun q m => (v.onF q (hJ m)).1, Finset.prod_congr rfl fun q m => (v.onB q m).1]
  simp only [Finset.prod_mul_distrib, zA, RingHom.comp_apply, Algebra.smul_def, map_mul]; ring

theorem arc (hl : l ∈ Tame K (lev K T (F ∪ B))) (v : Vals l F B a s) : ∃ ψ, θ.arc (lev K T (F ∪ B)) l = .X ^ (F ∪ B).card * ψ ∧
    ψ.constantCoeff = ∑ J ∈ F.powerset, zA A (∏ q ∈ J, s q) * term θ T F B c a J := by
  have k (j) := Task.choose_of_moment _ _ _ (h.moment d hl v) (j := j)
  simp only [one_mul] at k
  obtain ⟨ψ, e⟩ : .X ^ (F ∪ B).card ∣ θ.arc (lev K T (F ∪ B)) l :=
    PowerSeries.X_pow_dvd_iff.2 fun j hj => by rw [Sys.arc, PowerSeries.coeff_mk, k j hj.le, if_neg hj.ne]
  refine ⟨ψ, e, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul ψ (F ∪ B).card, ← e, zero_add, Sys.arc,
    PowerSeries.coeff_mk, k _ le_rfl, if_pos rfl]

theorem single (hl : l ∈ Tame K (lev K T (F ∪ B))) (hz : z ∈ F) (v : Vals l F B a fun q => if q = z then 1 else 0) :
    θ.m (lev K T (F ∪ B)) (up l ^ (F ∪ B).card) = (F ∪ B).card.factorial * (term θ T F B c a ∅ + term θ T F B c a {z}) := by
  rw [← one_mul (_ ^ _), h.moment d hl v _ le_rfl, if_pos rfl, Finset.sum_eq_add_of_mem ∅ {z} (by simp) (by simpa) (by simp)]
  · simp [mul_add]
  intro J _ n
  obtain ⟨q, m, k⟩ := Finset.not_subset.1 (mt Finset.subset_singleton_iff.1 (not_or.2 n))
  rw [Finset.prod_eq_zero m (by simpa using k), map_zero, zero_mul]

end Ready

variable (p A) in
include p in
theorem isUnit_nat {n : ℕ} (h : n ≠ 0) : IsUnit (n : A) := by
  simpa only [map_natCast] using (Nat.cast_ne_zero (R := Qp p) |>.2 h).isUnit.map (algebraMap _ A)

open Polynomial in
variable (p) in
include p in
theorem poly_ext {f g : A[X]} (h : ∀ n : ℕ, f.eval (n : A) = g.eval (n : A)) : f = g := by
  nontriviality A
  refine sub_eq_zero.1 (by_contra fun h0 => (monic_prod_X_sub_C (fun n : ℕ => (n : A))
    (.range ((f - g).natDegree + 1))).not_dvd_of_natDegree_lt h0 ?_ (Finset.prod_dvd_of_coprime
      (fun a _ b _ ne => isCoprime_X_sub_C_of_isUnit_sub ?_) fun n _ => dvd_iff_isRoot.2 (by simp [h])))
  · rw [natDegree_finset_prod_X_sub_C_eq_card]; simp
  · simpa only [map_natCast, map_sub] using (sub_ne_zero.2 ((Nat.cast_injective (R := Qp p)).ne ne)).isUnit.map (algebraMap _ A)

variable {θ' : Sys K' A} {c : A} (h' : Ready θ' T (F ∪ B') c) (d : Disjoint F B') (eF : ∀ T, lev K' T F = lev K T {q})
  (eB : ∀ T, lev K' T B' = lev K T B) (hq : q ∈ F) (hT : IsLevel K T) (normal : ∀ γ ∈ K, ∀ x ∈ K', γ * x * γ⁻¹ ∈ K')
  (hφ : ∀ z ∈ F ∪ B', ∀ w, w ∈ F ∪ B' ∨ w ∈ {q} ∪ B → ∀ δ : 𝔾 p, δ • z.w = w.w → δ * z.φ * δ⁻¹ = w.φ)
  (inv : ∀ γ ∈ K, ∀ c : K'.toSubgroup → K'.toSubgroup, (∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹) →
    ∀ f ∈ Fn (Tame K' (lev K T ({q} ∪ B))), θ'.m (lev K T ({q} ∪ B)) (f ∘ c) = θ'.m (lev K T ({q} ∪ B)) f)
  (le : K'.toSubgroup ≤ K.toSubgroup)
include h' d eF eB hq hT normal hφ inv

theorem term_eq {U} (hl : l ∈ Tame K U) (hz : z ∈ F) {a} (ha : ∀ u, l (Subgroup.inclusion le (inK _ u.τ)) = a u) :
    term θ' T F B' c a {z} = term θ' T F B' c a {q} := by
  obtain ⟨γ, hγ, e⟩ : ∃ γ ∈ K, γ • z.w = q.w := by simpa using down eF hz
  obtain ⟨κ, hκ⟩ : ∃ κ : K'.toSubgroup → K'.toSubgroup, ∀ g, (κ g : 𝔾 p) = γ * g * γ⁻¹ :=
    ⟨fun g => ⟨_, normal γ hγ g g.2⟩, fun _ => rfl⟩
  have eL : lev K' T (F ∪ B') = lev K T ({q} ∪ B) := by rw [← lev_lev, eF, eB, lev_lev]
  obtain ⟨m, hm, v⟩ := h'.exists_vals d a fun u => if u = q then 1 else 0
  have key {u u' k} (hu : u ∈ F ∪ B') (hu' : u' ∈ F ∪ B') (hk : k ∈ K') (e : k • γ • u.w = u'.w) {s b}
      (h : m (inK _ u'.τ) = s * a u' ∧ m (inK _ u'.φ) = b) : m (κ (inK _ u.τ)) = s * a u ∧ m (κ (inK _ u.φ)) = b := by
    have V {l U} (hl : l ∈ Tame K' U) := values_comp hκ hl.1 (h'.new.std _ hu') (h'.new.std _ hu) hk e (hφ u hu u' (.inl hu'))
    have := (V (tame_comp (c := Subgroup.inclusion le) (γ := 1) (by simp) hl (by simp))).1
    rw [Function.comp_apply, Function.comp_apply, show Subgroup.inclusion le (κ (inK _ u.τ)) =
      ⟨γ, hγ⟩ * Subgroup.inclusion le (inK _ u.τ) * ⟨γ, hγ⟩⁻¹ from Subtype.ext (hκ _), Homs.conj hl.1, ha, ha] at this
    exact ⟨by rw [(V hm).1, h.1, this, mul_left_comm], (V hm).2.trans h.2⟩
  have v' : Vals (m ∘ κ) F B' a fun u => if u = z then 1 else 0 := by
    constructor <;> intro u hu
    · obtain ⟨u', hu', k, hk, e'⟩ := move eF hu hγ
      have i {u} (h : u ∈ F) := Finset.mem_union_left B' h
      have : u' = q ↔ u = z := by
        refine ⟨fun h => h'.new.distinct u (i hu) z (i hz) _ (normal _ (inv_mem hγ) k hk) ?_,
          fun h => (h'.new.distinct q (i hq) u' (i hu') k hk (by rw [← e, ← h, e'])).symm⟩
        rw [mul_smul, mul_smul, inv_inv, e', h, ← e, inv_smul_smul]
      exact key (i hu) (i hu') hk e' (by simpa only [this] using v.onF u' hu')
    · obtain ⟨u', hu', k, hk, e'⟩ := move eB hu hγ
      simpa using key (s := 1) (b := 0) (Finset.mem_union_right _ hu) (Finset.mem_union_right _ hu') hk e' (by simpa using v.onB u' hu')
  refine add_left_cancel ((isUnit_nat p A (Nat.factorial_ne_zero _)).mul_left_cancel
    (((h'.single d (tame_comp hκ hm fun w => ?_) hz v').symm.trans ?_).trans (h'.single d hm hq v))) <;> rw [eL] at hm ⊢
  · exact ((isLevel_lev hT _).stable.smul_mem_iff hγ).1
  · exact inv γ hγ κ hκ _ (pow_mem (Fn.mem hm) _)

open Polynomial in
theorem core {ι : Type} [DecidableEq ι] {E : Finset ι} {o : ι} (ho : o ∈ E) {θ : ι → Sys K A} {R : ι → Set (Place p)}
    (h : ∀ i ∈ E, Ready (θ i) (T ∪ R i) ({q} ∪ B) c) (R0 : R o = ∅) (qB : q ∉ B) (hc : IsUnit c) (cF : F.card = E.card)
    (cB : B'.card = E.card * B.card) (odd : (θ o).raw T B = 0)
    (artin : ∀ l ∈ Tame K (lev K T ({q} ∪ B)), θ'.arc (lev K T ({q} ∪ B)) (l ∘ Subgroup.inclusion le) =
      ∏ i ∈ E, (θ i).arc (lev K T ({q} ∪ B) ∪ R i) l)
    {γ : Marked p → 𝔾 p} (hγ : ∀ z ∈ B', γ z ∈ K ∧ ∃ w ∈ B, γ z • z.w = w.w) :
    zA A (∏ z ∈ B', (eps p (γ z) : ℤ_[p])) * (E.card * θ'.raw T (insert q B')) =
      (θ o).raw T (insert q B) * ∏ i ∈ E.erase o, (θ i).raw (T ∪ R i) B := by
  have eL : lev K' T (F ∪ B') = lev K T ({q} ∪ B) := by rw [← lev_lev, eF, eB, lev_lev]
  have d₀ := Finset.disjoint_singleton_left.2 qB
  have h₀ := h o ho
  rw [R0, Set.union_empty] at h₀
  choose l hl v using fun n : ℕ => h₀.exists_vals d₀ (fun _ => 1) fun _ => n
  have ι1 (g) : (Subgroup.inclusion le g : 𝔾 p) = 1 * g * 1⁻¹ := by simp
  have V (n) {z w k} (hz : z ∈ F ∪ B') (hw : w ∈ {q} ∪ B) (hk : k ∈ K) (e : k • z.w = w.w) :=
    values_comp ι1 (hl n).1 (h₀.new.std _ hw) (h'.new.std _ hz) hk (by rwa [one_smul]) (hφ z hz w (.inr hw))
  obtain ⟨a, ha⟩ : ∃ a : Marked p → ℤ_[p], ∀ u, l 1 (Subgroup.inclusion le (inK _ u.τ)) = a u := ⟨_, fun _ => rfl⟩
  have vB (n z) (hz : z ∈ B') : l n (Subgroup.inclusion le (inK _ z.τ)) = eps p (γ z) ∧ l n (Subgroup.inclusion le (inK _ z.φ)) = 0 := by
    obtain ⟨k, w, hw, e⟩ := hγ z hz
    simpa [(v n).onB w hw] using V n (Finset.mem_union_right _ hz) (Finset.mem_union_right _ hw) k e
  have aq : a q = 1 := by
    simpa [(v 1).onF q (by simp), ha] using (V 1 (w := q) (Finset.mem_union_left _ hq) (by simp) (one_mem _) (one_smul _ _)).1
  have v' (n : ℕ) : Vals (l n ∘ Subgroup.inclusion le) F B' a fun _ => n := by
    refine ⟨fun z hz => ?_, fun z hz => by simp [← ha, vB _ z hz]⟩
    obtain ⟨w, hw, k, hk, e⟩ := down eF hz
    simp [← ha, V _ (Finset.mem_union_left _ hz) (Finset.mem_union_left _ hw) hk e, (v _).onF w hw, mul_comm]
  have poly : ∑ J ∈ F.powerset, monomial J.card (term θ' T F B' c a J) =
      ∏ i ∈ E, (C (c * (θ i).raw (T ∪ R i) B) + X * C ((θ i).raw (T ∪ R i) (insert q B))) := poly_ext p fun n => by
    obtain ⟨ψ', e', c'⟩ := h'.arc d (eL ▸ tame_comp ι1 (hl n) (by simp)) (v' n)
    choose! ψ e c₁ using fun i hi => (h i hi).arc d₀ (Tame.mono (lev_mono Set.subset_union_left subset_rfl) (hl n)) (v n)
    simp only [lev_add] at e
    rw [eL, artin _ (hl n), Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul',
      Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint d₀, cF, cB, Finset.card_singleton, mul_one_add] at e'
    rw [← PowerSeries.X_pow_mul_cancel e', map_prod, Finset.prod_congr rfl c₁] at c'
    have s (f : Finset (Marked p) → A) : ∑ J ∈ Finset.powerset {q}, f J = f ∅ + f {q} := by
      simpa using Finset.sum_powerset_insert (Finset.notMem_empty q) f
    rw [eval_finset_sum, eval_prod]
    exact ((Finset.sum_congr rfl fun J _ => by simp [mul_comm]).trans c'.symm).trans
      (Finset.prod_congr rfl fun i _ => by simp [s, term, mul_comm (n : A)])
  have := congrArg (coeff · (0 + 1)) poly
  beta_reduce at this
  rw [← Finset.mul_prod_erase E _ ho, R0, Set.union_empty, odd, mul_zero, C_0, zero_add (X * _), mul_assoc, coeff_X_mul, coeff_C_mul,
    coeff_zero_prod, finset_sum_coeff] at this
  simp only [coeff_monomial, zero_add, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
    Finset.sum_map, Function.Embedding.coeFn_mk, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at this
  rw [Finset.sum_eq_card_nsmul fun z hz => term_eq h' d eF eB hq hT normal hφ inv le (hl 1) hz ha, term, ← Finset.insert_eq,
    Finset.prod_insert (Finset.disjoint_left.1 d hq), aq, one_mul, Finset.prod_congr rfl fun z hz => (ha z).symm.trans (vB 1 z hz).1,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem ho, cF, Finset.card_singleton] at this
  exact (hc.pow (E.card - 1)).mul_left_cancel (by linear_combination this)

end ArtinSoluble.D.Artin
