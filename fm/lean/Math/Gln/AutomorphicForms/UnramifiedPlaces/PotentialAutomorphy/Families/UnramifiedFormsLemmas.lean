import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.FamCore
variable {X : Type}

structure Cusps (Cu : Finset X → (X → Multiset ℂ) → Prop) (M : (X → ℂ) → ℂ) : Prop where
  mean : IsMean M
  ae : ∀ φ ψ, Bdd φ → φ =ᶠ[cofinite] ψ → M φ = M ψ
  mono : ∀ S S' a, S ⊆ S' → Cu S a → Cu S' a
  congr : ∀ S a b, (∀ v ∉ S, a v = b v) → Cu S a → Cu S b
  one : ∀ S, Cu S fun _ => {1}
  cj : ∀ S a, Cu S a → Cu S fun v => (a v).map conj
  det : ∀ S a, Cu S a → Cu S fun v => {(a v).prod}
  tw : ∀ S a (e : X → ℂ), Cu S a → Cu S (fun v => {e v}) → Cu S fun v => (a v).map (· * e v)
  card : ∀ S a, Cu S a → ∃ n, 0 < n ∧ ∀ v ∉ S, (a v).card = n
  unit : ∀ S a, Cu S a → ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1
  mul : ∀ S a b, Cu S a → Cu S b → ∃ m : Multiset (X → Multiset ℂ), (∀ y ∈ m, Cu S y) ∧ ∀ v ∉ S, tens (a v) (b v) = m.bind (· v)
  ip : ∀ S a b, Cu S a → Cu S b → M (fun v => (a v).sum * conj (b v).sum) = if ∀ v ∉ S, a v = b v then 1 else 0

theorem bdd_of_ev {φ : X → ℂ} {C : ℝ} (h : ∀ᶠ v in cofinite, ‖φ v‖ ≤ C) : Bdd φ := by
  obtain ⟨D, hD⟩ := ((eventually_cofinite.1 h).image fun v => ‖φ v‖).bddAbove
  refine ⟨max C D, fun v => ?_⟩
  by_cases hv : ‖φ v‖ ≤ C
  · exact le_max_of_le_left hv
  · exact le_max_of_le_right (hD ⟨v, hv, rfl⟩)

theorem norm_sum_le {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  refine (norm_multiset_sum_le a).trans (le_of_eq ?_)
  rw [Multiset.map_congr rfl h]
  simp

theorem bdd_mul_conj {φ ψ : X → ℂ} (h : Bdd φ) (h' : Bdd ψ) : Bdd fun v => φ v * conj (ψ v) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  refine ⟨C * D, fun v => ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (h v) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h v))

theorem tens_sum (a b : Multiset ℂ) : (tens a b).sum = a.sum * b.sum := by
  have h (z : ℂ) : (b.map (z * ·)).sum = z * b.sum := by simpa using Multiset.sum_map_mul_left (s := b) (a := z) (f := id)
  rw [tens, Multiset.sum_bind, Multiset.map_congr rfl fun z _ => h z]
  simpa using Multiset.sum_map_mul_right (s := a) (a := b.sum) (f := id)

theorem tens_unit {a b : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) (hb : ∀ z ∈ b, ‖z‖ = 1) : ∀ z ∈ tens a b, ‖z‖ = 1 := fun z hz => by
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, ha x hx, hb y hy, one_mul]

theorem unshift {ι : Type} {t : Multiset ℂ} (ht : ∀ z ∈ t, ‖z‖ = 1) {m : Multiset ι} {y : ι → Multiset ℂ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i ∈ m, ∀ z ∈ y i, ‖z‖ = 1) (e : t = m.bind fun i => (y i).map (· * (w i : ℂ))) : t = m.bind y := by
  rw [e]
  refine Multiset.bind_congr fun i hi => (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id' _)
  have h := ht (z * w i) (e ▸ Multiset.mem_bind.2 ⟨i, hi, Multiset.mem_map_of_mem _ hz⟩)
  rw [norm_mul, hy i hi z hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)] at h
  rw [h, Complex.ofReal_one, mul_one]

namespace Cusps
variable {Cu : Finset X → (X → Multiset ℂ) → Prop} {M : (X → ℂ) → ℂ} (H : Cusps Cu M) {S T : Finset X}
include H

theorem bdd {a : X → Multiset ℂ} (h : Cu S a) : Bdd fun v => (a v).sum := by
  obtain ⟨n, -, hn⟩ := H.card S a h
  exact bdd_of_ev (C := n) (S.eventually_cofinite_notMem.mono fun v hv => hn v hv ▸ norm_sum_le (H.unit S a h v hv))

theorem cuspidal_singleton_mul {e f : X → ℂ} (he : Cu S fun v => {e v}) (hf : Cu S fun v => {f v}) : Cu S fun v => {e v * f v} :=
  H.congr S _ _ (fun v _ => by simp) (H.tw S _ f he hf)

theorem cuspidal_singleton_inv {e : X → ℂ} (he : Cu S fun v => {e v}) : Cu S fun v => {(e v)⁻¹} :=
  H.congr S _ _ (fun v hv => by
    rw [Multiset.map_singleton, Complex.inv_eq_conj (H.unit S _ he v hv _ (Multiset.mem_singleton_self _))]) (H.cj S _ he)

theorem cuspidal_singleton_pow {e : X → ℂ} (he : Cu S fun v => {e v}) (i : ℕ) : Cu S fun v => {e v ^ i} := by
  induction i with
  | zero => simpa using H.one S
  | succ i ih => simpa only [pow_succ] using H.cuspidal_singleton_mul ih he

theorem cuspidal_singleton_zpow {e : X → ℂ} (he : Cu S fun v => {e v}) (j : ℤ) : Cu S fun v => {e v ^ j} := by
  cases j with
  | ofNat i => simpa using H.cuspidal_singleton_pow he i
  | negSucc i => simpa only [zpow_negSucc] using H.cuspidal_singleton_inv (H.cuspidal_singleton_pow he (i + 1))

theorem Cu_singleton_of_eq_bind [Infinite X] {e : X → ℂ} {m : Multiset (X → Multiset ℂ)} (hm : ∀ y ∈ m, Cu S y) (he : ∀ v ∉ S, {e v} = m.bind (· v)) :
    Cu S fun v => {e v} := by
  obtain ⟨u, hu⟩ := S.exists_notMem
  obtain ⟨y, hy, -⟩ := Multiset.mem_bind.1 (he u hu ▸ Multiset.mem_singleton_self (e u))
  obtain ⟨n, n0, hn⟩ := H.card S y (hm y hy)
  refine H.congr S y _ (fun v hv => ?_) (hm y hy)
  have : y v ≤ {e v} := he v hv ▸ Multiset.le_bind m hy
  refine (Multiset.le_singleton.1 this).resolve_left fun h => n0.ne' ?_
  rw [← hn v hv, h, Multiset.card_zero]

theorem sum_zero {b : X → Multiset ℂ} (hb : Cu T b) (m : Multiset (X → Multiset ℂ)) (hm : ∀ y ∈ m, Cu T y ∧ ¬ ∀ v ∉ T, y v = b v) :
    Bdd (fun v => (m.bind (· v)).sum * conj (b v).sum) ∧ M (fun v => (m.bind (· v)).sum * conj (b v).sum) = 0 := by
  induction m using Multiset.induction_on with
  | empty =>
    have h := H.mean.smul 0 1 ⟨1, by simp⟩
    rw [zero_smul, zero_mul] at h
    simp only [Multiset.zero_bind, Multiset.sum_zero, zero_mul]
    exact ⟨⟨0, by simp⟩, h⟩
  | cons y m ih =>
    obtain ⟨⟨C, hC⟩, h0⟩ := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
    obtain ⟨h1, h2⟩ := hm y (Multiset.mem_cons_self _ _)
    obtain ⟨D, hD⟩ := bdd_mul_conj (H.bdd h1) (H.bdd hb)
    have h := H.mean.add _ _ ⟨D, hD⟩ ⟨C, hC⟩
    rw [h0, H.ip T y b h1 hb, if_neg h2, add_zero] at h
    simp only [Multiset.cons_bind, Multiset.sum_add, add_mul]
    exact ⟨⟨D + C, fun v => norm_add_le_of_le (hD v) (hC v)⟩, h⟩

theorem strong_multiplicity_one₄ {a b : X → Multiset ℂ} (ha : Cu S a) (hb : Cu S b) (h : a =ᶠ[cofinite] b) : ∀ v ∉ S, a v = b v := by
  by_contra n
  have e := H.ae _ (fun v => (b v).sum * conj (b v).sum) (bdd_mul_conj (H.bdd ha) (H.bdd hb)) (h.mono fun v hv => by simp only [hv])
  rw [H.ip S a b ha hb, H.ip S b b hb hb, if_neg n, if_pos fun _ _ => rfl] at e
  exact zero_ne_one e

theorem descend [Infinite X] (st : S ⊆ T) {a b : X → Multiset ℂ} {χ : X → ℂ} (ha : Cu S a) (hb : Cu S b) (hχ : Cu T fun v => {χ v})
    (h : ∀ v ∉ T, (a v).map (· * χ v) = b v) : ∃ e : X → ℂ, Cu S (fun v => {e v}) ∧ ∀ v ∉ S, (a v).map (· * e v) = b v := by
  obtain ⟨m, hm, em⟩ := H.mul S _ b (H.cj S a ha) hb
  obtain ⟨y, hy, ey⟩ : ∃ y ∈ m, ∀ v ∉ T, y v = {χ v} := by
    by_contra n
    obtain ⟨h1, h2⟩ := H.sum_zero hχ m fun y hy => ⟨H.mono S T y st (hm y hy), fun x => n ⟨y, hy, x⟩⟩
    have e := H.ae _ (fun v => (b v).sum * conj (b v).sum) h1 (T.eventually_cofinite_notMem.mono fun v hv => by
      have e1 : conj (b v).sum = conj (a v).sum * conj (χ v) := by
        rw [← h v hv, Multiset.sum_map_mul_right, Multiset.map_id', map_mul]
      simp only [← em v fun x => hv (st x), tens_sum, e1, Multiset.sum_singleton, ← map_multiset_sum]
      ring)
    rw [h2, H.ip S b b hb hb, if_pos fun _ _ => rfl] at e
    exact zero_ne_one e
  obtain ⟨n, -, hn⟩ := H.card S y (hm y hy)
  have he := H.det S y (hm y hy)
  refine ⟨_, he, H.strong_multiplicity_one₄ (H.tw S a _ ha he) hb (T.eventually_cofinite_notMem.mono fun v hv => ?_)⟩
  simp only [ey v hv, Multiset.prod_singleton, h v hv]

end Cusps

def ret {S : Finset X} (u : {v // v ∉ S}) (v : X) : {v // v ∉ S} := if h : v ∈ S then u else ⟨v, h⟩
theorem ret_val {S : Finset X} (u w : {v // v ∉ S}) : ret u w.1 = w := dif_neg w.2
theorem val_ret {S : Finset X} (u : {v // v ∉ S}) {v : X} (h : v ∉ S) : (ret u v).1 = v := congrArg Subtype.val (ret_val u ⟨v, h⟩)
theorem bdd_comp {Y : Type} {φ : X → ℂ} (h : Bdd φ) (r : Y → X) : Bdd (φ ∘ r) := h.imp fun _ h v => h (r v)

namespace Cusps
variable {Cu : Finset X → (X → Multiset ℂ) → Prop} {M : (X → ℂ) → ℂ} (H : Cusps Cu M) {S : Finset X} (u : {v // v ∉ S})

include H in
theorem Cu_comp_ret {a : X → Multiset ℂ} (h : Cu S a) : Cu S fun v => a (ret u v).1 := H.congr S _ _ (fun v hv => by rw [val_ret u hv]) h

def fam {n : ℕ} {c : X → Multiset ℂ} (hc : Cu S c) (hn : ∀ v ∉ S, (c v).card = n) : Fam n where
  P := {v // v ∉ S}
  M φ := M (φ ∘ ret u)
  mean := ⟨H.mean.one, fun _ _ h h' => H.mean.add _ _ (bdd_comp h _) (bdd_comp h' _), fun _ _ h => H.mean.smul _ _ (bdd_comp h _),
    fun _ h => H.mean.star _ (bdd_comp h _), fun _ h h' => H.mean.pos _ (bdd_comp h _) fun _ => h' _⟩
  C := {z | Cu S fun v => z (ret u v)}
  unit z hz := by
    obtain ⟨d, d0, hd⟩ := H.card S _ hz
    exact ⟨⟨d, d0, fun v => by simpa only [ret_val] using hd v.1 v.2⟩, fun v => by simpa only [ret_val] using H.unit S _ hz v.1 v.2⟩
  one := H.one S
  dual z hz := H.cj S _ hz
  mul z hz z' hz' := by
    obtain ⟨m, hm, em⟩ := H.mul S _ _ hz hz'
    refine ⟨m.map fun y v => y v.1, fun y hy => ?_, fun v => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact H.Cu_comp_ret u (hm x hx)
    · simpa only [ret_val, Multiset.bind_map] using em v.1 v.2
  orth z hz z' hz' := by
    refine (H.ip S _ _ hz hz').trans (if_congr ⟨fun h => funext fun v => ?_, fun h _ _ => by rw [h]⟩ rfl rfl)
    simpa only [ret_val] using h v.1 v.2
  det z hz z' hz' := H.congr S _ _ (fun v _ => by simp only [mul_comm]) (H.tw S _ _ hz' (H.det S _ hz))
  c v := c v.1
  mem := H.Cu_comp_ret u hc
  card v := hn v.1 v.2

theorem inside [Infinite X] {n d : ℕ} {N : ℝ} {c α : X → Multiset ℂ} (hc : Cu S c) (hn : ∀ v ∉ S, (c v).card = n) {D : X → Prop} {T : Finset X} (st : S ⊆ T)
    (small : ∀ φ, Bdd φ → (∀ᶠ v in cofinite, D v → φ v = 0) → M φ = 0) (d0 : 0 < d) (hα : ∀ v, (α v).card = d ∧ ∀ z ∈ α v, ‖z‖ = 1)
    (nm : (M fun v => (α v).sum * conj (α v).sum).re ≤ N) (hd : Cu T fun v => {(α v).prod}) (ins : ∀ v ∉ T, D v → α v ⊆ c v) :
    (H.fam u hc hn).Inside N {v | v.1 ∉ T ∧ D v.1} fun v => α v.1 := by
  have bα : Bdd fun v => (α v).sum := ⟨d, fun v => (hα v).1 ▸ norm_sum_le (hα v).2⟩
  refine ⟨fun φ b h => ?_, ⟨⟨d, d0, fun v => (hα v.1).1⟩, fun v => (hα v.1).2⟩, fun v hv => ins v.1 hv.1 hv.2, ?_, fun z hz z' hz' j => ?_⟩
  · refine small _ (bdd_comp b _) (T.eventually_cofinite_notMem.mono fun v hv h' => h _ ?_)
    show (ret u v).1 ∉ T ∧ D (ret u v).1
    rw [val_ret u fun x => hv (st x)]
    exact ⟨hv, h'⟩
  · refine (congrArg Complex.re (H.ae _ _ (bdd_mul_conj bα bα) (S.eventually_cofinite_notMem.mono fun v hv => ?_)).symm).trans_le nm
    show _ = (α (ret u v).1).sum * conj (α (ret u v).1).sum
    rw [val_ret u hv]
  · have hχ := H.cuspidal_singleton_zpow (H.cuspidal_singleton_mul (H.cuspidal_singleton_pow hd n) (H.cuspidal_singleton_inv (H.cuspidal_singleton_pow (H.det T c (H.mono S T c st hc)) d))) j
    have h1 := H.tw T _ _ (H.mono S T _ st hz) hχ
    have h2 := H.mono S T _ st hz'
    have e := H.ae _ (fun v => (z (ret u v)).sum * ((α (ret u v).1).prod ^ n / (c (ret u v).1).prod ^ (α (ret u v).1).card) ^ j * conj (z' (ret u v)).sum)
      (bdd_mul_conj (H.bdd h1) (H.bdd h2)) (S.eventually_cofinite_notMem.mono fun v hv => by
        simp only [val_ret u hv, (hα v).1, div_eq_mul_inv, Multiset.sum_map_mul_right, Multiset.map_id'])
    rw [H.ip T _ _ h1 h2] at e
    split_ifs at e with h
    · obtain ⟨f, hf, ef⟩ := H.descend st hz hz' hχ h
      refine Or.inr ⟨e.symm, fun v => {f v.1}, H.Cu_comp_ret u hf, fun _ => rfl, fun v => ?_⟩
      have : (z (ret u v.1)).map (· * f v.1) = z' (ret u v.1) := ef v.1 v.2
      rw [ret_val u v] at this
      simp only [tens, Multiset.map_singleton, Multiset.bind_singleton]
      exact this
    · exact Or.inl e.symm

include H in
theorem core [Infinite X] {n d h h' : ℕ} {N : ℝ}
    (good : ∀ (F : Fam n) Ω ρ, F.Inside N Ω ρ → (∃ v, Gen h (F.c v)) → ∃ v ∈ Ω, Gen h' (F.c v) ∧ F.c v ⊆ ρ v)
    {c α : X → Multiset ℂ} (hc : Cu S c) (hn : ∀ᶠ v in cofinite, (c v).card = n) (gen : ∃ v ∉ S, Gen h (c v)) {D : X → Prop}
    (small : ∀ φ, Bdd φ → (∀ᶠ v in cofinite, D v → φ v = 0) → M φ = 0) (d0 : 0 < d) (hα : ∀ᶠ v in cofinite, (α v).card = d ∧ ∀ z ∈ α v, ‖z‖ = 1)
    (nm : (M fun v => (α v).sum * conj (α v).sum).re ≤ N) {S' : Finset X} (hd : Cu S' fun v => {(α v).prod}) (ins : ∀ᶠ v in cofinite, D v → α v ⊆ c v) :
    ∃ᶠ v in cofinite, Gen h' (c v) ∧ (α v).toFinset = (c v).toFinset := fun bad => by
  obtain ⟨u, hu, gen⟩ := gen
  obtain ⟨n', -, hn'⟩ := H.card S c hc
  obtain ⟨w, hw, hw'⟩ := (hn.and S.eventually_cofinite_notMem).exists
  obtain rfl : n' = n := (hn' w hw').symm.trans hw
  have fin := eventually_cofinite.1 (bad.and (hα.and (ins.and (S.eventually_cofinite_notMem.and S'.eventually_cofinite_notMem))))
  obtain ⟨T, hT⟩ : ∃ T : Finset X, ∀ v ∉ T, ¬(Gen h' (c v) ∧ (α v).toFinset = (c v).toFinset) ∧ ((α v).card = d ∧ ∀ z ∈ α v, ‖z‖ = 1) ∧
      (D v → α v ⊆ c v) ∧ v ∉ S ∧ v ∉ S' := ⟨fin.toFinset, fun v hv => not_not.1 (mt (fin.mem_toFinset (a := v)).2 hv)⟩
  have bα : Bdd fun v => (α v).sum := bdd_of_ev (C := d) (hα.mono fun v hv => hv.1 ▸ norm_sum_le hv.2)
  have I := H.inside (α := fun v => if v ∈ T then Multiset.replicate d 1 else α v) (N := N) (T := T) ⟨u, hu⟩ hc hn'
    (fun v hv => by_contra fun x => (hT v x).2.2.2.1 hv) small d0 (fun v => by
      split_ifs with hv
      · exact ⟨Multiset.card_replicate _ _, fun z hz => by rw [Multiset.eq_of_mem_replicate hz, norm_one]⟩
      · exact (hT v hv).2.1)
    ((congrArg Complex.re (H.ae _ _ (bdd_mul_conj bα bα) (T.eventually_cofinite_notMem.mono fun v hv => by simp only [if_neg hv])).symm).trans_le nm)
    (H.congr T _ _ (fun v hv => by simp only [if_neg hv]) (H.mono S' T _ (fun v hv => by_contra fun x => (hT v x).2.2.2.2 hv) hd))
    (fun v hv => by simpa only [if_neg hv] using (hT v hv).2.2.1)
  obtain ⟨v, hv, g, s⟩ := good _ _ _ I ⟨⟨u, hu⟩, gen⟩
  simp only [if_neg hv.1] at s
  exact (hT v.1 hv.1).1 ⟨g, (Multiset.toFinset_subset.2 ((hT v.1 hv.1).2.2.1 hv.2)).antisymm (Multiset.toFinset_subset.2 s)⟩

end Cusps
end UnramifiedPlaces.PotentialAutomorphy.FamCore
