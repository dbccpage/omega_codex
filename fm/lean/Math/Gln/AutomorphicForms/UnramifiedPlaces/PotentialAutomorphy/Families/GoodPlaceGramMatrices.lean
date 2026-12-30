import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.GoodPlace

section
variable {P : Type} {φ ψ : P → ℂ} {M : (P → ℂ) → ℂ}

theorem bdd_const (c : ℂ) : Bdd fun _ : P => c := ⟨‖c‖, fun _ => le_rfl⟩
theorem bdd_add (h : Bdd φ) (h' : Bdd ψ) : Bdd fun v => φ v + ψ v := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  exact ⟨C + D, fun v => (norm_add_le _ _).trans (add_le_add (h v) (h' v))⟩
theorem bdd_mul (h : Bdd φ) (h' : Bdd ψ) : Bdd fun v => φ v * ψ v := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  exact ⟨C * D, fun v => (norm_mul_le _ _).trans (mul_le_mul (h v) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h v)))⟩
theorem bdd_conj (h : Bdd φ) : Bdd fun v => conj (φ v) := h.imp fun _ h v => by simpa using h v
theorem bdd_mul_star (h : Bdd φ) (h' : Bdd ψ) : Bdd fun v => φ v * conj (ψ v) := bdd_mul h (bdd_conj h')
theorem bdd_pow (h : Bdd φ) (j : ℕ) : Bdd fun v => φ v ^ j := by
  obtain ⟨C, h⟩ := h
  exact ⟨C ^ j, fun v => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h v) j⟩
theorem bdd_sum {ι : Type} (s : Finset ι) {f : ι → P → ℂ} (h : ∀ p ∈ s, Bdd (f p)) : Bdd fun v => ∑ p ∈ s, f p v := by
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact bdd_add (h a (Finset.mem_insert_self _ _)) (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

theorem norm_sum_le {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  refine (norm_multiset_sum_le a).trans (le_of_eq ?_)
  rw [Multiset.map_congr rfl h]
  simp

theorem norm_prod_one {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.prod‖ = 1 :=
  Multiset.prod_induction (fun z => ‖z‖ = 1) a (fun x y hx hy => by rw [norm_mul, hx, hy, mul_one]) norm_one h

theorem bdd_tr {z : P → Multiset ℂ} (h : (∃ d > 0, ∀ v, (z v).card = d) ∧ ∀ v, ∀ y ∈ z v, ‖y‖ = 1) : Bdd fun v => (z v).sum := by
  obtain ⟨⟨d, -, hd⟩, h⟩ := h
  exact ⟨d, fun v => hd v ▸ norm_sum_le (h v)⟩

theorem tens_sum (a b : Multiset ℂ) : (tens a b).sum = a.sum * b.sum := by
  have e : ∀ z : ℂ, (b.map (z * ·)).sum = z * b.sum := fun z => by
    simpa using Multiset.sum_map_mul_left (s := b) (a := z) (f := id)
  simp only [tens, Multiset.sum_bind, e]
  simpa using Multiset.sum_map_mul_right (s := a) (a := b.sum) (f := id)

variable (hM : IsMean M)
include hM

theorem m_add (h : Bdd φ) (h' : Bdd ψ) : M (fun v => φ v + ψ v) = M φ + M ψ := hM.add φ ψ h h'
theorem m_mul (c : ℂ) (h : Bdd φ) : M (fun v => c * φ v) = c * M φ := hM.smul c φ h
theorem m_const (c : ℂ) : M (fun _ => c) = c := by
  have h := m_mul hM c (φ := 1) (bdd_const 1)
  rw [hM.one] at h
  simpa using h
theorem m_sum {ι : Type} (s : Finset ι) {f : ι → P → ℂ} (h : ∀ p ∈ s, Bdd (f p)) : M (fun v => ∑ p ∈ s, f p v) = ∑ p ∈ s, M (f p) := by
  induction s using Finset.induction_on with
  | empty => simpa using m_const hM 0
  | insert a s ha ih =>
    have h' : ∀ p ∈ s, Bdd (f p) := fun p hp => h p (Finset.mem_insert_of_mem hp)
    simp only [Finset.sum_insert ha]
    rw [m_add hM (h a (Finset.mem_insert_self _ _)) (bdd_sum s h'), ih h']

theorem m_mono {Ω : Set P} (full : ∀ φ, Bdd φ → (∀ v ∈ Ω, φ v = 0) → M φ = 0) (h : Bdd φ) (h' : Bdd ψ)
    (le : ∀ v ∈ Ω, (φ v).re ≤ (ψ v).re) : (M φ).re ≤ (M ψ).re := by
  have b : Bdd fun v => ψ v + -1 * φ v := bdd_add h' (bdd_mul (bdd_const _) h)
  have bi : ∀ S : Set P, Bdd (S.indicator fun v => ψ v + -1 * φ v) := fun S => b.imp fun _ hC v => (norm_indicator_le_norm_self _ _).trans (hC v)
  have e := hM.add _ _ (bi Ω) (bi Ωᶜ)
  rw [Set.indicator_self_add_compl, full _ (bi Ωᶜ) fun v hv => Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv) _,
    m_add hM h' (bdd_mul (bdd_const _) h), m_mul hM _ h] at e
  have p := hM.pos _ (bi Ω) fun v => by
    by_cases hv : v ∈ Ω
    · rw [Set.indicator_of_mem hv]
      simpa using le v hv
    · rw [Set.indicator_of_notMem hv]
      simp
  rw [add_zero] at e
  rw [← e] at p
  simpa using p
end

theorem gram_abs {V W ι : Type} [AddCommGroup V] [AddCommGroup W] [Fintype ι] (B : V →+ V →+ ℝ) (sym : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) (φ : ι → V) (a : ι → ℤ) (w : ι → W) (h1 : ∀ p, B (φ p) (φ p) = 1)
    (h01 : ∀ p q, B (φ p) (φ q) = 0 ∨ B (φ p) (φ q) = 1 ∧ w p = w q) (hR : B (∑ p, a p • φ p) (∑ p, a p • φ p) < 1) :
    ∑ p, a p • w p = 0 := by
  let S : Setoid ι := ⟨fun p q => B (φ p) (φ q) = 1, h1, fun h => (sym _ _).trans h, fun {p q r} h h' => by
    have t := pos (φ p - φ q + φ r)
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, h1] at t
    rw [sym (φ q) (φ p), sym (φ r) (φ q), sym (φ r) (φ p), h, h'] at t
    rcases h01 p r with e | e
    · rw [e] at t; linarith
    · exact e.1⟩
  refine Finset.sum_cancels_of_partition_cancels S fun q _ => ?_
  set R := ∑ p, a p • φ p with hRd
  set k : ℤ := ∑ p ∈ Finset.univ with S p q, a p with hk
  have e1 : B (φ q) R = k := by
    rw [hRd, hk, map_sum, Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, sym]
    split_ifs with h
    · rw [show B (φ p) (φ q) = 1 from h]; simp
    · rw [(h01 p q).resolve_right fun c => h c.1]; simp
  have t := pos (R - k • φ q)
  rw [map_sub, map_zsmul, sym _ R, sym _ (φ q), map_sub, map_sub, map_zsmul, map_zsmul, sym R (φ q), e1, h1] at t
  simp only [zsmul_eq_mul] at t
  have k1 : (k : ℝ) * k < 1 := by nlinarith
  have k2 : k * k < 1 := by exact_mod_cast k1
  have k0 : k = 0 := by nlinarith
  rw [← zero_smul ℤ (w q), ← k0, hk, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : B (φ p) (φ q) = 1 := (Finset.mem_filter.1 hp).2
  rw [((h01 p q).resolve_left (by rw [h]; exact one_ne_zero)).2]

def boundedFunctionSubgroup (P : Type) : AddSubgroup (P → ℂ) where
  carrier := {φ | Bdd φ}
  add_mem' := bdd_add
  zero_mem' := bdd_const 0
  neg_mem' h := h.imp fun _ h v => by simpa using h v

theorem gram {P W ι : Type} [AddCommGroup W] {M : (P → ℂ) → ℂ} (hM : IsMean M) (s : Finset ι) (φ : ι → P → ℂ) (a : ι → ℤ) (w : ι → W)
    (hb : ∀ p ∈ s, Bdd (φ p)) (h1 : ∀ p ∈ s, M (fun v => φ p v * conj (φ p v)) = 1)
    (h01 : ∀ p ∈ s, ∀ q ∈ s, M (fun v => φ p v * conj (φ q v)) = 0 ∨ M (fun v => φ p v * conj (φ q v)) = 1 ∧ w p = w q)
    (hR : (M fun v => (∑ p ∈ s, a p * φ p v) * conj (∑ p ∈ s, a p * φ p v)).re < 1) : ∑ p ∈ s, a p • w p = 0 := by
  let B : boundedFunctionSubgroup P →+ boundedFunctionSubgroup P →+ ℝ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (M fun v => x.1 v * conj (y.1 v)).re) fun y y' => by
      rw [← Complex.add_re, ← m_add hM (bdd_mul_star x.2 y.2) (bdd_mul_star x.2 y'.2)]
      simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, mul_add]) fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]
      rw [← Complex.add_re, ← m_add hM (bdd_mul_star x.2 y.2) (bdd_mul_star x'.2 y.2)]
      simp only [AddSubgroup.coe_add, Pi.add_apply, add_mul]
  have hB : ∀ x y, B x y = (M fun v => x.1 v * conj (y.1 v)).re := fun _ _ => rfl
  rw [← Finset.sum_coe_sort]
  refine gram_abs B (fun x y => ?_) (fun x => ?_) (fun p : s => ⟨φ p, hb p p.2⟩) (fun p => a p) (fun p => w p) (fun p => ?_) (fun p q => ?_) ?_
  · rw [hB, hB, ← Complex.conj_re, ← hM.star _ (bdd_mul_star x.2 y.2)]
    simp only [map_mul, Complex.conj_conj, mul_comm]
  · refine hM.pos _ (bdd_mul_star x.2 x.2) fun v => ?_
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · exact congrArg Complex.re (h1 p p.2)
  · exact (h01 p p.2 q q.2).imp (congrArg Complex.re) fun h => ⟨congrArg Complex.re h.1, h.2⟩
  · have e : ∀ v, (∑ p : s, a p • (⟨φ p, hb p p.2⟩ : boundedFunctionSubgroup P)).1 v = ∑ p ∈ s, a p * φ p v := fun v => by
      rw [← Finset.sum_coe_sort s, AddSubgroup.val_finset_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ => by simp
    rw [hB]
    simpa only [e] using hR

theorem split {ι : Type} (s : Finset ι) (dg : ι → ℤ) (a : ι → ℂ) (h : ∀ u : UnitAddCircle, ∑ p ∈ s, circlePoint₂ (dg p • u) * a p = 0) (e : ℤ) :
    ∑ p ∈ s with dg p = e, a p = 0 := by
  have li : LinearIndependent ℂ (fourier (T := 1)) :=
    LinearIndependent.of_comp (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ).toLinearMap orthonormal_fourier.linearIndependent
  refine linearIndependent_iff'.1 li (insert e (s.image dg)) (fun e => ∑ p ∈ s with dg p = e, a p) ?_ e (Finset.mem_insert_self _ _)
  ext u
  rw [ContinuousMap.zero_apply, ← h u, ← Finset.sum_fiberwise_of_maps_to (t := insert e (s.image dg)) (g := dg)
    (fun p hp => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)), ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2, mul_comm]
  rfl

theorem half {n : ℕ} {a ρ : Multiset ℂ} (hn : 1 ≤ n) (ha : a.card = n) (hu : ∀ y ∈ a, ‖y‖ = 1) (sub : ρ ⊆ a) (big : (n : ℝ) - 1 / 2 < ‖a.sum‖) :
    (ρ.card : ℝ) ≤ 2 * ‖ρ.sum‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s0 : 0 < ‖a.sum‖ := by linarith
  have le : ∀ t : ℂ, (t * conj a.sum).re ≤ ‖t‖ * ‖a.sum‖ := fun t => (Complex.re_le_norm _).trans (by simp)
  have one : ∀ y ∈ a, ‖a.sum‖ / 2 ≤ (y * conj a.sum).re := fun y hy => by
    obtain ⟨a', e⟩ := Multiset.exists_cons_of_mem hy
    have c : (a'.card : ℝ) + 1 = n := by rw [← ha, e]; simp
    have l := norm_sum_le (a := a') fun z hz => hu z (e ▸ Multiset.mem_cons_of_mem hz)
    have e2 : a.sum = y + a'.sum := by rw [e, Multiset.sum_cons]
    have e3 : (y * conj a.sum).re + (a'.sum * conj a.sum).re = ‖a.sum‖ ^ 2 := by
      rw [← Complex.add_re, ← add_mul, ← e2, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have l2 := le a'.sum
    nlinarith [mul_le_mul_of_nonneg_right l s0.le, mul_le_mul_of_nonneg_right big.le s0.le]
  have all : (ρ.card : ℝ) * (‖a.sum‖ / 2) ≤ (ρ.sum * conj a.sum).re := by
    induction ρ using Multiset.induction_on with
    | empty => simp
    | cons y ρ ih =>
      have i1 := ih fun z hz => sub (Multiset.mem_cons_of_mem hz)
      have i2 := one y (sub (Multiset.mem_cons_self _ _))
      rw [Multiset.sum_cons, add_mul, Complex.add_re, Multiset.card_cons]
      push_cast
      linarith
  refine le_of_mul_le_mul_right ?_ s0
  linarith [le ρ.sum]

theorem dim_le {n j : ℕ} (hn : 2 ≤ n) {N : ℝ} {F : Fam n} {Ω ρ} (I : F.Inside N Ω ρ)
    (h : 2 * ((n : ℝ) - 1 / 2) ^ (2 * j) ≤ (F.M fun v => ((F.c v).sum * conj (F.c v).sum) ^ j).re) (v : F.P) :
    (ρ v).card ≤ ⌈4 * (n : ℝ) ^ (2 * j) * N⌉₊ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have bc := bdd_tr (F.unit _ F.mem)
  have bρ := bdd_tr I.unit
  obtain ⟨d, d0, hd⟩ := I.unit.1
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  set A : ℝ := ((n : ℝ) - 1 / 2) ^ (2 * j) with hA
  set C : ℝ := (n : ℝ) ^ (2 * j) with hC
  have A1 : 1 ≤ A := one_le_pow₀ (by linarith)
  have C0 : 0 ≤ C := by positivity
  have m := m_mono F.mean I.full (bdd_mul (bdd_const (((d : ℝ) ^ 2 : ℝ) : ℂ)) (bdd_pow (bdd_mul_star bc bc) j))
    (bdd_add (bdd_const (((d : ℝ) ^ 2 * A : ℝ) : ℂ)) (bdd_mul (bdd_const ((4 * C : ℝ) : ℂ)) (bdd_mul_star bρ bρ))) fun w hw => by
      rw [Complex.mul_conj', Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_re]
      rcases le_or_gt ‖(F.c w).sum‖ ((n : ℝ) - 1 / 2) with c | c
      · have l : ‖(F.c w).sum‖ ^ (2 * j) ≤ A := pow_le_pow_left₀ (norm_nonneg _) c _
        have l2 : 0 ≤ 4 * C * ‖(ρ w).sum‖ ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (d : ℝ))]
      · have l := half (by omega) (F.card w) ((F.unit _ F.mem).2 w) (I.sub w hw) c
        rw [hd] at l
        have l1 : (d : ℝ) ^ 2 ≤ (2 * ‖(ρ w).sum‖) ^ 2 := pow_le_pow_left₀ (by linarith) l 2
        have l2 : ‖(F.c w).sum‖ ^ (2 * j) ≤ C := pow_le_pow_left₀ (norm_nonneg _) 
          ((norm_sum_le ((F.unit _ F.mem).2 w)).trans_eq (by rw [F.card w])) _
        have l3 := mul_le_mul l1 l2 (by positivity) (by positivity)
        have l4 : 0 ≤ (d : ℝ) ^ 2 * A := by positivity
        linarith
  rw [m_mul F.mean _ (bdd_pow (bdd_mul_star bc bc) j), m_add F.mean (bdd_const _) (bdd_mul (bdd_const _) (bdd_mul_star bρ bρ)), m_const F.mean,
    m_mul F.mean _ (bdd_mul_star bρ bρ), Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at m
  have l1 := mul_le_mul_of_nonneg_left h (sq_nonneg (d : ℝ))
  have l2 := mul_le_mul_of_nonneg_left I.norm (show 0 ≤ 4 * C by positivity)
  have l3 := mul_le_mul_of_nonneg_left A1 (sq_nonneg (d : ℝ))
  have l4 : (d : ℝ) ≤ 4 * C * N := by nlinarith
  rw [hd]
  exact_mod_cast l4.trans (Nat.le_ceil _)

end UnramifiedPlaces.PotentialAutomorphy.GoodPlace
