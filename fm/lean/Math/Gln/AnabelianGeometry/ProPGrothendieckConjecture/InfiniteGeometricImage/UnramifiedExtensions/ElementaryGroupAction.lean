import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.W
open MulAction Multiplicative
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G V E : Type} [Group G] [MulAction G V] [MulAction G E] (o t : E →[G] V)
variable (p) in
def gD : (V → ZMod p) →ₗ[ZMod p] E → ZMod p := LinearMap.funLeft _ _ t - LinearMap.funLeft _ _ o
variable {o t} (con : ∀ f, gD p o t f = 0 → ∀ v w, f v = f w)
include con
theorem eq_of_eq_on_edges {X : Type} (f : V → X) (h : ∀ e, f (t e) = f (o e)) (v w : V) : f v = f w := by
  simpa using con (fun x => if f x = f w then 1 else 0) (funext fun e => by simp [gD, h]) v w
theorem smul_edge_eq_of_invariant_vertex [Finite E] (p2 : p ≠ 2) {g : G} {e : E} (n : Pi.single e 1 ∉ (gD p o t).range) (c : Pi.single e 1 - Pi.single (g • e) 1 ∈ (gD p o t).range)
    (H : ∀ Φ : V → ℕ → Prop, (∀ x, (∀ i : ℤ, g ^ i • x ≠ e) → Φ (t x) = Φ (o x)) → ∃ v, Φ (g • v) = Φ v) : g • e = e := by_contra fun ne => by
  obtain ⟨f, hf⟩ := c
  replace hf : ∀ x, f (t x) - f (o x) = (if x = e then 1 else 0) - if x = g • e then 1 else 0 := fun x => by simpa [gD, Pi.single_apply] using congrFun hf x
  let F : V → ℤ := fun v => if f v = f (t e) then 1 else 0
  have a0 : ∀ x ≠ e, x ≠ g • e → F (t x) = F (o x) := fun x a b => by simp only [F, sub_eq_zero.1 ((hf x).trans (by simp [a, b]))]
  have a1 : F (o e) = 0 := if_neg fun q => by simpa [q, Ne.symm ne] using hf e
  have a2 : F (t e) = 1 := if_pos rfl
  have a3 : F (t (g • e)) - F (o (g • e)) = -1 := by
    obtain ⟨b, hb⟩ : ∃ b, F (t (g • e)) - F (o (g • e)) = b := ⟨_, rfl⟩
    have : (b + 1 : ZMod p) = 0 := by_contra fun q => n ((Submodule.smul_mem_iff _ q).1 ⟨fun v => F v + b * f v, funext fun x => by
      rw [show gD p o t _ x = (F (t x) - F (o x) : ℤ) + b * (f (t x) - f (o x)) by simp [gD]; ring, hf]
      by_cases u : x = e
      · simp [u, a1, a2, Ne.symm ne, add_comm]
      by_cases w : x = g • e
      · rw [w, hb]; simp [ne]
      · simp [u, w, a0 x u w]⟩)
    have k := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := b + 1) (by simp only [← hb, F]; split_ifs <;> simp) (by have := hp.out.two_le; simp only [← hb, F]; split_ifs <;> omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by exact_mod_cast this))
    omega
  have a4 : ∀ x, F (t x) - F (o x) = (if g • x = g • e then 1 else 0) - if x = g • e then 1 else 0 := fun x => by
    by_cases u : x = e
    · simp [u, a1, a2, Ne.symm ne]
    by_cases w : x = g • e
    · rw [w, a3]; simp [ne]
    · simp [u, w, a0 x u w]
  obtain ⟨N, N0, hN⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (toPermHom G E g))
  have K := eq_of_eq_on_edges con (fun v => ∑ i ∈ Finset.range N, F (g ^ i • v)) fun x => by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← map_smul, a4, smul_smul, ← pow_succ']
    rw [Finset.sum_range_sub fun i => if g ^ i • x = g • e then (1 : ℤ) else 0, show g ^ N • x = x from DFunLike.congr_fun ((map_pow _ g N).trans hN) x]; simp
  obtain ⟨v, q⟩ := H (fun v i => F (g ^ i • v) = 1) fun x h => funext fun i => by
    rw [← map_smul, ← map_smul, a0 _ (by simpa using h i) fun r => h (-1 + i) (by rw [zpow_add, mul_smul, zpow_natCast, r]; simp)]
  have r : ∀ i, F (g ^ i • v) = F v := fun i => i.rec (by simp) fun i u => by
    have := congrFun q i
    rw [← u]
    simp only [smul_smul, ← pow_succ, F, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at this ⊢
    simp only [this]
  have l1 := Finset.sum_lt_sum (s := Finset.range N) (f := fun _ => (0 : ℤ)) (g := fun i => F (g ^ i • t e)) (fun i _ => by simp only [F]; split_ifs <;> simp) ⟨0, by simpa, by simp [a2]⟩
  have l2 := Finset.sum_lt_sum (s := Finset.range N) (g := fun _ => (1 : ℤ)) (f := fun i => F (g ^ i • o e)) (fun i _ => by simp only [F]; split_ifs <;> simp) ⟨0, by simpa, by simp [a1]⟩
  rw [K _ v] at l1 l2
  simp only [r] at l1 l2
  simp only [F] at l1 l2
  split_ifs at l1 l2
  exacts [lt_irrefl _ l2, lt_irrefl _ l1]
theorem smul_edge_eq_of_ne_top [Fintype E] (p2 : p ≠ 2) {g : G} {e : E} (n : Pi.single e 1 ∉ (gD p o t).range) (c : ∀ x, Pi.single x 1 - Pi.single (g • x) 1 ∈ (gD p o t).range) (r : (gD p o t).range ⊔ .span _ {Pi.single e 1} ≠ ⊤) : g • e = e := by
  refine smul_edge_eq_of_invariant_vertex con p2 n (c e) fun Φ h => ?_
  obtain ⟨z, z0, z1⟩ := Submodule.exists_le_ker_of_lt_top _ r.lt_top
  have iv : ∀ z : (E → ZMod p) →ₗ[ZMod p] ZMod p, (gD p o t).range ≤ z.ker → ∀ x, z (Pi.single (g • x) 1) = z (Pi.single x 1) := fun z k x => (sub_eq_zero.1 ((map_sub z _ _).symm.trans (k (c x)))).symm
  have i1 := iv z (le_sup_left.trans z1)
  have z2 : ∀ x, z (Pi.single x 1) ≠ 0 → Φ (t x) = Φ (o x) := fun x q => h x fun i u => q (by
    rw [← show z (Pi.single e 1) = 0 from z1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), ← u]
    clear u
    induction i using Int.induction_on with
    | zero => simp
    | succ i a => rwa [add_comm, zpow_one_add, mul_smul, i1]
    | pred i a => rwa [← i1 (_ • _), smul_smul, ← zpow_one_add, add_sub_cancel])
  have ex : ∀ h : E → ZMod p, z h = ∑ x, h x * z (Pi.single x 1) := fun h => by simp only [← smul_eq_mul, ← map_smul, ← map_sum]; exact congrArg z (pi_eq_sum_univ' h)
  obtain ⟨x, q⟩ : ∃ x, z (Pi.single x 1) ≠ 0 := not_forall.1 fun a => z0 (LinearMap.ext fun h => by simp [ex h, a])
  have := iv (z ∘ₗ LinearMap.mulLeft _ fun y => if Φ (o y) = Φ (o x) then 1 else 0) (by
    rintro _ ⟨f, rfl⟩
    refine .trans ?_ (z1 (Submodule.mem_sup_left ⟨fun v => if Φ v = Φ (o x) then f v else 0, rfl⟩))
    rw [LinearMap.comp_apply, ex, ex (gD _ _ _ _)]
    refine Finset.sum_congr rfl fun y _ => (em (z (Pi.single y 1) = 0)).elim (fun a => by simp [a]) fun a => ?_
    simp only [gD, LinearMap.mulLeft_apply, Pi.mul_apply, LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply, z2 y a]
    split_ifs <;> simp) x
  refine ⟨o x, by_contra fun a => q ?_⟩
  simpa [← Pi.single_mul_right, map_smul, a] using this.symm
theorem edge_not_mem_range_of_elementary [Fintype V] [Fintype E] [Nonempty V] (p2 : p ≠ 2) (A : Subgroup G) (pw : ∀ a ∈ A, (∀ v : V, a ^ p • v = v) ∧ ∀ x : E, a ^ p • x = x) (nv : ∀ v : V, ∃ a ∈ A, a • v ≠ v)
    (cy : ∀ x : E, ∃ χ : Fin 2 → A →* Multiplicative (ZMod p), (LinearIndependent (ZMod p) fun i a => (χ i a).toAdd) ∧ ∀ i (a : A), a • x = x → χ i a = 1) :
    ∃ e, Pi.single e 1 ∉ (gD p o t).range ∧ (gD p o t).range ⊔ .span _ {Pi.single e 1} ≠ ⊤ := by
  obtain ⟨e, n⟩ : ∃ e, Pi.single e 1 ∉ (gD p o t).range := not_forall.1 fun h => by
    have k := (gD p o t).finrank_range_add_finrank_ker
    rw [show (gD p o t).range = ⊤ from eq_top_iff.2 fun f _ => pi_eq_sum_univ' f ▸ sum_mem fun x _ => Submodule.smul_mem _ _ (h x), show (gD p o t).ker = .span _ {1} from le_antisymm (fun f q => Submodule.mem_span_singleton.2 ⟨f (Classical.arbitrary V), funext fun v => by simp [con f q v (Classical.arbitrary V)]⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (funext fun _ => sub_self _)), finrank_span_singleton one_ne_zero] at k
    have c : ∀ (X : Type) [Fintype X] [MulAction G X], (∀ a ∈ A, ∀ x : X, a ^ p • x = x) → (∀ x : X, ∃ a ∈ A, a • x ≠ x) → p ∣ Fintype.card X := fun X _ _ u w => by_contra fun q => by
      obtain ⟨x, m⟩ := IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card (G := A.map (toPermHom G X)) (p := p) (by rintro ⟨_, a, m, rfl⟩; exact ⟨1, Subtype.ext ((map_pow (toPermHom G X) a _).symm.trans (Equiv.ext fun x => (pow_one p).symm ▸ u a m x))⟩) X (by simpa using q)
      exact (w x).elim fun a b => b.2 (m ⟨_, a, b.1, rfl⟩)
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (c E (fun a m => (pw a m).2) fun x => (nv (o x)).imp fun a b => ⟨b.1, fun q => b.2 (by rw [← map_smul, q])⟩)).1 (by simpa using (c V (fun a m => (pw a m).1) nv).trans (dvd_of_eq (by simpa using k.symm))))
  refine ⟨e, n, fun r => ?_⟩
  have dc : ∀ h, ∃ c : ZMod p, h - c • Pi.single e 1 ∈ (gD p o t).range := fun h => by
    obtain ⟨a, u, b, w, rfl⟩ := Submodule.mem_sup.1 (r.ge (Submodule.mem_top (x := h)))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 w
    exact ⟨c, by simpa⟩
  have st : ∀ a ∈ A, ∀ v : V, a • v = v → a • e = e := fun a m v q => smul_edge_eq_of_invariant_vertex con p2 n (by
    obtain ⟨c, k⟩ := dc (Pi.single (a • e) 1)
    have : ∀ i : ℕ, Pi.single (a ^ i • e) 1 - c ^ i • Pi.single e 1 ∈ (gD p o t).range := fun i => i.rec (by simp) fun i ⟨f, u⟩ => by
      convert add_mem (LinearMap.mem_range_self _ fun v => f (a⁻¹ • v)) (Submodule.smul_mem _ (c ^ i) k) using 1
      ext x
      have := congrFun u (a⁻¹ • x)
      simp only [gD, LinearMap.sub_apply, Pi.sub_apply, Pi.add_apply, LinearMap.funLeft_apply, map_smul, Pi.smul_apply, Pi.single_apply, inv_smul_eq_iff, smul_eq_mul, pow_succ', mul_smul] at this ⊢
      rw [this]; ring
    have := this p
    rw [(pw a m).2, ZMod.pow_card] at this
    simpa using sub_mem this k) fun _ _ => ⟨v, by rw [q]⟩
  obtain ⟨χ, li, k⟩ := cy e
  choose γ hγ using fun v : V => (orbitRel A V).symm (Quotient.mk_out' v)
  have f1 : ∀ i (a : A) v, (χ i (γ (a • v))).toAdd = (χ i a).toAdd + (χ i (γ v)).toAdd := fun i a v => by
    have := k i ((γ (a • v))⁻¹ * (a * γ v)) (st _ (Subtype.property _) (Quotient.mk'' v : orbitRel.Quotient A V).out (show ((γ (a • v))⁻¹ * (a * γ v)) • (Quotient.mk'' v : orbitRel.Quotient A V).out = _ by
      rw [mul_smul, mul_smul, show γ v • _ = v from hγ v, inv_smul_eq_iff]; exact (hγ _).symm.trans (congrArg (γ (a • v) • Quotient.out ·) orbitRel.Quotient.quotient_smul_eq)))
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul] at this; exact this
  obtain ⟨f, f1⟩ : ∃ f : Fin 2 → V → ZMod p, ∀ i (a : A) v, f i (a • v) = (χ i a).toAdd + f i v := ⟨fun i v => (χ i (γ v)).toAdd, f1⟩
  choose κ hκ using fun i x => (ZMod.intCast_zmod_eq_zero_iff_dvd ((f i (t x) - f i (o x)).val - ((f i (t x)).val - (f i (o x)).val)) p).1 (by simp)
  choose c φ hφ using fun i => dc fun x => κ i x
  obtain ⟨l, l1, j, l0⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent (ZMod p) c => by simpa using q.fintype_card_le_finrank
  let F : V → ZMod (p ^ 2) := fun v => (∑ i, (l i).val * ((f i v).val + p * (φ i v).val) : ℤ)
  have dF : ∀ x, F (t x) - F (o x) = (∑ i, (l i).val * (f i (t x) - f i (o x)).val : ℤ) := fun x => by
    rw [← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow, sq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show _ = p * ((l i).val * (κ i x - ((φ i (t x)).val - (φ i (o x)).val))) by linear_combination (l i).val * hκ i x, ← Finset.mul_sum]
    refine mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_)
    simpa [show ∀ i, φ i (t x) - φ i (o x) = _ from fun i => congrFun (hφ i) x, add_mul, mul_assoc] using congrArg (· * (Pi.single e 1 : E → ZMod p) x) l1
  refine l0 (Fintype.linearIndependent_iff.1 li l (funext fun a => ?_) j)
  have v := Classical.arbitrary V
  have K := eq_of_eq_on_edges con (fun v => F (a • v) - F v) fun x => by
    have := dF (a.1 • x)
    rw [map_smul, map_smul, ← Subgroup.smul_def, ← Subgroup.smul_def] at this
    simp only [f1, add_sub_add_left_eq_sub] at this
    linear_combination this - dF x
  have := Finset.sum_range_sub (fun i => F (a ^ i • v)) p
  simp only [pow_succ', mul_smul, K _ v, Finset.sum_const, Finset.card_range, show a ^ p • v = v from (pw a a.2).1 v, pow_zero, one_smul, sub_self, nsmul_eq_mul] at this
  rw [← Int.cast_sub, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hp.out.ne_zero), ← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  simp [f1] at this ⊢
  linear_combination this
end ProPGrothendieck.SO.W
