import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferCharacters.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SubnormalSubgroups.Lemmas

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.H
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification.G
section
variable {G R : Type} [Group G] [AddCommGroup R]
theorem eq_zero_of_smul_eq_zero_of_prime_pow_smul {p c j : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) {v : R} (h1 : c • v = 0) (h2 : p ^ j • v = 0) : v = 0 := by
  have k : Nat.Coprime c (p ^ j) := Nat.Coprime.pow_right j (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hc))
  have h4 := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [k.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h4
  exact h4
theorem ad_apply_inv_mul_mul_eq {U : Subgroup G} {φ : G → R} (ad : IsAdditiveOn₂ U φ) {u v : G} (hu : u ∈ U) (hv : v ∈ U) : φ (u⁻¹ * v * u) = φ v := by
  rw [ad _ (U.mul_mem (U.inv_mem hu) hv) _ hu, ad _ (U.inv_mem hu) _ hv, isAdditiveOn_inv ad hu]; abel
theorem additive_list_prod {U : Subgroup G} {φ : G → R} (ad : IsAdditiveOn₂ U φ) (l : List G) (h : ∀ z ∈ l, z ∈ U) :
    l.prod ∈ U ∧ φ l.prod = (l.map φ).sum := by
  induction l with
  | nil => exact ⟨U.one_mem, by simpa using additiveOn_apply_one ad⟩
  | cons a l ih =>
    have i := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have ha := h a List.mem_cons_self
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact ⟨U.mul_mem ha i.1, by rw [ad _ ha _ i.1, i.2]⟩
theorem relIndex_dvd_relIndex_of_le_of_normal (N : Subgroup G) [N.Normal] {A B : Subgroup G} (le : A ≤ B) : N.relIndex A ∣ N.relIndex B := by
  rw [← Subgroup.relIndex_sup_right A N, ← Subgroup.relIndex_sup_right B N]
  exact ⟨_, (Subgroup.relIndex_mul_relIndex N (A ⊔ N) (B ⊔ N) le_sup_right (sup_le_sup_right le N)).symm⟩
theorem exists_finite_image_card_eq_relIndex {U B : Subgroup G} (h0 : U.relIndex B ≠ 0) :
    ∃ f : ((↑) '' (B : Set G) : Set (G ⧸ U)).Finite, f.toFinset.card = U.relIndex B := by
  have : (U.subgroupOf B).FiniteIndex := ⟨h0⟩
  let f : B ⧸ U.subgroupOf B → G ⧸ U := Quotient.map' Subtype.val fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; exact h
  have hr : ((↑) '' (B : Set G) : Set (G ⧸ U)) = Set.range f := by
    ext q; constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨QuotientGroup.mk ⟨b, hb⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      induction a using QuotientGroup.induction_on with
      | H a => exact ⟨a.1, a.2, rfl⟩
  have hf : ∀ a : B, f (QuotientGroup.mk a) = ((a.1 : G) : G ⧸ U) := fun _ => rfl
  have inj : Function.Injective f := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => intro h; rw [hf, hf] at h; have h1 := QuotientGroup.eq.1 h; exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h1)
  have fi : ((↑) '' (B : Set G) : Set (G ⧸ U)).Finite := hr ▸ Set.finite_range f
  refine ⟨fi, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ fi, hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj]; rfl
theorem transfer_eq_sum_conj_out {U B : Subgroup G} (f : ((↑) '' (B : Set G) : Set (G ⧸ U)).Finite) (φ : G → R) (w : G) :
    ProPGrothendieck.RestrictedRamification.G.tr U B φ w = ∑ q ∈ f.toFinset, φ (q.out⁻¹ * w * q.out) := by
  unfold ProPGrothendieck.RestrictedRamification.G.tr
  rw [finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_apply]; rfl
theorem out_mem_of_mem_image {U B : Subgroup G} (le : U ≤ B) {q : G ⧸ U} (h : q ∈ ((↑) '' (B : Set G) : Set (G ⧸ U))) : q.out ∈ B := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U b
  rw [hu]; exact B.mul_mem hb (le u.2)
theorem relTrace_eq_relIndex_smul {U B : Subgroup G} (le : U ≤ B) (h0 : U.relIndex B ≠ 0) {φ : G → R} (ad : IsAdditiveOn₂ B φ) {w : G} (hw : w ∈ B) :
    ProPGrothendieck.RestrictedRamification.G.tr U B φ w = U.relIndex B • φ w := by
  obtain ⟨f, c⟩ := exists_finite_image_card_eq_relIndex h0
  rw [transfer_eq_sum_conj_out f, Finset.sum_congr rfl fun q hq => ad_apply_inv_mul_mul_eq ad (out_mem_of_mem_image le (f.mem_toFinset.1 hq)) hw, Finset.sum_const, c]
theorem relTrace_conj {U B : Subgroup G} (le : U ≤ B) (n : (U.subgroupOf B).Normal) (h0 : U.relIndex B ≠ 0) {φ : G → R} (ad : IsAdditiveOn₂ U φ) {g : G}
    (gB : ∀ b ∈ B, g⁻¹ * b * g ∈ B) (gU : ∀ u, g⁻¹ * u * g ∈ U ↔ u ∈ U) {w : G} (hw : w ∈ U) :
    ProPGrothendieck.RestrictedRamification.G.tr U B (cj φ g) w = ProPGrothendieck.RestrictedRamification.G.tr U B φ (g⁻¹ * w * g) := by
  obtain ⟨f, -⟩ := exists_finite_image_card_eq_relIndex h0
  rw [transfer_eq_sum_conj_out f, transfer_eq_sum_conj_out f]
  have mp : Set.MapsTo (fun q : G ⧸ U => ((g⁻¹ * q.out * g : G) : G ⧸ U)) f.toFinset f.toFinset := fun q hq =>
    Finset.mem_coe.2 (f.mem_toFinset.2 ⟨_, gB _ (out_mem_of_mem_image le (f.mem_toFinset.1 (Finset.mem_coe.1 hq))), rfl⟩)
  have ij : Set.InjOn (fun q : G ⧸ U => ((g⁻¹ * q.out * g : G) : G ⧸ U)) f.toFinset := fun a _ b _ h => by
    have h1 := QuotientGroup.eq.1 h
    rw [show (g⁻¹ * a.out * g)⁻¹ * (g⁻¹ * b.out * g) = g⁻¹ * (a.out⁻¹ * b.out) * g by group, gU] at h1
    rw [← a.out_eq', ← b.out_eq']; exact QuotientGroup.eq.2 h1
  refine Finset.sum_nbij _ mp ij (Finset.surjOn_of_injOn_of_card_le _ mp ij le_rfl) fun q hq => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (g⁻¹ * q.out * g)
  have hd := gB _ (out_mem_of_mem_image le (f.mem_toFinset.1 hq))
  have hv : (g⁻¹ * q.out * g)⁻¹ * (g⁻¹ * w * g) * (g⁻¹ * q.out * g) ∈ U := by
    have := (Subgroup.normal_subgroupOf_iff le).1 n _ _ ((gU w).2 hw) (B.inv_mem hd)
    rwa [inv_inv] at this
  show φ (g⁻¹ * (q.out⁻¹ * w * q.out) * g) = _
  rw [hu, show (g⁻¹ * q.out * g * (u : G))⁻¹ * (g⁻¹ * w * g) * (g⁻¹ * q.out * g * (u : G)) =
    (u : G)⁻¹ * ((g⁻¹ * q.out * g)⁻¹ * (g⁻¹ * w * g) * (g⁻¹ * q.out * g)) * (u : G) by group, ad_apply_inv_mul_mul_eq ad u.2 hv]
  congr 1; group
end
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
theorem nonempty_mulEquiv_zmod_of_isCyclic {Q : Type} [Group Q] {n : ℕ} (h : Nat.card Q = n) (c : IsCyclic Q) : Nonempty (Q ≃* Multiplicative (ZMod n)) := by
  subst h; exact ⟨(zmodCyclicMulEquiv c).symm⟩
theorem exists_eq_ker_of_index_eq_prime (N : Subgroup G) [N.Normal] (h : N.index = p) : ∃ χ : G →* Multiplicative (ZMod p), N = χ.ker := by
  have c : Nat.card (G ⧸ N) = p := h
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_of_isCyclic c (isCyclic_of_prime_card c)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), ?_⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  show _ ↔ e _ = 1
  rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
theorem exists_additive_character_eq_zero_iff {T T' : Subgroup G} (n : (T'.subgroupOf T).Normal) (idx : T'.relIndex T = p) :
    ∃ χ : G → ZMod p, IsAdditiveOn₂ T χ ∧ ∀ z ∈ T, (χ z = 0 ↔ z ∈ T') := by
  classical
  obtain ⟨χ, e⟩ := exists_eq_ker_of_index_eq_prime (T'.subgroupOf T) idx
  refine ⟨fun g => if h : g ∈ T then (χ ⟨g, h⟩).toAdd else 0, fun a ha b hb => ?_, fun z hz => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (T.mul_mem ha hb)]
    exact congrArg toAdd (χ.map_mul ⟨a, ha⟩ ⟨b, hb⟩)
  · simp only [dif_pos hz]
    have h : (⟨z, hz⟩ : T) ∈ T'.subgroupOf T ↔ χ ⟨z, hz⟩ = 1 := by rw [e]; rfl
    rw [Subgroup.mem_subgroupOf] at h
    exact h.symm
theorem exists_transfer_eq_apply_pow {R : Type} [AddCommGroup R] {T T' : Subgroup G} (n : (T'.subgroupOf T).Normal) (idx : T'.relIndex T = p)
    (ψ : G → R) (ad : IsAdditiveOn₂ T' ψ) : ∃ l : G → R, IsAdditiveOn₂ T l ∧ ∀ z ∈ T, z ∉ T' → l z = ψ (z ^ p) := by
  classical
  obtain ⟨χ, e⟩ := exists_eq_ker_of_index_eq_prime (T'.subgroupOf T) idx
  have fi : (T'.subgroupOf T).FiniteIndex := ⟨by
    rw [show (T'.subgroupOf T).index = p from idx]; exact (Fact.out : p.Prime).ne_zero⟩
  let ψh : ↥(T'.subgroupOf T) →* Multiplicative R :=
    { toFun := fun h => ofAdd (ψ h.1.1)
      map_one' := by show ofAdd (ψ 1) = 1; rw [additiveOn_apply_one ad]; rfl
      map_mul' := fun a b => by show ofAdd (ψ (a.1.1 * b.1.1)) = _; rw [ad a.1.1 a.2 b.1.1 b.2]; rfl }
  refine ⟨fun g => if h : g ∈ T then (ψh.transfer ⟨g, h⟩).toAdd else 0, fun a ha b hb => ?_, fun z hz hz' => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (T.mul_mem ha hb)]
    exact congrArg toAdd (ψh.transfer.map_mul ⟨a, ha⟩ ⟨b, hb⟩)
  · simp only [dif_pos hz]
    have hp : (⟨z, hz⟩ : T) ^ p ∈ T'.subgroupOf T := by
      have := Subgroup.pow_index_mem (T'.subgroupOf T) (⟨z, hz⟩ : T)
      rwa [show (T'.subgroupOf T).index = p from idx] at this
    have h1 : χ ⟨z, hz⟩ ≠ 1 := fun h => hz' (by
      have : (⟨z, hz⟩ : T) ∈ T'.subgroupOf T := by rw [e]; exact h
      exact this)
    rw [ProPGrothendieck.RestrictedRamification.transfer_eq_apply_pow χ e ψh h1 ⟨_, hp⟩ rfl]; rfl
theorem relIndex_inf_inf_eq_prime {T T' : Subgroup G} (N : Subgroup G) [N.Normal] (le : T' ≤ T) (idx : T'.relIndex T = p) (h1 : ¬ p ∣ N.relIndex T) :
    (T' ⊓ N).relIndex (T ⊓ N) = p := by
  have pp : p.Prime := Fact.out
  have a1 := Subgroup.relIndex_inf_mul_relIndex T' N T
  have a2 := Subgroup.relIndex_inf_mul_relIndex N T' T
  rw [inf_eq_left.2 le, idx, inf_comm N T'] at a2
  obtain ⟨d, hd⟩ := relIndex_dvd_relIndex_of_le_of_normal N le
  have e0 : N.relIndex T' ≠ 0 := fun h => h1 (by rw [hd, h, zero_mul]; exact dvd_zero p)
  have a3 : T'.relIndex (N ⊓ T) * d = p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero e0)
    rw [a2, ← a1, hd]; ring
  have a4 : T'.relIndex (N ⊓ T) = p := Nat.dvd_antisymm ⟨d, a3.symm⟩
    (((Nat.Prime.dvd_mul pp).1 (a3 ▸ dvd_rfl : p ∣ T'.relIndex (N ⊓ T) * d)).resolve_right fun h => h1 (hd ▸ h.mul_left _))
  rw [← a4, inf_comm N T, ← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right T']
  congr 1
  exact le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_right)) inf_le_right)
end
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
omit [Fact p.Prime] in
theorem not_dvd_relIndex_inf {T T' : Subgroup G} (N : Subgroup G) [N.Normal] (le : T' ≤ T) (h1 : ¬ p ∣ N.relIndex T) :
    ¬ p ∣ (T' ⊓ N).relIndex T' := by
  rw [inf_comm, Subgroup.inf_relIndex_right]; exact fun h => h1 (h.trans (relIndex_dvd_relIndex_of_le_of_normal N le))
theorem normal_subgroupOf_inf {T T' : Subgroup G} (N : Subgroup G) [N.Normal] (le : T' ≤ T) (n : (T'.subgroupOf T).Normal) :
    ((T' ⊓ N).subgroupOf (T ⊓ N)).Normal :=
  (Subgroup.normal_subgroupOf_iff (inf_le_inf_right N le)).2 fun h k hh hk =>
    ⟨(Subgroup.normal_subgroupOf_iff le).1 n h k hh.1 hk.1, N.mul_mem (N.mul_mem hk.2 hh.2) (N.inv_mem hk.2)⟩
theorem exists_prod_conj_pow_eq_transfer (T T' N : Subgroup G) [nN : N.Normal] (le : T' ≤ T) (n : (T'.subgroupOf T).Normal) (idx : T'.relIndex T = p)
    (h1 : ¬ p ∣ N.relIndex T) :
    ∃ (c : ℕ) (X : G → G), ¬ p ∣ c ∧ ∀ x ∈ T, x ∉ T' → X x ∈ T ⊓ N ∧ X x ∉ T' ∧ x ^ p ∈ T' ∧ (x ^ p) ^ N.relIndex T ∈ T' ⊓ N ∧
      (∀ (R : Type) [AddCommGroup R] (φ : G → R), IsAdditiveOn₂ T φ → φ (X x) = c • φ x) ∧
      ∀ (R : Type) [AddCommGroup R] (ψ : G → R), IsAdditiveOn₂ (T' ⊓ N) ψ →
        ψ (X x ^ p) = ProPGrothendieck.RestrictedRamification.G.tr (T' ⊓ N) T' ψ ((x ^ p) ^ N.relIndex T) := by
  have pp : p.Prime := Fact.out
  have h2 := not_dvd_relIndex_inf N le h1
  have h20 : (T' ⊓ N).relIndex T' ≠ 0 := fun h => h2 (h ▸ dvd_zero p)
  obtain ⟨f, cf⟩ := exists_finite_image_card_eq_relIndex h20
  obtain ⟨χ, aχ, kχ⟩ := exists_additive_character_eq_zero_iff n idx
  refine ⟨f.toFinset.card * N.relIndex T, fun x => (f.toFinset.toList.map fun q => q.out⁻¹ * x ^ N.relIndex T * q.out).prod,
    ?_, fun x hx hx' => ?_⟩
  · rw [cf]; exact fun h => ((Nat.Prime.dvd_mul pp).1 h).elim h2 h1
  beta_reduce
  have xN : x ^ N.relIndex T ∈ N := Subgroup.pow_index_mem (N.subgroupOf T) (⟨x, hx⟩ : T)
  have xp : x ^ p ∈ T' := by
    have := Subgroup.pow_index_mem (T'.subgroupOf T) (⟨x, hx⟩ : T)
    rw [show (T'.subgroupOf T).index = p from idx] at this; exact this
  have qT : ∀ q ∈ f.toFinset, q.out ∈ T' := fun q hq => out_mem_of_mem_image inf_le_left (f.mem_toFinset.1 hq)
  have zq : ∀ q ∈ f.toFinset, q.out⁻¹ * x ^ N.relIndex T * q.out ∈ T ⊓ N := fun q hq =>
    ⟨T.mul_mem (T.mul_mem (T.inv_mem (le (qT q hq))) (T.pow_mem hx _)) (le (qT q hq)), nN.conj_mem' _ xN _⟩
  have zl : ∀ z ∈ f.toFinset.toList.map fun q => q.out⁻¹ * x ^ N.relIndex T * q.out, z ∈ T ⊓ N := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact zq q (Finset.mem_toList.1 hq)
  have hnz : ∀ k : ℕ, ¬ p ∣ k → k • χ x ≠ 0 := fun k hk h => by
    rw [nsmul_eq_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact hk ((ZMod.natCast_eq_zero_iff k p).1 h)
    · exact hx' ((kχ x hx).1 h)
  have a3 : ∀ (R : Type) [AddCommGroup R] (φ : G → R), IsAdditiveOn₂ T φ →
      φ (f.toFinset.toList.map fun q => q.out⁻¹ * x ^ N.relIndex T * q.out).prod = (f.toFinset.card * N.relIndex T) • φ x := by
    intro R _ φ ad
    have e := (additive_list_prod ad _ fun z hz => (zl z hz).1).2
    simp only [List.map_map, Function.comp_def] at e
    rw [e, Finset.sum_map_toList, Finset.sum_congr rfl fun q hq =>
      (ad_apply_inv_mul_mul_eq ad (le (qT q hq)) (T.pow_mem hx _)).trans (isAdditiveOn_pow ad hx _), Finset.sum_const, mul_smul]
  have XT := (additive_list_prod (U := T ⊓ N) (φ := fun _ => (0 : ℤ)) (fun _ _ _ _ => (add_zero 0).symm) _ zl).1
  have a2 : (f.toFinset.toList.map fun q => q.out⁻¹ * x ^ N.relIndex T * q.out).prod ∉ T' := fun h => by
    have e := a3 _ χ aχ
    rw [(kχ _ XT.1).2 h] at e
    exact hnz _ (by rw [cf]; exact fun h => ((Nat.Prime.dvd_mul pp).1 h).elim h2 h1) e.symm
  refine ⟨XT, a2, xp, ⟨T'.pow_mem xp _, by rw [← pow_mul, mul_comm, pow_mul]; exact N.pow_mem xN _⟩, a3, ?_⟩
  intro R _ ψ ad
  obtain ⟨l, al, kl⟩ := exists_transfer_eq_apply_pow (normal_subgroupOf_inf N le n) (relIndex_inf_inf_eq_prime N le idx h1) ψ ad
  rw [← kl _ XT fun h => a2 h.1]
  have e := (additive_list_prod al _ zl).2
  simp only [List.map_map, Function.comp_def] at e
  rw [e, Finset.sum_map_toList, transfer_eq_sum_conj_out f]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [kl _ (zq q hq) fun h => hnz _ h1 (by
    rw [← isAdditiveOn_pow aχ hx, ← ad_apply_inv_mul_mul_eq aχ (le (qT q hq)) (T.pow_mem hx _)]; exact (kχ _ (zq q hq).1).2 h.1)]
  have c := conj_pow (i := p) (a := q.out⁻¹) (b := x ^ N.relIndex T)
  rw [inv_inv] at c
  rw [c, ← pow_mul, ← pow_mul, mul_comm]
end
end ProPGrothendieck.RestrictedRamification.H
