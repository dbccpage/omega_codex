import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Part01

namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Module
variable {k H Γ : Type} [Field k] [IsAlgClosed k] [AddCommGroup H] [Module k H] [Module.Finite k H] [Nontrivial H] [Group Γ] (ρ : Γ →* End k H)
def IsSimpleUnder₂ (S : Set Γ) : Prop := ∀ W : Submodule k H, (∀ g ∈ S, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
variable {ρ}
theorem scalar_of_commute_of_simple {S} (h : IsSimpleUnder₂ ρ S) {x : End k H} (c : ∀ g ∈ S, ρ g * x = x * ρ g) : ∃ a : k, x = a • 1 := x.exists_eigenvalue.imp fun a e => LinearMap.ext fun v => End.mem_eigenspace_iff.1
  (((h _ fun g i v o => End.mem_eigenspace_iff.2 (by rw [← End.mul_apply, ← c g i, End.mul_apply, End.mem_eigenspace_iff.1 o, map_smul])).resolve_left e).ge trivial)
theorem simple_of_normal_index_pow [CharZero k] {p : ℕ} [hp : Fact p.Prime] (h : IsSimpleUnder₂ ρ (Set.range (· ^ p))) (n : ℕ) : ∀ Z : Subgroup Γ, Z.Normal → Z.index = p ^ n → IsSimpleUnder₂ ρ Z := n.rec (fun Z _ e W o => h W fun g _ => o g ((Subgroup.index_eq_one.1 e).ge trivial)) fun n ih Z nZ e W o => by
  have := Nat.finite_of_card_ne_zero (e.trans_ne (NeZero.ne _))
  have pg : IsPGroup p (Γ ⧸ Z) := .of_card e
  have := pg.nontrivial_iff_card.2 ⟨_, n.succ_pos, e⟩
  have := pg.center_nontrivial
  obtain ⟨⟨g, c⟩, og⟩ := exists_prime_orderOf_dvd_card' p ((pg.to_subgroup (.center _)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← Subgroup.orderOf_coe] at og
  have s := ih ((Subgroup.zpowers (g : Γ ⧸ Z)).comap (QuotientGroup.mk' Z)) (Subgroup.Normal.comap ⟨fun x i y => by rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 c i) y, mul_inv_cancel_right]⟩ _) (by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)]
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos ((congrArg _ ((Nat.card_zpowers _).trans og).symm).trans ((Subgroup.index_mul_card _).trans e)))
  replace s : IsSimpleUnder₂ ρ (insert g Z) := fun W o => s W fun x i => by
    obtain ⟨j, q⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.2 i
    rw [← mul_inv_cancel_left (g ^ j) x]
    exact fun v m => j.rec (motive := fun j => ∀ y, ρ y v ∈ W → ρ (g ^ j * y) v ∈ W) (by simp) (fun j k y m => by rw [pow_succ', mul_assoc, map_mul]; exact o g (.inl rfl) _ (k y m)) _ (o _ (.inr (QuotientGroup.eq.1 q)) v m)
  let T : Γ →* End k H ≃ₐ[k] End k H := (MulSemiringAction.toAlgAut _ k _).comp (ConjAct.toConjAct.toMonoidHom.comp ρ.toHomUnits)
  have t1 (y x) : T y x * ρ y = ρ y * x := (ρ.toHomUnits y).inv_mul_cancel_right _
  have t2 {y x} : T y x = x ↔ ρ y * x = x * ρ y := by rw [← t1]; exact ((ρ.toHomUnits y).mul_left_inj).symm
  have t3 (y z) : T y (ρ z) = ρ (y * z * y⁻¹) := by rw [map_mul ρ, map_mul ρ]; rfl
  let A := Algebra.adjoin k (ρ '' Z)
  have a1 (y) : A.map (T y) = A := (AlgHom.map_adjoin ..).trans (congrArg _ (Set.ext fun x => ⟨by rintro ⟨_, ⟨z, i, rfl⟩, rfl⟩; exact ⟨_, nZ.conj_mem z i y, (t3 ..).symm⟩, by rintro ⟨z, i, rfl⟩; exact ⟨_, ⟨_, nZ.conj_mem' z i y, rfl⟩, (t3 ..).trans (by simp [mul_assoc])⟩⟩))
  have := invariantTensors_lemma1 k (A := A) (G := Set.range fun y => (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits y)).toAddEquiv) (Set.forall_mem_range.2 fun y => ⟨(((T y).subalgebraMap A).trans (Subalgebra.equivOfEq _ _ (a1 y))).toRingEquiv, fun a => DFunLike.congr_fun (t1 y a)⟩)
    fun W o => by simpa using h (W.restrictScalars k) fun g _ => o _ ⟨g, rfl⟩
  let W' : Submodule A H := ⟨W.toAddSubmonoid, fun c v => Algebra.adjoin_induction (p := fun x _ => ∀ v ∈ W, x v ∈ W) (Set.forall_mem_image.2 o) (fun r v i => W.smul_mem r i) (fun _ _ _ _ a b v i => W.add_mem (a v i) (b v i)) (fun _ _ _ _ a b v i => a _ (b v i)) c.2 v⟩
  obtain ⟨π, hπ⟩ := IsSemisimpleModule.extension_property W'.subtype W'.subtype_injective .id
  let C : Submodule k (End k H) := ⟨⟨⟨{x | ∀ z ∈ Z, T z x = x}, fun a b z i => by rw [map_add, a z i, b z i]⟩, fun _ _ => map_zero _⟩, fun r x a z i => by rw [map_smul, a z i]⟩
  have c1 (y y' : Γ) (x) (i : x ∈ C) (q : (y : Γ ⧸ Z) = y') : T y x = T y' x := by rw [← mul_inv_cancel_left y y', map_mul T y, AlgEquiv.mul_apply, i _ (QuotientGroup.eq.1 q)]
  have c2 (y x) (i : x ∈ C) : T y x ∈ C := fun z j => by rw [← AlgEquiv.mul_apply, ← map_mul]; exact c1 _ _ x i (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).2 j, one_mul])
  have sc (x) (i : x ∈ C) (q : T g x = x) := scalar_of_commute_of_simple s (x := x) (Set.forall_mem_insert.2 ⟨t2.1 q, fun z j => t2.1 (i z j)⟩)
  have u : C.map ((T g).toLinearMap - 1) = ⊥ := by_contra fun u => by
    have := Submodule.nontrivial_iff_ne_bot.2 u
    obtain ⟨ζ, q⟩ := End.exists_eigenvalue ((T g).toLinearMap.restrict (p := C.map ((T g).toLinearMap - 1)) (by rintro _ ⟨x, i, rfl⟩; exact ⟨_, c2 g x i, (map_sub ..).symm⟩))
    obtain ⟨⟨x, y, i, (w : T g y - y = x)⟩, q, x0⟩ := q.exists_hasEigenvector
    replace q : T g x = ζ • x := congrArg Subtype.val (End.mem_eigenspace_iff.1 q)
    replace x0 : x ≠ 0 := fun z => x0 (Subtype.ext z)
    have xC : x ∈ C := w ▸ C.sub_mem (c2 g y i) i
    have pw (y : Γ) (a : k) (q : T y x = a • x) (n : ℕ) : T (y ^ n) x = a ^ n • x := n.rec (by simp) fun n o => by rw [pow_succ', map_mul, AlgEquiv.mul_apply, o, map_smul, q, smul_smul, pow_succ]
    have z1 : ζ ^ p = 1 := smul_left_injective k x0 ((pw g ζ q p).symm.trans ((xC _ ((QuotientGroup.eq_one_iff _).1 (og ▸ pow_orderOf_eq_one (g : Γ ⧸ Z)))).trans (one_smul ..).symm))
    have z0 : ζ ≠ 0 := fun o => by simp [o, hp.out.ne_zero] at z1
    obtain ⟨x, rfl⟩ := (LinearMap.isUnit_iff_ker_eq_bot x).2 ((s _ (Set.forall_mem_insert.2 ⟨fun v (m : _ = _) => (smul_eq_zero.1 (by simpa [q, m] using DFunLike.congr_fun (t1 g x) v)).resolve_left z0,
      fun z j v (m : _ = _) => by simpa [xC z j, m] using DFunLike.congr_fun (t1 z x) v⟩)).resolve_right (mt LinearMap.ker_eq_top.1 x0))
    have iv (y) (a : k) (q : T y x = a • x) : a • T y x⁻¹.1 = x⁻¹.1 := Units.eq_inv_of_mul_eq_one_left (by rw [mul_smul_comm, ← smul_mul_assoc, ← q, ← map_mul, x.mul_inv, map_one])
    obtain ⟨b, hb⟩ := sc (x ^ p) (fun z j => by rw [map_pow, xC z j]) (by rw [map_pow, q, smul_pow, z1, one_smul])
    obtain ⟨a, ha⟩ := scalar_of_commute_of_simple h (x := x) (Set.forall_mem_range.2 fun y => t2.1 (by
      obtain ⟨a, ha⟩ := sc (T y x * x⁻¹.1) (fun z j => by rw [map_mul, c2 y x xC z j, ← one_smul k (T z _), iv z 1 (by rw [xC z j, one_smul])]) (by
        rw [map_mul, ← AlgEquiv.mul_apply, ← map_mul, c1 _ (y * g) x xC (Subgroup.mem_center_iff.1 c y).symm, map_mul, AlgEquiv.mul_apply, q, map_smul, smul_mul_assoc, ← mul_smul_comm, iv g ζ q])
      rw [Units.mul_inv_eq_iff_eq_mul, smul_one_mul] at ha
      rw [pw y a ha, show a ^ p = 1 from smul_left_injective k (x.isUnit.pow p).ne_zero (show _ • _ = _ • _ by rw [← smul_pow, ← ha, ← map_pow, hb, map_smul, map_one, one_smul]), one_smul]))
    have := congrArg (LinearMap.trace k H) (w.trans ha)
    rw [map_sub, show LinearMap.trace k H (T g y) = _ from LinearMap.trace_conj .., sub_self, map_smul, LinearMap.trace_one] at this
    exact x0 (by rw [ha, (mul_eq_zero.1 this.symm).resolve_right (Nat.cast_ne_zero.2 finrank_pos.ne'), zero_smul])
  have m : (W'.subtype ∘ₗ π).restrictScalars k ∈ C := fun z j => t2.2 (LinearMap.ext fun v => ((W'.subtype ∘ₗ π).map_smul ⟨_, Algebra.subset_adjoin ⟨z, j, rfl⟩⟩ v).symm)
  obtain ⟨a, ha⟩ := sc _ m (sub_eq_zero.1 (u.le ⟨_, m, rfl⟩))
  replace ha : ∀ v, (π v).1 = a • v := DFunLike.congr_fun ha
  exact (eq_or_ne a 0).imp (fun z => eq_bot_iff.2 fun v i => show v = 0 by rw [← zero_smul k v, ← z, ← ha]; exact (congrArg Subtype.val (DFunLike.congr_fun hπ ⟨v, i⟩)).symm) fun z => eq_top_iff.2 fun v _ => (W.smul_mem_iff z).1 (ha v ▸ (π v).2)
end ProPGrothendieck.MonodromyTensorLemmas.K
