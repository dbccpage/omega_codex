import Gln.ForMathlib.Group.IndexBound

namespace AddSubgroup

theorem exists_classes_mod {M : Type*} [AddCommGroup M] {r n : ℕ} (rank_le : Module.rank ℤ M ≤ r)
    (hn : n ≠ 0) : ∃ cls : M → Fin (n ^ r), ∀ x y, cls x = cls y →
      ∃ z, IsOfFinAddOrder (x - y - n • z) := by
  let F := M ⧸ Submodule.torsion ℤ M
  let nF := (nsmulAddMonoidHom (α := F) n).range
  have card_le (s : Finset (F ⧸ nF)) : s.card ≤ n ^ r := by
    let L := Submodule.span ℤ (Quotient.out '' (s : Set (F ⧸ nF)))
    have : Module.Finite ℤ L := .span_of_finite ℤ (s.finite_toSet.image _)
    let nL := (nsmulAddMonoidHom (α := L) n).range
    have index_eq : nL.index = n ^ Module.finrank ℤ L := AddSubgroup.index_range_nsmul L n
    have : nL.FiniteIndex := ⟨index_eq ▸ pow_ne_zero _ hn⟩
    let lift (x : s) : L ⧸ nL := (⟨x.1.out, Submodule.subset_span ⟨x, x.2, rfl⟩⟩ : L)
    have injective : Function.Injective lift := fun x y eq => by
      obtain ⟨z, hz⟩ := QuotientAddGroup.eq.1 eq
      rw [Subtype.ext_iff, ← x.1.out_eq', ← y.1.out_eq']
      exact QuotientAddGroup.eq.2 ⟨z, congrArg Subtype.val hz⟩
    calc s.card ≤ nL.index := by
          simpa [AddSubgroup.index] using Nat.card_le_card_of_injective lift injective
      _ ≤ n ^ r := index_eq.trans_le <| Nat.pow_le_pow_right hn.bot_lt
        (Module.finrank_le_of_rank_le (L.rank_le.trans ((rank_quotient_le _).trans rank_le)))
  obtain ⟨e⟩ : Nonempty (F ⧸ nF ↪ Fin (n ^ r)) := by
    rw [← Cardinal.lift_mk_le', Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
    exact Cardinal.card_le_of card_le
  let π : M →ₗ[ℤ] F := Submodule.mkQ _
  refine ⟨fun x => e (π x), fun x y same => ?_⟩
  obtain ⟨⟨z⟩, hz : n • π z = π x - π y⟩ := QuotientAddGroup.eq_iff_sub_mem.1 (e.injective same)
  use z
  rw [← AddCommGroup.mem_torsion, ← Submodule.torsion_int]
  exact (Submodule.Quotient.eq _).1 hz.symm

@[to_additive]
theorem _root_.Subgroup.relIndex_dvd_of_map_le {A B : Type*} [CommGroup A] [CommGroup B]
    (f : A →* B) {H K : Subgroup A} {H' K' : Subgroup B} (map_le : K.map f ≤ K')
    (comap_le : K ⊓ H'.comap f ≤ H) : H.relIndex K ∣ H'.relIndex K' :=
  calc H.relIndex K ∣ (K ⊓ H'.comap f).relIndex K := Subgroup.relIndex_dvd_of_le_left K comap_le
    _ = (H'.subgroupOf K').relIndex ((K.map f).subgroupOf K') := by
      rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_comap, Subgroup.relIndex_subgroupOf map_le]
    _ ∣ H'.relIndex K' := Subgroup.relIndex_dvd_index_of_normal _ _

theorem relIndex_eq_map_mul {A D : Type*} [AddCommGroup A] [AddCommGroup D] (f : A →+ D)
    {P V : AddSubgroup A} (le : P ≤ V) :
    P.relIndex V = (P.map f).relIndex (V.map f) * P.relIndex (V ⊓ f.ker) := by
  have modular : (P ⊔ f.ker) ⊓ V = P ⊔ V ⊓ f.ker := by rw [sup_inf_assoc_of_le _ le, inf_comm]
  calc P.relIndex V = P.relIndex ((P ⊔ f.ker) ⊓ V) * (P ⊔ f.ker).relIndex V := by
        rw [relIndex_inf_mul_relIndex, inf_eq_left.2 le_sup_left]
    _ = _ := by rw [modular, relIndex_sup_left, ← relIndex_comap, comap_map_eq, mul_comm]

theorem relIndex_sup_map_eq_relIndex_inf_comap {G : Type*} [AddCommGroup G] (f : G →+ G)
    {H K : AddSubgroup G} (hHK : H ≤ K) (hH : H ≤ H.comap f) (hK : K.map f ≤ K)
    (finite : H.relIndex K ≠ 0) : (H ⊔ K.map f).relIndex K = H.relIndex (K ⊓ H.comap f) := by
  have image_mul_coker : H.relIndex (K.map f) * (H ⊔ K.map f).relIndex K = H.relIndex K := by
    rw [← relIndex_sup_left, relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hHK hK)]
  have image_mul_ker : H.relIndex (K.map f) * H.relIndex (K ⊓ H.comap f) = H.relIndex K := by
    rw [← relIndex_comap, ← inf_relIndex_left K, mul_comm,
      relIndex_mul_relIndex _ _ _ (le_inf hHK hH) inf_le_left]
  exact mul_left_cancel₀ (left_ne_zero_of_mul (image_mul_ker.trans_ne finite))
    (image_mul_coker.trans image_mul_ker.symm)

end AddSubgroup

theorem AddSubgroup.index_sup_range_nsmul {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    [IsAddTorsionFree D] (f : A →+ D) [Module.Finite ℤ f.range.toIntSubmodule] {H : AddSubgroup A}
    (le : H ≤ f.ker) (finite : H.relIndex f.ker ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (H ⊔ (nsmulAddMonoidHom n).range).index =
      n ^ Module.finrank ℤ f.range * H.relIndex (H.comap (nsmulAddMonoidHom n)) := by
  set ν := nsmulAddMonoidHom (α := A) n
  have pure : f.ker.comap ν = f.ker := AddSubgroup.ext (by simp [ν, hn])
  have lattice : (H ⊔ ν.range).map f = f.range.map (nsmulAddMonoidHom n) := by
    rw [map_sup, H.map_eq_bot_iff.2 le, bot_sup_eq, f.map_range, AddMonoidHom.map_range]
    exact congrArg AddMonoidHom.range (AddMonoidHom.ext (map_nsmul f n))
  have kernel : (H ⊔ ν.range) ⊓ f.ker = H ⊔ f.ker.map ν := by
    rw [sup_inf_assoc_of_le _ le, ← map_comap_eq, pure]
  calc _ = ((H ⊔ ν.range).map f).relIndex f.range * (H ⊔ ν.range).relIndex f.ker := by
        simpa [← f.range_eq_map] using relIndex_eq_map_mul f (P := H ⊔ ν.range) le_top
    _ = n ^ Module.finrank ℤ f.range * (H ⊔ f.ker.map ν).relIndex f.ker := by
        rw [lattice, relIndex_map_nsmul, ← kernel, inf_relIndex_right]
    _ = n ^ Module.finrank ℤ f.range * H.relIndex (f.ker ⊓ H.comap ν) := by
        rw [relIndex_sup_map_eq_relIndex_inf_comap ν le (fun _ => (nsmul_mem · n))
          (map_le_iff_le_comap.2 pure.ge) finite]
    _ = _ := by rw [← pure, ← comap_inf, inf_eq_right.2 le]

theorem AddSubgroup.index_range_nsmul_eq_mul (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    {n : ℕ} (hn : n ≠ 0) : (nsmulAddMonoidHom (α := A) n).range.index =
      n ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) n).ker := by
  let T := Submodule.torsion ℤ A
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have : IsAddTorsionFree (A ⧸ T) := .of_isTorsionFree ℤ _
  have rank : Module.finrank ℤ T.mkQ.range = Module.finrank ℤ A := by
    rw [T.range_mkQ, finrank_top, finrank_quotient_eq_of_le_torsion le_rfl]
  have finite : relIndex ⊥ T.mkQ.toAddMonoidHom.ker ≠ 0 := by simpa using Nat.card_pos.ne'
  rw [← rank, ← relIndex_bot_left, ← bot_sup_eq (AddMonoidHom.range _)]
  exact index_sup_range_nsmul T.mkQ.toAddMonoidHom bot_le finite hn

theorem AddSubgroup.relIndex_le_card_of_invariant {G X : Type*} [AddCommGroup G] [Finite X]
    {H A : AddSubgroup G} (f : A → X) (sub_mem : ∀ a b : A, f a = f b → (a - b : G) ∈ H) :
    H.relIndex A ∈ Set.Ioc 0 (Nat.card X) :=
  relIndex_mem_Icc_of_fibers f fun a b eq => neg_add_eq_sub (b : G) a ▸ sub_mem a b eq

theorem Set.encard_le_pow_of_torsion_exponent_le {G : Type} [AddCommGroup G] {S : Set G} {Y r : ℕ}
    (kills : ∀ n : ℕ, 0 < n → ∃ N ∈ Set.Icc 1 Y, ∀ x ∈ S, n • x = 0 → N • x = 0)
    (encard_le : ∀ N : ℕ, 0 < N → {x : G | N • x = 0}.encard ≤ N ^ r) :
    {x ∈ S | IsOfFinAddOrder x}.encard ≤ Y ^ r := by
  have factorial_smul (x : G) (hx : x ∈ S) (torsion : IsOfFinAddOrder x) : Y.factorial • x = 0 := by
    obtain ⟨N, ⟨pos, le⟩, hN⟩ := kills (addOrderOf x) torsion.addOrderOf_pos
    obtain ⟨m, hm⟩ := Nat.dvd_factorial pos le
    rw [hm, mul_nsmul, hN x hx (addOrderOf_nsmul_eq_zero x), nsmul_zero]
  obtain ⟨N, ⟨pos, le⟩, hN⟩ := kills Y.factorial Y.factorial_pos
  calc {x ∈ S | IsOfFinAddOrder x}.encard ≤ {x : G | N • x = 0}.encard :=
        Set.encard_le_encard fun x ⟨hx, torsion⟩ => hN x hx (factorial_smul x hx torsion)
    _ ≤ N ^ r := encard_le N pos
    _ ≤ Y ^ r := by gcongr
