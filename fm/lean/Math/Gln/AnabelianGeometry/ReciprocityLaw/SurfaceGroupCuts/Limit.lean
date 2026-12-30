import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Limit
open Filter Topology Subgroup

theorem mem_zpowers_of_orderOf_eq {Q : Type} [Group Q] [Finite Q] {c x y : Q} (hx : x ∈ zpowers c)
    (hy : y ∈ zpowers c) (h : orderOf y = orderOf x) : y ∈ zpowers x := by
  classical
  have := Fintype.ofFinite (zpowers c)
  have key : (zpowers (⟨x, hx⟩ : zpowers c) : Set (zpowers c)) = {z | z ^ orderOf x = 1} := by
    refine Set.eq_of_subset_of_ncard_le (fun z hz => orderOf_dvd_iff_pow_eq_one.1 ?_) ?_
    · simpa using orderOf_dvd_of_mem_zpowers hz
    · refine le_trans ?_ ((Nat.card_zpowers (⟨x, hx⟩ : zpowers c)).trans (orderOf_mk ..)).ge
      simpa [Set.ncard_eq_toFinset_card'] using
        IsCyclic.card_pow_eq_one_le (α := zpowers c) (orderOf_pos x)
  obtain ⟨n, hn⟩ := (Set.ext_iff.1 key ⟨y, hy⟩).2 (Subtype.ext (h ▸ pow_orderOf_eq_one y))
  exact ⟨n, congrArg Subtype.val hn⟩

variable {K : Type} [Field K] {X : Extension K}

noncomputable def reduce (R : OpenNormalSubgroup X.E) : X.Δ →* X.E ⧸ R.toSubgroup :=
  (QuotientGroup.mk' _).comp X.Δ.subtype

theorem reduce_eq_iff {R : OpenNormalSubgroup X.E} {x y : X.Δ} :
    reduce R x = reduce R y ↔ (x : X.E)⁻¹ * y ∈ R := QuotientGroup.eq

theorem reduce_eq_one {R : OpenNormalSubgroup X.E} {x : X.Δ} : reduce R x = 1 ↔ (x : X.E) ∈ R :=
  QuotientGroup.eq_one_iff _

@[fun_prop] theorem continuous_reduce (R : OpenNormalSubgroup X.E) : Continuous (reduce R) :=
  continuous_quot_mk.comp continuous_subtype_val

theorem reduce_conjNormal (R : OpenNormalSubgroup X.E) (e : X.E) (x : X.Δ) :
    reduce R (MulAut.conjNormal e x) = e * reduce R x * (e : X.E ⧸ R.toSubgroup)⁻¹ := rfl

theorem mem_zpowers_mono {R S : OpenNormalSubgroup X.E} (h : R ≤ S) {x y : X.Δ}
    (hx : reduce R x ∈ zpowers (reduce R y)) : reduce S x ∈ zpowers (reduce S y) := by
  simp only [mem_zpowers_iff, ← map_zpow, reduce_eq_iff] at hx ⊢
  exact hx.imp fun _ hn => h hn

theorem exists_reduce_of_mem_nhds {x : X.Δ} {U : Set X.Δ} (hU : U ∈ 𝓝 x) :
    ∃ R, ∀ y, reduce R x = reduce R y → y ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨W, hWV, hW, hx⟩ := mem_nhds_iff.1 hV
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hW.preimage (continuous_const_mul (x : X.E))) (by simpa using hx)
  exact ⟨R, fun y hy => hVU (hWV (by simpa using hR (reduce_eq_iff.1 hy)))⟩

theorem procyclicClosure_le {x y : X.Δ} (h : ∀ R, reduce R x ∈ zpowers (reduce R y)) :
    procyclicClosure x ≤ procyclicClosure y := by
  refine topologicalClosure_minimal _ (zpowers_le.2 ?_) (isClosed_topologicalClosure _)
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨R, hR⟩ := exists_reduce_of_mem_nhds hU
  obtain ⟨n, hn⟩ := h R
  exact ⟨y ^ n, hR _ (by simp [← hn]), n, rfl⟩

theorem exists_forall {T : Type} [TopologicalSpace T] [CompactSpace T]
    (P : OpenNormalSubgroup X.E → T → Prop) (hc : ∀ R, IsClosed {t | P R t})
    (hm : ∀ R S, R ≤ S → ∀ t, P R t → P S t) (h : ∀ R, ∃ t, P R t) : ∃ t, ∀ R, P R t := by
  have : Nonempty (OpenNormalSubgroup X.E) := ⟨⟨⊤, normal_top⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun R => {t | P R t}) (fun R S => ⟨R ⊓ S, hm _ _ inf_le_left, hm _ _ inf_le_right⟩) h
    (fun R => (hc R).isCompact) hc
  exact ⟨t, Set.mem_iInter.1 ht⟩

def IsCovered {N : ℕ} (R : OpenNormalSubgroup X.E) (c : Fin N → X.Δ) (x : X.Δ) : Prop :=
  ∀ e : X.E, ∃ (j : Fin N) (d : X.Δ), reduce R (MulAut.conjNormal (d * e) x) ∈ zpowers (reduce R (c j))

theorem IsCovered.mono {N : ℕ} {R S : OpenNormalSubgroup X.E} {c : Fin N → X.Δ} {x : X.Δ}
    (h : IsCovered R c x) (hRS : R ≤ S) : IsCovered S c x := fun e =>
  (h e).imp fun _ => .imp fun _ => mem_zpowers_mono hRS

theorem IsCovered.pow {N : ℕ} {R : OpenNormalSubgroup X.E} {c : Fin N → X.Δ} {x : X.Δ}
    (h : IsCovered R c x) (n : ℕ) : IsCovered R c (x ^ n) := fun e =>
  (h e).imp fun _ => .imp fun _ hd => by simpa only [map_pow] using pow_mem hd n

theorem finite_orbit {N : ℕ} {c : Fin N → X.Δ} {x : X.Δ} (h : ∀ R, IsCovered R c x) :
    ∃ S : Finset X.Δ, ∀ e : X.E, ∃ z ∈ S, ∃ d : X.Δ,
      procyclicClosure (MulAut.conjNormal e x) = procyclicClosure (d * z * d⁻¹) := by
  classical
  let P (j : Fin N) (e : X.E) := ∀ R, reduce R (MulAut.conjNormal e x) ∈ zpowers (reduce R (c j))
  have key {j e e'} (he : P j e) (he' : P j e') (d : X.E) :
      procyclicClosure (MulAut.conjNormal (d * e) x) ≤ procyclicClosure (MulAut.conjNormal (d * e') x) := by
    refine procyclicClosure_le fun R => ?_
    have order (e : X.E) : orderOf (reduce R (MulAut.conjNormal e x)) = orderOf (reduce R x) :=
      (MulAut.conj (e : X.E ⧸ R.toSubgroup)).orderOf_eq (reduce R x)
    obtain ⟨n, hn⟩ := mem_zpowers_of_orderOf_eq (he' R) (he R) (by rw [order, order])
    exact ⟨n, by simp only [map_mul, MulAut.mul_apply, reduce_conjNormal R d, conj_zpow, hn]⟩
  refine ⟨Finset.univ.image fun j => MulAut.conjNormal (Classical.epsilon (P j)) x, fun e => ?_⟩
  obtain ⟨⟨j, d⟩, hd⟩ := exists_forall (fun R (t : Fin N × X.Δ) =>
    reduce R (MulAut.conjNormal (t.2 * e) x) ∈ zpowers (reduce R (c t.1)))
    (fun R => (isClosed_discrete {t : Fin N × (X.E ⧸ R.toSubgroup) |
      t.2 * e * reduce R x * (t.2 * e)⁻¹ ∈ zpowers (reduce R (c t.1))}).preimage
        (continuous_id.prodMap (continuous_reduce R)))
    (fun _ _ h _ => mem_zpowers_mono h) fun R => Prod.exists.2 (h R e)
  have hj : P j (Classical.epsilon (P j)) := Classical.epsilon_spec (p := P j) ⟨_, hd⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), d⁻¹, ?_⟩
  convert le_antisymm (key hd hj (d : X.E)⁻¹) (key hj hd _) using 2 <;> ext <;> simp [mul_assoc]

theorem periodic_nonempty {p k N : ℕ} (hp : p.Prime) (O O₁ : OpenSubgroup X.Δ)
    (hcusp : ∀ x ∈ O, (x : X.E) ∈ X.cuspidal → x ∈ O₁) (hpow : ∀ x ∈ O, x ^ p ^ k ∈ O₁)
    (h : ∀ R, ∃ (c : Fin N → X.Δ) (x : X.Δ), x ∈ O ∧ x ∉ O₁ ∧ IsCovered R c x) :
    (X.periodic p).Nonempty := by
  obtain ⟨⟨c, x⟩, hx⟩ := exists_forall (fun R (t : (Fin N → X.Δ) × X.Δ) =>
    (t.2 ∈ O ∧ t.2 ∉ O₁) ∧ IsCovered R t.1 t.2 ∧ ∃ m : ℕ, reduce R t.2 ^ p ^ m = 1)
    (fun R => ((O.isClosed.sdiff O₁.isOpen).preimage continuous_snd).inter <|
      (isClosed_discrete {t : (Fin N → X.E ⧸ R.toSubgroup) × (X.E ⧸ R.toSubgroup) |
        (∀ e : X.E, ∃ j d, reduce R d * e * t.2 * (reduce R d * e)⁻¹ ∈ zpowers (t.1 j)) ∧
          ∃ m : ℕ, t.2 ^ p ^ m = 1}).preimage
        (f := fun t : (Fin N → X.Δ) × X.Δ => (fun j => reduce R (t.1 j), reduce R t.2)) (by fun_prop))
    (fun R S h t ht => ⟨ht.1, ht.2.1.mono h, ht.2.2.imp fun m hm => by
      rw [← map_pow, reduce_eq_one] at hm ⊢
      exact h hm⟩)
    fun R => by
      obtain ⟨c, x, hO, hO₁, hx⟩ := h R
      obtain ⟨m, n, hn, hmn⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (reduce R x)).ne' p hp.ne_one
      refine ⟨(c, x ^ n), ⟨pow_mem hO n, fun h => hO₁ ?_⟩, hx.pow n, m, ?_⟩
      · obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd.2 hn).pow_left k)
        have := mul_mem (zpow_mem (hpow x hO) a) (zpow_mem h b)
        rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_add, hab,
          zpow_one] at this
      · rw [map_pow, ← pow_mul', ← hmn, pow_orderOf_eq_one]
  obtain ⟨hO, hO₁⟩ := (hx ⟨⊤, normal_top⟩).1
  refine ⟨x, fun U hU => ?_, fun h => hO₁ (by simp [h]), fun h => hO₁ (hcusp x hO h),
    finite_orbit fun R => (hx R).2.1⟩
  obtain ⟨R, hR⟩ := exists_reduce_of_mem_nhds hU
  obtain ⟨m, hm⟩ := (hx R).2.2
  refine mem_map.2 (mem_atTop_sets.2 ⟨m, fun n hn => hR _ ?_⟩)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [map_one, map_pow, pow_add, pow_mul, hm, one_pow]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Limit
