import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MovingCusp

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open Pointwise MulAction
theorem swapLastTwoCusps_of_hypothesis (cc : SurfaceGroupCuspidalElements) : SwapLastTwoCusps := by
  intro p _ g n X U V
  classical
  let S := V.A.N.S
  let a : Fin (n + 1 + 1) := (Fin.last n).castSucc
  let z := Fin.last (n + 1)
  have az : a ≠ z := Fin.castSucc_ne_last _
  let c : Fin (n + 1 + 1) → Multiplicative ℤ_[p] →ₜ* V.P := fun i => if i = a then (lb_in (S.c a (ofAdd 1))).comp (S.c z) else S.c (Equiv.swap a z i)
  have ca : ∀ t, c a t = S.c a (ofAdd 1) * S.c z t * (S.c a (ofAdd 1))⁻¹ := fun t => by simp [c, lb_in_eq_conj]
  have cz : c z = S.c a := by simp [c, az.symm]
  have co : ∀ i, i ≠ a → i ≠ z → c i = S.c i := fun i h h' => by simp [c, h, Equiv.swap_apply_of_ne_of_ne h h']
  have cj : ∀ i s, IsConj (c i s) (S.c (Equiv.swap a z i) s) := fun i s => by
    by_cases h : i = a
    · rw [h, Equiv.swap_apply_left]; exact (isConj_iff.2 ⟨_, (ca s).symm⟩).symm
    · simp only [c, if_neg h]; rfl
  obtain ⟨T, t1, t2, t3⟩ := surfaceGroupBasicProperties_holds.2.2.2.2.2.1 p g _ V.P S S.a S.b c (by
      rw [← S.one, CuspidalExtension.rel, CuspidalExtension.rel]
      congr 1
      simp only [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      erw [ca, cz]
      rw [mul_assoc, inv_mul_cancel_right, ← mul_assoc]
      congr 4
      funext i
      rw [co _ (fun h => Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)]) (S.dense.mono (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 (by
      have m : ∀ i, c i (ofAdd 1) ∈ Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => c i (ofAdd 1)) := fun i => Subgroup.subset_closure (.inr ⟨i, rfl⟩)
      rintro _ (h | ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (.inl h)
      by_cases h : i = a
      · have := m z; rwa [cz, ← h] at this
      by_cases h' : i = z
      · have := mul_mem (mul_mem (inv_mem (m z)) (m a)) (m z)
        rw [ca, cz] at this
        simpa [h', mul_assoc] using this
      · have := m i; rwa [co i h h'] at this))))
  have cj' : ∀ i s, IsConj (T.c (Equiv.swap a z i) s) (S.c i s) := fun i s => by simpa [t3] using cj (Equiv.swap a z i) s
  refine ⟨⟨T, V.A.N.j, V.A.N.π, V.A.N.inj, V.A.N.surj, V.A.N.ex, fun x σ hσ => ?_⟩, rfl, rfl, t1, t2, t3 ▸ cj, fun e => ?_⟩
  · obtain rfl : σ = KernelConj V.A.N x := funext fun q => V.A.N.inj ((hσ q).trans (j_kernelConj _ _ _).symm)
    obtain ⟨m1, m2⟩ := V.A.N.mark x _ hσ
    refine ⟨fun i => ?_, fun l m hl hm => ?_⟩
    · obtain ⟨k, h⟩ := m1 (Equiv.swap a z i)
      exact ⟨_, (cj' k _).trans (h.trans ((KernelConj V.A.N x).toMonoidHom.map_isConj (t3 ▸ cj i _).symm))⟩
    · have := m2 l m (l2_kill (.id _) (fun i => ⟨_, _, cj' i _⟩) l hl) (l2_kill (.id _) (fun i => ⟨_, _, cj' i _⟩) m hm)
      simpa only [ProPSurfaceGroup.om, t1, t2] using this
  · obtain ⟨k, h⟩ := (V.A.N.mark e _ (j_kernelConj V.A.N e)).1 a
    suffices k = a by
      obtain ⟨q, hq⟩ := isConj_iff.1 h
      refine ⟨q, ?_⟩
      change e * V.A.N.j (T.c z _) * e⁻¹ = V.A.N.j (q * T.c z (ofAdd (V.fo.χ (V.A.N.π e) : ℤ_[p])) * q⁻¹)
      rw [t3, cz, ← j_kernelConj, ← hq, this]
    have h1 := V.A.φ.toMonoidHom.map_isConj h
    erw [phi_kernelConj_eq_kernelConj_phi V.A] at h1
    obtain ⟨e', e1, -, e2⟩ := U.A.pt (U.A.N.π (V.A.f e))
    obtain ⟨q, hq⟩ := (U.A.N.ex (V.A.f e * e'⁻¹)).1 (by rw [map_mul, map_inv, e1, mul_inv_cancel])
    rw [← j_kernelConj] at e2
    have h2 : IsConj (KernelConj U.A.N e' (U.A.N.S.c (Fin.last n) (ofAdd 1))) (KernelConj U.A.N (V.A.f e) (U.A.N.S.c (Fin.last n) (ofAdd 1))) := isConj_iff.2 ⟨q, by
      rw [← eq_mul_inv_iff_mul_eq.1 hq, map_mul, kernelConj_j_eq_conj]; rfl⟩
    rw [U.A.N.inj e2] at h2
    have h3 := (h2.trans ((KernelConj U.A.N (V.A.f e)).toMonoidHom.map_isConj (V.A.old (Fin.last n)))).trans h1.symm
    have u1 : ∀ u : ℤ_[p]ˣ, ofAdd (u : ℤ_[p]) ≠ 1 := fun u h => u.ne_zero h
    induction k using Fin.lastCases with
    | last =>
      erw [phi_last_cusp_generator_eq_one V.A] at h3
      exact (u1 _ (((unitriangular_CU_holds p g _ U.P U.A.N.S U.fo.hy).2.2 _).1 ((isConj_one_left.1 h3).trans (map_one _).symm))).elim
    | cast k =>
      obtain ⟨y, hy⟩ := isConj_iff.1 (h3.trans (isConj_map_ofAdd_of_isConj_one V.A.φ.toMonoidHom V.A.φ.continuous _ _ (V.A.old k) _).symm)
      rw [← ((cc p g _ U.P U.A.N.S U.fo.hy).2.2.1 _ _ _ _ _ (u1 _) hy).1]
theorem exists_bijective_blocks_of_orbits {O Y : Type} [Group O] [MulAction O Y] [Finite Y] (q : ℕ) (h : ∀ y : Y, q ∣ Nat.card (orbit O y)) :
    ∃ (m : ℕ) (y : Fin m → Y) (x : Fin m → Fin q → O), Function.Bijective fun z : Fin m × Fin q => x z.1 z.2 • y z.1 := by
  choose d hd using h
  let J := Σ o : orbitRel.Quotient O Y, Fin (d o.out)
  have e : ∀ y : Y, Fin (d y) × Fin q ≃ orbit O y := fun y => (Finite.card_eq.1 (by simp [hd y, mul_comm])).some
  choose x hx using fun y z => (e y z).2
  let i := (Finite.equivFin J).symm
  refine ⟨_, fun a => (i a).1.out, fun a l => x _ ((i a).2, l), ?_⟩
  have := ((i.prodCongr (.refl (Fin q))).trans ((Equiv.sigmaProdDistrib _ _).trans ((Equiv.sigmaCongrRight fun o : orbitRel.Quotient O Y => e o.out).trans (selfEquivSigmaOrbits O Y).symm))).bijective
  convert this using 1
  funext z
  refine (hx _ _).trans ?_
  simp [selfEquivSigmaOrbits, selfEquivSigmaOrbits']
  rfl
theorem compactActionBlocks_holds : CompactActionBlocks := by
  intro p hp G X _ _ _ _ R W H k ⟨⟨G₀, g0, va⟩, ct, kp, sep, sw, inf⟩ hH
  classical
  let O := H ⊓ G₀ ⊓ stabilizer G W
  have iO : O.index ≠ 0 := Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero hH g0) (va W sw.1).1
  have sm : ∀ (x : G) C, IsClopenSaturated R C → IsClopenSaturated R (x • C) := fun x C h => by
    rw [show x • C = (fun t => x⁻¹ • t) ⁻¹' C from Set.ext fun t => Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨h.1.preimage (ct _), fun s t a b => h.2 _ _ (kp _ _ _ a) b⟩
  have loc : ∀ t ∈ W, ∃ (x : Fin (p ^ k) → O) (B : Finset (Set X)), (∀ C ∈ B, IsClopenSaturated R C) ∧ ∀ᶠ s in nhds t, ∀ i l, i ≠ l → ∃ C ∈ B, x i • s ∈ C ∧ x l • s ∉ C := fun t ht => by
    let S : Subgroup G := ⟨⟨⟨{x | R (x • t) t}, fun {a b} u v => R.trans (mul_smul a b t ▸ kp a _ _ v) u⟩, by simp⟩,
      fun {a} u => by simpa using R.symm (kp a⁻¹ _ _ u)⟩
    have : Infinite (O ⧸ S.subgroupOf O) := Subgroup.index_eq_zero_iff_infinite.1 (by
      by_contra c
      have := Subgroup.relIndex_mul_index (inf_le_right : S ⊓ O ≤ O)
      rw [Subgroup.inf_relIndex_right, inf t ht (S ⊓ O) fun x h => h.1] at this
      exact mul_ne_zero c iO this)
    let x : Fin (p ^ k) → O := fun i => (Infinite.natEmbedding (O ⧸ S.subgroupOf O) i).out
    choose! C c1 c2 c3 using fun (z : Fin (p ^ k) × Fin (p ^ k)) (h : z.1 ≠ z.2) => sep (x z.1 • t) (x z.2 • t) fun r => h (Fin.ext ((Infinite.natEmbedding (O ⧸ S.subgroupOf O)).injective (by
      rw [← Quotient.out_equiv_out]
      refine QuotientGroup.leftRel_apply.2 (show R (((x z.1).1⁻¹ * x z.2) • t) t from ?_)
      have := R.symm (kp (x z.1).1⁻¹ _ _ r)
      rwa [Subgroup.smul_def, Subgroup.smul_def, inv_smul_smul, ← mul_smul] at this)))
    refine ⟨x, (Finset.univ.filter fun z => z.1 ≠ z.2).image C, fun D h => ?_, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => Filter.eventually_imp_distrib_left.2 fun h => ?_⟩
    · obtain ⟨z, a, rfl⟩ := Finset.mem_image.1 h
      exact c1 z (Finset.mem_filter.1 a).2
    · filter_upwards [((c1 (i, l) h).1.2.preimage (ct (x i))).mem_nhds (c2 _ h), ((c1 (i, l) h).1.1.preimage (ct (x l))).isOpen_compl.mem_nhds (c3 _ h)] with s a b
      exact ⟨_, Finset.mem_image_of_mem _ (by simpa using h), a, b⟩
  choose! x B b1 b2 using loc
  obtain ⟨T, t1, t2⟩ := sw.1.1.isCompact.elim_nhds_subcover _ b2
  let A : Set (Set X) := ⋃ t ∈ T, ⋃ C ∈ B t, orbit G C
  have mA : ∀ D, D ∈ A ↔ ∃ t ∈ T, ∃ C ∈ B t, ∃ y : G, y • C = D := fun D => by simp [A, mem_orbit_iff]
  have fA : A.Finite := T.finite_toSet.biUnion fun t h => (B t).finite_toSet.biUnion fun C c =>
    Set.finite_of_ncard_ne_zero (index_stabilizer G C ▸ (va C (b1 t (t1 t h) C c).1).1)
  have sA : ∀ D ∈ A, IsClopenSaturated R D := fun D h => let ⟨t, a, C, c, y, e⟩ := (mA D).1 h; e ▸ sm y C (b1 t (t1 t a) C c)
  have gA : ∀ (y : G), ∀ D ∈ A, y • D ∈ A := fun y D h => let ⟨t, a, C, c, u, e⟩ := (mA D).1 h; (mA _).2 ⟨t, a, C, c, y * u, by rw [mul_smul, e]⟩
  let α : X → Set X := fun t => {s | s ∈ W ∧ ∀ D ∈ A, (s ∈ D ↔ t ∈ D)}
  have wO : ∀ (y : O) s, y • s ∈ W ↔ s ∈ W := fun y s => by
    conv_lhs => rw [← show y.1 • W = W from y.2.2]
    exact Set.smul_mem_smul_set_iff
  have αs : ∀ (y : O) t, α (y • t) = y • α t := fun y t => Set.ext fun s => by
    obtain ⟨s, rfl⟩ := MulAction.surjective y s
    rw [Set.smul_mem_smul_set_iff]
    refine and_congr (wO y s) ⟨fun h D d => ?_, fun h D d => ?_⟩
    · simpa [Subgroup.smul_def] using h _ (gA y D d)
    · simpa [Set.mem_inv_smul_set_iff, Subgroup.smul_def] using h _ (gA y⁻¹ D d)
  have αa : ∀ t, IsClopenSaturated R (α t) := fun t => ⟨by
    rw [show α t = W ∩ ⋂ D ∈ A, {s | s ∈ D ↔ t ∈ D} from Set.ext fun s => by simp [α]]
    exact sw.1.inter (fA.isClopen_biInter fun D d => by
      by_cases c : t ∈ D
      · simpa [c] using (sA D d).1
      · simp only [c, iff_false]; exact (sA D d).1.compl), fun s u r h => ⟨sw.2 _ _ r h.1, fun D d => (Iff.intro ((sA D d).2 _ _ (R.symm r)) ((sA D d).2 _ _ r)).trans (h.2 D d)⟩⟩
  have αe : ∀ s t, s ∈ α t → α s = α t := fun s t h => Set.ext fun u => and_congr_right fun _ => forall₂_congr fun D d => by rw [h.2 D d]
  let Y : SubMulAction O (Set X) := ⟨α '' W, by rintro y _ ⟨t, a, rfl⟩; exact ⟨_, (wO y t).2 a, αs y t⟩⟩
  have : Finite Y := by
    have := fA.to_subtype
    exact ((Set.finite_range fun f : A → Prop => {s | s ∈ W ∧ ∀ D : A, (s ∈ D.1 ↔ f D)}).subset (by
      rintro _ ⟨t, -, rfl⟩; exact ⟨fun D => t ∈ D.1, by simp [α]⟩)).to_subtype
  have sY : ∀ y : Y, IsClopenSaturated R y.1 ∧ y.1 ⊆ W := by rintro ⟨_, t, -, rfl⟩; exact ⟨αa t, fun s h => h.1⟩
  have pg : IsPGroup p (toPermHom O Y).range := by
    rintro ⟨_, u, rfl⟩
    choose a ha using fun y : Y => (va _ (sY y).1.1).2
    obtain ⟨b, hb⟩ := Finite.exists_le a
    refine ⟨b, Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)⟩
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (hb y)
    have := ha y _ (G₀.pow_mem u.2.1.2 (p ^ c))
    rw [← pow_mul, ← pow_add, ← e] at this
    rw [SubgroupClass.coe_pow, ← map_pow]; exact this
  obtain ⟨m, y, u, h⟩ := exists_bijective_blocks_of_orbits (O := O) (Y := Y) (p ^ k) (by
    rintro ⟨_, s, hs, rfl⟩
    obtain ⟨a, e⟩ := pg.card_orbit (⟨_, s, hs, rfl⟩ : Y)
    rw [show orbit (toPermHom O Y).range (⟨_, s, hs, rfl⟩ : Y) = orbit O _ from Set.ext fun z => ⟨by rintro ⟨⟨_, w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩, by rintro ⟨w, rfl⟩; exact ⟨⟨_, w, rfl⟩, rfl⟩⟩] at e
    obtain ⟨t, a1, a2⟩ := Set.mem_iUnion₂.1 (t2 hs)
    have := Nat.card_le_card_of_injective (fun i => (⟨_, mem_orbit (⟨_, s, hs, rfl⟩ : Y) (x t i)⟩ : orbit O _)) fun i l c => by
      by_contra d
      obtain ⟨C, c1, c2, c3⟩ := a2 i l d
      have c : α (x t i • s) = α (x t l • s) := by rw [αs, αs]; exact congrArg (·.1.1) c
      exact c3 (((c.le ⟨(wO _ _).2 hs, fun _ _ => Iff.rfl⟩).2 C ((mA C).2 ⟨t, a1, C, c1, 1, one_smul _ _⟩)).1 c2)
    rw [e] at this ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 (by simpa using this)))
  refine ⟨m, fun i => y i, fun i l => ⟨u i l, (u i l).2.1.1⟩, fun i => ⟨(sY _).1, (sY _).2, fun l => (sY (u i l • y i)).2⟩, fun t ht => ?_⟩
  refine (existsUnique_congr fun z => ?_).1 (h.existsUnique ⟨_, t, ht, rfl⟩)
  change _ ↔ t ∈ (u z.1 z.2 • y z.1).1
  generalize u z.1 z.2 • y z.1 = w
  obtain ⟨_, s, -, rfl⟩ := w
  exact ⟨fun c => (congrArg Subtype.val c).ge ⟨ht, fun _ _ => Iff.rfl⟩, fun c => Subtype.ext (αe _ _ c).symm⟩
end ProPGrothendieck.MarkedExtensions₂
