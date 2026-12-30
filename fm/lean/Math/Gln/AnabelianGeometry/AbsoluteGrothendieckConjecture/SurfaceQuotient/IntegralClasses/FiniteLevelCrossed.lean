import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.LevelStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.CrossedHoms

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finiteLevelCrossed_holds : crossedHomAtFiniteLevel p := by
  intro G _ _ _ _ _ _ Φ _ _ _ _ _ _ g s x pr N U c P _ _ _ γ hC hN hNc hU hNU hB ⟨k, hk⟩ ht hl ha he
  obtain ⟨hP, ⟨e, hF⟩, hc, hs, -, hker⟩ := hC
  set I := AddSubgroup.closure (Set.range fun y : Φ => y • γ (ProPSurfaceGroupDuality.surfaceRelator₄ x)) with hI
  have st : ∀ y : Φ, I ≤ I.comap (DistribSMul.toAddMonoidHom P y) := fun y => by
    rw [hI, AddSubgroup.closure_le]
    rintro _ ⟨z, rfl⟩
    exact AddSubgroup.subset_closure ⟨y * z, mul_smul y z _⟩
  let _ : DistribMulAction Φ (P ⧸ I) :=
    { smul := fun y a => QuotientAddGroup.map I I (DistribSMul.toAddMonoidHom P y) (st y) a
      one_smul := fun a => QuotientAddGroup.induction_on a fun m => congrArg _ (one_smul Φ m)
      mul_smul := fun y z a => QuotientAddGroup.induction_on a fun m => congrArg _ (mul_smul y z m)
      smul_zero := fun y => map_zero _
      smul_add := fun y => map_add _ }
  have sm : ∀ (y : Φ) (m : P), y • (m : P ⧸ I) = ((y • m : P) : P ⧸ I) := fun _ _ => rfl
  have kU : ∀ y : Φ, pr y = 1 → y ∈ U.comap pr := fun y hy => by rw [Subgroup.mem_comap, hy]; exact U.one_mem
  have tA : ∀ v ∈ U.comap pr, ∀ a : P ⧸ I, v • a = a := fun v hv a =>
    QuotientAddGroup.induction_on a fun m => by rw [sm, ht v hv]
  have eqA : ∀ y y' : Φ, pr y = pr y' → ∀ a : P ⧸ I, y • a = y' • a := fun y y' h a => by
    have := tA (y'⁻¹ * y) (kU _ (by rw [map_mul, map_inv, h, inv_mul_cancel])) a
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this
  choose σ hσ using hs
  let _ : DistribMulAction G (P ⧸ I) :=
    { smul := fun y a => σ y • a
      one_smul := fun a => tA _ (kU _ (hσ 1)) a
      mul_smul := fun y z a => (eqA _ (σ y * σ z) (by rw [map_mul, hσ, hσ, hσ]) a).trans (mul_smul _ _ _)
      smul_zero := fun y => smul_zero (σ y)
      smul_add := fun y => smul_add (σ y) }
  have sG : ∀ (y : Φ) (a : P ⧸ I), pr y • a = y • a := fun y a => eqA _ _ (hσ _) a
  have kR : pr.ker ≤ N.comap pr := fun y hy => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hy]; exact N.one_mem
  have hRc : IsClosed (N.comap pr : Set Φ) := hNc.preimage hc
  have g1 : γ 1 = 0 := by
    have := ha 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at this
    exact left_eq_add.1 this
  have kI : ∀ r ∈ pr.ker, γ r ∈ I := by
    let K : Subgroup Φ :=
      { carrier := {r | r ∈ N.comap pr ∧ γ r ∈ I}
        one_mem' := ⟨Subgroup.one_mem _, g1 ▸ I.zero_mem⟩
        mul_mem' := fun {a b} h1 h2 => ⟨Subgroup.mul_mem _ h1.1 h2.1, by
          rw [ha _ h1.1 _ h2.1]; exact I.add_mem h1.2 h2.2⟩
        inv_mem' := fun {a} h1 => ⟨Subgroup.inv_mem _ h1.1, by
          have := ha _ h1.1 _ (Subgroup.inv_mem _ h1.1)
          rw [mul_inv_cancel, g1] at this
          rw [← neg_eq_of_add_eq_zero_right this.symm]
          exact I.neg_mem h1.2⟩ }
    have : K.Normal := ⟨fun a h1 y => ⟨(hN.comap pr).conj_mem _ h1.1 y, by rw [he y a h1.1]; exact st y h1.2⟩⟩
    have hK : IsClosed (K : Set Φ) := by
      have h1 : IsClosed ((fun r : N.comap pr => γ r) ⁻¹' I) := ⟨hl (I : Set P)ᶜ⟩
      have h2 := hRc.isClosedMap_subtype_val _ h1
      convert h2 using 1
      ext r
      exact ⟨fun h => ⟨⟨r, h.1⟩, h.2, rfl⟩, fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩⟩
    have hx : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ pr.ker := hker ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
    have : pr.ker ≤ K := hker ▸ Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 ⟨kR hx, AddSubgroup.subset_closure ⟨1, one_smul _ _⟩⟩)) hK
    exact fun r hr => (this hr).2
  let β : G → P ⧸ I := fun n => (γ (σ n) : P ⧸ I)
  have bp : ∀ r ∈ N.comap pr, β (pr r) = (γ r : P ⧸ I) := fun r hr => by
    have h1 : r⁻¹ * σ (pr r) ∈ pr.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, inv_mul_cancel]
    have h2 := ha r hr _ (kR h1)
    rw [mul_inv_cancel_left] at h2
    show ((γ (σ (pr r)) : P) : P ⧸ I) = _
    rw [h2, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 (kI _ h1), add_zero]
  have sN : ∀ n ∈ N, σ n ∈ N.comap pr := fun n hn => by rw [Subgroup.mem_comap, hσ]; exact hn
  have hkA : ∀ a : P ⧸ I, p ^ k • a = 0 := fun a => QuotientAddGroup.induction_on a fun m => by
    rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]
  obtain ⟨φ, f1, f2, f3⟩ := hB (P ⧸ I) ⟨k, hkA⟩
    (Subgroup.isOpen_mono (H₂ := actionKernel G (P ⧸ I)) (fun u hu a => tA _ (by rw [Subgroup.mem_comap, hσ]; exact hu) a) hU)
    (fun n hn a => tA _ (Subgroup.comap_mono hNU (sN n hn)) a) β
    (by
      have : CompactSpace (N.comap pr) := isCompact_iff_compactSpace.1 hRc.isCompact
      have c1 : Continuous (pr.subgroupComap N) := (hc.comp continuous_subtype_val).subtype_mk _
      have hq := c1.isClosedMap.isQuotientMap c1 (pr.subgroupComap_surjective_of_surjective N fun n => ⟨_, hσ n⟩)
      intro S
      rw [← hq.isOpen_preimage]
      convert hl.comp (QuotientAddGroup.mk (s := I)) S using 1
      ext r
      show β (pr r) ∈ S ↔ _
      rw [bp _ r.2]; rfl)
    (fun n hn n' hn' => by
      rw [← hσ n, ← hσ n', ← map_mul, bp _ (Subgroup.mul_mem _ (sN n hn) (sN n' hn')), bp _ (sN n hn), bp _ (sN n' hn'),
        ha _ (sN n hn) _ (sN n' hn'), QuotientAddGroup.mk_add])
    (fun y n hn => by
      rw [← hσ n, ← hσ y, ← map_inv, ← map_mul, ← map_mul, bp _ ((hN.comap pr).conj_mem _ (sN n hn) _), bp _ (sN n hn),
        he _ _ (sN n hn), sG, sm])
  choose m hm using fun i : Fin (2 * g) => QuotientAddGroup.mk_surjective (φ (pr (x (e i))))
  have oU : IsOpen (U.comap pr : Set Φ) := hU.preimage hc
  obtain ⟨T, t1, t2, t3⟩ := exists_crossedHom_of_free p hP hF ⟨k, hk⟩ (Subgroup.isOpen_mono (H₂ := actionKernel Φ P) ht oU) m
  have eq := crossedHom_unique_of_free p hP hF ⟨k, hkA⟩ (Subgroup.isOpen_mono (H₂ := actionKernel Φ (P ⧸ I)) tA oU)
    (fun y => (T y : P ⧸ I)) (fun y => φ (pr y)) (t1.comp _) (fun y z => by rw [t2, QuotientAddGroup.mk_add, sm])
    (f1.comp_continuous hc) (fun y z => by rw [map_mul, f2, sG]) fun i => by rw [t3, hm]
  refine ⟨T, t1, t2, fun r hr => ?_⟩
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, congrFun eq r, f3 _ hr, bp r hr,
    QuotientAddGroup.mk_nsmul, sub_self]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
