import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem id_closed (a : F) : IsClosed (Cyc a : Set F) := Subgroup.isClosed_topologicalClosure _
theorem conjSubgroup_cyc (f a : F) : cj f (Cyc a) = Cyc (f * a * f⁻¹) := by
  have key : ∀ f a : F, Cyc (f * a * f⁻¹) ≤ cj f (Cyc a) := fun f a => by
    refine procyclic_le_of_isClosed₄ ?_ (mul_mul_inv_mem_conjSubgroup f (self_mem_procyclic a))
    have : (cj f (Cyc a) : Set F) = (fun w => f⁻¹ * w * f) ⁻¹' (Cyc a) := Set.ext fun _ => mem_cj_iff
    rw [this]; exact (id_closed a).preimage (by fun_prop)
  refine le_antisymm ?_ (key f a)
  rw [← cj_le_cj_iff (f := f⁻¹), cj_inv_cj₂]
  simpa [mul_assoc] using key f⁻¹ (f * a * f⁻¹)
theorem id_cyc_inv (y : F) : Cyc y⁻¹ = Cyc y := by unfold Cyc; rw [Subgroup.zpowers_inv]
theorem id_cc {a b : F} : ConjCyc a b ↔ ∃ t : F, Cyc b = cj t (Cyc a) := by simp only [ConjCyc, conjSubgroup_cyc]
theorem id_cc_symm {a b : F} (h : ConjCyc a b) : ConjCyc b a := by
  obtain ⟨t, h⟩ := id_cc.1 h
  exact id_cc.2 ⟨t⁻¹, by rw [h, cj_inv_cj₂]⟩
theorem id_cc_trans {a b c : F} (h : ConjCyc a b) (h' : ConjCyc b c) : ConjCyc a c := by
  obtain ⟨t, h⟩ := id_cc.1 h
  obtain ⟨s, h'⟩ := id_cc.1 h'
  exact id_cc.2 ⟨s * t, by rw [h', h, cj_mul_left]⟩
theorem id_cyc_bot [T2Space F] {a : F} : Cyc a = ⊥ ↔ a = 1 :=
  ⟨fun h => Subgroup.mem_bot.1 (h ▸ self_mem_procyclic a), fun h => le_bot_iff.1 (procyclic_le_of_isClosed₄ (by simp) (by simp [h]))⟩
theorem id_rel {t a b : F} (h : t * a * t⁻¹ * b = 1) : Cyc b = cj t (Cyc a) := by
  rw [conjSubgroup_cyc, eq_inv_of_mul_eq_one_left h, id_cyc_inv]
theorem id_sub [CompactSpace F] [T2Space F] {D : Subgroup F} (hD : IsClosed (D : Set F)) (a : D) :
    (Cyc a).map D.subtype = Cyc (a : F) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  exact procyclic_map_of_continuous D.subtype continuous_subtype_val a
theorem id_sub_le [CompactSpace F] [T2Space F] {D : Subgroup F} (hD : IsClosed (D : Set F)) {a b : D} :
    Cyc a ≤ Cyc b ↔ Cyc (a : F) ≤ Cyc (b : F) := by
  rw [← id_sub hD, ← id_sub hD, Subgroup.map_le_map_iff_of_injective D.subtype_injective]
theorem id_sub_eq [CompactSpace F] [T2Space F] {D : Subgroup F} (hD : IsClosed (D : Set F)) {a b : D} :
    Cyc a = Cyc b ↔ Cyc (a : F) = Cyc (b : F) := by simp only [le_antisymm_iff, id_sub_le hD]
variable {p : ℕ}
theorem id_mem_sup {N A : Subgroup F} (hA : A ≤ N) {s : F} :
    s ∈ A ⊔ Op p N ↔ ∃ o ∈ Op p N, ∃ a ∈ A, s = o * a := by
  constructor
  · intro h
    rw [sup_comm, ← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (hA.trans (Subgroup.le_normalizer.trans (normaliser_le_normaliser_proPResidual N)))] at h
    obtain ⟨o, ho, a, ha, rfl⟩ := h
    exact ⟨o, ho, a, ha, rfl⟩
  · rintro ⟨o, ho, a, ha, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ho) (Subgroup.mem_sup_left ha)
theorem id_mem_Im {N Z : Subgroup F} {s : F} :
    s ∈ Im p N Z ↔ ∃ o ∈ Op p N, ∃ a ∈ N ⊓ nz Z, s = o * a := id_mem_sup inf_le_left
theorem stabiliserImage_conj {N : Subgroup F} {s : F} (h : s ∈ N) (X : Subgroup F) : Im p N (cj s X) = cj s (Im p N X) :=
  Im_cj_of_mem_nz (Subgroup.le_normalizer h) X
theorem id_Im_ne {N : Subgroup F} {s : F} (h : s ∈ N) {X : Subgroup F} (hX : Im p N X ≠ Op p N) :
    Im p N (cj s X) ≠ Op p N := fun h2 => hX ((Im_cj_eq_Op_iff (Subgroup.le_normalizer h) X).1 h2)
variable {n : ℕ} {x : Fin n → F} {N : Subgroup F} (L : Lv x N)
theorem id_pre_map (h : ProfiniteSurfaceGroupLocal.Up p N L.q) {A : Subgroup F} (hA : A ≤ N) :
    L.pre ((A.subgroupOf N).map L.q) = A ⊔ Op p N := by
  rw [Lv.pre, Subgroup.comap_map_eq, Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hA, ← Nq_eq_Op_of_Up h]
  rfl
theorem id_pre_cyc [CompactSpace F] [T2Space F] (h : ProfiniteSurfaceGroupLocal.Up p N L.q) (hN : IsOpen (N : Set F)) (u : N) :
    L.pre (Cyc (L.q u)) = Cyc (u : F) ⊔ Op p N := by
  have hc := N.isClosed_of_isOpen hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hc.isCompact
  rw [← procyclic_map_of_continuous L.q h.1, Lv.pre, Subgroup.comap_map_eq, Subgroup.map_sup, id_sub hc, ← Nq_eq_Op_of_Up h]
  rfl
theorem id_pre_ne (h : ProfiniteSurfaceGroupLocal.Up p N L.q) {y : L.F1} : L.pre (Cyc y) ≠ Op p N ↔ y ≠ 1 := by
  rw [← levelPreimage_bot L h, Ne, levelPreimage_inj L h.2.1, id_cyc_bot]
theorem id_Op_mono [Fact p.Prime] {N N' : Subgroup F} (h : N' ≤ N) : Op p N' ≤ Op p N := by
  intro a ha
  obtain ⟨h1, hV⟩ := mem_proPResidual_iff.1 ha
  refine mem_proPResidual_iff.2 ⟨h h1, fun V h2 h3 ⟨b, hb⟩ => ?_⟩
  have hc : Continuous (Subgroup.inclusion h) := continuous_subtype_val.subtype_mk _
  refine hV (V.comap (Subgroup.inclusion h)) (h2.comap _) (h3.preimage hc) ?_
  have hd : (V.comap (Subgroup.inclusion h)).index ∣ p ^ b := by
    rw [Subgroup.index_comap, ← hb]; exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  exact ⟨c, hc⟩
theorem id_cop {N : Subgroup F} {m : ℕ} (hm : Nat.Coprime p m) {t : F} (hN : t ∈ N) (ht : t ^ m ∈ Op p N) :
    t ∈ Op p N := by
  obtain ⟨h1, hV⟩ := mem_proPResidual_iff.1 ht
  refine mem_proPResidual_iff.2 ⟨hN, fun V h2 h3 ⟨b, hb⟩ => ?_⟩
  have h1 : (QuotientGroup.mk' V ⟨t, hN⟩) ^ m = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hV V h2 h3 ⟨b, hb⟩)
  have h2 : (QuotientGroup.mk' V ⟨t, hN⟩) ^ p ^ b = 1 := by
    rw [← map_pow, ← hb]; exact (QuotientGroup.eq_one_iff _).2 (V.pow_index_mem _)
  have h3 := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rw [(hm.pow_left b : Nat.gcd _ _ = 1), pow_one] at h3
  exact (QuotientGroup.eq_one_iff _).1 h3
end Gp
end
end AbsoluteGrothendieck.LevelTreeComparison.Id
