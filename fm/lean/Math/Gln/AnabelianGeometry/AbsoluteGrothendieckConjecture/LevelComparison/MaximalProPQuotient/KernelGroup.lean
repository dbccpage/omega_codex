import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.PlaceStabiliserProcyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.MaximalProcyclicSubgroups

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
section
variable {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def centraliserModProPResidual (p : ℕ) (N V : Subgroup F) : Subgroup F where
  carrier := {s : F | CentralisesModProPResidual p N V s}
  one_mem' := ⟨one_mem _, fun d _ => by simp⟩
  mul_mem' := fun {s t} hs ht => ⟨mul_mem hs.1 ht.1, fun d hd => by
    simpa [mul_assoc] using (Op p N).mul_mem (conj_mem_proPResidual hs.1 (ht.2 d hd)) (hs.2 d hd)⟩
  inv_mem' := fun {s} hs => ⟨inv_mem hs.1, fun d hd => by
    simpa [mul_assoc] using conj_mem_proPResidual (inv_mem hs.1) ((Op p N).inv_mem (hs.2 d hd))⟩
theorem Ks_eq_kernelGroup (N V : Subgroup F) : CentraliserModProPResidual₂ p N V = centraliserModProPResidual p N V := Subgroup.closure_eq (centraliserModProPResidual p N V)
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem mem_normaliser_iff_conj_mem {X : Subgroup F} {s : F} : s ∈ nz X ↔ ∀ a ∈ X, s * a * s⁻¹ ∈ X ∧ s⁻¹ * a * s ∈ X :=
  ⟨fun h a ha => ⟨conj_mem_of_mem_normaliser₂ h ha, by simpa using conj_mem_of_mem_normaliser₂ (inv_mem h) ha⟩, fun h =>
    Subgroup.mem_normalizer_iff.2 fun a => ⟨fun ha => (h a ha).1, fun ha => by simpa [mul_assoc] using (h _ ha).2⟩⟩
theorem normaliser_isClosed {X : Subgroup F} (h : IsClosed (X : Set F)) : IsClosed (nz X : Set F) := by
  have : (nz X : Set F) = ⋂ a ∈ X, ((fun s => s * a * s⁻¹) ⁻¹' X ∩ (fun s => s⁻¹ * a * s) ⁻¹' X) :=
    Set.ext fun s => by rw [Set.mem_iInter₂]; exact mem_normaliser_iff_conj_mem
  rw [this]
  exact isClosed_biInter fun a _ => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
theorem mem_nz_of_Kc {N V : Subgroup F} (h : Op p N ≤ V) {s : F} (hs : CentralisesModProPResidual p N V s) : s ∈ nz V :=
  mem_normaliser_iff_conj_mem.2 fun a ha => ⟨by simpa using V.mul_mem (h (hs.2 a ha)) ha,
    by simpa using V.mul_mem (h (((centraliserModProPResidual p N V).inv_mem hs).2 a ha)) ha⟩
end
variable (p : ℕ) [Fact p.Prime]

theorem levelKernelGroupsProperty_of_levelTrees (hL : LevelTrees p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) : LevelKernelGroupsProperty p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N hN
  have := TowerChain.as_cpt p hA.2.1
  have k1 : ∀ (s : π.ker) (m : ℕ), s ∈ nz N → s ^ p ^ m ∈ Op p N → s ∈ Op p N := fun s m hs h => by
    let μ := QuotientGroup.mk' (N.subgroupOf (nz N))
    let U : Subgroup π.ker := ((Subgroup.zpowers (μ ⟨s, hs⟩)).comap μ).map (nz N).subtype
    have hle : N ≤ U := fun a ha => ⟨⟨a, Subgroup.le_normalizer ha⟩, by
      change μ _ ∈ Subgroup.zpowers _
      rw [show μ ⟨a, Subgroup.le_normalizer ha⟩ = 1 from (QuotientGroup.eq_one_iff _).2 ha]
      exact one_mem _, rfl⟩
    have e := proPResidual_eq_of_pow_mem (p := p) hN hle m (by
      rintro _ ⟨a, ⟨i, hi⟩, rfl⟩
      refine (QuotientGroup.eq_one_iff (N := N.subgroupOf (nz N)) (a ^ p ^ m)).1 ?_
      change μ _ = 1
      rw [map_pow, ← hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow,
        show μ (⟨s, hs⟩ ^ p ^ m) = 1 from (QuotientGroup.eq_one_iff _).2 (proPResidual_le₂ N h), one_zpow])
    obtain ⟨L, -, l2, l3, -, -, l6, -⟩ := (hL hp Γ E π g n α β x hA U (Subgroup.isOpen_mono hle hN)).2.1
    have hsU : s ∈ U := ⟨⟨s, hs⟩, Subgroup.mem_zpowers _, rfl⟩
    rw [← e] at h ⊢
    refine (mem_proPResidual_iff_map_eq_one l2 ⟨s, hsU⟩).2 (by_contra fun h1 => ?_)
    obtain ⟨ε, -, e1, -, e2⟩ := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p L.F1 _ _ _ _ _ l3 l6).2.2 (L.q ⟨s, hsU⟩)
    have h2 := (mem_proPResidual_iff_map_eq_one l2 (⟨s, hsU⟩ ^ p ^ m)).1 h
    rw [map_pow, ← e1, ← map_pow, ← ofAdd_nsmul, nsmul_one, map_eq_one_iff _ (e2 h1), ofAdd_eq_one] at h2
    exact pow_ne_zero m (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h2)
  refine ⟨k1, fun V hV => ?_⟩
  obtain ⟨o1, -⟩ := hO hp Γ E π g n α β x hA N hN
  obtain ⟨v1, v2, v3, v4⟩ := o1 V (Or.inl hV)
  obtain ⟨⟨KK, _, _, ac, ht⟩, t2⟩ := hT hp Γ E π g n α β x hA N hN V hV
  have t3 := (t2 KK ac ht).1
  obtain ⟨a1, a2, h, γ, m, z, X, ⟨f1, f2⟩, ⟨-, g2, ⟨M, _, _, _, _, _, j, hj, -⟩, O, g3, g4⟩, -⟩ := ht
  have k2 : ∀ s ∈ N, CentralisesModProPResidual p N V s → s ∈ Op p N := fun s hs h1 => by
    have h2 : s ∈ V := v4.le ⟨hs, mem_nz_of_Kc v2.le h1⟩
    exact (g2 ⟨s, h2⟩).1 ((t3 s ⟨_, h ⟨s, h2⟩⟩ rfl).2 h1)
  have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hN
  refine ⟨k2, fun s => by rw [Ks_eq_kernelGroup]; rfl, fun s hs => ?_, ?_, fun Y hY hYV A hA hAN => ?_⟩
  · obtain ⟨i, i1, -, i2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero N.index_ne_zero_of_finite s
    obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd i1.ne' p (Fact.out : p.Prime).ne_one
    refine ⟨b, (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb, k1 _ a (pow_mem hs.1 b) ?_⟩
    rw [← pow_mul, mul_comm]
    exact k2 _ i2 ((centraliserModProPResidual p N V).pow_mem hs _)
  · rw [Ks_eq_kernelGroup, Subgroup.relIndex, show (Op p N).subgroupOf (centraliserModProPResidual p N V) = N.subgroupOf (centraliserModProPResidual p N V) from
      Subgroup.ext fun s => ⟨fun h => proPResidual_le₂ N h, fun h => k2 _ h s.2⟩]
    have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero
  let G : Subgroup π.ker := nz N ⊓ nz V
  have : CompactSpace G := isCompact_iff_compactSpace.1
    ((normaliser_isClosed (N.isClosed_of_isOpen hN)).inter (normaliser_isClosed v1)).isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 v1.isCompact
  have hG : ∀ a : G, ((a : π.ker) : E) ∈ Sv π N V := fun a => ⟨(coe_NE π).2 a.2.1, (coe_NE π).2 a.2.2⟩
  have hVG : V ≤ G := fun a ha => ⟨Subgroup.le_normalizer (v3 ha), Subgroup.le_normalizer ha⟩
  let af := rs π ac G hG
  have hLin : Lin (Qb p) af := ⟨fun f c => by
      have h1 := a1 ⟨_, hG f⟩ c
      rwa [show π (⟨_, hG f⟩ : Sv π N V) = 1 from (f : π.ker).2] at h1,
    fun w => (a2 w).preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hG)⟩
  have hX : ∀ c : Fin m, V ⊓ nz (X c) = X c := fun c => le_antisymm
    ((inf_le_inf_right _ v3).trans (o1 _ (Or.inr (f1 c).1)).2.2.2.le) (le_inf (f1 c).2.1 Subgroup.le_normalizer)
  have s1 : ∀ (c : Fin m) (v : G), (v : π.ker) ∈ V → (MapsPlaceTo af v (O c) (O c) ↔ (v : π.ker) ∈ X c) := fun c v hv => by
    refine (g3 c ⟨v, hv⟩).trans ?_
    rw [← Subgroup.mem_map_iff_mem V.subtype_injective, Subgroup.map_sup, procyclic_map_of_continuous _ continuous_subtype_val,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.2 v2.le, ← hX c, (f1 c).2.2]
    rfl
  have s2 : ∀ (c : Fin m) (f v : G), (v : π.ker) ∈ V →
      (MapsPlaceTo af v (cm_mv hLin.1 f (O c)) (cm_mv hLin.1 f (O c)) ↔ (v : π.ker) ∈ cj (f : π.ker) (X c)) := fun c f v hv => by
    rw [cm_conj, s1 c _ (mem_normaliser_iff_conj_mem.1 f.2.2 _ hv).2, mem_cj_iff]; rfl
  obtain ⟨c, ⟨a, ha, rfl⟩, hu⟩ := f2 Y hY hYV
  obtain ⟨y1, y2, -⟩ := o1 _ (Or.inr hY)
  have : (V.subgroupOf G).Normal := ⟨fun v hv f => conj_mem_of_mem_normaliser₂ (s := (f : π.ker)) (X := V) f.2.2 hv⟩
  obtain ⟨ν, hν, hc⟩ := place_stabiliser_procyclic_mod_kernel hLin (U := V.subgroupOf G) (j := j) (by
      rw [show V.subgroupOf G = N.subgroupOf G from Subgroup.ext fun s => ⟨fun h => v3 h, fun h => v4.le ⟨h, s.2.2⟩⟩]
      exact hN.preimage continuous_subtype_val)
    (fun w => Iff.trans ⟨fun h (f : V) => h ⟨f, hVG f.2⟩ f.2, fun h f hf => h (⟨f, hf⟩ : V)⟩ (hj w))
    (cm_mv hLin.1 ⟨a, hVG ha⟩ (O c)) (H := (A ⊓ nz (cj a (X c))).subgroupOf G)
    (((A.isClosed_of_isOpen hA).inter (normaliser_isClosed y1)).preimage continuous_subtype_val) (fun s hs => by
      have s3 := s2 c (s * ⟨a, hVG ha⟩)
      rw [show ((s * ⟨a, hVG ha⟩ : G) : π.ker) = s * a from rfl, cj_mul_left, mem_normaliser_iff_conj_eq.1 (show (s : π.ker) ∈ _ from hs.2)] at s3
      rw [cm_st hLin.1, ← cm_mv_mul]
      rcases g4 (cm_mv hLin.1 (s * ⟨a, hVG ha⟩) (O c)) with ⟨c', f, hf⟩ | h0
      · have e1 := (cm_Mv_iff hLin.1 ⟨f, hVG f.2⟩ _ _).1 hf
        have e2 : cj a (X c) = cj (f : π.ker) (X c') := by
          have h1 : cj (f : π.ker) (X c') ≤ V := (cj_le_cj_iff.2 (f1 c').2.1).trans (cj_eq_self_of_mem f.2).le
          refine le_antisymm (fun v hv => ?_) fun v hv => ?_
          · exact (s2 c' ⟨f, hVG f.2⟩ ⟨v, hVG (hYV hv)⟩ (hYV hv)).1 (e1 ▸ (s3 ⟨v, _⟩ (hYV hv)).2 hv)
          · exact (s3 ⟨v, hVG (h1 hv)⟩ (h1 hv)).1 (e1 ▸ (s2 c' ⟨f, hVG f.2⟩ ⟨v, _⟩ (h1 hv)).2 hv)
        obtain rfl := hu c' ⟨f, f.2, e2⟩
        have h2 : a⁻¹ * f ∈ V := V.mul_mem (V.inv_mem ha) f.2
        have h3 := (cm_st hLin.1 _ _).1 ((s1 c' ⟨_, hVG h2⟩ h2).2 ((hX c').le ⟨h2, mem_normaliser_iff_conj_eq.2 (by
          rw [cj_mul_left, ← e2, cj_inv_cj₂])⟩))
        rw [e1, show (⟨f, hVG f.2⟩ : G) = ⟨a, hVG ha⟩ * ⟨_, hVG h2⟩ from Subtype.ext (by simp), cm_mv_mul, h3]
      · exact absurd (fun v hv => h0 ⟨v, hYV hv⟩ ((s3 ⟨v, hVG (hYV hv)⟩ (hYV hv)).2 hv)) y2.not_ge)
  refine ⟨ν, ⟨hν, ν.2.2⟩, fun s hs => ?_⟩
  obtain ⟨d, d1, d2⟩ := hc ⟨s, hAN hs.1.1, hs.2⟩ hs.1
  exact ⟨d, (procyclic_map_of_continuous G.subtype continuous_subtype_val ν).le ⟨d, d1, rfl⟩, 
    (t3 (s * (d : π.ker)⁻¹) ⟨_, hG ((⟨s, hAN hs.1.1, hs.2⟩ : G) * d⁻¹)⟩ rfl).1 d2⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
