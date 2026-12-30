import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.CommutatorGeneration
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroupOverImage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroups

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B B1 : BaseAtEveryPrime p}

theorem mem_of_isClosed_of_mul_generator_mem_atEveryPrime {c : CapAtEveryPrime p B} (hc : c.n = 1) (K : Set c.F) (hK : IsClosed K) (h1 : (1 : c.F) ∈ K)
    (h : ∀ v ∈ K, ∀ r : Fin c.g × Bool, v * gn (taAtEveryPrime c) (tbAtEveryPrime c) r ∈ K) (v : c.F) : v ∈ K :=
  mem_of_isClosed_of_mul_generators_atEveryPrime hc K hK h1 (fun v hv i => ⟨h v hv (i, false), h v hv (i, true)⟩) v

theorem mem_normal_of_commutators_mem_of_homs_vanish_atEveryPrime {c : CapAtEveryPrime p B} (hc : c.n = 1) (S : Subgroup c.F) [S.Normal] (hS : IsClosed (S : Set c.F))
    (h : ∀ r s : Fin c.g × Bool, cm (gn (taAtEveryPrime c) (tbAtEveryPrime c) r) (gn (taAtEveryPrime c) (tbAtEveryPrime c) s) ∈ S) (y : c.F)
    (hy : ∀ l : c.F → ℤ_[p], Continuous l → (∀ u v : c.F, l (u * v) = l u + l v) → l y = 0) : y ∈ S := by
  classical
  let π : c.F →* c.F ⧸ S := QuotientGroup.mk' S
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have h1 : ∀ (x : c.F), (∀ s, Commute (π x) (π (gn (taAtEveryPrime c) (tbAtEveryPrime c) s))) → ∀ z, Commute (π x) (π z) := fun x hx z =>
    mem_of_isClosed_of_mul_generator_mem_atEveryPrime hc {z | π x * π z = π z * π x} (isClosed_eq (continuous_const.mul hπ) (hπ.mul continuous_const))
      (by simp) (fun v hv r => by
        show Commute (π x) (π (v * _))
        rw [map_mul]
        exact Commute.mul_right hv (hx r)) z
  have h2 : ∀ x z, Commute (π x) (π z) := fun x => h1 x fun s => (h1 _ (fun r => by
    have := (QuotientGroup.eq_one_iff _).2 (h s r)
    rw [show ((cm (gn (taAtEveryPrime c) (tbAtEveryPrime c) s) (gn (taAtEveryPrime c) (tbAtEveryPrime c) r) : c.F) : c.F ⧸ S) = π _ from rfl, cm] at this
    simp only [map_mul, map_inv] at this
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)) x).symm
  let _ : CommGroup (c.F ⧸ S) :=
    { (inferInstance : Group (c.F ⧸ S)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective S a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective S b
        exact h2 a b }
  choose e he he1 using fun r => AbsoluteGrothendieck.CrossedHomProP.Inst.exists_padicInt_continuous_hom_apply_one p c.hyp.1.2.2.1 (gn (taAtEveryPrime c) (tbAtEveryPrime c) r)
  choose l hl ha hv using fun r : Fin c.g × Bool => exists_padicInt_hom_generators_eq_atEveryPrime hc (fun i => if r = (i, false) then (1 : ℤ_[p]) else 0)
    fun i => if r = (i, true) then 1 else 0
  have hg : ∀ r s, l r (gn (taAtEveryPrime c) (tbAtEveryPrime c) s) = if r = s then 1 else 0 := by
    rintro r ⟨i, _ | _⟩
    exacts [(hv r i).1, (hv r i).2]
  have h0 : ∀ r, l r 1 = 0 := fun r => by simpa using ha r 1 1
  have key := mem_of_isClosed_of_mul_generator_mem_atEveryPrime hc {z | π z = ∏ r, π (e r (Multiplicative.ofAdd (l r z)))}
    (isClosed_eq hπ (continuous_finsetProd _ fun r _ => hπ.comp ((he r).comp (continuous_ofAdd.comp (hl r)))))
    (by simp [h0]) (fun v hv s => by
      simp only [Set.mem_ofPred_eq] at hv ⊢
      simp only [ha, ofAdd_add, map_mul, Finset.prod_mul_distrib, ← hv, hg]
      rw [Finset.prod_eq_single s (fun r _ hr => by simp [hr]) (by simp), if_pos rfl, he1]) y
  simp only [Set.mem_ofPred_eq, fun r => hy (l r) (hl r) (ha r), ofAdd_zero, map_one, Finset.prod_const_one] at key
  exact (QuotientGroup.eq_one_iff _).1 key
variable {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {V : Subgroup c.F} {q : c1.F →* B.F}

theorem vanishes_on_abelianisationKernel_of_commutators_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (hc : c1.n = 1) (α β : Fin c1.g → V)
    (h : ∀ r, c.pr (gn α β r) = q (gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r)) (e : c.F → ℂ_[p]) (he : ContinuousOn e (AbelianisationKernel p V))
    (ha : ∀ z ∈ AbelianisationKernel p V, ∀ z' ∈ AbelianisationKernel p V, e (z * z') = e z + e z') (hN : ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), e n = 0)
    (hcm : ∀ w ∈ V, ∀ r s : Fin c1.g × Bool, e (w * cm (gn α β r) (gn α β s) * w⁻¹) = 0) :
    ∀ z ∈ AbelianisationKernel p V, e z = 0 := by
  have hn : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  have hinv : ∀ φ ∈ HomsKillingCusps p V, ∀ v : V, φ v⁻¹ = -φ v := fun φ hφ v => by
    have := hφ.1.2 v⁻¹ v
    rw [inv_mul_cancel, WeightFrameBasis.frame_hom_one p hφ.1] at this
    linear_combination -this
  have k1 : (1 : c.F) ∈ AbelianisationKernel p V := ⟨V.one_mem, fun φ hφ => WeightFrameBasis.frame_hom_one p hφ.1⟩
  have ki : ∀ z ∈ AbelianisationKernel p V, z⁻¹ ∈ AbelianisationKernel p V := fun z ⟨hz, h0⟩ =>
    ⟨V.inv_mem hz, fun φ hφ => (hinv φ hφ ⟨z, hz⟩).trans (by rw [h0 φ hφ, neg_zero])⟩
  have kc : ∀ w ∈ V, ∀ z ∈ AbelianisationKernel p V, w * z * w⁻¹ ∈ AbelianisationKernel p V := fun w hw z ⟨hz, h0⟩ =>
    ⟨V.mul_mem (V.mul_mem hw hz) (V.inv_mem hw), fun φ hφ =>
      (hφ.1.2 (⟨w, hw⟩ * ⟨z, hz⟩) (⟨w, hw⟩ : V)⁻¹).trans (by rw [hφ.1.2, hinv φ hφ, h0 φ hφ]; ring)⟩
  have kcl : IsClosed (AbelianisationKernel p V) := by
    have e1 : AbelianisationKernel p V = Subtype.val '' ⋂ φ ∈ HomsKillingCusps p V, {v : V | φ v = 0} := by
      ext z; simp [AbelianisationKernel]
    rw [e1]
    exact (V.isClosed_of_isOpen d.opn.2.1).isClosedMap_subtype_val _
      (isClosed_biInter fun φ hφ => isClosed_eq hφ.1.1 continuous_const)
  have hgV : ∀ r, gn α β r ∈ V := by
    rintro ⟨i, _ | _⟩
    exacts [(α i).2, (β i).2]
  let S0 : Subgroup c.F :=
    { carrier := AbelianisationKernel p V ∩ e ⁻¹' {0}
      one_mem' := ⟨k1, hN 1 (one_mem _)⟩
      mul_mem' := fun {x y} hx hy => ⟨⟨V.mul_mem hx.1.1 hy.1.1, fun φ hφ =>
        (hφ.1.2 ⟨x, hx.1.1⟩ ⟨y, hy.1.1⟩).trans (by rw [hx.1.2 φ hφ, hy.1.2 φ hφ, add_zero])⟩, by
          show e (x * y) = 0
          rw [ha x hx.1 y hy.1, show e x = 0 from hx.2, show e y = 0 from hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨ki x hx.1, by
        have := ha x hx.1 _ (ki x hx.1)
        rw [mul_inv_cancel, hN 1 (one_mem _), show e x = 0 from hx.2, zero_add] at this
        exact this.symm⟩ }
  have h0c : IsClosed (S0 : Set c.F) := he.preimage_isClosed_of_isClosed kcl isClosed_singleton
  let S : Subgroup c.F := ⨅ w : V, S0.comap (MulAut.conj (w : c.F)).toMonoidHom
  have hS : ∀ z, z ∈ S ↔ ∀ w : V, (w : c.F) * z * (w : c.F)⁻¹ ∈ S0 := fun z => by simp [S, Subgroup.mem_iInf]
  have hSc : IsClosed (S : Set c.F) := by
    rw [show (S : Set c.F) = ⋂ w : V, (fun z => (w : c.F) * z * (w : c.F)⁻¹) ⁻¹' S0 from by ext z; simp [hS]]
    exact isClosed_iInter fun w => h0c.preimage (by fun_prop)
  have hNS : (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ S := fun n hn' => (hS n).2 fun w =>
    ⟨⟨d.opn.2.2 (hn.conj_mem n hn' w), fun φ hφ => hφ.2 _ (hn.conj_mem n hn' w)⟩, hN _ (hn.conj_mem n hn' w)⟩
  have : ((S.map c.pr).comap q).Normal := ⟨fun y ⟨z, hz, e1⟩ u => by
    obtain ⟨v, hv⟩ := d.rgt u
    refine ⟨v * z * (v : c.F)⁻¹, (hS _).2 fun w => ?_, by simp only [map_mul, map_inv, e1, hv]⟩
    simpa only [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using (hS z).1 hz (w * v)⟩
  intro z hz
  obtain ⟨y, hy⟩ := d.lft ⟨z, hz.1⟩
  obtain ⟨w, hw, e1⟩ := mem_normal_of_commutators_mem_of_homs_vanish_atEveryPrime hc ((S.map c.pr).comap q) ((hSc.isCompact.image c.pr_cont).isClosed.preimage d.cont)
    (fun r s => ⟨cm (gn α β r) (gn α β s), (hS _).2 fun w => ⟨kc w w.2 _ ⟨V.mul_mem (V.mul_mem (V.mul_mem (hgV r)
      (hgV s)) (V.inv_mem (hgV r))) (V.inv_mem (hgV s)), fun φ hφ =>
        (hφ.1.2 (⟨_, hgV r⟩ * ⟨_, hgV s⟩ * (⟨_, hgV r⟩ : V)⁻¹) (⟨_, hgV s⟩ : V)⁻¹).trans (by
          rw [hφ.1.2, hφ.1.2, hinv φ hφ, hinv φ hφ]; ring)⟩, hcm w w.2 r s⟩, by simp only [cm, map_mul, map_inv, h]⟩)
    y fun l hl hla => by
      obtain ⟨φ, h1, h2⟩ := mv_hom2_atEveryPrime d (fun u => padicIntToComplexPadic p (l u))
        ⟨⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (hl.comp continuous_subtype_val), fun u v => by
          show padicIntToComplexPadic p (l (u * v)) = padicIntToComplexPadic p (l u) + padicIntToComplexPadic p (l v)
          rw [hla]; exact map_add _ _ _⟩, fun r hr => by
          show padicIntToComplexPadic p (l r) = 0
          rw [additive_eq_zero_of_pr_eq_one_atEveryPrime c1 hc l hl hla r ((c1.pr_ker r).2 hr)]; exact map_zero _⟩
      have := h2 ⟨z, hz.1⟩ ⟨y, trivial⟩ hy.symm
      rw [hz.2 φ h1] at this
      exact SenOperatorRankOne.TorsionPointNormalForm.injective_rankOneBaseCp_iota p (this.symm.trans (map_zero _).symm)
  have h3 := hNS ((c.pr_ker (w⁻¹ * z)).1 (by rw [map_mul, map_inv, e1, hy, inv_mul_cancel]))
  have h4 := (hS z).1 ((S.mul_mem_cancel_left (S.inv_mem hw)).1 h3) 1
  simpa using h4.2

end

end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
