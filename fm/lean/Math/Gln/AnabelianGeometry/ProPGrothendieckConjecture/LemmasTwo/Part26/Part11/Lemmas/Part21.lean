import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension Function Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
attribute [local instance] normal_sInf_pcS
theorem proPQuotientStatement_holds : ProPQuotientStatement := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b hp xt hg pa o m
  obtain ⟨κa, k1, k2⟩ := k_act xt
  have kc : ∀ e, Continuous (κa e) := fun e => k2.comp (continuous_const.prodMk continuous_id)
  have nM : ((sInf (pcS p P)).map j).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    exact ⟨κa e x, mulAut_apply_mem_sInf_pcS (κa e) (kc e) hx, k1 e x⟩⟩
  have cM : IsClosed (((sInf (pcS p P)).map j : Subgroup E) : Set E) := by
    rw [Subgroup.coe_map]
    exact (isClosed_sInf_pcS.isCompact.image xt.1).isClosed
  have pQ : Pf (P ⧸ sInf (pcS p P)) := SO.V.profinite_quo _ isClosed_sInf_pcS
  have pE : Pf (E ⧸ (sInf (pcS p P)).map j) := SO.V.profinite_quo _ cM
  let r : P →* P ⧸ sInf (pcS p P) := QuotientGroup.mk' _
  let φ : E →* E ⧸ (sInf (pcS p P)).map j := QuotientGroup.mk' _
  let jq : P ⧸ sInf (pcS p P) →* E ⧸ (sInf (pcS p P)).map j := QuotientGroup.map _ _ j fun x hx => ⟨x, hx, rfl⟩
  have jqc : Continuous jq := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_quot_mk.comp xt.1)
  have jqi : Injective jq := (injective_iff_map_eq_one jq).2 fun y hy => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, hn, e⟩ := (QuotientGroup.eq_one_iff (j x)).1 hy
    exact (QuotientGroup.eq_one_iff x).2 (xt.2.1 e ▸ hn)
  let πq : E ⧸ (sInf (pcS p P)).map j →* (κ ≃ₐ[K] κ) := QuotientGroup.lift _ π (by
    rintro _ ⟨x, -, rfl⟩
    exact xt.2.2.2.2.ge ⟨x, rfl⟩)
  have πqc : Continuous πq := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 xt.2.2.1
  have sf := sf_quotient_sInf_pcS (isProPSurfaceGroup_of_presentation pa hg p)
  let S : CuspidalExtension.ProPSurfaceGroup p g 0 (P ⧸ sInf (pcS p P)) :=
    { a := r ∘ a
      b := r ∘ b
      c := fun i => i.elim0
      pro := index_eq_prime_pow_quotient_sInf_pcS
      one := by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one]
        exact sf.2.1
      univ := fun D _ _ hD u v w hr => by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one] at hr
        obtain ⟨t, ⟨t1, t2, t3⟩, tu⟩ := sf.2.2 D hD u v hr
        exact ⟨t, ⟨t1, congrFun t2, congrFun t3, fun i => i.elim0⟩, fun t' h => tu t' ⟨h.1, funext h.2.1, funext h.2.2.1⟩⟩ }
  let X : Mx (cy p K κ) g 0 (P ⧸ sInf (pcS p P)) (E ⧸ (sInf (pcS p P)).map j) :=
    { S := S
      j := ⟨jq, jqc⟩
      π := ⟨πq, πqc⟩
      inj := jqi
      surj := fun s => by
        obtain ⟨e, rfl⟩ := xt.2.2.2.1 s
        exact ⟨φ e, rfl⟩
      ex := fun e' => by
        obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e'
        constructor
        · intro h
          obtain ⟨x, rfl⟩ := xt.2.2.2.2.le (show π e = 1 from h)
          exact ⟨r x, rfl⟩
        · rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
          rw [← hy]
          exact xt.2.2.2.2.ge ⟨x, rfl⟩
      mark := fun e' σ hσ => ⟨fun i => i.elim0, fun l m _ _ => by
        obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e'
        have hs : ∀ x, σ (r x) = r (κa e x) := fun x => jqi (by
          refine (hσ (r x)).trans ?_
          show φ e * φ (j x) * (φ e)⁻¹ = φ (j (κa e x))
          rw [k1, map_mul, map_mul, map_inv])
        have h := o e (κa e) (k1 e) (l.toMonoidHom.comp r) (m.toMonoidHom.comp r) (l.continuous_toFun.comp continuous_quot_mk) (m.continuous_toFun.comp continuous_quot_mk)
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
        show toAdd (l (σ (r (a i)))) * toAdd (m (σ (r (b i)))) - toAdd (l (σ (r (b i)))) * toAdd (m (σ (r (a i)))) = _
        rw [hs, hs]
        rfl⟩ }
  exact ⟨P ⧸ sInf (pcS p P), E ⧸ (sInf (pcS p P)).map j, inferInstance, inferInstance, pQ, inferInstance, inferInstance, pE, X, r, φ, proP_quotient_universal, continuous_quot_mk, QuotientGroup.mk_surjective,
    fun _ => rfl, fun _ => rfl, lx_of_lm_proP_quotient xt X r continuous_quot_mk QuotientGroup.mk_surjective (fun x => QuotientGroup.eq_one_iff x) φ continuous_quot_mk QuotientGroup.mk_surjective (fun _ => rfl) (fun _ => rfl) m⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
