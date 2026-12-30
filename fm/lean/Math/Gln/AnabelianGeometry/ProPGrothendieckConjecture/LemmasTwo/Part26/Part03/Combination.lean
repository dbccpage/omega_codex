import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
section
variable {K κ P E E' E'' : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group E''] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {j' : P →* E'} {π' : E' →* (κ ≃ₐ[K] κ)}
  {j'' : P →* E''} {π'' : E'' →* (κ ≃ₐ[K] κ)} {N : Subgroup P} [n : N.Normal]
omit [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace E'] in
theorem ou_symm (h : CarriesOuterActionModulo j π j' π' id N) : CarriesOuterActionModulo j' π' j π id N := fun e' e o => (h e e' o.symm).elim fun q u => ⟨q⁻¹, fun y z' z a b => by simpa [mul_assoc] using n.1 _ (inv_mem (u y z z' b a)) q⁻¹⟩
omit [TopologicalSpace E] in
theorem carriesOuterActionModulo_trans (x : IsGaloisExtensionByGroup j' π') {α : P ≃* P} (s : ∀ y ∈ N, α y ∈ N) (h : CarriesOuterActionModulo j π j' π' id N) (k : CarriesOuterActionModulo j' π' j'' π'' α N) : CarriesOuterActionModulo j π j'' π'' α N := fun e e'' o => by
  obtain ⟨e', a⟩ := x.2.2.2.1 (π e)
  obtain ⟨q, u⟩ := h e e' a.symm
  obtain ⟨q', v⟩ := k e' e'' (a.trans o)
  refine ⟨q' * α q, fun y z z'' b c => ?_⟩
  obtain ⟨z', d⟩ := x.2.2.2.2.le (π'.normal_ker.1 _ (x.2.2.2.2.ge ⟨y, rfl⟩) e')
  simpa [mul_assoc] using mul_mem (n.1 _ (s _ (u y z z' b d)) q') (v y z' z'' d c)
omit n in
theorem normal_map_proPKernel {p : ℕ} [Fact p.Prime] [CompactSpace P] [IsTopologicalGroup E] [T2Space E] (x : IsGaloisExtensionByGroup j π) : ((ProPQuotientKernel p ⊤).map j).Normal := ⟨by
  rintro _ ⟨y, m, rfl⟩ e
  obtain ⟨c, u⟩ := ProPGrothendieck.SurfaceActionWeightCriterion.exists_mulAut_conj_of_normal_range j x.2.1 (x.2.2.2.2 ▸ π.normal_ker)
  exact ⟨_, ProPGrothendieck.MotivicMarkedExtensions.T1.B.map_mem_kn_of_continuous (c e).toMonoidHom ((x.1.isClosedEmbedding x.2.1).isInducing.continuous_iff.2 (((continuous_const.mul x.1).mul continuous_const).congr fun q => (u e q).symm)) (fun _ => id) y m, u e y⟩⟩
omit n in
theorem c1_cl {p : ℕ} [Fact p.Prime] [IsTopologicalGroup P] : IsClosed (ProPQuotientKernel p (⊤ : Subgroup P) : Set P) := by
  rw [ProPQuotientKernel, Subgroup.coe_map]
  refine isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [Subgroup.coe_sInf]
  exact isClosed_biInter fun O h => O.isClosed_of_isOpen h.1
end
def CombinedAuxiliaryStatement : Prop := ForallGaloisExtensionData fun p _ _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => IsSubPadic p K
theorem c1_of (sp : CombinedAuxiliaryStatement) (t0 : T0) (sq : CenterlessWithSurfaceGroupLayers) (ly : PrimeToPLayers) (mo : ModelProfiniteGroup) (ce : OpenPartToGaloisGroup) (fg : FirstProLGroupStatement) (is : TwoCurvesOneProLGroup) (lm : ProLGroupLimitStatement) (gm : SecondProLGroupStatement) : C1 := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x g inf
  have nr : ∀ {O : Subgroup P}, IsOpenCharacteristicSubgroup O → O.Normal := fun o => ⟨fun y m g => o.2 (MulAut.conj g) (show Continuous fun z => g * z * g⁻¹ by fun_prop) y m⟩
  have k : ∀ p, GoodReductionMotivicAtP j π g p → g + 2 < p → p.Prime ∧ ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : MeasureValuedCocycles.Pf F) (i : P →* F) (ϖ : F →* (κ ≃ₐ[K] κ)), IsGaloisExtensionByGroup i ϖ ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} i ϖ ∧ ∀ O, IsOpenCharacteristicSubgroup O → ¬ p ∣ O.index → CarriesOuterActionModulo j π i ϖ id O := by
    rintro p ⟨hp, Ω, _, _, _, M, h, ι, gn, mc, lo, gv, mt⟩ l
    have A : ∀ {R}, ForallGaloisExtensionData R → R p g K κ Ω P E M ι h j π := fun H => H p g Ω P M h (by omega) gn mc K κ E ι j π x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lo
    obtain ⟨a, b, sf⟩ := (sq p g Ω P M h (by omega) gn mc).2 ⊤ p hp.1
    have g1 : ¬ p ∣ g - 1 := Nat.not_dvd_of_pos_of_lt (show 1 ≤ g - 1 by simpa using sf.1) (by omega)
    have e : (MaxProPUnramifiedKernel M ∅ p).map (j.comp h) = (ProPQuotientKernel p ⊤).map j := by rw [← Subgroup.map_map, T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc]
    have := normal_map_proPKernel (p := p) x
    have : IsClosed (((ProPQuotientKernel p ⊤).map j : Subgroup E) : Set E) := ((c1_cl (p := p)).isCompact.image x.1).isClosed
    have u := (QuotientGroup.ker_mk' _).trans e.symm
    have s := QuotientGroup.mk'_surjective ((ProPQuotientKernel p ⊤).map j)
    let π' := QuotientGroup.lift _ π ((Subgroup.map_le_range j (ProPQuotientKernel p ⊤)).trans x.2.2.2.2.ge)
    obtain ⟨F, _, _, _, i, ϖ, y, m, w, o⟩ := A mo _ _ π' continuous_quotient_mk' s u rfl (A t0 _ _ π' continuous_quotient_mk' s u rfl g1 gv mt)
    exact ⟨hp.1, F, _, _, ‹_›, i, ϖ, y, m, fun O cr n e e' q => (A ce F i ϖ O y cr w (A ly g1 gv mt O cr n) o e e' q).imp fun _ v a b c d f => Subgroup.map_subtype_le _ (v a b c d f)⟩
  obtain ⟨l, ⟨hl, Ω, _, _, _, M, h, ι, gn, mc, lo, -⟩, l2⟩ := inf.exists_gt (g + 2)
  have f := fg l g Ω P M h (by omega) gn mc
  obtain ⟨p, m, lp⟩ := inf.exists_gt l
  obtain ⟨hp, F, _, _, _, i, ϖ, y, G, o⟩ := k p m (by omega)
  refine ⟨p, hp, ((lm K κ P E j π x F i ϖ y f).2 fun O cr => ?_).elim fun α a => gm K κ P E j π x F i ϖ y α p (sq l g Ω P M h (by omega) gn mc).1 a G⟩
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨q, m', lq⟩ := inf.exists_gt (l + O.index)
  obtain ⟨hq, F', _, _, _, i', ϖ', y', G', o'⟩ := k q m' (by omega)
  have := nr cr
  refine (is K κ P F' i' ϖ' y' F i ϖ y l q p (by omega) (sp l g Ω P M h (by omega) gn mc K κ E ι j π x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lo) (fun c => ?_) G' G ((lm K κ P F' i' ϖ' y' F i ϖ y f).1 l fun U u ⟨n, e⟩ => ?_)).imp fun α a =>
    carriesOuterActionModulo_trans y' (α := α.toMulEquiv) (cr.2 _ α.continuous) (o' O cr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by omega))) fun e e' w => (a e e' w).imp fun _ v a b c d f => bot_le (a := O) (v a b c d f)
  · obtain ⟨a, b, n⟩ := mc.2.2.2.2.1
    rw [ProPGrothendieck.proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hl.1, ← Subgroup.comap_map_eq_self (f := h) (H := MaxProPUnramifiedKernel M ∅ l) (mc.2.2.2.1.trans_le (sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩)), ← T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc] at n
    exact n (c (by simp only [map_mul, map_inv]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (h a)) (Subgroup.mem_top (h b))))
  have := nr u
  have d : ∀ r : ℕ, r.Prime → l < r → ¬ r ∣ U.index := fun r a b c => b.not_ge (Nat.le_of_dvd hl.1.pos (a.dvd_of_dvd_pow (e ▸ c)))
  exact carriesOuterActionModulo_trans x (α := .refl P) (fun _ => id) (ou_symm (o' U u (d q hq (by omega)))) (o U u (d p hp lp))
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
