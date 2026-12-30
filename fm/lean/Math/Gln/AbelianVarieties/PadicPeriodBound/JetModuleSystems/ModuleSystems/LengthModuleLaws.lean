import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LengthModule
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NormalisedLength
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
section
variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] {M : FiniteLengthSystem.{0} R}
theorem res_inf {b a : M.Sub Unit} (h : b ≤ a) (x : M.Sub ι) : subquotientRestrict h ι (x ⊓ a.pow ι) = subquotientRestrict h ι x :=
  le_antisymm ((subquotientRestrict h ι).monotone inf_le_left) ((subquotientRestrict_le_iff h).2 (le_sup_of_le_left (le_inf le_rfl inf_le_right)))
theorem length_subquotientRestrict_sup {b a : M.Sub Unit} (h : b ≤ a) (x y : M.Sub ι) : lg (subquotientRestrict h ι x ⊔ subquotientRestrict h ι y) =
    lg (x ⊓ a.pow ι ⊔ y ⊓ a.pow ι ⊔ b.pow ι : M.Sub ι) - lg (b.pow ι : M.Sub ι) := by
  rw [← res_inf h x, ← res_inf h y, ← subquotientRestrict_sup h inf_le_right, length_subquotientRestrict, inf_eq_left.2 (sup_le inf_le_right inf_le_right)]
  linarith [length_modular₂ (x ⊓ a.pow ι ⊔ y ⊓ a.pow ι) (b.pow ι)]
variable (C : M.FChain)
theorem length_grMap_sup_eq_sum (x y : M.Sub ι) : lg (C.grMap ι x ⊔ C.grMap ι y) = ∑ i, lg (subquotientRestrict (C.step_le i) ι x ⊔ subquotientRestrict (C.step_le i) ι y) := by
  have a := C.length_grMap_inf x x
  have c := C.length_grMap_inf y y
  have e := Finset.sum_congr (rfl (a := Finset.univ)) fun i _ => length_modular₂ (subquotientRestrict (C.step_le i) ι x) (subquotientRestrict (C.step_le i) ι y)
  simp only [inf_idem, Finset.sum_add_distrib] at a c e
  linarith [C.length_grMap_inf x y, length_modular₂ (C.grMap ι x) (C.grMap ι y)]
theorem gr_rk (h : ∀ i, Pur (C.c i)) (θ : Matrix κ ι R) : (⊤ : C.gr.Sub ι).map θ = C.grMap κ ((⊤ : M.Sub ι).map θ) := by
  refine le_antisymm ((Sub.map_mono _ (C.degen.gr_top ι).ge).trans (C.map_grMap_le θ _)) ?_
  obtain ⟨φ, -, e⟩ := C.exists_piecesHom
  rw [← e, ← φ.app_top, ← φ.app_map]
  refine φ.mono ((piSub_le.2 fun i => ?_).trans ((piSub_map θ ⊤).trans_le (Sub.map_mono _ le_top)))
  rw [← res_inf, ← h, subquotientRestrict_map _ _ le_rfl]
  exact Sub.map_mono _ le_top
end
theorem gradedStatement_holds : LayerGroundStatement := by
  intro b R G _ _ S c n h
  let C : ∀ j, (S.M j).FChain := fun j => ⟨n j, fun i => c j i, fun _ _ l => (h j).1.1 l, (h j).1.2.1, (h j).1.2.2⟩
  choose α hα _ using fun j => (C j).exists_act ((S.a j).comap (S.familyStabilizer₂ c j).subtype) fun g i => g.2 i
  have m : ∀ j, (C j).gr.mass = 1 := fun j => (C j).degen.mass.trans (S.mass j)
  refine ⟨⟨UltrafilterModuleSystem.of b α m, ⟨fun j => (C j).grMap, fun j => (C j).degen.lengthGr, fun j _ _ _ _ θ => (C j).map_grMap_le θ, fun j ι _ g => hα j g ι,
    fun ι j => S.vm _ ((C j).grMap _) ((C j).degen.lengthGr _), fun _ => OrderIso.apply_symm_apply _ _⟩, fun j ι κ _ _ θ => ?_, fun j ι _ x y => ?_⟩⟩
  · exact (congrArg lg (gr_rk (C j) (fun i => (h j).2 i) θ)).trans (((C j).degen.lengthGr _ _).trans (S.rk_eq θ).symm)
  · refine (length_grMap_sup_eq_sum (C j) x y).trans ?_
    rw [PeriodBoundGradedLattices.jt, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => length_subquotientRestrict_sup _ x y
theorem pure_of_field {k : Type} [Field k] {M : FiniteLengthSystem.{0} k} (U : M.Sub Unit) : Pur U := fun ι κ _ _ θ => by
  refine le_antisymm (le_inf (Sub.map_mono _ le_top) (Sub.map_pow_le _ _)) ?_
  rintro _ ⟨⟨x, -, rfl⟩, h⟩
  obtain ⟨g, e, -⟩ := ginv θ
  exact ⟨_, Sub.map_pow_le g U ⟨_, h, rfl⟩, by rw [act_act, act_act, e]⟩
theorem limitLawsStatement_holds : LimitLawsStatement := by
  intro b F k _ _ W rp L m
  refine ⟨fun c => ?_, fun c j g a i => (m.mo j).inj ?_, fun ι ν z h => ?_, fun ι κ z z' Wd h h' t c' c l => ?_⟩
  · obtain ⟨g⟩ := gradedStatement_holds _ _ _ m.ms (m.chn c) (fun j => 2 * c.n j) fun j =>
      have k := isChain_filtrationChain ((W j).F (c.x j)) _ (c.pos j)
      ⟨⟨fun _ _ l => OrderHomClass.mono (m.mo j).up (k.1 l), (congrArg _ k.2.1).trans (m.mo j).up.map_top',
        (congrArg _ k.2.2).trans (m.mo j).up.map_bot'⟩, fun _ => pure_of_field _⟩
    refine ⟨g, fun ι x y => ?_⟩
    let r := um (L.U ι) (g.S'.U ι) (g.D.v ι)
    have e : ∀ x y, val (r.f x ⊔ r.f y) = val ((L.g c ι).f x ⊔ (L.g c ι).f y) := (L.U ι).surj.forall₂.2 fun x y => by
      rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
      refine tendsto_nhds_unique ((g.S'.U ι).tendsto_val _) ((L.tendsto_pair_law c ι x y).congr fun j => ?_)
      have p : ∀ i, m.e ((L.dsV ι j).f fun _ => PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i) = (m.chn c j i).pow _ := fun i =>
        (m.mo j).inj (((m.ε_e _).trans (L.lattice_directSum_eq _)).trans ((m.mo j).ε_pow _).symm)
      rw [Pi.sup_apply, g.S'.val_e, OrderIso.map_sup, g.D.e_v, g.D.e_v, g.jt]
      simp only [PeriodBoundGradedLattices.jt, m.val_e, OrderIso.map_sup, OrderIso.map_inf, p, Finset.mul_sum, mul_sub, val_eq_length]
    exact le_antisymm (dist_le_of_join r _ fun _ _ => (e _ _).le) (dist_le_of_join _ r fun _ _ => (e _ _).ge)
  · refine ((m.mo j).ε_act _ _ _).trans ?_
    rw [LevelwiseModuleStructure.chn, StableSubobjectModule.ε_up, rn, Hom.app_pow]
    refine congrArg _ ?_
    unfold PeriodBoundGradedLattices.chn; split_ifs
    exacts [Hom.app_top _, congrArg (Fil.step · _) a, Hom.app_bot _]
  · have e : (m.ms.ps fun j q => (L.dsV ι j).fil (FamT.toFil _ fun a => z j (a, q))) =
        fun j => (L.dsV (ι.mul ν) j).fil (FamT.toFil _ (z j)) := funext fun j => Fil.ext (funext fun c => L.ext' ((L.e_pi _).trans
      (((congrArg _ (funext fun q => L.lattice_directSum_eq fun a => (z j (a, q)).step c)).trans (Sub.ext fun v => by
        simp only [mem_piS, Gr.mem_subobjectDirectSum_iff]
        exact ⟨fun a p => a p.1.2 (p.1.1, p.2), fun a q p => a ((p.1, q), p.2)⟩)).trans (L.lattice_directSum_eq fun a => (z j a).step c).symm)))
    have u := L.ui h
    rw [← e] at u
    have p := UltrafilterModuleSystem.isDirectSum_lim_of_unifIntegrable (S := m.ms) u
    rw [e] at p
    exact p
  · obtain ⟨c₁, l₁, l₂⟩ := exists_between l
    let D := fun j => (L.dsV κ j).comp (Gr.diag κ.ι (fun j => (W j).M.Sub Unit) j)
    refine ⟨_, lim_le_cls _ (L.ui h) l₂, (cls_mono _ (y := fun j => (D j).f (⨆ w ∈ Wd j, rn w ((z j).step c₁))) (.of_forall fun j =>
      iSup₂_le fun p k => L.le_of ?_)).trans (le_trans ((L.U κ).cls_le_cls.2 (Metric.tendsto_nhds.2 fun ε p => ?_)) (cls_le_lim _ (L.ui h') c'))⟩
    · refine ((L.e_mp _ _).trans (congrArg _ ((L.e_rn _ _).trans ((congrArg _ (L.lattice_directSum_eq fun _ => (z j).step c₁)).trans (rename_directSum _ _))))).trans_le
        ((directSum_map_le fun _ _ _ => ?_).trans (L.lattice_directSum_eq fun _ => ⨆ w ∈ Wd j, rn w ((z j).step c₁)).ge)
      exact le_iSup₂ (f := fun w (_ : w ∈ Wd j) => rn w ((z j).step c₁)) p.1 k
    · refine (t c₁ (min (ε / 2) (c₁ - c')) (lt_min (half_pos p) (sub_pos.2 l₁))).mono fun j a => ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ValLat.rel_nonneg _ _)]
      refine ((ValLat.rel_map_le (D j).f.monotone (D j).hv _ ((z' j).step c')).trans ((ValLat.rel_anti_right _ ((z' j).anti ?_)).trans a)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self p))
      linarith [min_le_right (ε / 2) (c₁ - c')]

end JetModuleSystems
