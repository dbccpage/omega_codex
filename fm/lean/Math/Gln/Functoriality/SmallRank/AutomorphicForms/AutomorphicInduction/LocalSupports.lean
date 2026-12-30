import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.da
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
lemma riso_of_cl_eq {x : WeilDeligneTheory.Pt} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (h : cl ρ = cl ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  let ⟨e, k⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 h; open LocalHarmonicAnalysis.LinkedSegments AutomorphicRepresentationsGL AutomorphicRepresentationsGL.ZelevinskyClassification LocalHarmonicAnalysis LocalHarmonicAnalysis.DescendingProductExponents in tr (sy (reidx_perm_iso e ρ)) k
lemma cU_symm_eq_cN_of_split {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} {e : (ptV K v).K ≃+* (ptV K' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (χ : BaseChangeAndInduction.Chr (ptV K v)) : BaseChangeAndInduction.cU e.symm χ = BaseChangeAndInduction.cN h w χ := by
  have hv := BaseChangeAndInduction.placeUnder_eq_of_splE hs
  subst hv
  refine MonoidHom.ext fun b => congrArg χ (Units.ext ?_)
  refine Eq.trans ?_ (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (BaseChangeAndInduction.pointUnder_le h w) b).symm
  rw [WeilDeligneTheory.F.localNorm_eq₂ (x := BaseChangeAndInduction.ptU h w) (y := ptV K' w) h hs]
  let _ := e.toRingHom.toAlgebra
  have hb : Function.Bijective (algebraMap (ptV K (und h w)).K (ptV K' w).K) := e.bijective
  have f1 : Module.finrank (ptV K (und h w)).K (ptV K' w).K = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hb).toLinearEquiv.finrank_eq, Module.finrank_self]
  have tb : Algebra.norm (ptV K (und h w)).K (e (e.symm b)) = e.symm b := by
    rw [show ∀ b, e b = algebraMap _ _ b from fun _ => rfl, Algebra.norm_algebraMap, f1, pow_one]
  rw [e.apply_symm_apply] at tb
  exact tb.symm
lemma sph_pull {x y : WeilDeligneTheory.Pt} {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)}
    {ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) y.v)} (e : cl ρ' = pull c.toRingHom (cl ρ)) (s : ρ.Sph) : ρ'.Sph := by
  rw [BaseChangeAndInduction.pull_cl] at e
  obtain ⟨f, hf⟩ := riso_of_cl_eq e.symm
  obtain ⟨y, y0, hy⟩ := s
  exact ⟨f y, fun z => y0 (f.map_eq_zero_iff.1 z), fun k hk => (hf k y).symm.trans (congrArg f (hy _ (h.map_mem_integralGL_iff₃.2 hk)))⟩
lemma isobaricConj_local_support (S : Sp) (τ : K ≃+* K) {u v : AutomorphicTensorProduct.Pl K} (h : AutomorphicTensorProduct.below τ.toRingHom v = u) :
    ∃ e, IsSplitCompletionIso τ.toRingHom u v e ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ (∀ π : AutomorphicTensorProduct.CF K, localComponentClass (π.f.cj τ) u = pull e.toRingHom (localComponentClass π.f v)) ∧
      ∀ X : Isob K, isobaricSupport (cjI τ X) u = (isobaricSupport X v).map (pull e.toRingHom) ∧ (SphI X v → SphI (cjI τ X) u) := by
  subst h
  have G := fun π : AutomorphicTensorProduct.CF K => (S.glob K _ π.f v π.2).2.2.2.2.2.2.2.2.1 τ
  obtain ⟨e, he⟩ := ((S.glob K _ (Hecke.one K).cusp v one_pos).2.2.2.2.2.2.2.2.1 τ).1
  have t := BaseChangeAndInduction.splE_aut he
  refine ⟨e, he, t, fun π => (G π).2 _ e he, fun X => ⟨?_, fun s π m => ?_⟩⟩
  · rw [isobaricSupport, cjI, isobaricSupport, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun π _ => by
      rw [← BaseChangeAndInduction.supp_pull t (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)]; exact congrArg supp ((G π).2 _ e he)
  · obtain ⟨π', m', rfl⟩ := Multiset.mem_map.1 m
    exact sph_pull (x := ptV K v) (y := ptV K _) t ((G π').2 _ e he) (s π' m')
theorem support_baseChange_tower_determined (S : Sp) (t : FieldTower₃ K K') (h : K ≤ K') (w : AutomorphicTensorProduct.Pl K') : ∀ v, und h w = v →
    ∃ F : Cl (ptV K v) → Multiset (Cl (ptV K' w)),
      (∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → isobaricSupport A' w = (isobaricSupport A v).bind F) ∧
      ∀ c, Cu c → BaseChangeAndInduction.AllCuspidal (F c) ∧ ∀ χ : BaseChangeAndInduction.Chr (ptV K v), Continuous χ →
        F (tw χ c) = (F c).map (tw (BaseChangeAndInduction.cN h w χ)) := by
  refine fieldTower_induction_bottom (Q := fun a _ h => ∀ v, und h w = v → ∃ F : Cl (ptV a v) → Multiset (Cl (ptV K' w)),
      (∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → isobaricSupport A' w = (isobaricSupport A v).bind F) ∧
      ∀ c, Cu c → BaseChangeAndInduction.AllCuspidal (F c) ∧ ∀ χ : BaseChangeAndInduction.Chr (ptV a v), Continuous χ → F (tw χ c) = (F c).map (tw (BaseChangeAndInduction.cN h w χ)))
    (fun v e => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih v e => ?_) t h
  · rw [BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅] at e
    subst e
    refine ⟨fun c => {c}, fun A A' u u' b => by
      rw [weakBaseChange_unique₃ S u' u b (weakBaseChange_refl _ _)]; exact (Multiset.map_id _).symm.trans (Multiset.bind_singleton _ id).symm, fun c hc =>
      ⟨fun _ m => Multiset.mem_singleton.1 m ▸ hc, fun χ _ => by rw [BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl]; rfl⟩⟩
  · obtain ⟨F, f1, f2⟩ := ih _ rfl
    have e' : und C.le (und h w) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂]; exact e
    have key : ∃ F' : Cl (ptV a v) → Multiset (Cl (ptV a' (und h w))),
        (∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' _ = (isobaricSupport A v).bind F') ∧
        ∀ c, Cu c → BaseChangeAndInduction.AllCuspidal (F' c) ∧ ∀ χ : BaseChangeAndInduction.Chr (ptV a v), Continuous χ →
          F' (tw χ c) = (F' c).map (tw (BaseChangeAndInduction.cN C.le _ χ)) := by
      by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
      · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C st.2.2.1 e' sp
        have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C st.2.2.1 e' sp)).symm
        refine ⟨fun c => {pull ε.symm.toRingHom c}, fun A A' uA uA' b => ?_, fun c hc =>
          ⟨by simpa [BaseChangeAndInduction.AllCuspidal] using BaseChangeAndInduction.cuspidal_pull_class tp hc, fun χ _ => ?_⟩⟩
        · rw [((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b).1 v _ ε hε, Multiset.bind_singleton]
        · beta_reduce
          rw [BaseChangeAndInduction.tw_pull, Multiset.map_singleton, cU_symm_eq_cN_of_split hε]
      · obtain ⟨w', hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C st.2.2.1 v).1 sp
        obtain rfl : und h w = w' := Finset.mem_singleton.1 (hw ▸ BaseChangeAndInduction.mem_placesOver₆.2 e')
        obtain ⟨B, b1, b2, -⟩ := S.locBC a a' d s σ η C st.2.2.1 u u' v _ hw
        exact ⟨B, b1, fun c hc => ⟨(b2 c hc).1, (b2 c hc).2.2⟩⟩
    obtain ⟨F', g1, g2⟩ := key
    refine ⟨fun c => (F' c).bind F, fun A A'' uA uA'' b => ?_, fun c hc => ⟨fun x hx => ?_, fun χ hχ => ?_⟩⟩
    · obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
      obtain ⟨A₃, u₃, b₃⟩ := exists_weakBaseChange_of_fieldTower S t h A' uA'
      rw [weakBaseChange_unique₃ S uA'' u₃ b (weakBaseChange_trans S b' b₃), f1 _ _ uA' u₃ b₃, g1 _ _ uA uA' b', Multiset.bind_assoc]
    · obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hx
      exact (f2 y ((g2 c hc).1 y hy)).1 x hx
    · beta_reduce
      rw [(g2 c hc).2 χ hχ, Multiset.bind_map, Multiset.map_bind, BaseChangeAndInduction.characterCompNorm_trans _ _ _ e']
      exact Multiset.bind_congr fun y hy => (f2 y ((g2 c hc).1 y hy)).2 _ (BaseChangeAndInduction.continuous_compNorm e' hχ)
theorem support_baseChange_tower_of_split (S : Sp) (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) : loc K P ≤ Gal K' →
    ∃ e : (ptV K (pt K P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → isobaricSupport A' _ = (isobaricSupport A _).map (pull e.symm.toRingHom) := by
  refine fieldTower_induction_bottom (Q := fun a _ h => loc a P ≤ Gal K' →
    ∃ e : (ptV a (pt a P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → isobaricSupport A' _ = (isobaricSupport A _).map (pull e.symm.toRingHom))
    (fun _ => ⟨RingEquiv.refl _, ⟨fun _ => rfl, rfl⟩, fun A A' u u' b => ?_⟩)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih l => ?_) t h
  · rw [weakBaseChange_unique₃ S u' u b (weakBaseChange_refl _ _)]
    exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun c _ => (BaseChangeAndInduction.pull_id c).symm)
  · obtain ⟨e, te, f⟩ := ih ((inf_le_inf_left _ (Gal_anti C.le)).trans l)
    have sp : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v := (ke.splitIn_iff a a' P hP C.le).2 fun g hg x hx => by
      have := nor_of_step st g hg _ (Gal_anti h (l (x := g⁻¹ * x * g) ?_))
      · simpa [mul_assoc] using this
      · exact Subgroup.mem_inf.2 ⟨mem_Dec_smul.1 hx.1, mul_mem (mul_mem (inv_mem hg) hx.2) hg⟩
    have e' := ka.under_place_point C.le P hP
    obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C st.2.2.1 e' sp
    have tp := BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C st.2.2.1 e' sp)
    refine ⟨ε.trans e, ⟨fun x => (te.nrm _).trans (tp.nrm x), tp.q.trans te.q⟩, fun A A'' uA uA'' b => ?_⟩
    obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := exists_weakBaseChange_of_fieldTower S t h A' uA'
    rw [weakBaseChange_unique₃ S uA'' u₃ b (weakBaseChange_trans S b' b₃), f _ _ uA' u₃ b₃,
      ((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b').1 _ _ ε hε, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => BaseChangeAndInduction.pull_pull _ _ c
end PolarisedDeformation.da
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K']

structure IsLocalBaseChangeMap₂ (h : K ≤ K') (v : AutomorphicTensorProduct.Pl K) (w : AutomorphicTensorProduct.Pl K') (F : Cl (ptV K v) → Multiset (Cl (ptV K' w))) : Prop where
  sup : ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → isobaricSupport A' w = (isobaricSupport A v).bind F
  cuspCondition₂ : ∀ c, Cu c → BaseChangeAndInduction.AllCuspidal (F c)
  rk : ∀ c, Cu c → BaseChangeAndInduction.rk (F c) = dm c
  tw : ∀ c, Cu c → ∀ χ : BaseChangeAndInduction.Chr (ptV K v), Continuous χ → F (tw χ c) = (F c).map (tw (BaseChangeAndInduction.cN h w χ))
  un : ∀ c, Cu c → (∀ u, ‖(cc c u : ℂ)‖ = 1) → ∀ b ∈ F c, ∀ u, ‖(cc b u : ℂ)‖ = 1
  ch : ∀ χ : BaseChangeAndInduction.Chr (ptV K v), Continuous χ → F (ch χ) = {ch (BaseChangeAndInduction.cN h w χ)}

theorem rk_bind {x y : WeilDeligneTheory.Pt} {S : Multiset (Cl x)} {F : Cl x → Multiset (Cl y)} (hS : BaseChangeAndInduction.AllCuspidal S)
    (hF : ∀ c, Cu c → BaseChangeAndInduction.rk (F c) = dm c) : BaseChangeAndInduction.rk (S.bind F) = BaseChangeAndInduction.rk S := by
  induction S using Multiset.induction_on with
  | empty => simp [BaseChangeAndInduction.rk]
  | cons a S ih =>
    have := ih fun c m => hS c (Multiset.mem_cons_of_mem m)
    simp only [BaseChangeAndInduction.rk, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons] at this ⊢
    rw [this, ← BaseChangeAndInduction.rk, hF a (hS a (Multiset.mem_cons_self _ _))]

theorem exists_localBaseChange_tower (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') (h : K ≤ K') (w : AutomorphicTensorProduct.Pl K') :
    ∀ v, und h w = v → ∃ F, IsLocalBaseChangeMap₂ h v w F := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => ∀ v, und h w = v → ∃ F, IsLocalBaseChangeMap₂ h v w F)
    (fun v e => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih v e => ?_) t h
  · rw [BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅] at e
    subst e
    exact ⟨fun c => {c}, ⟨fun A A' u u' b => by rw [da.weakBaseChange_unique₃ S u' u b (da.weakBaseChange_refl _ _), Multiset.bind_singleton, Multiset.map_id'],
      fun c hc _ m => Multiset.mem_singleton.1 m ▸ hc, fun c hc => by simp [BaseChangeAndInduction.rk],
      fun c _ χ _ => by rw [BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl]; rfl, fun c _ hu b m => Multiset.mem_singleton.1 m ▸ hu,
      fun χ _ => by rw [BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl]⟩⟩
  · obtain ⟨F, f⟩ := ih _ rfl
    have e' : und C.le (und h w) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂]; exact e
    have key : ∃ F' : Cl (ptV a v) → Multiset (Cl (ptV a' (und h w))), IsLocalBaseChangeMap₂ C.le v (und h w) F' := by
      by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
      · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C st.2.2.1 e' sp
        have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C st.2.2.1 e' sp)).symm
        refine ⟨fun c => {pull ε.symm.toRingHom c}, ⟨fun A A' uA uA' b => ?_,
          fun c hc => by simpa [BaseChangeAndInduction.AllCuspidal] using BaseChangeAndInduction.cuspidal_pull_class tp hc, fun c hc => by simpa [BaseChangeAndInduction.rk] using BaseChangeAndInduction.rank_pull_class tp c,
          fun c hc χ _ => ?_, fun c hc hu b m => ?_, fun χ _ => ?_⟩⟩
        · rw [((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b).1 v _ ε hε, Multiset.bind_singleton]
        · beta_reduce
          rw [BaseChangeAndInduction.tw_pull, Multiset.map_singleton, da.cU_symm_eq_cN_of_split hε]
        · rw [Multiset.mem_singleton.1 m, BaseChangeAndInduction.cc_pull tp hc.pos]
          exact fun u => hu _
        · beta_reduce
          rw [BaseChangeAndInduction.pull_character_class, da.cU_symm_eq_cN_of_split hε]
      · obtain ⟨w', hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C st.2.2.1 v).1 sp
        obtain rfl : und h w = w' := Finset.mem_singleton.1 (hw ▸ BaseChangeAndInduction.mem_placesOver₆.2 e')
        obtain ⟨B, b1, b2, -, b4, b5⟩ := B2 a a' d s σ η C st.2.2.1 u u' v _ hw
        exact ⟨B, ⟨b1, fun c hc => (b2 c hc).1, fun c hc => (b2 c hc).2.1, fun c hc => (b2 c hc).2.2,
          fun c hc => (b5 c hc).1, b4⟩⟩
    obtain ⟨F', g⟩ := key
    refine ⟨fun c => (F' c).bind F, ⟨fun A A'' uA uA'' b => ?_, fun c hc x hx => ?_, fun c hc => ?_,
      fun c hc χ hχ => ?_, fun c hc hu b m => ?_, fun χ hχ => ?_⟩⟩
    · obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
      obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A' uA'
      rw [da.weakBaseChange_unique₃ S uA'' u₃ b (da.weakBaseChange_trans S b' b₃), f.sup _ _ uA' u₃ b₃, g.sup _ _ uA uA' b',
        Multiset.bind_assoc]
    · obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hx
      exact f.cuspCondition₂ y (g.cuspCondition₂ c hc y hy) x hx
    · rw [rk_bind (g.cuspCondition₂ c hc) f.rk, g.rk c hc]
    · beta_reduce
      rw [g.tw c hc χ hχ, Multiset.bind_map, Multiset.map_bind, BaseChangeAndInduction.characterCompNorm_trans _ _ _ e']
      exact Multiset.bind_congr fun y hy => f.tw y (g.cuspCondition₂ c hc y hy) _ (BaseChangeAndInduction.continuous_compNorm e' hχ)
    · obtain ⟨y, hy, hb⟩ := Multiset.mem_bind.1 m
      exact f.un y (g.cuspCondition₂ c hc y hy) (g.un c hc hu y hy) b hb
    · beta_reduce
      rw [g.ch χ hχ, Multiset.singleton_bind, f.ch _ (BaseChangeAndInduction.continuous_compNorm e' hχ), BaseChangeAndInduction.characterCompNorm_trans _ _ _ e']

end PolarisedDeformation.kb2
end
end
