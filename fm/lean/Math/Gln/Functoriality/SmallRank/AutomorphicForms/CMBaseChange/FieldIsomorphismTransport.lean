import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K L : Fld} [NumberField K] [NumberField L] {n : ℕ}
def cuspTransport (σ : K ≃+* L) (π : Cusp L (Fin n)) : Cusp K (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
theorem isConj_cuspTransport (σ : K ≃+* L) (π : Cusp L (Fin n)) : IsConj σ (cuspTransport σ π) π := (isConj_iff σ).2 rfl
theorem cuspTransport_val (σ : K ≃+* L) (π : Cusp L (Fin n)) : (cuspTransport σ π).1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) :=
  (isConj_iff σ).1 (isConj_cuspTransport σ π)
theorem cuspTransport_unitary (σ : K ≃+* L) {π : Cusp L (Fin n)} (h : π.Unitary) : (cuspTransport σ π).Unitary :=
  h.imp fun s h => ⟨h.1, fun φ hφ t g => by
    rw [cuspTransport_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, h.2 ψ hψ]⟩
theorem localClass_cuspTransport (σ : K ≃+* L) (π : Cusp L (Fin n)) {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K}
    (he : IsSplitCompletionIso σ.toRingHom u v e) : localComponentClass (cuspTransport σ π) u = pull e.toRingHom (localComponentClass π v) := by
  have ho := BaseChangeAndInduction.CuspFormLocalComponents₂.liesOver_of_continuous_extension he
  obtain ⟨c, hc, hc', hl⟩ := LocalCoefficients.locConj K L σ n (cuspTransport σ π) π u v (isConj_cuspTransport σ π) fun a => by
    rw [← Ideal.mem_comap]; exact (congrArg (a ∈ ·) ho).to_iff.symm
  have : c.toRingHom = e.toRingHom := WeilDeligneTheory.F.Ex.uniq (c := σ.toRingHom) (f := c.toRingHom) ⟨hc.continuous, fun a => hc' a⟩ he
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ u hl]
  rw [this]; exact (BaseChangeAndInduction.CuspFormLocalComponents₂.pull_cl (x := ptV L v) (y := ptV K u) e.toRingHom (π.loc v)).symm
theorem over_of_splE {σ : K ≃+* L} {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K}
    (he : IsSplitCompletionIso σ.toRingHom u v e) : AutomorphicRepresentationsGL.Over σ u v := fun a => by
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.liesOver_of_continuous_extension he]; exact Iff.rfl
theorem TP_of_splE {σ : K ≃+* L} {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K}
    (he : IsSplitCompletionIso σ.toRingHom u v e) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e :=
  of_splE he (over_of_splE he).residue_card_eq_of_over.symm
theorem splE_symm_ringEquiv {σ : K ≃+* L} {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K}
    (he : IsSplitCompletionIso σ.toRingHom u v e) : IsSplitCompletionIso σ.symm.toRingHom v u e.symm := by
  refine ⟨(TP_of_splE he).symm.cont, fun a => ?_⟩
  show e.symm (algebraMap L (v.adicCompletion L) a) = algebraMap K (u.adicCompletion K) (σ.symm a)
  apply e.injective
  have h1 : e (algebraMap K (u.adicCompletion K) (σ.symm a)) = algebraMap L (v.adicCompletion L) (σ (σ.symm a)) :=
    he.2 (σ.symm a)
  exact (e.apply_symm_apply _).trans ((h1.trans (congrArg _ (σ.apply_symm_apply a))).symm)
theorem exists_splE_below (σ : K ≃+* L) (w : AutomorphicTensorProduct.Pl L) : ∃ e, IsSplitCompletionIso σ.toRingHom (below σ.toRingHom w) w e := by
  have hb : below σ.toRingHom w = plE σ w := below_eq.2 rfl
  rw [hb]
  exact ⟨show (ptV K (plE σ w)).K ≃+* (ptV L w).K from completionTransportEquiv σ w, continuous_completionTransportEquiv w, fun a => completionTransportEquiv_toV w a⟩
theorem additiveChar_apply_of_splE {σ : K ≃+* L} {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K}
    (hs : IsSplitCompletionIso σ.toRingHom u v e) (b : (ptV K u).K) : ψv v (e b) = ψv u b := by
  have hu : below σ.toRingHom v = u := below_of_ex hs
  have ps : WeilDeligneTheory.F.Std (K := L) (v := v) (ψv v) := WeilDeligneTheory.F.psi_std (ptV L v)
  have std : WeilDeligneTheory.F.Std (K := K) (v := u) ((ψv v).compAddMonoidHom e.toAddMonoidHom) := by
    refine ⟨fun y hy => ?_, fun a ha => ?_⟩
    · show ψv v (e y) = 1
      exact ps.1 _ ((le_of_eq (valuation_isSplitCompletionIso hs y)).trans hy)
    · show ψv v (e (algebraMap K (u.adicCompletion K) a)) = _
      have h2 : e (algebraMap K (u.adicCompletion K) a) = algebraMap L (v.adicCompletion L) (σ a) := hs.2 a
      rw [h2]
      refine (ps.2 (σ a) fun w hw => ?_).trans ?_
      · rw [(over_placeTransport σ w).val a]
        exact ha _ fun e' => hw ((plE σ).injective (by rw [e', (over_of_splE hs).eq]))
      · simp only [WeilDeligneTheory.F.eT, AddChar.coe_mk]
        rw [show σ a = σ.toRatAlgEquiv a from rfl, Algebra.trace_eq_of_algEquiv]
  have pu : WeilDeligneTheory.F.Std (K := K) (v := u) (ψv u) := WeilDeligneTheory.F.psi_std (ptV K u)
  have := pu.uniq std
  exact (DFunLike.congr_fun this b).symm
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K L : Fld} [NumberField K] [NumberField L] {n : ℕ}
theorem spherical_and_satake_eq_of_matching_class (hG : Glob) (hE : LocalExponentBounds) (π : Cusp L (Fin n)) (π' : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary)
    {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {c : (ptV K u).K ≃+* (ptV L v).K} (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c)
    (hc : localComponentClass π' u = pull c.toRingHom (localComponentClass π v)) (hs : (π.loc v).Sph) :
    (π'.loc u).Sph ∧ sat (π'.loc u) = sat (π.loc v) := by
  obtain ⟨Z, h1, h2, h3⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half hG hE π hn hu v hs
  obtain ⟨-, -, -, hdm, -⟩ := hG L n π v hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hG K n π' u hn
  have hsupp : supp (localComponentClass π' u) = Z.map fun z => ch (nu _ z) := by
    rw [hc, BaseChangeAndInduction.supp_pull tp (by rw [hdm]; exact hn), h2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tp]
  obtain ⟨hs', hsat⟩ := h11 Z hsupp (by simpa using UnitarityOfLifts.spread Z h3 id fun z z' => Or.inl rfl)
  refine ⟨hs', ?_⟩
  rw [hsat, h1, show SymplecticTransfer.qv u = SymplecticTransfer.qv v from tp.q]
theorem satake_cuspTransport (hG : Glob) (hE : LocalExponentBounds) (σ : K ≃+* L) (π : Cusp L (Fin n)) (hn : 0 < n) (hu : π.Unitary)
    {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K} (he : IsSplitCompletionIso σ.toRingHom u v e) :
    sat ((cuspTransport σ π).loc u) = sat (π.loc v) := by
  have hc := localClass_cuspTransport σ π he
  have tp := TP_of_splE he
  by_cases hs : (π.loc v).Sph
  · exact (spherical_and_satake_eq_of_matching_class hG hE π _ hn hu tp hc hs).2
  have hs' : ¬ ((cuspTransport σ π).loc u).Sph := fun h => hs (spherical_and_satake_eq_of_matching_class hG hE (cuspTransport σ π) π hn (cuspTransport_unitary σ hu) tp.symm
    (by rw [hc]; exact (pull_symm' e.symm _ ▸ rfl)) h).1
  unfold sat
  congr 1
  funext t
  exact propext ⟨fun ⟨α, h, _⟩ => absurd h.1 hs', fun ⟨α, h, _⟩ => absurd h.1 hs⟩
def isobaricTransport (σ : K ≃+* L) (A : Isob L) : Isob K := A.map fun π => cf (cuspTransport σ π.f) π.2
theorem isobaricTransport_unit (σ : K ≃+* L) {A : Isob L} (h : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (isobaricTransport σ A) := fun π hπ => by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hπ
  exact cuspTransport_unitary σ (h p hp)
theorem isobaricTransport_sat (hG : Glob) (hE : LocalExponentBounds) (σ : K ≃+* L) {A : Isob L} (hA : AutomorphicTensorProduct.Unit A)
    {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K} (he : IsSplitCompletionIso σ.toRingHom u v e) :
    satI (isobaricTransport σ A) u = satI A v := by
  simp only [satI, isobaricTransport, Multiset.bind_map]
  exact Multiset.bind_congr fun p hp => satake_cuspTransport hG hE σ p.f p.2 (hA p hp) he
theorem isobaricTransport_sup (hG : Glob) (σ : K ≃+* L) (A : Isob L)
    {u : AutomorphicTensorProduct.Pl K} {v : AutomorphicTensorProduct.Pl L} {e : (ptV K u).K ≃+* (ptV L v).K} (he : IsSplitCompletionIso σ.toRingHom u v e) :
    isobaricSupport (isobaricTransport σ A) u = (isobaricSupport A v).map (pull e.toRingHom) := by
  simp only [isobaricSupport, isobaricTransport, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun p _ => ?_
  obtain ⟨-, -, -, hdm, -⟩ := hG L p.rk p.f v p.2
  show supp (localComponentClass (cuspTransport σ p.f) u) = _
  rw [localClass_cuspTransport σ p.f he]
  exact BaseChangeAndInduction.supp_pull (TP_of_splE he) (by rw [hdm]; exact p.2)
theorem trC (I : AutomorphicTensorProduct.In) : TrC := by
  intro E E' _ _ e A uA
  refine ⟨isobaricTransport e.symm A, isobaricTransport_unit _ uA, fun w' => ?_⟩
  obtain ⟨ε, hε⟩ := exists_splE_below e w'
  refine ⟨⟨ε, hε⟩, isobaricTransport_sat I.glob I.exp e.symm uA (splE_symm_ringEquiv hε), fun ε' h => ?_⟩
  exact isobaricTransport_sup I.glob e.symm A (splE_symm_ringEquiv h)
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem nmL_eq_of_extension_iso {K₀ K₁ K₂ : Type} [Field K₀] [NumberField K₀] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    [Algebra K₀ K₁] [Algebra K₀ K₂] {v : AdelicSymplecticBasics.Pl K₀} {w₁ : AdelicSymplecticBasics.Pl K₁} {w₂ : AdelicSymplecticBasics.Pl K₂}
    (ε : AdelicSymplecticBasics.Fv K₁ w₁ ≃+* AdelicSymplecticBasics.Fv K₂ w₂) {ι : AdelicSymplecticBasics.Fv K₀ v →+* AdelicSymplecticBasics.Fv K₁ w₁}
    (hι : WeilDeligneTheory.F.Ex (algebraMap K₀ K₁) ι) (hι' : WeilDeligneTheory.F.Ex (algebraMap K₀ K₂) (ε.toRingHom.comp ι)) (b : AdelicSymplecticBasics.Fv K₁ w₁) :
    AutomorphicRepresentationsGL.nmL v w₂ (ε b) = AutomorphicRepresentationsGL.nmL v w₁ b := by
  rw [AutomorphicRepresentationsGL.localNorm_eq hι, AutomorphicRepresentationsGL.localNorm_eq hι']
  let := ι.toAlgebra
  let := (ε.toRingHom.comp ι).toAlgebra
  let E : AdelicSymplecticBasics.Fv K₁ w₁ ≃ₐ[AdelicSymplecticBasics.Fv K₀ v] AdelicSymplecticBasics.Fv K₂ w₂ := AlgEquiv.ofRingEquiv (f := ε) fun a => rfl
  exact Algebra.norm_eq_of_algEquiv E b
variable {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E']
theorem cN_comp_eq_of_splE {e : E ≃+* E'} {h : k ≤ E} {h' : k ≤ E'} (hc : e.toRingHom.comp (incl h) = incl h') {v : AutomorphicTensorProduct.Pl k}
    {u : AutomorphicTensorProduct.Pl E} {w' : AutomorphicTensorProduct.Pl E'} {ε : (ptV E u).K ≃+* (ptV E' w').K} (hε : IsSplitCompletionIso e.toRingHom u w' ε) (hu : und h u = v)
    (χ : Chr (ptV k v)) : (cN h u χ).comp (Units.map ε.symm.toRingHom.toMonoidHom) = cN h' w' χ := by
  let a1 : Algebra k E := (incl h).toAlgebra
  let a2 : Algebra k E' := (incl h').toAlgebra
  have hm : u ∈ AutomorphicRepresentationsGL.placesOver₃ E v := BaseChangeAndInduction.mem_placesOver₆.2 hu
  obtain ⟨ι, hι⟩ := AutomorphicRepresentationsGL.exists_completion_hom_of_mem_plOv hm
  have hι' : WeilDeligneTheory.F.Ex (algebraMap k E') (ε.toRingHom.comp ι) := by
    have := WeilDeligneTheory.F.Ex.comp hε hι
    rwa [show e.toRingHom.comp (algebraMap k E) = algebraMap k E' from hc] at this
  let ε' : AdelicSymplecticBasics.Fv E u ≃+* AdelicSymplecticBasics.Fv E' w' := ε
  have hn : ∀ b : AdelicSymplecticBasics.Fv E' w', AutomorphicRepresentationsGL.nmL v u (ε'.symm b) = AutomorphicRepresentationsGL.nmL v w' b := fun b => by
    have := nmL_eq_of_extension_iso ε' hι hι' (ε'.symm b)
    rw [ε'.apply_symm_apply] at this
    exact this.symm
  ext b
  simp only [MonoidHom.comp_apply, characterCompNorm_apply]
  congr 2
  exact Units.ext (hn b.val)
theorem und_below_and_fd_below {e : E ≃+* E'} {h : k ≤ E} {h' : k ≤ E'} (hc : e.toRingHom.comp (incl h) = incl h') (w' : AutomorphicTensorProduct.Pl E') :
    und h (below e.toRingHom w') = und h' w' ∧ fd h (below e.toRingHom w') = fd h' w' := by
  have h1 : und h (below e.toRingHom w') = und h' w' := by
    rw [und, ← BaseChangeAndInduction.below_comp, hc]
  refine ⟨h1, ?_⟩
  have ho : AutomorphicRepresentationsGL.Over e (below e.toRingHom w') w' := fun a => by rw [below_spec]; exact Iff.rfl
  have hq : Ideal.absNorm (below e.toRingHom w').asIdeal = Ideal.absNorm w'.asIdeal := by
    have := ho.residue_card_eq_of_over
    simp only [SymplecticTransfer.qv] at this
    exact_mod_cast this.symm
  simp only [fd]
  rw [h1, hq]
theorem weakBaseChange_eq_isobaricTransport (I : AutomorphicTensorProduct.In) {e : E ≃+* E'} {h : k ≤ E} {h' : k ≤ E'} (hc : e.toRingHom.comp (incl h) = incl h')
    {A : Isob k} {A₁ : Isob E} {A₂ : Isob E'} (u₁ : AutomorphicTensorProduct.Unit A₁) (u₂ : AutomorphicTensorProduct.Unit A₂) (w₁ : WBC h A A₁) (w₂ : WBC h' A A₂) :
    A₂ = isobaricTransport e.symm A₁ := by
  refine I.smo E' _ _ u₂ (isobaricTransport_unit _ u₁) ?_
  have hb : (below e.toRingHom : AutomorphicTensorProduct.Pl E' → AutomorphicTensorProduct.Pl E) = plE e := funext fun w => below_eq.2 rfl
  have inj : Function.Injective (below e.toRingHom : AutomorphicTensorProduct.Pl E' → AutomorphicTensorProduct.Pl E) := by rw [hb]; exact (plE e).injective
  have t := inj.tendsto_cofinite.eventually w₁
  filter_upwards [w₂, t] with w' a b
  obtain ⟨ε, hε⟩ := exists_splE_below e w'
  rw [a, isobaricTransport_sat I.glob I.exp e.symm u₁ (splE_symm_ringEquiv hε), b, (und_below_and_fd_below hc w').1, (und_below_and_fd_below hc w').2]
theorem gamma_isobaricTransport (I : AutomorphicTensorProduct.In) {e : E ≃+* E'} {h : k ≤ E} {h' : k ≤ E'} (hc : e.toRingHom.comp (incl h) = incl h') {v : AutomorphicTensorProduct.Pl k}
    {u : AutomorphicTensorProduct.Pl E} {w' : AutomorphicTensorProduct.Pl E'} {ε : (ptV E u).K ≃+* (ptV E' w').K} (hε : IsSplitCompletionIso e.toRingHom u w' ε) (hu : und h u = v)
    (A₁ B₁ : Isob E) (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    isobaricTwistedLocalGamma (isobaricTransport e.symm A₁) (isobaricTransport e.symm B₁) w' (cN h' w' χ) = isobaricTwistedLocalGamma A₁ B₁ u (cN h u χ) := by
  have hs := splE_symm_ringEquiv hε
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso ε.symm := TP_of_splE hs
  have hψ : AutomorphicRepresentationsGL.Ld.pψ ε.symm (ψv u) = ψv w' := AddChar.ext _ _ fun b => additiveChar_apply_of_splE hs b
  have G : GoodPsi (ptV E u) (ψv u) := WeilDeligneTheory.F.psi_good _
  have cu : ∀ (C : Isob E), ∀ a ∈ isobaricSupport C u, Cu a := fun C a ha => by
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.1 ha
    obtain ⟨-, -, -, hdm, -⟩ := I.glob E p.rk p.f u p.2
    exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [hdm]; exact p.2) a hp
  have hk := continuous_compNorm hu hχ
  have key := multisetGammaFactor_pull tp (S := (isobaricSupport A₁ u).map (tw (cN h u χ))) (T := isobaricSupport B₁ u) G
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      have c := (cu A₁ b hb).tw hk
      exact ⟨c.pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp G c⟩)
    (fun a ha => ⟨(cu B₁ a ha).pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp G (cu B₁ a ha)⟩)
  rw [hψ] at key
  unfold isobaricTwistedLocalGamma
  rw [← key, isobaricTransport_sup I.glob _ A₁ hs, isobaricTransport_sup I.glob _ B₁ hs, Multiset.map_map, Multiset.map_map]
  congr 2
  funext a
  simp only [Function.comp]
  rw [BaseChangeAndInduction.tw_pull, show BaseChangeAndInduction.cU ε.symm (cN h u χ) = cN h' w' χ from cN_comp_eq_of_splE hc hε hu χ]
theorem nRs (I : AutomorphicTensorProduct.In) (_ : F1) (_ : TrC) : NRs := by
  intro k E E' _ _ _ h h' s P hP hP' A B A₁ B₁ A₂ B₂ hs hg uA₁ uB₁ uA₂ uB₂ wA₁ wB₁ wA₂ wB₂ v χ hv hχ
  let e : E ≃+* E' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.e hg
  have hes : ∀ a, (e a : Qb) = s a := fun _ => rfl
  have hc : e.toRingHom.comp (incl h) = incl h' := RingHom.ext fun a => Subtype.ext (mem_Gal.1 hs _ a.2)
  have hb : below e.toRingHom (PolarisedDeformation.pt E' (s • P) hP').v = (PolarisedDeformation.pt E P hP).v :=
    below_eq.2 (Ideal.ext fun a => AutomorphicRepresentationsGL.GaloisRepresentationBasics.under_tr e hes a)
  have hex : ∀ (w' : AutomorphicTensorProduct.Pl E') (u : AutomorphicTensorProduct.Pl E), below e.toRingHom w' = u → ∃ ε, IsSplitCompletionIso e.toRingHom u w' ε :=
    fun w' u hh => hh ▸ exists_splE_below e w'
  obtain ⟨ε, hε⟩ := hex _ _ hb
  rw [weakBaseChange_eq_isobaricTransport I hc uA₁ uA₂ wA₁ wA₂, weakBaseChange_eq_isobaricTransport I hc uB₁ uB₂ wB₁ wB₂, gamma_isobaricTransport I hc hε hv A₁ B₁ χ hχ]
  exact Filter.EventuallyEq.rfl
end CMBaseChange
end
end
