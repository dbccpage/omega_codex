import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.CyclicBaseChange
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.CompletionExtension₄
variable {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] (h : k ≤ k') (hA : algebraMap k k' = incl h)
include hA
theorem dn_eq_und (w : Pl k') : (dn w : Pl k) = und h w := by
  symm; refine BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 ?_
  rw [← hA, CompletionExtension₄.mapRingHom_eq]; rfl
theorem qq_eq_qq_pow_fX (w : Pl k') : GaloisComparison.qq k' (ptV k' w).P = GaloisComparison.qq k (ptV k' w).P ^ fX k w := by
  have e1 : GaloisComparison.qq k' (ptV k' w).P = Ideal.absNorm w.asIdeal := by
    rw [GaloisComparison.qq, show (ptV k' w).P.under (𝓞 k') = w.asIdeal from (ptV k' w).ov]; rfl
  have e2 : GaloisComparison.qq k (ptV k' w).P = Ideal.absNorm (und h w).asIdeal := by
    rw [GaloisComparison.qq, show (ptV k' w).P.under (𝓞 k) = (und h w).asIdeal from (BaseChangeAndInduction.ptU h w).ov]; rfl
  have := residueCard_eq_pow_inertiaDeg₃ (F := k) w
  rw [dn_eq_und h hA] at this
  rw [e1, e2]
  simp only [SymplecticTransfer.qv] at this
  exact_mod_cast this
theorem relIndex_II_eq_eX (w : Pl k') : (LocalInertiaGroup k' (ptV k' w).P).relIndex (LocalInertiaGroup k (ptV k' w).P) = eX k w := by
  have hl := BaseChangeAndInduction.pointUnder_le h w
  obtain ⟨a, ha⟩ := (und h w).valuation_exists_uniformizer k
  have h1 := L.val_e hl a
  have h2 := val_alg_pow (F := k) w a
  rw [dn_eq_und h hA, ha] at h2
  have h3 : (WithZero.exp (-1 : ℤ)) ^ (LocalInertiaGroup k' (ptV k' w).P).relIndex (LocalInertiaGroup k (ptV k' w).P) = WithZero.exp (-1 : ℤ) ^ eX k w := by
    refine Eq.trans ?_ h2
    rw [hA]
    refine Eq.trans ?_ h1.symm
    show _ = (und h w).valuation k a ^ _
    rw [ha]; rfl
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at h3
  have := WithZero.exp_injective h3
  simpa using this
theorem finrank_eq_ramificationIdx_mul_inertiaDeg {u : Pl k} {w : Pl k'} {ι : Fv k u →+* Fv k' w} (hι : IsExt ι) :
    (letI := ι.toAlgebra; Module.finrank (Fv k u) (Fv k' w)) = eX k w * fX k w := by
  obtain rfl : und h w = u := (dn_eq_und h hA w).symm.trans (CompletionExtension₄.IsExt.dn_eq hι)
  have hl := BaseChangeAndInduction.pointUnder_le h w
  have hf : (BaseChangeAndInduction.ptU h w).IsExt (ptV k' w) ι := (F.isExt_iff hl.1).2 (by
    have := (CompletionExtension₄.isExt_iff ι).1 hι
    rw [hA] at this
    exact this)
  have d := locDeg hl hf
  rw [L.relIndex_eq_inertia_relIndex_mul hl (zero_lt_fX w) (qq_eq_qq_pow_fX h hA w)] at d
  exact d.trans (congrArg (· * fX k w) (relIndex_II_eq_eX h hA w))
theorem ncard_places_above_eq_card (u : Pl k) : {w | und h w = u}.ncard = (WeilDeligneTheory.F.PlacesOverHom (algebraMap k k') u).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext x
  simp [WeilDeligneTheory.F.mem_placesOverHom, liesOver_iff_placeBelow_eq, dn_eq_und h hA]
theorem rel_eq : k.relfinrank k' = Module.finrank k k' := by
  obtain rfl : ‹Algebra k k'› = (incl h).toAlgebra := Algebra.algebra_ext _ _ fun r => congrFun (congrArg DFunLike.coe hA) r
  exact (relfinrank_eq h).1.trans (F.index_Gal h)
theorem fund' [IsGalois k k'] (w : Pl k') :
    {w' | und h w' = und h w}.ncard * (eX k w * fX k w) = Module.finrank k k' := by
  rw [ncard_places_above_eq_card h hA, ← dn_eq_und h hA]; exact fund w
theorem exists_ext' (w : Pl k') : ∃ ι : Fv k (und h w) →+* Fv k' w, IsExt ι := dn_eq_und h hA w ▸ exists_ext w
theorem ext_iff (u : Pl k) (w : Pl k') : (∃ ι : Fv k u →+* Fv k' w, IsExt ι) ↔ und h w = u :=
  ⟨fun ⟨_, hι⟩ => (dn_eq_und h hA w).symm.trans (CompletionExtension₄.IsExt.dn_eq hι), fun e => e ▸ exists_ext' h hA w⟩
theorem splitIn_iff [IsGalois k k'] (u : Pl k) : SplitIn h u ↔ Splits k' u := by
  have d0 : 0 < Module.finrank k k' := Module.finrank_pos
  constructor
  · intro hs
    obtain ⟨w, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ h u
    obtain ⟨ι, hι⟩ := exists_ext' h hA w
    have f := fund' h hA w
    rw [show {w' | und h w' = und h w}.ncard = _ from hs, rel_eq h hA] at f
    have f1 : eX k w * fX k w = 1 := Nat.eq_of_mul_eq_mul_left d0 (f.trans (mul_one _).symm)
    have e := finrank_eq_ramificationIdx_mul_inertiaDeg h hA hι
    refine ⟨w, ι, hι, fun y => ?_⟩
    let _ := ι.toAlgebra
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Fv k' w) one_ne_zero).1 (e.trans f1) y
    exact ⟨c, by rw [Algebra.smul_def, mul_one] at hc; exact hc⟩
  · rintro ⟨w, ι, hι, hs⟩
    obtain rfl : und h w = u := (ext_iff h hA _ _).1 ⟨ι, hι⟩
    have e := finrank_eq_ramificationIdx_mul_inertiaDeg h hA hι
    let _ := ι.toAlgebra
    have o : Module.finrank (Fv k (und h w)) (Fv k' w) = 1 := finrank_eq_one (1 : Fv k' w) one_ne_zero fun y => by
      obtain ⟨c, rfl⟩ := hs y
      exact ⟨c, by simp [Algebra.smul_def]; rfl⟩
    have f := fund' h hA w
    rw [← e, o, mul_one] at f
    exact f.trans (rel_eq h hA).symm
end SimpleTraceFormula.LocalDegreesAndTwists
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.CompletionExtension₄
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem norm_surj {A B : Type} [Field A] [Field B] (ι : A →+* B) (hs : Function.Surjective ι) (x : A) :
    (letI := ι.toAlgebra; Algebra.norm A (ι x)) = x := by
  let _ := ι.toAlgebra
  have o : Module.finrank A B = 1 := finrank_eq_one (1 : B) one_ne_zero fun y => by
    obtain ⟨c, rfl⟩ := hs y
    exact ⟨c, by simp [Algebra.smul_def]; rfl⟩
  have := Algebra.norm_algebraMap (R := A) (S := B) x
  rw [o, pow_one] at this
  exact this
section alg
variable [Algebra k k'] (h : k ≤ k') (hA : algebraMap k k' = incl h)
include hA
theorem e_one {u : Pl k} (hU : Unram k' u) (w : Pl k') (hw : und h w = u) : eX k w = 1 := by
  subst hw
  obtain ⟨ι, hι⟩ := exists_ext' h hA w
  have e := hU w ι hι
  rw [norm_ext hι, SymplecticTransfer.norm_unif, residueCard_eq_pow_inertiaDeg₃ (F := k) w, dn_eq_und h hA, inv_pow, inv_inj] at e
  have q := SymplecticTransfer.one_lt_residueCard₇ (und h w)
  have := pow_right_injective₀ (by linarith) q.ne' e
  have f0 := zero_lt_fX (F := k) w
  exact Nat.eq_of_mul_eq_mul_right f0 (this.trans (one_mul _).symm)
theorem exists_localNorm_eq_unit_of_unramified {u : Pl k} (hU : Unram k' u) {x : (Fv k u)ˣ} (hx : ‖x.val‖ = 1) :
    ∃ (w : Pl k') (b : (Fv k' w)ˣ), und h w = u ∧ Units.map (nmL u w : Fv k' w →* Fv k u) b = x := by
  obtain ⟨w, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ h u
  have hl := BaseChangeAndInduction.pointUnder_le h w
  have r := (relIndex_II_eq_eX h hA w).trans (e_one h hA hU w rfl)
  have hI : LocalInertiaGroup (BaseChangeAndInduction.ptU h w).k (BaseChangeAndInduction.ptU h w).P ≤ (ptV k' w).D := fun g hg => by
    have := Subgroup.relIndex_eq_one.1 r hg
    exact ⟨Ine_le_Dec _ this.1, this.2⟩
  obtain ⟨b, hb⟩ := ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds (BaseChangeAndInduction.ptU h w) (ptV k' w) hl hI x
    (F.mem_completionUnits_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hx.le)
      (not_lt.1 fun c => (Valued.toNormedField.norm_lt_one_iff.2 c).ne hx)))
  obtain rfl : ‹Algebra k k'› = (incl h).toAlgebra := Algebra.algebra_ext _ _ fun r => congrFun (congrArg DFunLike.coe hA) r
  exact ⟨w, b, rfl, Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm hl b).trans hb.symm)⟩
theorem exists_localNorm_eq_of_surjective {u : Pl k} {w : Pl k'} {ι : Fv k u →+* Fv k' w} (hι : IsExt ι) (hs : Function.Surjective ι) (x : (Fv k u)ˣ) :
    ∃ b : (Fv k' w)ˣ, Units.map (nmL u w : Fv k' w →* Fv k u) b = x := by
  refine ⟨Units.map ι.toMonoidHom x, Units.ext ?_⟩
  rw [Units.coe_map, localNorm_eq ((CompletionExtension₄.isExt_iff ι).1 hι)]
  exact norm_surj ι hs x.val
theorem localNorm_apply_of_under {u : Pl k} {w : Pl k'} (hw : und h w = u) (b : Fv k' w) :
    (nmL u w : Fv k' w →* Fv k u) b = (ptV k u).nm (ptV k' w) b := by
  obtain ⟨ι, hι⟩ := (ext_iff h hA u w).2 hw
  have hf := (CompletionExtension₄.isExt_iff ι).1 hι
  rw [localNorm_eq hf]
  rw [hA] at hf
  exact (F.localNorm_eq₂ (x := ptV k u) (y := ptV k' w) h hf b).symm
end alg
end SimpleTraceFormula.LocalDegreesAndTwists
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.CompletionExtension₄
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem chi_ex (C : CycExt k k' d s σ η) : ∃ χ : Gal k →* ℂˣ, Continuous χ ∧ (∀ g, χ g = 1 ↔ (g : G) ∈ Gal k') ∧ AutomorphicRepresentationsGL.IsArt χ η := by
  obtain ⟨χ, hχ, hη⟩ := C.eta
  have o : IsOpen (Gal k' : Set G) := IntermediateField.fixingSubgroup_isOpen k'
  have c : Continuous χ := continuous_of_continuousAt_one χ (by
      refine (continuousAt_const (y := 1)).congr ?_
      filter_upwards [(o.preimage continuous_subtype_val).mem_nhds (one_mem (Gal k'))] with g hg
      exact ((hχ g).2 hg).symm)
  exact ⟨χ, c, hχ, hη⟩
theorem eta_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (a) : η.χ a ^ d = 1 := by
  obtain ⟨χ, c, hχ, hη⟩ := chi_ex C
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have : NeZero d := ⟨hd.ne_zero⟩
  refine AutomorphicRepresentationsGL.IsArt.pow c hη d (fun g => ?_) a
  rw [← map_pow]
  refine (hχ _).2 ((hξ _).1 ?_)
  have := pow_card_eq_one' (x := ξ g)
  rwa [← map_pow, Nat.card_eq_fintype_card, show Fintype.card (Multiplicative (ZMod d)) = d by simp [ZMod.card]] at this
theorem eta_inf (C : CycExt k k' d s σ η) (hd : d.Prime) [IsTotallyComplex k] (x) : η.χ (x, 1) = 1 := by
  have hR : IsEmpty (RP k) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  choose y hy using fun w => IsAlgClosed.exists_pow_nat_eq ((x.2 w : ℂˣ) : ℂ) hd.pos
  have y0 : ∀ w, y w ≠ 0 := fun w e => (x.2 w).ne_zero (by rw [← hy, e, zero_pow hd.ne_zero])
  have : ((x, 1) : IdeleGroup₃ k) = (((x.1, fun w => Units.mk0 (y w) (y0 w)), 1) : IdeleGroup₃ k) ^ d :=
    Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => Units.ext (by simp [hy]))) (by simp)
  rw [this, map_pow, eta_pow C hd]
theorem eta_prod (C : CycExt k k' d s σ η) (hd : d.Prime) [IsTotallyComplex k] (S : Finset (AutomorphicTensorProduct.Pl k)) (a : IdeleGroup₃ k)
    (h : ∀ u ∉ S, η.χ (localIdeleEmbedding₂ u (Units.map (ev u).toMonoidHom a.2)) = 1) :
    η.χ a = ∏ u ∈ S, η.χ (localIdeleEmbedding₂ u (Units.map (ev u).toMonoidHom a.2)) := by
  have e : ∀ u, localIdeleEmbedding₂ u (Units.map (ev u).toMonoidHom a.2) = F.atI u (WeilDeligneTheory.evI u a) := fun u =>
    F.isLocalIdeleAtFinitePlace_unique (isConcentratedAt_localIdeleInclusion u _) (F.isLocalIdeleAtFinitePlace_localIdele u _)
  simp only [e] at h ⊢
  have a1 : a = (a.1, 1) * (1, a.2) := Prod.ext (by simp) (by simp)
  have t := (η.cont.tendsto _).comp (F.tends_prod a)
  have l : η.χ ((1, a.2) : IdeleGroup₃ k) = ∏ u ∈ S, η.χ (F.atI u (WeilDeligneTheory.evI u a)) :=
    tendsto_nhds_unique t (tendsto_const_nhds.congr' ((eventually_ge_atTop S).mono fun T hT => by
      simp only [Function.comp, map_prod]
      exact Finset.prod_subset hT fun u _ hu => h u hu))
  have e2 := congrArg η.χ a1
  rw [map_mul, eta_inf C hd, one_mul] at e2
  exact e2.trans l
section alg
variable [Algebra k k'] (C : CycExt k k' d s σ η) (hA : algebraMap k k' = incl C.le)
include hA
theorem character_localNorm_eq_one {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = u) (b : (Fv k' w)ˣ) :
    η.χ (localIdeleEmbedding₂ u (Units.map (nmL u w : Fv k' w →* Fv k u) b)) = 1 := by
  obtain ⟨χ, c, hχ, hη⟩ := chi_ex C
  have hc := ClassFieldsTheory.reciprocity_main_statements.classFieldTheory_of_inputs
  obtain ⟨Φ, h0, h1⟩ := F.exists_galoisAbelianization_conj (H := Gal k') (H' := Gal k) 1 fun g hg => by simpa using Gal_anti C.le hg
  simp only [one_mul, inv_one, mul_one] at h1
  obtain ⟨g, e⟩ := F.toAb_surj (globalArtinMap₂ k' (F.atI w b))
  have hw' : w ∈ placesOver₅ C.le u := (mem_plOver C.le u).2 (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 hw).symm
  have n := F.globalArtinMap_norm_finite (h := C.le) hc h1 hw' b (Units.map (nmL u w : Fv k' w →* Fv k u) b) (localNorm_apply_of_under C.le hA hw _)
  rw [e, h1 g ⟨g, Gal_anti C.le g.2⟩ rfl] at n
  rw [F.isLocalIdeleAtFinitePlace_unique (isConcentratedAt_localIdeleInclusion u _) (F.isLocalIdeleAtFinitePlace_localIdele u _), hη, F.hecke_spec c _ _ n.symm, inv_eq_one]
  exact (hχ _).2 g.2
end alg
end SimpleTraceFormula.LocalDegreesAndTwists
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.CompletionExtension₄ SimpleTraceFormula.LocalDegreesAndTwists
theorem eta : PrimeCyclicExtensionProperties := fun k k' _ _ d s σ η C hd _ => by
  letI := (incl C.le).toAlgebra
  have hA : algebraMap k k' = incl C.le := rfl
  have Cn := C.cyclicExtensionNormCharacter_of_cycExt ClassFieldsTheory.reciprocity_main_statements.gr hd
  obtain ⟨g1, -, g3, -, -, g6⟩ := LocalCoefficients.BaseChangeRankOne.cyc_gal Cn
  have fr : Module.finrank k k' = d := (F.index_Gal C.le).symm.trans g6
  refine ⟨g1, fr, ⟨LocalCoefficients.BaseChangeRankOne.aut Cn, rfl, g3⟩, fun u w => ext_iff C.le hA u w, splitIn_iff C.le hA,
    fun w => BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree C.le w, eta_pow C hd, eta_inf C hd, fun u x hs => ?_, fun u x hU hx => ?_, eta_prod C hd⟩
  · obtain ⟨w, ι, hι, hs⟩ := hs
    obtain ⟨b, rfl⟩ := exists_localNorm_eq_of_surjective C.le hA hι hs x
    exact character_localNorm_eq_one C hA ((ext_iff C.le hA u w).1 ⟨ι, hι⟩) b
  · obtain ⟨w, b, hw, rfl⟩ := exists_localNorm_eq_unit_of_unramified C.le hA hU hx
    exact character_localNorm_eq_one C hA hw b
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.CompletionExtension₄
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem fd_eq [Algebra k k'] (h : k ≤ k') (hA : algebraMap k k' = incl h) (w : Pl k') : fd h w = fX k w := by
  have a := BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w
  have b := residueCard_eq_pow_inertiaDeg₃ (F := k) w
  rw [dn_eq_und h hA] at b
  simp only [SymplecticTransfer.qv] at b
  have b' : Ideal.absNorm w.asIdeal = Ideal.absNorm (und h w).asIdeal ^ fX k w := by exact_mod_cast b
  exact Nat.pow_right_injective (BaseChangeAndInduction.one_lt_absNorm _) (a.symm.trans b')
theorem fX_eq_one_of_local_character_trivial [Algebra k k'] (C : CycExt k k' d s σ η) (hA : algebraMap k k' = incl C.le) (w : Pl k')
    (h1 : ∀ x, η.χ (localIdeleEmbedding₂ (und C.le w) x) = 1) : fX k w = 1 := by
  obtain ⟨χ, c, hχ, hη⟩ := chi_ex C
  have hc := ClassFieldsTheory.reciprocity_main_statements.classFieldTheory_of_inputs
  have hl := BaseChangeAndInduction.pointUnder_le C.le w
  have := (ptV k' w).max
  obtain ⟨φ, hφ⟩ := exists_frob k (ptV k' w).P
  have hg : φ ∈ Gal k := hφ.1
  have e1 := F.hecke_loc hc c (und C.le w) (ptV k' w).P (ptV k' w).max (BaseChangeAndInduction.ptU C.le w).ov ⟨φ, mem_weilGroup_of_isFrob hφ⟩ ⟨φ, hg⟩
    (localIdeleEmbedding₂ _ (weilReciprocityMap (BaseChangeAndInduction.ptU C.le w) ⟨φ, mem_weilGroup_of_isFrob hφ⟩)) rfl (isConcentratedAt_localIdeleInclusion _ _)
  have e2 : χ ⟨φ, hg⟩ = 1 := by rw [← e1, ← hη]; exact h1 _
  have e3 : φ ∈ Gal k' := (hχ _).1 e2
  obtain ⟨a, f, -, b, c', -⟩ := weil.sub _ _ hl
  have e4 := (deg_frob hφ).symm.trans (c' φ (a.ge ⟨mem_weilGroup_of_isFrob hφ, e3⟩))
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg f) e4.symm
  have q := qq_eq_qq_pow_fX C.le hA w
  have t := GaloisComparison.two_le_residueCard₄ (k := k) inferInstance (ptV k' w).max
  exact Nat.pow_right_injective t (q.symm.trans b)
theorem loc_case (C : CycExt k k' d s σ η) (hd : d.Prime) {v : Pl k} {w : Pl k'} (hw : und C.le w = v)
    (hU : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v)) : fd C.le w = 1 ∨ (fd C.le w = d ∧ IsPrimitiveRoot ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) d) := by
  subst hw
  let _ := (incl C.le).toAlgebra
  have hA : algebraMap k k' = incl C.le := rfl
  have Cn := C.cyclicExtensionNormCharacter_of_cycExt ClassFieldsTheory.reciprocity_main_statements.gr hd
  obtain ⟨g1, -, -, -, -, g6⟩ := LocalCoefficients.BaseChangeRankOne.cyc_gal Cn
  have fr : Module.finrank k k' = d := (F.index_Gal C.le).symm.trans g6
  rw [fd_eq C.le hA]
  have dv : fX k w ∣ d := by
    rw [← fr, ← fund' C.le hA w, ← mul_assoc]; exact Dvd.intro_left _ rfl
  by_cases hz : η.loc (und C.le w) (SymplecticTransfer.unif (und C.le w)) = 1
  · left
    have e : η.loc (und C.le w) = 1 := LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext hU (fun _ _ => rfl) hz
    exact fX_eq_one_of_local_character_trivial C hA w fun x => by rw [← Hecke.loc_apply, e]; rfl
  · rcases (Nat.dvd_prime hd).1 dv with f | f
    · exact .inl f
    · refine .inr ⟨f, ?_⟩
      have : Fact d.Prime := ⟨hd⟩
      have o := orderOf_eq_prime (x := η.loc (und C.le w) (SymplecticTransfer.unif (und C.le w))) (by
        rw [Hecke.loc_apply]; exact eta_pow C hd _) hz
      have := (IsPrimitiveRoot.orderOf (η.loc (und C.le w) (SymplecticTransfer.unif (und C.le w)))).map_of_injective
        (f := Units.coeHom ℂ) Units.val_injective
      rwa [o] at this
end SimpleTraceFormula.LocalDegreesAndTwists
end
end
