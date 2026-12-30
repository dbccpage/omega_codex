import Gln.ArtinConjecture.AllFields.Assembly.Support.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ScalarKoszulComplex
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing _root_.ArtinAllFields.OperatorCalculus
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O B C : Type} [CommRing O] [IsCoef p O] [CommRing B] [IsCNL B] [CommRing C]

theorem reg_of_etale {A : Type} [CommRing A] [IsRegularLocalRing A] [FFinite p A] [IsLocalRing C] [IsNoetherianRing C] [FFinite p C] {f : A →+* C} (h : PEtale p f)
    (m : (p : C) ∈ maximalIdeal C) : IsRegularLocalRing C := by
  have := RegularLocalRings.isRegularRing A
  have := ((Stalk.etale_local h _ (maximalIdeal C) rfl).regular_iff (by
    rw [← map_natCast (algebraMap C _)]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (maximalIdeal C) _).2 m)).2 inferInstance
  exact .of_ringEquiv (IsLocalization.atUnits C (maximalIdeal C).primeCompl (S := Localization.AtPrime (maximalIdeal C)) fun _ => not_not.1).toRingEquiv.symm

omit [IsCNL B] in
theorem loc_quot {J : Ideal B} {M : Submonoid B} (t : J ≤ RingHom.ker (algebraMap B (Localization M))) :
    letI := (Ideal.Quotient.lift J _ t).toAlgebra; IsLocalization (M.map (Ideal.Quotient.mk J)) (Localization M) :=
  letI := (Ideal.Quotient.lift J _ t).toAlgebra
  .of_surjective M (Localization M) _ Ideal.Quotient.mk_surjective (.id _) Function.surjective_id rfl fun x (h : x = 0) => h ▸ zero_mem _

theorem height_eq [IsCM B] {I J P : Ideal B} [P.IsPrime] [IsCM (B ⧸ I)] (i : I ≤ P) (j : J ≤ P) (t : J ≤ RingHom.ker (algebraMap B (Localization.AtPrime P)))
    (e : P.map (algebraMap B (Localization.AtPrime P)) = I.map (algebraMap _ _)) : (P.map (Ideal.Quotient.mk J)).height = I.height := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime i
  have ni := ne_top_of_le_ne_top ‹P.IsPrime›.ne_top i
  have := Ideal.Quotient.nontrivial_iff.2 ni
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have min : P ∈ I.minimalPrimes := ⟨⟨‹_›, i⟩, fun Q q l a m =>
    let ⟨s, n, k⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ I a).1 (e.le (Ideal.mem_map_of_mem _ m))
    (q.1.mem_or_mem (q.2 k)).resolve_left fun m => n (l m)⟩
  have z : (P.map (Ideal.Quotient.mk I)).height = 0 := Ideal.height_eq_zero_iff.2 <| by
    obtain ⟨Q, m, e⟩ := Ideal.minimalPrimes_eq_comap.le min
    rwa [← e, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have a := IsCM.height_add_dim (I := P.map (Ideal.Quotient.mk I)) Ideal.IsPrime.ne_top'
  rw [z, WithBot.coe_zero, zero_add, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE i)] at a
  have b := (IsCM.height_add_dim ‹P.IsPrime›.ne_top).trans (IsCM.height_add_dim ni).symm
  rw [a, ← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at b
  refine .trans ?_ (WithTop.add_right_cancel Ideal.height_ne_top_of_isPrime b)
  let _ := (Ideal.Quotient.lift J _ t).toAlgebra
  have := loc_quot t
  have u : ((maximalIdeal (Localization.AtPrime P)).under (B ⧸ J)).comap (Ideal.Quotient.mk J) = P := Localization.AtPrime.under_maximalIdeal
  have v := (IsLocalization.height_under (P.primeCompl.map (Ideal.Quotient.mk J)) (maximalIdeal (Localization.AtPrime P))).trans (IsLocalization.height_under P.primeCompl _).symm
  rwa [Localization.AtPrime.under_maximalIdeal, ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (Ideal.under (B ⧸ J) _), u] at v

theorem exists_off [IsLocalRing C] {x : Pt O (S.Tor (n + 1)) C} (int : S.IsInterior (x.map (residue C)).chr) :
    ∃ b ∈ S.bdry O (n + 1), (∀ J, S.IsFamily J → b ∈ S.famIdeal O J) ∧ IsUnit (x b) := by
  by_contra! h
  have P := RingHom.ker_isPrime (x.map (residue C))
  have no (J) (f : S.IsFamily J) (le : S.famIdeal O J ≤ RingHom.ker (x.map (residue C))) : False := int J ⟨f, fun a m => (Pt.augIdeal_le_ker _).1 le _ ⟨a, m, rfl⟩⟩
  obtain k | k := (P.inf_le (I := S.bdry O (n + 1)) (J := Finset.inf {J | S.IsFamily J} (S.famIdeal O))).1 fun b m =>
    (residue_eq_zero_iff _).2 (h b m.1 fun J f => Submodule.mem_finsetInf.1 m.2 J (by simpa))
  · obtain ⟨I, m, le⟩ := P.prod_le.1 k
    have m := (Finset.mem_filter.1 m).2
    exact no _ ⟨I.card, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 m.1), (I.card_lt_iff_ne_univ.2 m.2).trans_eq (by simp), fun _ => rfl⟩ le
  · obtain ⟨J, m, le⟩ := P.inf_le'.1 k
    exact no J (by simpa using m) le

open Pat in
theorem real_comm [Algebra ℤ_[p] O] (κ : KroneckerClassFamily E O) (𝒮 : Set (S.Fam (n + 1))) {w} (hw : w ∉ S) (k) (a : CyclicPatchedModules.Name S S _) :
    Htpy (((real κ).ch (.id (S.Tor (n + 1)))).op 𝒮 a ≫ ((real κ).ch (.id _)).hecke 𝒮 (F.prime w) k)
      (((real κ).ch (.id _)).hecke 𝒮 (F.prime w) k ≫ ((real κ).ch (.id _)).op 𝒮 a) := by
  rw [real_chains_eq]
  have := (isLim O (S.Tor (n + 1))).htpy ((st_notMem hw).mono fun i m => ord_comm (isChar O (.id _) i) (isSupp_supp i.2 𝒮) (isKernel_ker κ i) m k (stName i a))
  rw [patchedMap_comp₂, patchedMap_comp₂] at this
  rw [op_eq]; exact this

theorem exists_chart (x : Pt O (S.Tor (n + 1)) B) (seed : S.IsSeedPt x.centre) : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : IsCM A) (y : Pt O (S.Tor (n + 1)) A)
    (h : A →+* B), IsLocalHom h ∧ IsRegularLocalRing (A ⧸ (tors O _).map y) ∧ S.IsChart y ∧ x = y.map h := by
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : IsCM O := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have := IsCM.iwasawa (A := O) (p := p) (S.Tor (n + 1))
  have := Sheet.isFFinite_coef (p := p) O
  obtain ⟨A, _, _, _, (y : Pt O (S.Tor (n + 1)) A), h, st, _, -, (rfl : x = Pt.map y h)⟩ := CyclicPatchedModules.Sd.exists_stalk p x
  rw [Pt.centre_map] at seed
  have m : (p : A) ∈ maximalIdeal A := map_natCast y p ▸ (seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) : y p ∈ maximalIdeal A)
  refine ⟨A, _, ‹_›, st.etale.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ m), y, h, ‹_›, ?_, ⟨⟨Top.ResolutionSupport.complete y seed.eis_le, seed⟩, inferInstance, st.flat, st.etale, ‹_›⟩, rfl⟩
  have : IsRegularLocalRing (S.𝔸 O (n + 1) ⧸ tors O _) := by
    let q : S.Tor (n + 1) →ₜ* _ ⧸ CommGroup.torsion (S.Tor (n + 1)) := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
    have := RegularLocalRings.iwasawa O (p := p) (_ ⧸ CommGroup.torsion (S.Tor (n + 1)))
    exact .of_ringEquiv (((Ideal.quotientKerAlgEquivOfSurjective (push_surjective (A := O) (φ := q) QuotientGroup.mk_surjective)).toRingEquiv.symm).trans
      (Ideal.quotEquivOfEq ((ker_push q).trans (congrArg (augIdeal O) (Set.ext QuotientGroup.eq_one_iff)))))
  have : Nontrivial (A ⧸ (tors O _).map y) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.map_le_of_le_comap (Sheet.tors_le seed)))
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
  exact reg_of_etale (st.etale.quotient _) (map_nonunit (Ideal.Quotient.mk _) _ m)

variable {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) {y : Pt O (S.Tor (n + 1)) B} (ch : S.IsChart y)
include re hS ch

theorem exists_word : Pa.toEnds.hat (fun _ => true) y = Th.T y ∧ ∃ (z : List (S.LevelClassGroup → S.𝔸 O (n + 1))) (v : _), (∀ l ∈ z, CyclicPatchedModules.IsLetter l) ∧
    OneModule y (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) ∧ Defines y (maximalIdeal B) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) (Th.T y) v ∧
    ∀ w ∉ S, ∀ k, v ((Pa.ch (.id (S.Tor (n + 1)))).hecke _ (F.prime w) k) - (Th.hecke y (F.prime w)).coeff k ∈ Th.sheet y := by
  have H := re.imports
  have A := re.partI.atLevel hS n
  have seed := ch.near.seed
  have par : CyclicPatchedModules.IsPar (.id (S.Tor (n + 1))) := ⟨.id _, fun _ => rfl⟩
  have cm (I : Ideal (S.𝔸 O (n + 1))) : I.comap (push O (.id _)) = I := by ext; rw [Ideal.mem_comap, push_id]
  obtain ⟨z, hz⟩ := H.exists_seedWord hS.toFull.ample hS.l2.hypP par (𝔰 := y.centre) (by rwa [cm])
  have ad : Pa.IsAdapted (.id _) y.centre y.centre z := ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h =>
    ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (seed.eis_le.trans (cm _).ge) (h.2.2 j m)⟩⟩
  have sy : S.IsSeedPt (y.pull (.id _)).centre := by rwa [Pt.pull_id]
  obtain ⟨v, df⟩ := H.defines hS.polar (fun _ => true) par sy ad
  rw [Pt.pull_id] at df
  have d (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : B →+* R) [IsLocalHom q] := df R q <|
    let ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›; ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩
  have e : Pa.toEnds.hat (fun _ => true) y = Th.T y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun R _ _ _ q _ => by
    have nil := AdicCompletionLimits.nil_map seed q
    have k := H.ideal_eq hS.polar (fun _ => true) (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id])
    rw [Pt.pull_id] at k
    exact (d R q).2.1.symm.trans (k.trans ((re.gives.T_eq hS _ nil).symm.trans (A.T_map _ q ch.near (AdicCompletionLimits.near_of_nil nil))))
  refine ⟨e, z, v, hz.letter, H.oneModule hS.polar _ par sy ad ch.flat, e ▸ df, fun w hw k => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_⟩
  have nil := AdicCompletionLimits.nil_map seed q
  have nr := AdicCompletionLimits.near_of_nil nil
  have T := (Ideal.map_eq_bot_iff_le_ker q).2 ((le_sup_left.trans (re.partI.le_sheet hS ch.near)).trans le)
  obtain ⟨-, id, V⟩ := d R q
  rw [e, T] at id
  rw [map_sub]
  refine id.le ((V _).iff.1 ?_)
  have := H.val_hecke hS.polar (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id]) hw k
  rwa [Pt.pull_id, ← re.gives.hecke_eq hS _ ⟨nil, (re.gives.T_eq hS _ nil).symm.trans ((A.T_map _ q ch.near nr).trans T)⟩ w hw,
    A.hecke_map _ q ch.near ((re.partI.on_map_iff hS ch.near nr).2 le) w hw, Polynomial.coeff_map] at this

theorem sheet_hecke [IsCNL C] (h : B →+* C) [IsLocalHom h] : Th.sheet (y.map h) = (Th.sheet y).map h ∧
    ∀ w ∉ S, ∀ k, h ((Th.hecke y (F.prime w)).coeff k) - (Th.hecke (y.map h) (F.prime w)).coeff k ∈ Th.sheet (y.map h) := by
  have A := re.partI.atLevel hS n
  have s : S.IsSeedPt (y.map h).centre := y.centre_map h ▸ ch.near.seed
  have nr : S.Near (y.map h) := ⟨Top.ResolutionSupport.complete _ s.eis_le, s⟩
  refine ⟨A.sheet_map y h ch.near nr, fun w hw k => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_⟩
  have on := (re.partI.on_map_iff hS nr (AdicCompletionLimits.near_map nr q)).2 le
  simpa [sub_eq_zero] using congrArg (·.coeff k) ((A.hecke_map y (q.comp h) ch.near on w hw).symm.trans (A.hecke_map _ q nr on w hw))

theorem loc_eq {M : Submonoid B} (φ : B →+* C) (tf : (tors O _).map y ≤ RingHom.ker φ) (hp : ∀ a (k : ℕ), φ a = p ^ k → a ∈ M) {b} (bd : b ∈ S.bdry O (n + 1)) (m : y b ∈ M) :
    (tors O _).map y ≤ RingHom.ker (algebraMap B (Localization M)) ∧ (Th.sheet y).map (algebraMap B (Localization M)) = (Th.T y).map (algebraMap _ _) := by
  have t : (tors O _).map y ≤ RingHom.ker (algebraMap B (Localization M)) := by
    refine Ideal.map_le_of_le_comap ((y.map (algebraMap B (Localization M))).augIdeal_le_ker.2 fun t o => Units.ext ?_)
    have e : φ (y.chr t) = 1 := congrArg Units.val ((y.map φ).augIdeal_le_ker.1 (Ideal.le_comap_of_map_le tf :) t o)
    obtain ⟨k, o⟩ := IsFiniteZpModule.exists_pow_eq_one o
    have := (IsLocalization.map_eq_zero_iff M (Localization M) (y.chr t - 1)).2 ⟨⟨∑ i ∈ .range (p ^ k), (y.chr t : B) ^ i, hp _ k (by simp only [map_sum, map_pow, e]; simp)⟩,
      (geom_sum_mul ..).trans (by rw [← Units.val_pow_eq_pow_val, ← map_pow, o, map_one, Units.val_one, sub_self])⟩
    rwa [map_sub, map_one, sub_eq_zero] at this
  refine ⟨t, (Ideal.map_le_of_le_comap fun a h => ?_).antisymm (Ideal.map_mono (le_sup_left.trans (re.partI.le_sheet hS ch.near)))⟩
  obtain ⟨k, h⟩ := ((re.partI.atLevel hS n).mem_sheet y ch.near ch.flat a).1 h
  have := sup_le (Th.T y).le_comap_map (t.trans (Ideal.ker_le_comap _)) (h _ (Ideal.pow_mem_pow bd k))
  rwa [Ideal.mem_comap, map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ ⟨_, M.pow_mem m k⟩)] at this

theorem exists_gens [IsCM B] [IsRegularLocalRing (B ⧸ (tors O _).map y)] : ∃ r : Fin (F.d * (n + 1) - 1 + (n + 1) * S.primes.card) → B ⧸ (tors O _).map y,
    RegularLocalRings.Indep r ∧ (Th.sheet y).map (Ideal.Quotient.mk _) = .span (.range r) := by
  have le := sup_le_iff.1 (re.partI.le_sheet hS ch.near)
  obtain ⟨pr, np, -⟩ := re.partI.isPrime hS ch
  obtain ⟨b, bd, nb⟩ : ∃ b ∈ S.bdry O (n + 1), y b ∉ Th.sheet y := by
    by_contra! h
    have mem := (re.partI.atLevel hS n).mem_sheet y ch.near ch.flat
    obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := S.bdry O (n + 1)) (J := (Th.T y ⊔ (tors O _).map y).comap y) (fun b m =>
      let ⟨k, l⟩ := (mem _).1 (h b m); ⟨k + 1, by rw [Ideal.mem_comap, pow_succ, map_mul]; exact l _ (Ideal.pow_mem_pow m k)⟩) (IsNoetherian.noetherian _)
    exact pr.one_notMem ((mem 1).2 ⟨k, fun b m => by rw [mul_one]; exact l m⟩)
  obtain ⟨t, e⟩ := loc_eq re hS ch (M := (Th.sheet y).primeCompl) (Ideal.Quotient.mk (Th.sheet y)) (by rw [Ideal.mk_ker]; exact le.2)
    (fun a k e m => np (Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_pow_eq_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))))) bd nb
  have cy := re.imports.isCyc hS.polar (fun _ => true) ch.near.seed ch.flat
  rw [(exists_word re hS ch).1] at cy
  have := cy.cm
  choose a _ ha using fun j : Fin n => ch.near.seed.exists_isT hS j.succ
  have := (re.partI.regular hS ch ha ∅).1
  rw [Set.image_empty, Ideal.span_empty, sup_bot_eq] at this
  have := IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE le.2).symm
  obtain ⟨c, r, ind, sp⟩ := RegularLocalRings.exists_indep ((Th.sheet y).map (Ideal.Quotient.mk ((tors O _).map y)))
  obtain ⟨k, u, -, hu, -⟩ := (re.imports.at' hS.toFull _).framed (n := 0) (.id _) ⟨.id _, fun _ => rfl⟩ fun _ => true
  have ht := cy.height k u hu
  rw [← height_eq le.1 le.2 t e, sp, ind.height, Fintype.card_fin] at ht
  have ht : c + 1 = (n + 1) * (k + 1) := mod_cast ht
  rw [Top.card_uBasis hS hu, mul_add, mul_comm] at ht
  obtain rfl : c = F.d * (n + 1) - 1 + (n + 1) * S.primes.card := by have := Nat.mul_pos (Top.d_pos F) n.add_one_pos; omega
  exact ⟨r, ind, sp⟩

end ArtinAllFields.EF.Sh.ScalarKoszulComplex
