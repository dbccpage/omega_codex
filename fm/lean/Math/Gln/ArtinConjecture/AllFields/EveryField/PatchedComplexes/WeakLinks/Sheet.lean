import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Stalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.KatzExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O B C : Type} [CommRing O] [IsCoef p O] [CommRing B] [IsCNL B] [CommRing C]

theorem weak_of_seed {𝔰 : Ideal (S.𝔸 O n)} (h : S.IsSeedPt 𝔰) : S.IsWeakSeedPoint 𝔰 := ⟨h.1, h.2, fun j pos =>
  let ⟨i, lt, l, u⟩ := h.3 j pos
  ⟨i, lt, ⟨l.prime, l.p_mem, l.zeta_mem, l.zeta'_mem, fun a b k => l.smooth a b 0 1 (by simpa only [zero_mul, add_zero])⟩, u⟩⟩

omit [IsCNL B] in
theorem sq_quot [IsLocalRing B] (X : Ideal B) [IsLocalRing (B ⧸ X)] : maximalIdeal (B ⧸ X) ^ 2 = (maximalIdeal B ^ 2).map (Ideal.Quotient.mk X) := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]

theorem smooth_param [IsCNL C] {g : B →+* C} {V} (sm : Common.Smooth g V) {Y : Ideal B} (reg : IsRegularLocalRing (B ⧸ Y)) {a} (m : a ∈ maximalIdeal B)
    (n : a ∉ Y ⊔ maximalIdeal B ^ 2) : g a ∉ V ⊔ Y.map g ⊔ maximalIdeal C ^ 2 := fun k => by
  have r₁ := sm.regular reg
  have r₂ := sm.regular (Common.regular_cut reg m n)
  refine (Common.isPrime_of_regular r₁).one_notMem (sm.mem (fun _ h => ((Common.isPrime_of_regular reg).mem_or_mem h).resolve_left (mt Ideal.mem_sup_left n)) ?_)
  rw [Ideal.map_sup, ← sup_assoc] at r₂
  generalize V ⊔ Y.map g = Z at *
  have := IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup Z ((Ideal.span {a}).map g)).symm
  obtain ⟨c, x, ind, e⟩ := RegularLocalRings.exists_indep (((Ideal.span {a}).map g).map (Ideal.Quotient.mk Z))
  simp only [Ideal.map_span, Set.image_singleton] at e
  rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, ← sq_quot, ← Ideal.span_singleton_le_iff_mem, e] at k
  have : IsEmpty (Fin c) := ⟨fun i => ind.2 (Pi.single i 1) (by simpa [Pi.single_apply] using k (Ideal.subset_span ⟨i, rfl⟩)) i (by simp)⟩
  simpa [Set.range_eq_empty, Ideal.Quotient.eq_zero_iff_mem] using e

theorem indep_cons {J X : Ideal B} [IsLocalRing (B ⧸ J)] (le : J ≤ X) {r : Fin n → B ⧸ J} (ind : RegularLocalRings.Indep r) (sp : X.map (Ideal.Quotient.mk J) = .span (.range r))
    {a} (m : a ∈ maximalIdeal B) (k : a ∉ X ⊔ maximalIdeal B ^ 2) : RegularLocalRings.Indep (Fin.cons (Ideal.Quotient.mk J a) r : Fin (n + 1) → B ⧸ J) := by
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  replace m := map_nonunit (Ideal.Quotient.mk J) a m
  rw [← Ideal.mem_quotient_iff_mem (le_sup_of_le_left le), Ideal.map_sup, sp, ← sq_quot] at k
  refine ⟨Fin.cases m ind.1, fun c h => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
  have z : c 0 ∈ maximalIdeal _ := fun u => k ((Ideal.unit_mul_mem_iff_mem _ u).1 ((Ideal.add_mem_iff_left _
    (Ideal.mem_sup_left (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩))).1 (Ideal.mem_sup_right h)))
  exact Fin.cases z (ind.2 _ ((Ideal.add_mem_iff_right _ (by rw [sq]; exact Ideal.mul_mem_mul z m)).1 h))

variable {Pa : CyclicPatchedModules.Patched E O} (H : Pa.Imports)
include H

open _root_.ArtinAllFields.CyclicPatchedModules.Sd in
theorem weak_partI : Pa.toWeakEnds.PartOneWeakLinkStatement where
  one hS _ _ _ _ _ h := hecke_rank_one_weakEnds H hS h.1
  atLevel hS n := {
    T_map := fun e _ _ _ _ _ _ _ _ x g h h' => by
      simpa only [Pt.pull_id] using! (ideal_eq_of_isWeakAdapted_artinian H hS.polar (isWeakAdapted_of_nilpotentAtWeakSeed H hS h h') e).symm.trans (((invWk H hS.polar e n).cuts_seed h).ideal_map g)
    step := fun e R _ _ x h => by
      have := h.stalk.cnl
      have := fFinite_of_isWeakStalkPoint h
      exact (ends_inductionStepAtWeakSeed H hS.polar e h.seed h.stalk).imp fun μ k b => k _ fun j l => Function.update_of_ne l.ne ..
    agree := fun e e' _ _ _ x h => have := h.stalk.cnl; exists_bdry_pow_mul_hat_le_weak H hS.polar e e' h.seed
    central := fun x o a ha => Units.ext (sub_eq_zero.1 (o.2.le (central H hS.1.ample (δ := .id _) ha))) }

variable (hS : S.Large)
include hS

theorem exists_sh [IsLocalRing C] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (hx : S.IsWeakStalkPoint x) : ∃ X, Common.WeakSheet Pa.toWeakEnds x X ∧ (p : C) ∉ X ⊔ maximalIdeal C ^ 2 := by
  have P := weak_partI H
  induction n generalizing C with
  | zero =>
    have := hx.stalk.cnl
    have nr : S.Near x := .of_complete ⟨hx.1.1, hx.1.2, fun j h => by omega⟩
    have T := (CyclicPatchedModules.Sd.partI H).theory
    have e : Pa.toWeakEnds.weakLinkIdeal Pa.toWeakEnds.e₀ x = (S.GlobalCharacterIdeal O 0).map x := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by
      rw [Common.map_hat_eq_of_nearWeakSeed_artinian (P.atLevel hS 0) (Common.nearWk hx), (P.one hS _ (AdicCompletionLimits.nil_weakMap hx.1 q)).1, Sheet.map_pt]
    have k := (T.regular hS ⟨nr, inferInstance, hx.2.flat, hx.2.etale, CyclicPatchedModules.Sd.fFinite_of_isWeakStalkPoint hx⟩ (a := Fin.elim0) (·.elim0) ∅).2 0 id
    rw [(T.one hS x nr).2.1, Ideal.map_sup, ← e, Set.image_empty, Ideal.span_empty, sup_bot_eq] at k
    exact ⟨_, Common.weakSheet_rank_one P hS hx, k⟩
  | succ n ih =>
    obtain ⟨A, _, _, y, g, h⟩ := Common.exists_weakLowering hx
    obtain ⟨Y, k, np⟩ := ih h.down
    obtain ⟨μ, s⟩ := (P.atLevel hS n).step Pa.toWeakEnds.e₀ x hx
    obtain ⟨t, a, b⟩ := (s (Pa.toWeakEnds.e₀ (n + 1))).gen
    rw [Function.update_eq_self] at b
    obtain ⟨X, sh, V, sm, le⟩ := h.step (BaseChange₃.hypU_of_full hS.toFull) n.succ_pos (P.atLevel hS n) (P.atLevel hS _) k a b
    have := hx.stalk.cnl
    have := h.down.stalk.cnl
    exact ⟨X, sh, fun m => smooth_param sm k.regular (Common.prime_mem_maximalIdeal_of_weakSeed h.down.seed) np (by rw [map_natCast]; exact sup_le_sup_right le _ m)⟩

variable (n) in
def eisMeas : Iwasawa (S.𝔸 O (n + 1)) S.LevelClassGroup :=
  algebraMap O (S.𝔸 O (n + 1)) (H.val_eisenstein_weakSeed hS.polar (fun _ => true) (δ := .id (S.Tor (n + 1))) CyclicPatchedModules.Sd.par_id le_rfl).choose • Pa.tail (.id _) le_rfl 0

theorem weak_word {y : ArtinAllFields.Pt O (S.Tor (n + 1)) B} (st : S.IsWeakStalkPoint y) : ∃ z v, Pa.IsAdapted (.id _) y.centre y.centre z ∧
    ArtinAllFields.OperatorCalculus.OneModule y (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) ∧
    ArtinAllFields.OperatorCalculus.Defines y (maximalIdeal B) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) (Pa.toWeakEnds.weakLinkIdeal (fun _ => true) y) v := by
  have a := CyclicPatchedModules.Sd.isWeakAdapted_of_isWeakSeedWord (CyclicPatchedModules.Sd.isWeakSeedWord_weakSeedWord H hS.polar st.1)
  obtain ⟨v, df⟩ := H.exists_defines_of_weakSeed hS.polar (fun _ => true) a.1 a.2 a.3
  exact ⟨_, v, a.3, H.oneModule_of_weakSeed hS.polar _ a.1 a.2 a.3 st.2.flat, by rwa [Pt.pull_id] at df⟩

open ScalarKoszulComplex

omit H hS in
theorem stalk_facts {A : Type} [CommRing A] [IsCNL A] {y : ArtinAllFields.Pt O (S.Tor (n + 1)) A} (h : S.IsWeakStalkPoint y) :
    IsCM A ∧ IsRegularLocalRing (A ⧸ (tors O _).map y) := by
  have := CyclicPatchedModules.Sd.fFinite_of_isWeakStalkPoint h
  obtain ⟨seed, st, -⟩ := h
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : IsCM O := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have := IsCM.iwasawa (A := O) (p := p) (S.Tor (n + 1))
  have := Sheet.isFFinite_coef (p := p) O
  have m : (p : A) ∈ maximalIdeal A := map_natCast y p ▸ (seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) : y p ∈ maximalIdeal A)
  refine ⟨st.etale.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ m), ?_⟩
  have : IsRegularLocalRing (S.𝔸 O (n + 1) ⧸ tors O _) := by
    let q : S.Tor (n + 1) →ₜ* _ ⧸ CommGroup.torsion (S.Tor (n + 1)) := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
    have := RegularLocalRings.iwasawa O (p := p) (_ ⧸ CommGroup.torsion (S.Tor (n + 1)))
    exact .of_ringEquiv (((Ideal.quotientKerAlgEquivOfSurjective (push_surjective (A := O) (φ := q) QuotientGroup.mk_surjective)).toRingEquiv.symm).trans
      (Ideal.quotEquivOfEq ((ker_push q).trans (congrArg (augIdeal O) (Set.ext QuotientGroup.eq_one_iff)))))
  have : Nontrivial (A ⧸ (tors O _).map y) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Common.torsion_map_le_maximalIdeal_of_weakSeed seed))
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
  exact reg_of_etale (st.etale.quotient _) (map_nonunit (Ideal.Quotient.mk _) _ m)

variable {y : ArtinAllFields.Pt O (S.Tor (n + 1)) B} {X : Ideal B} (sh : Common.WeakSheet Pa.toWeakEnds y X)
include sh

omit H hS in
theorem weak_loc {M : Submonoid B} (φ : B →+* C) (tf : (tors O _).map y ≤ RingHom.ker φ) (hp : ∀ a (k : ℕ), φ a = p ^ k → a ∈ M) {b} (bd : b ∈ S.bdry O (n + 1)) (m : y b ∈ M) :
    (tors O _).map y ≤ RingHom.ker (algebraMap B (Localization M)) ∧ X.map (algebraMap B (Localization M)) = (Pa.toWeakEnds.weakLinkIdeal (fun _ => true) y).map (algebraMap _ _) := by
  have t : (tors O _).map y ≤ RingHom.ker (algebraMap B (Localization M)) := by
    refine Ideal.map_le_of_le_comap ((y.map (algebraMap B (Localization M))).augIdeal_le_ker.2 fun t o => Units.ext ?_)
    have e : φ (y.chr t) = 1 := congrArg Units.val ((y.map φ).augIdeal_le_ker.1 (Ideal.le_comap_of_map_le tf :) t o)
    obtain ⟨k, o⟩ := IsFiniteZpModule.exists_pow_eq_one o
    have := (IsLocalization.map_eq_zero_iff M (Localization M) (y.chr t - 1)).2 ⟨⟨∑ i ∈ .range (p ^ k), (y.chr t : B) ^ i, hp _ k (by simp only [map_sum, map_pow, e]; simp)⟩,
      (geom_sum_mul ..).trans (by rw [← Units.val_pow_eq_pow_val, ← map_pow, o, map_one, Units.val_one, sub_self])⟩
    rwa [map_sub, map_one, sub_eq_zero] at this
  refine ⟨t, (Ideal.map_le_of_le_comap fun a h => ?_).antisymm (Ideal.map_mono (le_sup_left.trans sh.le))⟩
  obtain ⟨k, h⟩ := sh.mem_iff.1 h
  have := sup_le (Pa.toWeakEnds.weakLinkIdeal (fun _ => true) y).le_comap_map (t.trans (Ideal.ker_le_comap _)) (h _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem y bd) k))
  rwa [Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ ⟨_, M.pow_mem m k⟩)] at this

theorem weak_gens (st : S.IsWeakStalkPoint y) (np : (p : B) ∉ X) [IsCM B] [IsRegularLocalRing (B ⧸ (tors O _).map y)] : ∃ r : Fin (F.d * (n + 1) - 1 + (n + 1) * S.primes.card) → B ⧸ (tors O _).map y,
    RegularLocalRings.Indep r ∧ X.map (Ideal.Quotient.mk _) = .span (.range r) := by
  have le : Pa.toWeakEnds.weakLinkIdeal (fun _ => true) y ≤ X ∧ _ := sup_le_iff.1 sh.le
  have pr := Common.isPrime_of_regular sh.regular
  obtain ⟨b, bd, nb⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.map_le_of_le_comap sh.off)
  obtain ⟨t, e⟩ := weak_loc sh (M := X.primeCompl) (Ideal.Quotient.mk X) (by rw [Ideal.mk_ker]; exact le.2)
    (fun a k e m => np (Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_pow_eq_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))))) bd nb
  have cy := H.isCyc_of_weakSeed hS.polar (fun _ => true) st.1 st.2.flat
  have := cy.cm
  have := sh.regular
  have := IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE le.2).symm
  obtain ⟨c, r, ind, sp⟩ := RegularLocalRings.exists_indep (X.map (Ideal.Quotient.mk ((tors O _).map y)))
  obtain ⟨k, u, -, hu, -⟩ := (H.at' hS.toFull _).framed (n := 0) (.id _) ⟨.id _, fun _ => rfl⟩ fun _ => true
  have ht := cy.height k u hu
  rw [← height_eq le.1 le.2 t e, sp, ind.height, Fintype.card_fin] at ht
  have ht : c + 1 = (n + 1) * (k + 1) := mod_cast ht
  rw [Top.card_uBasis hS hu, mul_add, mul_comm] at ht
  obtain rfl : c = F.d * (n + 1) - 1 + (n + 1) * S.primes.card := by have := Nat.mul_pos (Top.d_pos F) n.add_one_pos; omega
  exact ⟨r, ind, sp⟩

end ArtinAllFields.EF.Sh.PerfectComplexOperators
