import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.StepFunctionsDense
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open CategoryTheory IsLocalRing Sh Sh.OperatorProjectors _root_.ArtinAllFields.OperatorCalculus
open ArtinSoluble.CA (IsCNL)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A B C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [CommRing B] [IsCNL B] [CommRing C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A} {y : Datum (n + 1) (StageRingProduct R) S} {Ω : Type*} [Monoid Ω]

section
variable {O : Type} [CommRing O] [IsCoef p O] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (ξ : ArtinAllFields.Pt O (S.Tor (n + 1)) B)

theorem exists_base (seed : S.IsSeedPt ξ.centre) : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : IsCM A) (y : ArtinAllFields.Pt O (S.Tor (n + 1)) A) (h : A →+* B),
    IsLocalHom h ∧ S.IsChart y ∧ ξ = y.map h ∧ ∀ K, ∀ V ≠ (⊤ : Ideal B), Sh.PatchedCrossing.Col ((Ideal.Quotient.mk V).comp ξ) K ⊥ → Sh.PatchedCrossing.Col ((Ideal.Quotient.mk V).comp h) (K.map y) ⊥ := by
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : IsCM O := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have := IsCM.iwasawa (A := O) (p := p) (S.Tor (n + 1))
  have := Sheet.isFFinite_coef (p := p) O
  obtain ⟨𝔰, h𝔰⟩ : ∃ 𝔰 : Ideal (S.𝔸 O (n + 1)), 𝔰 = (maximalIdeal B).comap ξ := ⟨_, rfl⟩
  have : 𝔰.IsPrime := h𝔰 ▸ inferInstance
  have le : 𝔰.map ξ ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 h𝔰.le
  obtain ⟨A, _, ff, u, c, et⟩ : ∃ (A : Type) (_ : CommRing A) (_ : FFinite p A) (u : ArtinAllFields.Pt O (S.Tor (n + 1)) A), AdicCompletionLimits.IsLocalisedAdicCompletion 𝔰 𝔰.primeCompl u ∧ PEtale p u :=
    ⟨_, _, inferInstance, _, AdicCompletionLimits.isCpl (I := 𝔰) (M := 𝔰.primeCompl) (Localization.AtPrime 𝔰), (PEtale.adicCompletion _ _ _).comp (ArtinAllFields.Stalk.etale_loc _)⟩
  obtain ⟨lo, m, -⟩ := c.isLocalRing le_rfl
  have cnl : IsCNL A := @ArtinSoluble.CA.IsCNL.mk A _ lo c.noetherian (m ▸ c.complete)
  obtain ⟨g, (rfl : ξ = u.map g)⟩ := c.lift (y := ξ) ⟨ArtinAllFields.complete_of_le (J := maximalIdeal B) inferInstance (IsNoetherian.noetherian _) (le.trans Ideal.le_radical),
    fun a ha => not_not.1 fun k => ha (h𝔰.ge k)⟩
  have : IsLocalHom g := ((local_hom_TFAE g).out 4 1).1 (m.ge.trans (Ideal.map_le_of_le_comap (K := (maximalIdeal B).comap g) h𝔰.le))
  rw [ArtinAllFields.Pt.centre_map] at seed
  have m : (p : A) ∈ maximalIdeal A := map_natCast u p ▸ (seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) : u p ∈ maximalIdeal A)
  refine ⟨A, _, cnl, et.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ m), u, g, ‹_›, ⟨⟨ArtinAllFields.Top.ResolutionSupport.complete u seed.eis_le, seed⟩, inferInstance, c.flat, et, ‹_›⟩, rfl, fun K V ne col => ?_⟩
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := V))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := V))
  exact .of_comp c (le_trans (Ideal.map_le_of_le_comap (K := maximalIdeal _) fun a m => map_nonunit (Ideal.Quotient.mk V) _ (h𝔰.le m)) (maximalIdeal_le_jacobson _)) col

theorem kill_tors [IsLocalRing C] (φ : B →+* C) (tf : tors O _ ≤ RingHom.ker (ξ.map φ)) (hp : IsUnit (p : C)) : ∃ s, IsUnit (φ s) ∧ ∀ a ∈ (tors O _).map ξ, s * a = 0 := by
  obtain ⟨P, _, un⟩ : ∃ P : Ideal B, P.IsPrime ∧ ∀ a, a ∉ P ↔ IsUnit (φ a) := ⟨(maximalIdeal C).comap φ, inferInstance, fun _ => not_not⟩
  suffices h : Sh.PatchedCrossing.LeAt P ((tors O _).map ξ) ⊥ from h.imp fun s h => ⟨(un s).1 h.1, h.2⟩
  rw [Sh.PatchedCrossing.LeAt.iff_map, Ideal.map_bot, le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
  refine Ideal.map_le_of_le_comap ((ξ.map (algebraMap B (Localization.AtPrime P))).augIdeal_le_ker.2 fun t o => Units.ext ?_)
  have e : φ (ξ.chr t) = 1 := congrArg Units.val ((ξ.map φ).augIdeal_le_ker.1 tf t o)
  obtain ⟨k, o⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_eq_one o
  have := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) (ξ.chr t - 1)).2
    ⟨⟨∑ i ∈ .range (p ^ k), (ξ.chr t : B) ^ i, (un _).2 (by simp only [map_sum, map_pow, e]; simpa using hp.pow k)⟩,
    (geom_sum_mul ..).trans (by rw [← Units.val_pow_eq_pow_val, ← map_pow, o, map_one, Units.val_one, sub_self])⟩
  rwa [map_sub, map_one, sub_eq_zero] at this

def side (m : ℕ) (c : Bool) (i : ℕ) : Bool := if i ≤ m then c else !c

theorem on_side (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) (seed : S.IsSeedPt ξ.centre) {Q : Ideal B} [q : Q.IsPrime] (on : Pa.toEnds.hat₀ (fun _ => true) ξ ≤ Q) (off : ¬ Th.sheet ξ ≤ Q)
    {m} (only : ∀ J, Sh.PatchedCrossing.fam ξ J ≤ Q → ∀ j : Fin n, J j ≠ J (j + 1) → j.1 = m) (c) : Sh.PatchedCrossing.fam ξ (side m c) ≤ Q := by
  have L := re.partI.atLevel hS n
  have nr : S.Near ξ := .of_complete seed
  obtain ⟨bd, cen⟩ : (S.bdry O _).map ξ ≤ Q ∧ ∀ a ∈ S.U, (ξ.chr (fun _ => a) : B) - 1 ∈ Q := by
    obtain ⟨A, _, _, _, u, g, _, ch, rfl, -⟩ := exists_base ξ seed
    rw [Sh.PatchedCrossing.hat₀_map re hS ch.near nr, Ideal.map_le_iff_le_comap, Ends.hat₀, (ScalarKoszulComplex.exists_word re hS ch).1] at on
    rw [L.sheet_map u g ch.near nr, Ideal.map_le_iff_le_comap] at off
    obtain ⟨r, m, nq⟩ := SetLike.not_le_iff_exists.1 off
    obtain ⟨k, h⟩ := (L.mem_sheet u ch.near ch.flat r).1 m
    exact ⟨Ideal.map_le_of_le_comap fun b m => (q.comap _).mem_of_pow_mem k (((q.comap g).mem_or_mem (on (h _ (Ideal.pow_mem_pow m k)))).resolve_right nq),
      fun a m => by have := Ideal.mem_comap.1 (on (Ideal.mem_sup_left (L.central u ch.near a m))); rwa [map_sub, map_one] at this⟩
  obtain ⟨J, le, k, lt, ne⟩ : ∃ J, Sh.PatchedCrossing.fam ξ J ≤ Q ∧ ∃ k ≤ n, J k ≠ J 0 := by by_contra! h; exact Sh.PatchedCrossing.bdry_iff.2 h bd
  have two (i) (l : i ≤ n) : J i = if i ≤ m then J 0 else J (m + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have : J i ≠ J (i + 1) → i = m := only J le ⟨i, l⟩
      clear * - this ih l; grind
  have eq (i : Fin (n + 1)) : side m c i = if c = J 0 then J i else !J i := by
    have a := two i i.is_le
    have b := two k lt
    have e : J (m + 1) = !J 0 := Bool.eq_not_iff.2 fun e => ne (by rw [b, e, ite_self])
    rw [a, e, side]
    by_cases l : i.1 ≤ m <;> cases c <;> cases J 0 <;> simp only [l] <;> rfl
  refine Sh.PatchedCrossing.fam_le.2 fun a u => ?_
  replace le := Sh.PatchedCrossing.fam_le.1 le a u
  by_cases e : c = J 0
  · simp only [eq, if_pos e]; exact le
  have : (fun _ => a : S.Tor (n + 1)) = (fun i : Fin (n + 1) => if J i then a else 1) * fun i : Fin (n + 1) => if side m c i then a else 1 := funext fun i => by
    simp only [Pi.mul_apply, eq, if_neg e]; cases J i <;> simp
  have one := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (cen a u)
  rwa [this, map_mul, Units.val_mul, map_mul, le, one_mul] at one
end

theorem exists_vec {L H : Type} {κ : Type*} [Field L] [AddCommGroup H] [Module L H] {Y : ArtinAllFields.OperatorCalculus.Cx A} {f : A →+* B} {g : B →+* L} (T : κ → (Y ⟶ Y)) (z) {j I t u r}
    (df : Defines f (maximalIdeal B) (T z) j I t) (be : Betti u Y r) (un : IsUnit (g (f u))) (le : I ≤ RingHom.ker g) {a : κ → Module.End L H}
    (eq : Sh.OperatorProjectors.Eqv (fun k => hm (g.comp f) j (T k)) a) :
    ∃ c, (∀ k, Htpy (T z ≫ T k) (T k ≫ T z) → a k c = g (t (T k)) • c) ∧ ∀ k (r : L), a k c = r • c → g (t (T k)) = r := by
  obtain ⟨v, V, hv, mo, cut⟩ := exists_cut T z df be
  obtain ⟨q, d⟩ := Mod.drazin_of_monic mo
  obtain ⟨c, ct⟩ := cut q d L g un
  obtain ⟨e, he⟩ := eq
  refine ⟨e c, fun k h => ?_, fun k r h => ?_⟩
  · have := ct.of_comm (w := .ι B k) (by
      rw [act_ι]; exact LinearMap.ext fun x => by simpa only [homologyMapAt_comp, Module.End.mul_apply] using (LinearMap.congr_fun (homologyMapAt_eq_of_homotopic (g.comp f) j h) x))
    rw [act_ι, hv] at this
    rw [← he, ← map_smul]; exact congrArg e this
  · obtain ⟨ζ, un, ei⟩ := ct.eigen
    have h : hm (g.comp f) j (T k) c = r • c := e.injective ((he k c).trans (h.trans (map_smul ..).symm))
    have := (ct.val (.ι B k)).symm
    rwa [act_ι, hv, h, map_smul, ct.fix ζ c un ei, ← sub_eq_zero, ← sub_smul, ct.ann, (Ideal.map_eq_bot_iff_le_ker g).2 le, Ideal.mem_bot, sub_eq_zero] at this

variable (x) in
structure Cells (τ : Ω → D.Ops (n + 1) S R) (𝔐 : Submonoid Ω) : Prop where
  one : τ 1 = 1
  mul : ∀ a b, τ (a * b) = τ a * τ b
  ex : ∀ (U : OpenSubgroup S.LevelClassGroup) (q : S.LevelClassGroup ⧸ U.toSubgroup), ∃ T ∈ 𝔐, ∃ la, D.Approx x (PerfectComplexOperators.cell A q) la ∧ ∀ᶠ i in Pat.StageUltrafilter₃, τ T i = D.katz (n + 1) S (D.kr 𝒪) S la i

theorem push_cell {R' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, Algebra W (R' j)] (φ : ∀ i : Pat.StageIndex₂, R i.1 →+* R' i.1)
    (w : ∀ i a, φ i (algebraMap W _ a) = algebraMap W _ a) (st : ∀ j, IsSt p (R j)) {x' : StageRingProduct R' →+* C} (f : A →+* C) (e : ∀ a, f (x a) = x' fun i => φ i (a i))
    {U : OpenSubgroup S.LevelClassGroup} {g : S.LevelClassGroup} {la} (ap : D.Approx x (fun h : S.LevelClassGroup => if h / g ∈ U then 1 else 0) la) {T : D.Ops (n + 1) S R}
    (h : ∀ᶠ i in Pat.StageUltrafilter₃, T i = D.katz (n + 1) S (D.kr 𝒪) S la i) :
    ∃ la, D.Approx x' (PerfectComplexOperators.cell C (g : S.LevelClassGroup ⧸ U.toSubgroup)) la ∧ ∀ᶠ i in Pat.StageUltrafilter₃, D.push S φ T i = D.katz (n + 1) S (D.kr 𝒪) S la i := by
  refine ⟨fun i => φ i ∘ la i, ⟨fun i => Pat.cls_comp (ap.cls i) _, fun a => (e fun i => la i (a i)).symm.trans ?_⟩, h.mono fun i h => ?_⟩
  · rw [ap.lim]; simp [PerfectComplexOperators.cell, QuotientGroup.eq_iff_div_mem]
  have z := ArtinAllFields.Cx.Side.isStdZ (D.isLev S i.2) (st i.1).nil (StageRingComparison.isKernel (N := n + 1) (D.kr 𝒪 i.2) (st i.1).nil) (ap.cls i)
  rw [Sh.Num.push, h]
  exact (Sh.Oper.zeta_push z le_rfl (φ i) le_rfl).trans (congrArg₂ (Sh.Oper.zeta _ _ _) (funext₂ fun _ _ => w i _) rfl)

variable {D 𝒪} in
theorem Cells.wk [IsLocalRing A] [IsNoetherianRing A] {τ : Ω → D.Ops (n + 1) S R} {𝔐} (h : Cells D 𝒪 x τ 𝔐) (lm : Pat.IsLim Pat.StageUltrafilter₃ x) (ok : y.Ok) {𝒜 : ℕ → _}
    (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) {la : List _} (ap : ∀ a ∈ la, ∃ l : S.LevelClassGroup → A, CyclicPatchedModules.IsLetter l ∧ D.Approx x l a) (k : ℕ) :
    PerfectComplexOperators.InWeakClosure₂ A ((fun T => D.patchedOperatorEnd x 𝒜 (τ T) y) '' 𝔐) (D.patchedOperatorEnd x 𝒜 (la.map (D.katz (n + 1) S (D.kr 𝒪) S)).prod y ^ k) := by
  simp only [← PerfectComplexOperators.act_apply D su]
  let G := 𝔐.map ((PerfectComplexOperators.act D y x su).comp ⟨⟨τ, h.one⟩, h.mul⟩)
  let M : Submonoid (End (D.patchedFlagComplex x 𝒜 y)) := ⟨⟨{a | PerfectComplexOperators.InWeakClosure₂ A (G : Set (End (D.patchedFlagComplex x 𝒜 y))) a}, fun a b => PerfectComplexOperators.InWeakClosure₂.mul (G := G) a b⟩, PerfectComplexOperators.InWeakClosure₂.of_mem G.one_mem⟩
  change PerfectComplexOperators.act D y x su _ ^ k ∈ M
  refine M.pow_mem (Submonoid.mem_comap.1 (Submonoid.list_prod_mem _ (List.forall_mem_map.2 fun a m => ?_))) k
  obtain ⟨l, hl, ap⟩ := ap a m
  refine PerfectComplexOperators.katz_inWeakClosure D su lm ok _ le_rfl hl ap fun U q => ?_
  obtain ⟨T, m, b, ap, e⟩ := h.ex U q
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have d := PerfectComplexOperators.dense D su lm ok (D.kr 𝒪) le_rfl ap (fun r => if r = q then 1 else 0) (𝔟 := ⊥) fun g => sub_eq_zero.2 (by simp [PerfectComplexOperators.cell])
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero, Fintype.sum_eq_single q fun r ne => by rw [if_neg ne, zero_smul], if_pos rfl, one_smul] at d
  refine ⟨T, m, Eq.trans (a := PerfectComplexOperators.act D y x su (τ T)) ?_ d⟩
  exact eq_of_heq (((PerfectComplexOperators.act_heq D su _).trans (heq_of_eq (PerfectComplexOperators.patF_map_congr_of_eventually_eq lm (e.mono fun i e => by simp only [e])))).trans (PerfectComplexOperators.act_heq D su _).symm)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
