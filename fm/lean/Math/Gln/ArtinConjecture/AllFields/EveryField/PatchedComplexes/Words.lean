import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.StageRings
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Stalk
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open IsLocalRing
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {W B : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] [∀ j, Module.Finite W (R j)] (𝒪 : OrdTh E W) [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [ArtinSoluble.CA.IsCNL B] {y : Datum (N + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A}

namespace ScalarKoszulComplex
open _root_.ArtinAllFields.OperatorCalculus ArtinSoluble.Iwasawa

theorem word_defines {O : Type} [CommRing O] [IsCoef p O] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) {n} {y : ArtinAllFields.Pt O (S.Tor (n + 1)) B}
    (seed : S.IsSeedPt y.centre) {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} (hz : Pa.IsSeedWord (.id (S.Tor (n + 1))) y.centre z) (e) : ∃ v,
    Defines y (maximalIdeal B) (Pa.on (.id _) e z) (CyclicPatchedModules.topDeg F (n + 1)) (Pa.toEnds.hat e y) v ∧ (e = (fun _ => true) → Pa.toEnds.hat e y ≤ Th.sheet y ∧
    ∀ w ∉ S, ∀ k, v ((Pa.ch (.id (S.Tor (n + 1)))).hecke _ (F.prime w) k) - (Th.hecke y (F.prime w)).coeff k ∈ Th.sheet y) := by
  have H := re.imports
  have A := re.partI.atLevel hS n
  have near : S.Near y := ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩
  have par : CyclicPatchedModules.IsPar (.id (S.Tor (n + 1))) := ⟨.id _, fun _ => rfl⟩
  have cm (I : Ideal (S.𝔸 O (n + 1))) : I.comap (push O (.id _)) = I := by ext; rw [Ideal.mem_comap, push_id]
  have ad : Pa.IsAdapted (.id _) y.centre y.centre z := ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h =>
    ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (seed.eis_le.trans (cm _).ge) (h.2.2 j m)⟩⟩
  have sy : S.IsSeedPt (y.pull (.id _)).centre := by rwa [Pt.pull_id]
  obtain ⟨v, df⟩ := H.defines hS.polar e par sy ad
  rw [Pt.pull_id] at df
  refine ⟨v, df, ?_⟩
  rintro rfl
  have d (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : B →+* R) [IsLocalHom q] := df R q <|
    let ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›; ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩
  have e : Pa.toEnds.hat (fun _ => true) y = Th.T y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun R _ _ _ q _ => by
    have nil := AdicCompletionLimits.nil_map seed q
    have k := H.ideal_eq hS.polar (fun _ => true) (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id])
    rw [Pt.pull_id] at k
    exact (d R q).2.1.symm.trans (k.trans ((re.gives.T_eq hS _ nil).symm.trans (A.T_map _ q near (AdicCompletionLimits.near_of_nil nil))))
  refine ⟨e.le.trans (le_sup_left.trans (re.partI.le_sheet hS near)), fun w hw k => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_⟩
  have nil := AdicCompletionLimits.nil_map seed q
  have nr := AdicCompletionLimits.near_of_nil nil
  have T := (Ideal.map_eq_bot_iff_le_ker q).2 ((le_sup_left.trans (re.partI.le_sheet hS near)).trans le)
  obtain ⟨-, id, V⟩ := d R q
  rw [e, T] at id
  rw [map_sub]
  refine id.le ((V _).iff.1 ?_)
  have := H.val_hecke hS.polar (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id]) hw k
  rwa [Pt.pull_id, ← re.gives.hecke_eq hS _ ⟨nil, (re.gives.T_eq hS _ nil).symm.trans ((A.T_map _ q near nr).trans T)⟩ w hw,
    A.hecke_map _ q near ((re.partI.on_map_iff hS near nr).2 le) w hw, Polynomial.coeff_map] at this

section
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'} {Y : ArtinAllFields.OperatorCalculus.Cx Λ} {Y' : ArtinAllFields.OperatorCalculus.Cx Λ'} (L : Lift φ Y Y')

theorem defines_lift {f : Λ' →+* B} {z j I v} (h : Defines (f.comp φ) (maximalIdeal B) z j I v) :
    ∃ v', Defines f (maximalIdeal B) (L.map z) j I v' ∧ ∀ T, v' (L.map T) - v T ∈ I := by
  obtain ⟨I', v', k⟩ := ArtinAllFields.OperatorCalculus.exists_defines (J := maximalIdeal B) (x := f) (L.cuts (h _ (Ideal.Quotient.mk (maximalIdeal B)) ⟨1, by simp⟩).1)
  refine ⟨v', fun C _ g n => ⟨(k C g n).1, (Cuts.ideal_lift L (x := g.comp f) (h C g n).1).trans (h C g n).2.1, (k C g n).2.2⟩,
    fun T => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ g _ le => ?_⟩
  obtain ⟨c, e, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing h g
  rw [map_sub]
  exact (e.trans ((Ideal.map_eq_bot_iff_le_ker g).2 le)).le (((Cuts.val_lift L (x := g.comp f) c).1 ((CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing k g).2.2 (L.map T))).iff.1 (V T))

theorem comm_lift {f : End Y} {l : List (End Y)} (h : ∀ a ∈ l, Htpy (a ≫ f) (f ≫ a)) : Htpy (L.map l.prod ≫ L.map f) (L.map f ≫ L.map l.prod) := by
  have k : Htpy (l.prod ≫ f) (f ≫ l.prod) := Mod.cl_eq.1 (show Commute (Mod.cl f) (Mod.clHom l.prod) by
    rw [map_list_prod]; exact .list_prod_right _ _ (List.forall_mem_map.2 fun a m => Mod.cl_eq.2 (h a m)))
  have k : Htpy (L.map (f * l.prod)) (L.map (l.prod * f)) := ⟨((L.C.F.mapHomotopy k.some).compRight _).compLeft _⟩
  rwa [map_mul, map_mul] at k
end

variable (x y) in
def operatorMonoidHom (𝒮 : Set (S.Fam (N + 1))) : D.Ops (N + 1) S R →* End (D.patchedFlagComplex x (D.supp 𝒮) y) :=
  have su (m) : D.X.IsSupp (D.lev S m) (D.supp 𝒮 m) := fun _ ⟨J, m, I₀, e, s⟩ _ s' => ⟨J, m, I₀, e, EndAndLeviPositions.spec_trans s s'⟩
  { toFun T := D.patchedOperatorEnd x _ T y
    map_one' := .trans (congrArg (patchingFunctor x).map (funext fun i => by exact dif_pos (su i.2))) ((patchingFunctor x).map_id _)
    map_mul' T U := .trans (congrArg (patchingFunctor x).map (funext fun i => by simp only [Pi.comp_apply, Oper.on, dif_pos (su i.2)]; rfl)) ((patchingFunctor x).map_comp _ _) }

theorem under_local (ok : y.Ok) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) : IsLocalHom δ := ⟨fun a => not_imp_not.1 fun m => by
  obtain ⟨a, n, rfl⟩ := (FixedFieldPlaces.mem_max (Pat.isLim W (S.Tor (N + 1))) (StageRingComparison.isStage_stageRing W _) a).1 m
  obtain ⟨φ, -, e⟩ := un
  exact (FixedFieldPlaces.mem_max l ok.ring _).2 ⟨_, fun i => (n i).map (φ i), (e a).symm⟩⟩

end ScalarKoszulComplex

theorem Num.exists_seedWord (large : S.Large) (ok : y.Ok) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) {𝔰 : Ideal (S.𝔸 (OO W) (N + 1))} [𝔰.IsPrime] (seed : S.IsSeedPt 𝔰) :
    ∃ z la, (Pat.real 𝒪.κ).IsSeedWord (.id (S.Tor (N + 1))) 𝔰 z ∧ List.Forall₂ (fun a => D.Approx x (T := S) (δ ∘ a)) z la := by
  obtain ⟨z, hz⟩ := 𝒪.real.imports.exists_seedWord large.toFull.ample large.l2.hypP (δ := .id (S.Tor (N + 1))) ⟨.id _, fun _ => rfl⟩ (𝔰 := 𝔰) (by
    rwa [show 𝔰.comap (ArtinSoluble.Iwasawa.push (OO W) (.id _)) = 𝔰 by ext; rw [Ideal.mem_comap, ArtinSoluble.Iwasawa.push_id]])
  have := ScalarKoszulComplex.under_local ok l un
  have := StageRingComparison.complete l
  have : ArtinSoluble.CA.IsCNL A := {}
  choose! la ap using fun a m => D.exists_approx l ((hz.letter a m).map δ)
  exact ⟨z, z.map la, hz, List.forall₂_map_right_iff.2 (List.forall₂_same.2 ap)⟩

theorem Num.word_lift (ok : y.Ok) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) {z la} (ap : List.Forall₂ (fun a => D.Approx x (T := S) (δ ∘ a)) z la) (lt : ∀ l ∈ z, CyclicPatchedModules.IsLetter l) (𝒮) :
    letI C := (Pat.real 𝒪.κ).ch (.id (S.Tor (N + 1))); ∃ L : ArtinAllFields.OperatorCalculus.Lift δ (C.Y 𝒮) (D.patchedFlagComplex x (D.supp 𝒮) y),
      L.map (C.word 𝒮 z) = D.patchedOperatorEnd x _ (la.map (D.katz _ S (D.kr 𝒪) S)).prod y ∧ ∀ v ∉ S.primes, ∀ k, L.map (C.hecke 𝒮 v k) = D.patchedOperatorEnd x _ (D.hecke _ S R v k) y := by
  have kr : D.IsEventuallySameKroneckerClass 𝒪.κ (D.kr 𝒪) := (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec
  obtain ⟨L, ze, he⟩ := kr.lift (𝒮 := 𝒮) (.inl rfl) ok l un
  refine ⟨L, (map_list_prod L.map _).trans (.trans (congrArg List.prod ?_) (map_list_prod (ScalarKoszulComplex.operatorMonoidHom D y x 𝒮) _).symm), he⟩
  induction ap with
  | nil => rfl
  | cons a _ ih => rw [List.forall_mem_cons] at lt; exact congrArg₂ List.cons (ze S le_rfl _ _ lt.1 a) (ih lt.2)

theorem Num.word_defines (large : S.Large) (ok : y.Ok) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) (f : A →+* B) (seed : S.IsSeedPt (δ.map f).centre) {z la}
    (hz : (Pat.real 𝒪.κ).IsSeedWord (.id (S.Tor (N + 1))) (δ.map f).centre z) (ap : List.Forall₂ (fun a => D.Approx x (T := S) (δ ∘ a)) z la) (e) :
    letI op T := D.patchedOperatorEnd x (D.supp (S.ends e (N + 1))) T y; letI Z := (la.map (D.katz (N + 1) S (D.kr 𝒪) S)).prod
    ∃ v, ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (op Z) (top (N + 1) D.K) ((Pat.real 𝒪.κ).toEnds.hat e (δ.map f)) v ∧ ∀ w ∉ S.primes, ∀ k,
      ArtinAllFields.OperatorCalculus.Htpy (op Z ≫ op (D.hecke _ S R w k)) (op (D.hecke _ S R w k) ≫ op Z) ∧
        (e = (fun _ => true) → v (op (D.hecke _ S R w k)) - (𝒪.Th.hecke (δ.map f) w).coeff k ∈ 𝒪.Th.sheet (δ.map f)) := by
  obtain ⟨v, df, val⟩ := ScalarKoszulComplex.word_defines 𝒪.real large seed hz e
  obtain ⟨L, ze, he⟩ := D.word_lift 𝒪 ok l un ap hz.letter (S.ends e _)
  obtain ⟨v', df, vv⟩ := ScalarKoszulComplex.defines_lift L df
  beta_reduce
  rw [← ze, show top (N + 1) D.K = CyclicPatchedModules.topDeg F (N + 1) by rw [top, D.deg_eq]; rfl]
  refine ⟨v', df, fun w n k => ?_⟩
  rw [← he w n]
  obtain ⟨w, rfl⟩ : ∃ u, F.prime u = w := ⟨_, F.prime_place w⟩
  have n := mt S.prime_mem_primes.2 n
  exact ⟨ScalarKoszulComplex.comm_lift L (List.forall_mem_map.2 fun a m => ScalarKoszulComplex.real_comm 𝒪.κ _ n k (.zeta S le_rfl a (hz.letter a m))),
    fun t => Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 ((val t).1 (vv _))).trans (Ideal.Quotient.eq.2 ((val t).2 w n k)))⟩

theorem Num.exists_defines (large : S.Large) (ok : y.Ok) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) (f : A →+* B) (seed : S.IsSeedPt (δ.map f).centre) :
    ∃ z : D.Ops (N + 1) S R, ∀ e, letI op T := D.patchedOperatorEnd x (D.supp (S.ends e (N + 1))) T y
      ∃ v, ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (op z) (top (N + 1) D.K) ((Pat.real 𝒪.κ).toEnds.hat e (δ.map f)) v ∧ ∀ w ∉ S.primes, ∀ k,
        ArtinAllFields.OperatorCalculus.Htpy (op z ≫ op (D.hecke _ S R w k)) (op (D.hecke _ S R w k) ≫ op z) ∧
          (e = (fun _ => true) → v (op (D.hecke _ S R w k)) - (𝒪.Th.hecke (δ.map f) w).coeff k ∈ 𝒪.Th.sheet (δ.map f)) := by
  obtain ⟨z, la, hz, ap⟩ := D.exists_seedWord 𝒪 large ok l un seed
  exact ⟨_, D.word_defines 𝒪 large ok l un f seed hz ap⟩

end ArtinAllFields.EF.Sh
