import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Occurrence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.Assembly.Support.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 : Set (D.Ops (n + 1) S R × C)} {𝔭 𝔯 : Ideal C} {L : Type} [Field L]
open Sh.OperatorProjectors

variable (𝒪 C δ) in
abbrev IsWord (z : List (S.LevelClassGroup → S.𝔸 (OO W) (n + 1))) : Prop := (Pat.real 𝒪.κ).IsSeedWord (.id (S.Tor (n + 1))) (δ.map (algebraMap A C)).centre z

section
open ArtinSoluble Iwasawa _root_.ArtinAllFields.OperatorCalculus
variable {O : Type} [CommRing O] [IsCoef p O] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O}

theorem comap_push_id (I : Ideal (S.𝔸 O (n + 1))) : I.comap (push O (.id _)) = I := by ext; rw [Ideal.mem_comap, push_id]

theorem word_spec (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) {y : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (near : S.Near y) {z} (hz : Pa.IsSeedWord (.id _) y.centre z) (e) :
    ∃ v, Defines y (maximalIdeal C) (Pa.on (.id _) e z) (CyclicPatchedModules.topDeg F (n + 1)) (Pa.toEnds.hat e y) v ∧ (e = (fun _ => true) → Pa.toEnds.hat e y ≤ Th.sheet y ∧
    ∀ w ∉ S, ∀ k, v ((Pa.ch (.id (S.Tor (n + 1)))).hecke _ (F.prime w) k) - (Th.hecke y (F.prime w)).coeff k ∈ Th.sheet y) := by
  have H := re.imports
  have A := re.partI.atLevel hS n
  have seed := near.seed
  have ad : Pa.IsAdapted (.id _) y.centre y.centre z := ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h =>
    ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (seed.eis_le.trans (comap_push_id _).ge) (h.2.2 j m)⟩⟩
  obtain ⟨v, df⟩ := H.defines hS e hz.par (by rwa [Pt.pull_id]) ad
  rw [Pt.pull_id] at df
  refine ⟨v, df, ?_⟩
  rintro rfl
  have d (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : C →+* R) [IsLocalHom q] := df R q <|
    let ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›; ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩
  have e : Pa.toEnds.hat (fun _ => true) y = Th.T y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun R _ _ _ q _ => by
    have nil := AdicCompletionLimits.nil_map seed q
    have k := H.ideal_eq hS (fun _ => true) (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id])
    rw [Pt.pull_id] at k
    exact (d R q).2.1.symm.trans (k.trans ((re.gives.T_eq hS _ nil).symm.trans (A.T_map _ q near (AdicCompletionLimits.near_of_nil nil))))
  have ts := le_sup_left.trans (re.partI.le_sheet hS near)
  refine ⟨e.le.trans ts, fun w hw k => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_⟩
  have nil := AdicCompletionLimits.nil_map seed q
  have nr := AdicCompletionLimits.near_of_nil nil
  have T := (Ideal.map_eq_bot_iff_le_ker q).2 (ts.trans le)
  obtain ⟨-, id, V⟩ := d R q
  rw [e, T] at id
  rw [map_sub]
  refine id.le ((V _).iff.1 ?_)
  have := H.val_hecke hS (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id]) hw k
  rwa [Pt.pull_id, ← re.gives.hecke_eq hS _ ⟨nil, (re.gives.T_eq hS _ nil).symm.trans ((A.T_map _ q near nr).trans T)⟩ w hw,
    A.hecke_map _ q near ((re.partI.on_map_iff hS near nr).2 le) w hw, Polynomial.coeff_map] at this
end

section
open _root_.ArtinAllFields.OperatorCalculus
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {Y : ArtinAllFields.OperatorCalculus.Cx Λ} {Y' : ArtinAllFields.OperatorCalculus.Cx Λ'} {z : End Y} {j : ℤ} {I : Ideal C} {v : End Y → C}

theorem defines_lift {φ : Λ →+* Λ'} {f : Λ' →+* C} (M : Lift φ Y Y') (df : Defines (f.comp φ) (maximalIdeal C) z j I v) :
    ∃ v', Defines f (maximalIdeal C) (M.map z) j I v' ∧ ∀ a, v' (M.map a) - v a ∈ I := by
  obtain ⟨I', v', d⟩ := ArtinAllFields.OperatorCalculus.exists_defines (x := f) (J := maximalIdeal C) (M.cuts (df _ (Ideal.Quotient.mk (maximalIdeal C)) ⟨1, by simp⟩).1)
  have : Defines (f.comp φ) (maximalIdeal C) z j I' fun a => v' (M.map a) := fun B _ g nil =>
    have c : Cuts ((g.comp f).comp φ) z j := (df B g nil).1
    ⟨c, (c.ideal_lift M).symm.trans (d B g nil).2.1, fun a => (c.val_lift M).1 ((d B g nil).2.2 _)⟩
  obtain ⟨rfl, k⟩ := this.unique (maximalIdeal_le_jacobson _) df
  exact ⟨v', d, k⟩

theorem defines_above {f : Λ →+* C} (df : Defines f (maximalIdeal C) z j I v) {i} (lt : j < i) : Defines f (maximalIdeal C) z i ⊤ 0 := fun B _ g nil => by
  have c := (df B g nil).1
  obtain ⟨k, e⟩ := c.above i lt
  have z0 : RankOneValues.rho (tens (g.comp f)) i (z ^ k) = RankOneValues.rho _ i 0 := RankOneValues.rho_congr _ (by rwa [sub_zero])
  rw [map_pow, map_zero] at z0
  have V (a r) : Val (g.comp f) z i a r := RankOneValues.val_iff.2 ⟨k, by simp [z0]⟩
  exact ⟨⟨c.riesz, fun _ h => c.above _ (lt.trans h), k, e.mono zero_le_one⟩, by rw [Ideal.map_top, Ideal.eq_top_iff_one]; exact Ideal.subset_span (V _ _), fun _ => V _ _⟩
end

variable (D x y) in
def operatorMonoidHom {𝒜 : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) : D.Ops (n + 1) S R →* End (D.patchedFlagComplex x 𝒜 y) where
  toFun T := D.patchedOperatorEnd x 𝒜 T y
  map_one' := by
    refine (congrArg (patchingFunctor x).map (funext fun i => ?_)).trans ((patchingFunctor x).map_id _)
    simp only [Oper.on, dif_pos (su i.2)]; rfl
  map_mul' T U := by
    refine (congrArg (patchingFunctor x).map (funext fun i => ?_)).trans ((patchingFunctor x).map_comp _ _)
    simp only [CategoryTheory.Pi.comp_apply, Oper.on, dif_pos (su i.2)]; rfl

variable (D 𝒪 C x y δ) in
def CutsOutEnds (Z : D.Ops (n + 1) S R) : Prop := ∀ e, ∃ v,
  ArtinAllFields.OperatorCalculus.Defines (algebraMap A C) (maximalIdeal C) (D.patchedOperatorEnd x (D.supp (S.ends e (n + 1))) Z y) (top (n + 1) D.K) ((Pat.real 𝒪.κ).toEnds.hat e (δ.map (algebraMap A C))) v ∧
  (e = (fun _ => true) → (Pat.real 𝒪.κ).toEnds.hat e (δ.map (algebraMap A C)) ≤ 𝒪.Th.sheet (δ.map (algebraMap A C)) ∧ ∀ w ∉ S.primes, ∀ k,
    v (D.patchedOperatorEnd x _ (D.hecke _ S R w k) y) - (𝒪.Th.hecke (δ.map (algebraMap A C)) w).coeff k ∈ 𝒪.Th.sheet (δ.map (algebraMap A C)))

namespace AtSeed
variable (h : AtSeed C x y δ)
include h

theorem near : S.Near (δ.map (algebraMap A C)) := .of_complete h.seed

variable (𝒪) in
theorem exists_word : ∃ z, IsWord C 𝒪 δ z :=
  𝒪.real.imports.exists_seedWord h.large.1.ample h.large.2.hypP ⟨.id _, fun _ => rfl⟩ (by rw [comap_push_id]; exact h.seed)

theorem isCutter {z} (hz : IsWord C 𝒪 δ z) {la : _ → _} (ap : ∀ l ∈ z, D.Approx x (δ ∘ l) (la l)) :
    CutsOutEnds D C 𝒪 x y δ (z.map fun l => D.katz (n + 1) S (D.kr 𝒪) S (la l)).prod := fun e => by
  have := h.finite
  obtain ⟨M, a, b⟩ := Num.IsEventuallySameKroneckerClass.lift (κ := D.kr 𝒪) (𝒮 := S.ends e (n + 1)) (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec (.inl rfl) h.ok h.lim h.under
  obtain ⟨v, df, k⟩ := word_spec 𝒪.real h.large h.near hz e
  obtain ⟨v', d, s⟩ := defines_lift (f := algebraMap A C) M df
  refine ⟨v', ?_, fun t => ⟨(k t).1, fun w m i => ?_⟩⟩
  · have e : M.map ((Pat.real 𝒪.κ).on (.id _) e z) = D.patchedOperatorEnd x _ (z.map fun l => D.katz (n + 1) S (D.kr 𝒪) S (la l)).prod y := by
      refine (map_list_prod M.map _).trans (.trans ?_ (map_list_prod (operatorMonoidHom D x y (D.supp_isSupp _)) _).symm)
      rw [List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun l m => a S le_rfl l _ (hz.letter l m) (ap l m))
    rw [← e, top, D.deg_eq]; exact d
  · have := (k t).2 w.place (mt S.mem_primes.2 m) i
    rw [F.prime_place] at this
    rw [← b w m, ← sub_add_sub_cancel]; exact add_mem ((k t).1 (s _)) this

theorem torChr (φ : A →+* L) (a) : y.torChr (φ.comp x) a = (δ.map φ).chr a := by
  obtain ⟨ψ, e, k⟩ := h.under
  conv_rhs => rw [← Finset.univ_prod_mulSingle a, map_prod]
  refine Finset.prod_congr rfl fun i _ => Units.ext (congrArg φ ?_)
  have := k fun j => Pat.StageRing.of W (S.emb i (a i) : Pat.Qt (S.Tor (n + 1)) j.1)
  rw [Pat.lim_of (h := tendsto_const_nhds)] at this
  simp only [e] at this
  exact this.symm

theorem mem_fams_ker_of_contributes (g : C →+* L) {J} (c : S.Contributes (y.torChr ((g.comp (algebraMap A C)).comp x)) J) : J ∈ contributingFamilies δ (RingHom.ker g) :=
  ⟨c.1, (δ.map (g.comp (algebraMap A C))).augIdeal_le_ker.2 (by rintro _ ⟨a, m, rfl⟩; rw [← h.torChr]; exact c.2 a m)⟩

theorem interior {g : C →+* L} (int : contributingFamilies δ (RingHom.ker g) = ∅) {𝒜 : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) :
    (∃ u r, IsUnit (g (algebraMap A C u)) ∧ Betti u (D.patchedFlagComplex x 𝒜 y) r) ∧
      ∀ j, Eqv (fun T => hm (g.comp (algebraMap A C)) j (D.patchedOperatorEnd x 𝒜 T y)) fun T => hm (g.comp (algebraMap A C)) j (D.patchedOperatorEnd x ⊥ T y) := by
  obtain ⟨u, ne, ⟨c, e⟩, i⟩ := y.exists_dvd_idle_of_not_contributes x (g.comp (algebraMap A C)) (h.disc.map g).ne_zero
  have ak := D.akin (𝒜' := ⊥) h.ok h.large.1 h.lim su (fun _ _ m _ _ => m) fun m I f c => (c (i _ (D.isFamily_fam f m) fun c => int.le (h.mem_fams_ker_of_contributes g c))).elim
  obtain ⟨r, be⟩ := (D.betti_and_perf_ocx h.ok (factorsThroughGerm_of_isLim h.lim) (.inl rfl) h.nb).1
  refine ⟨⟨u, r, ne.isUnit, ak.1 r fun i => (be i).imp fun k hk => ?_⟩, fun j => ak.2 _ j ne.isUnit⟩
  rw [e, mul_comm, mul_pow, mul_smul]; exact hk.smul _

theorem cut {g : C →+* L} (int : contributingFamilies δ (RingHom.ker g) = ∅) {𝒮 : Set (S.Fam (n + 1))} {Z j I t}
    (df : ArtinAllFields.OperatorCalculus.Defines (algebraMap A C) (maximalIdeal C) (D.patchedOperatorEnd x (D.supp 𝒮) Z y) j I t) :
    ∃ Q v c, Cut g (fun T => hm (g.comp (algebraMap A C)) j (D.patchedOperatorEnd x ⊥ T y)) Z Q I v c ∧ ∀ T, v (.ι C T) = t (D.patchedOperatorEnd x _ T y) := by
  obtain ⟨⟨u, r, un, be⟩, e⟩ := h.interior int (D.supp_isSupp 𝒮)
  obtain ⟨v, V, a, mo, k⟩ := exists_cut (fun T => D.patchedOperatorEnd x _ T y) Z df be
  obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic mo
  obtain ⟨c, k⟩ := (e j).cut (k q d L g un)
  exact ⟨_, v, c, k, a⟩
end AtSeed

end ArtinAllFields.EF.MC.MainConjecturePropagation
