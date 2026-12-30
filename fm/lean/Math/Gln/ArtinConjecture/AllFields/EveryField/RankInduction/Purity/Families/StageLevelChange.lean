import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.CohomologyLines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Sh (StageRingProduct sqMap Datum Kos kos)

theorem cones_of {Ω Ω' L : Type*} {κ : Type} [Fintype κ] {A A' C C' : ArtinAllFields.OperatorCalculus.Cx R} {a : Ω → (A ⟶ A)} {a' : Ω' → (A' ⟶ A')} {b : Ω → (C ⟶ C)} {b' : Ω' → (C' ⟶ C')}
    (q : InductionComplexes.Eqv b a) (q' : InductionComplexes.Eqv b' a') (X : L → Ω) (X' : L → Ω') (h : κ → Ω) (s c : κ → R) (comm) (e : C' ≅ kos.obj ⟨C, fun k => s k • b (h k) - c k • 𝟙 _, comm⟩)
    (ex : ∀ l, ∃ t, b' (X' l) ≫ e.hom = e.hom ≫ kos.map t ∧ t.1 = b (X l)) :
    Cones (Set.range .inr) (Sum.elim (fun l => a (X l)) fun k => s k • a (h k) - c k • 𝟙 _) (Sum.elim (fun l => a' (X' l)) 0) := by
  choose t te tb using ex
  have : Cones (Set.range .inr) (Sum.elim (fun l => a (X l)) fun k => s k • a (h k) - c k • 𝟙 _) fun g => (Sum.elim t (Sh.PatchedBaseChange.opU _) g).1 :=
    Cones.refl.iso fun j => (of_eqv q.symm j).imp fun f (k : ∀ g z, f _ = hm j _ (f z)) => by rintro (l | l) z <;> simp [tb, k, Sh.PatchedBaseChange.opU, homologyMap_sub₃, homologyMap_smul₆]
  have : Cones _ _ fun g => kos.map (Sum.elim t (Sh.PatchedBaseChange.opU _) g) := this.kos (Set.range_comp ..).symm Finset.univ.toList
  refine this.iso fun j => ?_
  obtain ⟨f, k : ∀ g z, f _ = hm j _ (f z)⟩ := of_eqv (InductionComplexes.Eqv.iso e te).symm j
  obtain ⟨f', k' : ∀ g z, f' _ = hm j _ (f' z)⟩ := of_eqv q' j
  exact ⟨f.trans f', by rintro (l | l) z <;> simp [k, k', kos_null]⟩

section
open ArtinAllFields.Cx Ch Sh.ExactFreeChains
theorem push_push {K : Type} [Field K] [NumberField K] {X : Side p K} {S T U} (Z : Sh.Oper n R X S) (φ : R →+* B) (ψ : B →+* H) (l : T ⊆ S) (l' : U ⊆ T) :
    (Z.push φ T).push ψ U = Z.push (ψ.comp φ) U := Sh.Oper.injective_operator_ch <| funext fun C'' => LinearMap.ext <| by
  obtain ⟨C', v, a⟩ := exists_res ψ l' C''
  obtain ⟨C, w, b⟩ := exists_res φ l C'
  refine a.bijective.2.forall.2 (b.bijective.2.forall.2 fun x => ?_)
  replace a := a.isChange; replace b := b.isChange
  have : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  have c : IsChange (v.comp w) (sy C) (sy C'') := ⟨b.act.trans a.act, fun γ f => (congrArg (v ∘ ·) (b.eqv γ f)).trans (a.eqv γ _),
    fun s f m => a.sub s _ (b.sub s f m), fun s f m => a.null s _ (b.null s f m)⟩
  have e (x) : change v (sy C') (sy C'') (change w (sy C) (sy C') x) = change (v.comp w) (sy C) (sy C'') x := by
    refine Sys.Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
    rw [b.of m, c.of m, a.of (b.sub s f m)]; rfl
  rw [Sh.Oper.ov_ch_push_ch ψ l' _ C' C'' v a, Sh.Oper.ov_ch_push_ch φ l _ C C' w b, e, e, Sh.Oper.ov_ch_push_ch _ (l'.trans l) _ C C'' _ c]
end

variable (n S T) in
abbrev New : Type := {v : Sh.Tame T // v.1.1 ∉ S.primes} × Fin (n + 1)

variable {A A' C : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)] [∀ j, CommRing (C j)] [∀ j, Algebra ℤ_[p] (A j)] [∀ j, Algebra ℤ_[p] (A' j)] [∀ j, Algebra ℤ_[p] (C j)]

theorem cones_gen {𝔫 : Sh.Num D.K} [st : ∀ j, Sh.IsSt p (C j)] {y : Datum (n + 1) (StageRingProduct A) S} {y' : Datum (n + 1) (StageRingProduct A') T} (ok : y.Ok) (ok' : y'.Ok) (un : IsUnit (p : R))
    {z : StageRingProduct C →+* R} (ae : Sh.FactorsThroughGerm z) {φ φ' x x'} (e : x = z.comp (sqMap (R := A) φ)) (e' : x' = z.comp (sqMap (R := A') φ')) (ex : (y'.map (sqMap φ')).Extends (y.map (sqMap φ)))
    {V V'} (fin : ∃ c, 𝔫.IsFin y (p ^ c) V) (fin' : ∃ c, 𝔫.IsFin y' (p ^ c) V')
    (bc : ∃ U : Sh.Tower _ 𝔫.K C, Sh.IsTower (ArtinAllFields.Cx.wild p _) U ∧ (∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (V i) (U i))) ∧ ∀ i, Nonempty (Sh.ComplexBaseChangeData (φ' i) (V' i) (U i)))
    {L : Type*} (X : L → 𝔫.Ops (n + 1) S A) (X' : L → 𝔫.Ops (n + 1) T A') (res : ∀ l, ∀ᶠ i in Pat.StageUltrafilter₃, 𝔫.push S φ' (X' l) i = 𝔫.push S φ (X l) i) :
    Cones (Set.range .inr) (Sum.elim (fun l => InductionComplexes.ops x y id V (X l)) fun k : New n S T =>
      (-1 : R) ^ (k.2.1 + 1) • InductionComplexes.ops x y id V (𝔫.hecke _ S A k.1.1 (k.2 + 1)) - x' (y'.s k.1 k.2) • 𝟙 _) (Sum.elim (fun l => InductionComplexes.ops x' y' id V' (X' l)) 0) := by
  obtain ⟨U, tw, b, b'⟩ := bc
  have key := cones_of (InductionComplexes.eqv_change ok un ae e fin b) (InductionComplexes.eqv_change ok' un ae e' fin' b') X X' (fun k : New n S T => 𝔫.hecke _ S A k.1.1 (k.2 + 1))
    (fun k => (-1) ^ (k.2.1 + 1)) fun k => x' (y'.s k.1 k.2)
  have h := 𝔫.change_level (InductionComplexes.datum_valid_map ok st φ) ae (.inl rfl) (InductionComplexes.datum_valid_map ok' st φ') ex tw
  have hk : 𝔫.hecke (n + 1) S C = fun v k => 𝔫.push S φ (𝔫.hecke _ S A v k) := funext₃ fun v k i => by
    by_cases m : 𝔫.pl v i.2 ∈ 𝔫.lev S i.2
    · simp only [Sh.Num.push, Sh.Num.hecke, Sh.Oper.hecke, if_pos m]; exact (Sh.Oper.pushHom (φ i) subset_rfl).map_zero.symm
    · exact (Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ m k).symm
  generalize 𝔫.hecke (n + 1) S C = hh at h hk
  subst hk e'
  obtain ⟨comm, E, h⟩ := h
  exact key comm E fun l => (h (𝔫.push T φ' (X' l))).imp fun t h => ⟨h.2, h.1.trans (NatTrans.congr_app
    (Sh.patchOp_congr 𝔫.X (𝔫.lev S) z _ ⊥ _ _ ae ((res l).mono fun i k => (push_push (X' l i) (φ' i) (.id _) subset_rfl (𝔫.lev_mono S ex.le _)).trans k)) _)⟩

variable (𝔱 : ComplexChoices W D) (hb : b + D.N ≤ n + 1) (y : Datum (n + 1) (StageRingProduct A) S) (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* A i.1) (w : StageRingProduct A) (r : ∀ i : StageIndex₂, 𝔱.V.ι → Fin D.N → A i.1)

def twr : Test → Sh.Tower (n + 1) 𝔱.𝔫.K A
  | .ord => 𝔱.𝔫.ordWild y
  | .comp => (𝔱.𝔫.blkWild y (InductionComplexes.block 𝔱 hb)).obj fun i => CochainComplex.mappingCone (𝔱.V.toCrit 0 (r i) 𝔱.V.𝒱 𝔱.V.k (j i))
  | .crit => (𝔱.𝔫.blkWild y (InductionComplexes.block 𝔱 hb)).obj fun i => 𝔱.V.test (𝔱.V.crit 𝔱.V.𝒱 𝔱.V.k (j i) (w i)) 0 (r i)

variable {y}

theorem tower_baseChange (ok : y.Ok) [∀ j, Sh.IsSt p (C j)] (φ : ∀ i : StageIndex₂, A i.1 →+* C i.1) (t i) :
    Nonempty (Sh.ComplexBaseChangeData (φ i) (twr 𝔱 hb y j w r t i) (twr 𝔱 hb (y.map (sqMap φ)) (fun i u => (φ i).comp (j i u)) (fun i => φ i (w i)) (fun i u a => φ i (r i u a)) t i)) := by
  have nil (j) := (ok.ring j).nil
  have cr (w) := (𝔱.V.isTest_crit 𝔱.V.𝒱 𝔱.V.k 0 nil j w r (InductionComplexes.two_lt D)).isTower _
  cases t <;> rw [twr, twr]
  · exact 𝔱.𝔫.nonempty_baseChange_ordWild _ ok i
  · obtain ⟨_, _, h⟩ := 𝔱.V.exists_baseChange_comm_toCrit 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (InductionComplexes.two_lt D) (nil _) (φ i)
    obtain ⟨B, -⟩ := An.KosBC.cone h
    exact 𝔱.𝔫.nonempty_baseChange_blkWild (B := InductionComplexes.block 𝔱 hb) φ ok 𝔱.V.set_le (InductionComplexes.isTower_cone ((𝔱.V.isTest_alg _ _ _ nil j r).isTower _) (cr fun _ => 0) _) i B
  · obtain ⟨B⟩ := 𝔱.V.nonempty_baseChange_critical_test 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (InductionComplexes.two_lt D) (nil _) (φ i) (w i)
    exact 𝔱.𝔫.nonempty_baseChange_blkWild (B := InductionComplexes.block 𝔱 hb) φ ok 𝔱.V.set_le (cr w) i B

theorem isTower_twr (ok : y.Ok) (t) : Sh.IsTower (ArtinAllFields.Cx.wild p _) (twr 𝔱 hb y j w r t) := by
  have nil (j) := (ok.ring j).nil
  have cr (w) := (𝔱.V.isTest_crit 𝔱.V.𝒱 𝔱.V.k 0 nil j w r (InductionComplexes.two_lt D)).isTower _
  have k {π} (h : Sh.IsTower 𝔱.V.set π) : Sh.IsTower (ArtinAllFields.Cx.wild p _) ((𝔱.𝔫.blkWild y (InductionComplexes.block 𝔱 hb)).obj π) := ⟨h.1.imp fun c k i a l => (Sh.ind _).map_isZero (k i a l),
    fun i a => Sh.isMod_par 𝔱.𝔫.X (Sh.PatchedBaseChange.fin_wild 𝔱.𝔫 S) (nil i.1) (Sh.PatchedBaseChange.smooth_wild 𝔱.𝔫 ok i) (B := InductionComplexes.block 𝔱 hb) 𝔱.V.set_le (h.mod i a)⟩
  cases t <;> rw [twr]
  exacts [Sh.Num.IsFin.ord.isTower ok, k (InductionComplexes.isTower_cone ((𝔱.V.isTest_alg _ _ _ nil j r).isTower _) (cr fun _ => 0) _), k (cr w)]

theorem twr_congr_of_delta_eq {y' : Datum (n + 1) (StageRingProduct A) T} (ok : y.Ok) (ok' : y'.Ok) (h : ∀ k (v : WildPrime D.K) (g : Dec v.1), y.δ k (S.loc v.1.place g.1) = y'.δ k (T.loc v.1.place g.1)) (t) :
    twr 𝔱 hb y j w r t = twr 𝔱 hb y' j w r t := by
  replace h (k a) : y.δ k (𝔱.𝔫.toH S a) = y'.δ k (𝔱.𝔫.toH T a) := by
    have := Sh.ChartTwist.wildPartLimit_ext 𝔱.𝔫 ((y.δ k).comp (T.mapH S le_rfl : T.H →* S.H)) (y'.δ k) (ArtinAllFields.Cx.wild p _)
      (fun v m w _ g d => .trans (congrArg (y.δ k) (T.levelNormHom_loc S le_rfl m g.2)) (h k ⟨v, w⟩ ⟨g, d⟩)) a
    rw [Sh.FixedFieldPlaces.wildPartLimit_part] at this
    refine .trans (congrArg (y.δ k) (.symm ((𝔱.𝔫.map_lim_eq_lim_part T S fun _ => ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p _) a).trans ?_))) this
    simp only [ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (𝔱.𝔫.isLev T _).wild, Sh.FixedFieldPlaces.wildPartLimit_apply]
  have e (i) : 𝔱.𝔫.X.wt (ArtinAllFields.Cx.wild p _) (𝔱.𝔫.stageCharacter₂ y i) = 𝔱.𝔫.X.wt (ArtinAllFields.Cx.wild p _) (𝔱.𝔫.stageCharacter₂ y' i) := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, 𝔱.𝔫.stageCharacter_part_wild ok, 𝔱.𝔫.stageCharacter_part_wild ok', Datum.map, h]
  have a : 𝔱.𝔫.ordWild y = 𝔱.𝔫.ordWild y' := funext fun i => congrArg (fun 𝔅 => Sh.one.obj ((Sh.ind 𝔅).obj (.trivial (A i.1) Unit (A i.1)))) (by rw [Sh.psRel, Sh.psRel, e])
  have b (B : Sh.Blk _ D.N _) : 𝔱.𝔫.blkWild y B = 𝔱.𝔫.blkWild y' B := congrArg Functor.pi (funext fun i => congrArg (fun 𝔅 => Sh.onComplexes (Sh.ind 𝔅)) (by rw [Sh.parRel, Sh.parRel, e]))
  cases t <;> simp only [twr, a, b]

theorem exists_common_baseChange_tower [st : ∀ j, Sh.IsSt p (C j)] {y' : Datum (n + 1) (StageRingProduct A') T} (ok : y.Ok) (ok' : y'.Ok) (φ : ∀ i : StageIndex₂, A i.1 →+* C i.1) (φ' : ∀ i : StageIndex₂, A' i.1 →+* C i.1)
    {j w r j' w' r' t V V'} (e : V = twr 𝔱 hb y j w r t) (e' : V' = twr 𝔱 hb y' j' w' r' t)
    (h : ∀ k (v : WildPrime D.K) (g : Dec v.1) i, φ i ((y.at_ i).δ k (S.loc v.1.place g.1)) = φ' i ((y'.at_ i).δ k (T.loc v.1.place g.1)))
    (hj : ∀ i u a, φ i (j i u a) = φ' i (j' i u a)) (hw : ∀ i, φ i (w i) = φ' i (w' i)) (hr : ∀ i u a, φ i (r i u a) = φ' i (r' i u a)) :
    ∃ U : Sh.Tower _ 𝔱.𝔫.K C, Sh.IsTower (ArtinAllFields.Cx.wild p _) U ∧ (∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (V i) (U i))) ∧ ∀ i, Nonempty (Sh.ComplexBaseChangeData (φ' i) (V' i) (U i)) := by
  subst e e'
  have a := tower_baseChange 𝔱 hb j w r ok φ t
  rw [twr_congr_of_delta_eq 𝔱 hb _ _ _ (InductionComplexes.datum_valid_map ok st φ) (InductionComplexes.datum_valid_map ok' st φ') fun k v g => Units.ext (funext (h k v g))] at a
  simp only [hw, hr, show ∀ i u, (φ i).comp (j i u) = (φ' i).comp (j' i u) from fun i u => RingHom.ext (hj i u)] at a
  exact ⟨_, isTower_twr 𝔱 hb _ _ _ (InductionComplexes.datum_valid_map ok' st φ') t, a, tower_baseChange 𝔱 hb j' w' r' ok' φ' t⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
