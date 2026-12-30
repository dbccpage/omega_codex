import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SimpleTransformLemmas.CharacterExtensionality
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

namespace Ex.SimpleTransformLemmas
variable {𝔫 : Sh.Num D.K} {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* A) {y : Sh.Datum n (Sh.StageRingProduct R) S} (ok : y.Ok) {Ω : Type*} (𝔐 : Set Ω) (T T' : Ω → 𝔫.Ops n S R)
  (U V : Sh.Tower n 𝔫.K R) (e : ∀ a ∈ 𝔐, 𝔫.op x ⊥ (T' a) = 𝔫.op x ⊥ (T a))
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

variable (y) in
abbrev chartOrdinaryComplex : OrdinaryComplexParts A Ω := ⟨(UnipotentRadical₂.patchedChartComplex 𝔫 x y).obj U, fun a => UnipotentRadical₂.opW 𝔫 x y (T a) U⟩

include ok e

theorem isTr_gen (c γ) (h : UnipotentRadical₂.IsTransform₂ 𝔫 x y (V := U) (W := V) c γ) : (chartOrdinaryComplex x y T U).IsTr (chartOrdinaryComplex x y T' V) 𝔐 c γ := by
  refine ⟨(h.isChainMap_of_isTransform ok :), fun a m => ?_⟩
  have k : (chartOrdinaryComplex x y T' V).op a = UnipotentRadical₂.opW 𝔫 x y (T a) V := NatTrans.congr_app (e a m) _
  rw [k]; exact (h.inter ok (T a) :)

theorem sees_gen {Z I} {q : U ⟶ Z} {q' : V ⟶ Z} (r : UnipotentRadical₂.IsRed 𝔫 I q) (r' : UnipotentRadical₂.IsRed 𝔫 I q') (fg : I.FG) (s : ∀ i k, Sh.IsSmoothRep ((U i).X k)) (s' : ∀ i k, Sh.IsSmoothRep ((V i).X k))
    {ψ : A →+* B} (le : I.map x ≤ RingHom.ker ψ) (u : A) (un : IsUnit (ψ u)) (γ : CyclicPatchedModules.Mat ((UnipotentRadical₂.patchedChartComplex 𝔫 x y).obj U) ((UnipotentRadical₂.patchedChartComplex 𝔫 x y).obj V))
    (h : ∀ r z, (((UnipotentRadical₂.patchedChartComplex 𝔫 x y).map q').f r).hom (γ r r z) = u • (((UnipotentRadical₂.patchedChartComplex 𝔫 x y).map q).f r).hom z) (i) (c : Vec ((chartOrdinaryComplex x y T U).bc ψ).X i) :
    (chartOrdinaryComplex x y T U).SeesAt (chartOrdinaryComplex x y T' V) 𝔐 ψ (fun a => c.val (((chartOrdinaryComplex x y T U).bc ψ).op a)) i 0 γ := by
  refine sees_red (X := chartOrdinaryComplex x y T U) (Y := chartOrdinaryComplex x y T' V) (chartOrdinaryComplex x y T Z) ((UnipotentRadical₂.patchedChartComplex 𝔫 x y).map q) ((UnipotentRadical₂.patchedChartComplex 𝔫 x y).map q')
    (r.patch x ok fg s :) (r'.patch x ok fg s' :) le (InductionComplexes.ops_map (x := x) y T q :) (fun a m => ?_) un h i c
  have k : (chartOrdinaryComplex x y T Z).op a = UnipotentRadical₂.opW 𝔫 x y (T' a) Z := NatTrans.congr_app (e a m).symm _
  rw [k]; exact (InductionComplexes.ops_map (x := x) y T' q' a :)
end Ex.SimpleTransformLemmas

namespace Ex.Stages
variable {𝔣 : Frame W n S} {ρ : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 ρ) (𝔫 : Sh.Num D.K) (σ : CharacterOrdering D n)

variable (𝔣 ρ) in
theorem nonempty [Nontrivial A] : Nonempty (Stages 𝔣 ρ) := by
  obtain ⟨R, _, _, _, φ, x, a, b, c, d, e⟩ := SimpleTransformLemmas.exists_stages (p := p) (W := W) (Λ := 𝔣.Λ) (O := OO 𝔣.Λ) (l := Sh.lim _)
    (Sh.isSt_st fun h => IsScal.p_mem (O := W) (by simpa using h.map MvPowerSeries.constantCoeff))
    (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.isLim_lim 𝔣.Λ)) (Sh.lim_red _) ρ 𝔣.framePermuteCharacters 1 𝔣.framePermuteCharacters_one 𝔣.exists_permΛ
  exact ⟨⟨R, φ, x, a, b, c, d, e⟩⟩

def ofΛ : 𝔣.Λ →+* Sh.StageRingProduct 𝔰.R := (Sh.sqMap (R := Sh.TruncatedStageRing 𝔣.Λ) fun i => 𝔰.φ σ i.1).comp (algebraMap _ _)

theorem x_ofΛ (a) : 𝔰.x (𝔰.ofΛ σ a) = ρ (𝔣.framePermuteCharacters σ (ultraLimitHom _ fun _ => a)) := by
  rw [← Sh.lim_red]; exact (RingHom.congr_fun (𝔰.eq σ) _).symm

theorem wildIdeleCharacter_val (i a) : (UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y σ) i a).val = 𝔰.ofΛ σ (𝔣.y.δ i (𝔫.toH S a)) := by
  rw [UnipotentRadical₂.wildIdeleCharacter, MonoidHom.comp_apply]; generalize 𝔫.toH S a = h; rfl

theorem ofΛ_fixed {a : 𝔣.Λ} (h : permuteCharacters _ σ (𝔣.ι (ultraLimitHom _ fun _ => a)) = 𝔣.ι (ultraLimitHom _ fun _ => a)) : 𝔰.ofΛ σ a = 𝔰.ofΛ 1 a := by
  refine funext fun i => 𝔰.ker σ 1 a a (congrArg ρ ?_) i.1
  rw [𝔣.framePermuteCharacters_one, RingHom.id_apply, ← sub_eq_zero, ← Ideal.mem_bot, ← 𝔣.inj, Ideal.mem_comap, 𝔣.ι.map_sub, ← h]
  exact 𝔣.iota_framePermuteCharacters σ _

theorem wildIdeleCharacter_congr (τ : CharacterOrdering D n) {V i k} (h : ∀ v : WildPrime D.K, 𝔫.pl v.1 0 ∈ V → σ v i = τ v k) (a) :
    UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y σ) i (ArtinAllFields.Cx.part V a) = UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y τ) k (ArtinAllFields.Cx.part V a) := by
  rw [Units.ext_iff, wildIdeleCharacter_val, wildIdeleCharacter_val]
  exact SimpleTransformLemmas.chr_ext 𝔫 _ _ _ _ V (fun v m g => funext fun j => 𝔰.ker σ τ _ _
    (congrArg ρ (((𝔣.framePermuteCharacters_delta σ v g i).trans (congrArg _ (h v m))).trans (𝔣.framePermuteCharacters_delta τ v g k).symm)) j.1) a

theorem sharp_eq : 𝔫.sharp (𝔰.y σ) = 𝔫.sharp (𝔰.y 1) := by
  refine SimpleTransformLemmas.sharp_congr 𝔫 (funext₂ fun v i => 𝔰.ofΛ_fixed σ (a := 𝔣.y.η v i) ?_) (funext₂ fun v i => 𝔰.ofΛ_fixed σ (a := 𝔣.y.s v i) ?_)
  · rw [𝔣.η]; exact congrArg (·.η ⟨v.1.1, v.2⟩ i) (uT_map_permuteCharacters (O := OO W) σ)
  · rw [𝔣.s, map_mul, permuteCharacters_rev, map_pow, map_neg, map_one]
theorem wildIdeleCharacter_perm (v : WildPrime D.K) (i a) : UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y σ) i (ArtinAllFields.Cx.part {𝔫.pl v.1 0} a) = UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y 1) (σ v i) (ArtinAllFields.Cx.part {𝔫.pl v.1 0} a) :=
  𝔰.wildIdeleCharacter_congr 𝔫 σ 1 (fun _ m => congrArg (σ · i) (SimpleTransformLemmas.wildPrime_eq_of_place_eq 𝔫 m)) a
theorem op_eq {T : 𝔣.Ops 𝔫} (h : 𝔣.IsConst T) : 𝔫.op 𝔰.x ⊥ (𝔰.push 𝔫 σ T) = 𝔫.op 𝔰.x ⊥ (𝔰.push 𝔫 1 T) := by
  refine Sh.patchOp_congr _ _ _ _ _ _ _ 𝔰.ae (Filter.Eventually.mono h fun i h => ?_)
  obtain ⟨s, e⟩ := 𝔰.sub σ i.1
  simp only [push, Sh.Num.push]
  rw [e, SimpleTransformLemmas.push_push, Sh.Oper.push_eq s.toRingHom subset_rfl _ ((Sh.Oper.over_iff_chainMap_over _ _).1 (h s))]
theorem locDeg_eq (v : WildPrime D.K) : ArtinAllFields.Cx.locDeg p (𝔫.pl v.1 0) = v.1.place.locDeg D.K.G := SimpleTransformLemmas.locDeg_eq 𝔫 v

theorem reflect (v : WildPrime D.K) (j : Fin n) : ArtinAllFields.Cx.IsReflect (ArtinAllFields.Cx.wild p _) (UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y σ)) (UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y (σ * .step v j))) (𝔫.pl v.1 0) j.castSucc j.succ :=
  ⟨fun l => 𝔰.wildIdeleCharacter_congr 𝔫 _ _ fun u m => by simp [SimpleTransformLemmas.wildPrime_eq_of_place_eq 𝔫 m, CharacterOrdering.step],
    fun l => 𝔰.wildIdeleCharacter_congr 𝔫 _ _ fun u m => by simp [show u ≠ v from fun e => m.2 (by simp [e]), CharacterOrdering.step]⟩

theorem exists_coll (v : WildPrime D.K) (j : Fin n) : ∃ I : Ideal (Sh.StageRingProduct 𝔰.R), I.FG ∧ ArtinAllFields.Cx.collision (UnipotentRadical₂.wildIdeleCharacter 𝔫 (𝔰.y σ)) (𝔫.pl v.1 0) j.castSucc j.succ ≤ I ∧
    ∀ {K : Type} [Field K] (ψ : A →+* K), (∀ r, ψ (ρ (𝔣.framePermuteCharacters (σ * .step v j) r)) = ψ (ρ (𝔣.framePermuteCharacters σ r))) → I.map 𝔰.x ≤ RingHom.ker ψ := by
  refine ⟨_, ?_, le_rfl, fun ψ h => Ideal.map_le_of_le_comap (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_))⟩
  · simp only [ArtinAllFields.Cx.collision, wildIdeleCharacter_val, ← RingHom.map_sub]
    rw [Set.range_comp' (𝔰.ofΛ σ), ← Ideal.map_span]; exact Ideal.FG.map (IsNoetherian.noetherian _) _
  · have e := (𝔰.reflect 𝔫 σ v j).here j.castSucc a
    rw [Equiv.swap_apply_left] at e
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, ← e, RingHom.map_sub, wildIdeleCharacter_val, x_ofΛ, h, sub_self]

variable (dp : S.IsDeep)
include dp

theorem permuted_datum_ok : (𝔰.y σ).Ok := InductionComplexes.datum_valid_map (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) 𝔰.st _

theorem eqv {τ : 𝔣.Tower 𝔫} {V : Sh.Tower (n + 1) 𝔫.K 𝔰.R} (fin : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) (bc : ∀ i : StageIndex₂, Nonempty (Sh.ComplexBaseChangeData (𝔰.φ σ i.1) (τ i) (V i)))
    (ψ : A →+* B) (up : IsUnit (p : B)) : (𝔣.cxR τ ((ψ.comp ρ).comp (𝔣.framePermuteCharacters σ))).Eqv ((𝔰.cx 𝔫 σ V).bc ψ) :=
  OrdinaryComplexParts.Eqv.symm <| (SimpleTransformLemmas.baseChange_opW_eqv 𝔫 (𝔰.sharp_eq 𝔫 σ) 𝔰.x ψ (𝔰.push 𝔫 σ) V).trans <|
    InductionComplexes.eqv_change (x := ((ψ.comp ρ).comp (𝔣.framePermuteCharacters σ)).comp (Sh.lim _)) (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) up (𝔰.ae.comp ψ) (congrArg ψ.comp (𝔰.eq σ)) fin bc
theorem eqv_ord (ψ : A →+* B) (up : IsUnit (p : B)) : (𝔣.cxR (𝔣.ord 𝔫) ((ψ.comp ρ).comp (𝔣.framePermuteCharacters σ))).Eqv ((𝔰.ord 𝔫 σ).bc ψ) :=
  𝔰.eqv 𝔫 σ dp ⟨0, .ord⟩ (𝔫.nonempty_baseChange_ordWild _ (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp)) ψ up

theorem isT_id : 𝔰.IsOrderingTransform 𝔫 σ σ 0 (CyclicPatchedModules.mat (𝟙 _)) := by
  have := UnipotentRadical₂.isT_map (D := 𝔫) (x := 𝔰.x) (𝔰.permuted_datum_ok 1 dp) (fun i k => ((Sh.Num.IsFin.ord.isTower (𝔰.permuted_datum_ok σ dp)).mod i k).smooth) (𝟙 (𝔫.ordWild (𝔰.y σ)))
  rwa [CategoryTheory.Functor.map_id] at this

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.ordWild
set_option maxHeartbeats 800000

theorem simple (v : WildPrime D.K) (j : Fin n) : letI f := v.1.place.locDeg D.K.G; letI τ := σ * .step v j
    ∃ (a : Fin (f + 1) → A) (M : Finset (Fin (f + 1)) → CyclicPatchedModules.Mat (𝔰.ord 𝔫 σ).X (𝔰.ord 𝔫 τ).X),
      (∀ (J : Finset _) (r s : ℤ), r + J.card + 1 = s → CyclicPatchedModules.comm J.card (M J) r s = ∑ l ∈ Jᶜ, ((-1) ^ (J.filter (· < l)).card * a l) • M (insert l J) r s) ∧
      M .univ = 0 ∧ (∀ J : Finset _, J.card = f → 𝔰.IsOrderingTransform 𝔫 σ τ f (M J)) ∧
      ∀ (K : Type) [Field K] (ψ : A →+* K), IsUnit (p : K) → (∀ r, ψ (ρ (𝔣.framePermuteCharacters τ r)) = ψ (ρ (𝔣.framePermuteCharacters σ r))) → (∀ l, ψ (a l) = 0) ∧
        ∀ i (c : Vec ((𝔰.ord 𝔫 σ).bc ψ).X i), (𝔰.ord 𝔫 σ).SeesAt (𝔰.ord 𝔫 τ) {T | 𝔣.IsConst T} ψ (fun T => c.val (((𝔰.ord 𝔫 σ).bc ψ).op T)) i 0 (M ∅) := by
  obtain ⟨I, fg, le, ker⟩ := 𝔰.exists_coll 𝔫 σ v j
  have rf := 𝔰.reflect 𝔫 σ v j
  generalize σ * .step v j = τ at *
  rw [← SimpleTransformLemmas.locDeg_eq 𝔫 v]
  have ok (σ) := 𝔰.permuted_datum_ok σ dp
  have sm (σ i k) := (((Sh.Num.IsFin.ord (D := 𝔫)).isTower (ok σ)).mod i k).smooth
  obtain ⟨k, a, _, M, mem, -, -, d, top, t, V, q, q', r, r', e⟩ := UnipotentRadical₂.simple 𝔰.x (ok 1) (ok σ) (ok τ) ((𝔫.stagePlace_wild _ 0).1.2 v.2) (i := j.castSucc) (j := j.succ) rfl rf fg le
  delta IsOrderingTransform ord cx
  refine ⟨a, M, d, top, fun J h => ?_, fun K _ ψ up h => ⟨fun l => ker ψ h (mem l), ?_⟩⟩
  · have := t J h; rwa [h] at this
  have := SimpleTransformLemmas.sees_gen 𝔰.x (ok 1) {T | 𝔣.IsConst T} (𝔰.push 𝔫 σ) (𝔰.push 𝔫 τ) _ _ (fun T m => (𝔰.op_eq 𝔫 τ m).trans (𝔰.op_eq 𝔫 σ m).symm)
    r r' fg (sm σ) (sm τ) (ker ψ h) (p ^ k) (by rw [map_pow, map_natCast]; exact up.pow k) (M ∅) e
  exact this

variable {𝔰 𝔫 σ} {τ υ : CharacterOrdering D n} {c c' : ℕ}
theorem IsOrderingTransform.isTr {γ} (h : 𝔰.IsOrderingTransform 𝔫 σ τ c γ) : (𝔰.ord 𝔫 σ).IsTr (𝔰.ord 𝔫 τ) {T | 𝔣.IsConst T} c γ := by
  have := SimpleTransformLemmas.isTr_gen 𝔰.x (𝔰.permuted_datum_ok 1 dp) {T | 𝔣.IsConst T} (𝔰.push 𝔫 σ) (𝔰.push 𝔫 τ) (𝔫.ordWild (𝔰.y σ)) (𝔫.ordWild (𝔰.y τ))
    (fun T m => (𝔰.op_eq 𝔫 τ m).trans (𝔰.op_eq 𝔫 σ m).symm) c γ h
  exact this
theorem IsOrderingTransform.comp {γ γ'} (h' : 𝔰.IsOrderingTransform 𝔫 τ υ c' γ') (h : 𝔰.IsOrderingTransform 𝔫 σ τ c γ) : 𝔰.IsOrderingTransform 𝔫 σ υ (c + c') (CyclicPatchedModules.comp c γ' γ) := by
  rw [Nat.add_comm c]; exact UnipotentRadical₂.IsTransform₂.comp (𝔰.permuted_datum_ok 1 dp) h' h

end ArtinAllFields.EF.RankInduction₂.Ex.Stages
