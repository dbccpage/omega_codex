import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Level
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {R' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1)

def sqMap : StageRingProduct R →+* StageRingProduct R' := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i)

structure Datum.Extends {S' : F.Lev} (y' : Datum N A S') (y : Datum N A S) : Prop where
  le : S ≤ S'
  old : ∀ (v : Tame S) (v' : Tame S'), v.1.1 = v'.1.1 → y'.η v' = y.η v ∧ y'.s v' = y.s v
  new : ∀ v' : Tame S', v'.1.1 ∉ S.primes → y'.η v' = 0

theorem Datum.Ok.change [st : ∀ j, IsSt p (R' j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) : (y.map (sqMap φ)).Ok :=
  have k (i : StageIndex₂) {a} (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (FixedFieldPlaces.nil_iff (st _) _).1 (((FixedFieldPlaces.nil_iff (ok.ring _) a).2 h).map _)
  ⟨ok.deep, st, fun i => ⟨fun j h => by have := k i ((ok.small i).δ j h); rwa [map_sub, map_one] at this, fun v j => k i ((ok.small i).η v j)⟩⟩

namespace PatchedBaseChange

variable (R) in
abbrev ultra := Ideal.Quotient.mk (aeIdeal (fun i : StageIndex₂ => R i.1) StageUltrafilter₃)

theorem isAE_ultra : FactorsThroughGerm (ultra R) := fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h

theorem isogeny_of_isHomotopyEquivalence {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {c : Y ⟶ Y'} (h : IsHomotopyEquivalence c) (u : A) : Isog (u ^ 0) c := by
  obtain ⟨e, rfl⟩ := h
  simp only [Isog, pow_zero, one_smul]; exact ⟨e.inv, ⟨e.homotopyHomInvId⟩, ⟨e.homotopyInvHomId⟩⟩

theorem supp_cases {α : Type} {𝒜 : ℕ → Set α} (h : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (m) : 𝒜 m = ∅ ∨ 𝒜 m = .univ := h.imp (congrFun · m) (congrFun · m)

theorem patF_change_of_rings {κ : StageIndex₂ → Type 1} {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R' i.1)} {u : StageRingProduct R} {top r}
    {t : ∀ i, κ i → (Y i ⟶ Y i)} {t' : ∀ i, κ i → (Y' i ⟶ Y' i)} (h : ∀ᶠ i in StageUltrafilter₃, IsOver (φ i) top (Y i) (Y' i) (t i) (t' i))
    (be : Betti (ultra R u) ((patchingFunctor (ultra R)).obj Y) r) (hu : IsUnit (x (sqMap φ u))) : ∃ c : (patchingFunctor (x.comp (sqMap φ))).obj Y ⟶ (patchingFunctor x).obj Y', IsHomotopyEquivalence c ∧
      Carries c (fun T : ∀ i, κ i => (patchingFunctor _).map fun i => t i (T i)) fun T => (patchingFunctor x).map fun i => t' i (T i) := change_pi φ x h be ae hu

theorem change_patch {K H ι : Type} [Field K] [NumberField K] [Group H] (X : Side p K) (S : ℕ → Set (Pl K)) (st : ∀ j, IsSt p (R j)) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x)
    {𝒜 : ℕ → Set (Pos K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1)} {𝔅' : ∀ i : StageIndex₂, Set (GA K N × H × R' i.1)}
    (off : ∀ (i : StageIndex₂) b, (part (S i.2)ᶜ b, 1, 1) ∈ 𝔅 i) (off' : ∀ (i : StageIndex₂) b, (part (S i.2)ᶜ b, 1, 1) ∈ 𝔅' i) (un : ∀ i, ∀ b ∈ 𝔅 i, IsUnit b.2.2)
    (V : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H) (V' : ∀ i : StageIndex₂, RepCochainComplex (R' i.1) H) (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V')) (u : StageRingProduct R) (top : ℤ) {r}
    (be : Betti (ultra R u) ((patch X S (ultra R) 𝔅 𝒜).obj V) r) (hu : IsUnit (x (sqMap φ u)))
    (h : ∀ᶠ i in StageUltrafilter₃, ∃ b : ComplexBaseChangeData (φ i) (V i) (V' i), (∀ a, IsInducedBaseChange (𝔅 i) (𝔅' i) _ _ (b.η a).f) ∧ (∀ a > top, Limits.IsZero ((V i).X a)) ∧
      ∀ a, An.KosBC.Comm b b (f a i) (f' a i)) : ∃ c : (patch X S (x.comp (sqMap φ)) 𝔅 𝒜).obj V ⟶ (patch X S x 𝔅' 𝒜).obj V', IsHomotopyEquivalence c ∧
      (Carries c (fun T => (patchOp X S _ 𝔅 𝒜 T).app V) fun T => (patchOp X S x 𝔅' 𝒜 fun i => (T i).push (φ i) _).app V') ∧
      Carries c (fun a => (patch X S _ 𝔅 𝒜).map (f a)) fun a => (patch X S x 𝔅' 𝒜).map (f' a) := by
  have := h.mono fun i k => isOver_tot X (supp_cases h𝒜 i.2) (off i) (off' i) (un i) k.choose k.choose_spec.1 k.choose_spec.2.1 _ _ k.choose_spec.2.2
  obtain ⟨c, he, k⟩ := patF_change_of_rings φ ae this be hu
  exact ⟨c, he, fun T => k fun i => .inl (T i), fun a => k fun _ => .inr a⟩

theorem commOr_apply {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {ι : Type} {V : 𝒞} (U : ι → (V ⟶ V)) (h : ∀ a b, U a ≫ U b = U b ≫ U a) (a) : commOr U a = U a := by
  rw [commOr, if_pos h]

theorem ae_snd {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 :=
  (Filter.Eventually.of_forall fun _ => h : ∀ᶠ _ : ℕ in ArtinSoluble.NatHyperfilter, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m)

theorem fin_wild (S : F.Lev) : (wild p D.K).Finite := (D.isLev S 0).1.subset (D.isLev S 0).wild

variable {y : Datum N (StageRingProduct R) S} (ok : y.Ok)
include ok

theorem smooth_wild (i k) : IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k).elim fun _ h => FixedFieldPlaces.smooth_part (fin_wild D S) h

theorem symMod_eq : ∀ᶠ i in StageUltrafilter₃, ∀ a, D.symMod y i a = chartT p N _ _ a.1 a.2 :=
  (D.isChart ok).mono fun i h a => by
    have _ := ok.ring i.1
    have c := fun a b : Tame S × Fin N => h.comm (N := N) D.X.odd a.1 b.1 a.2 b.2
    have := commOr_apply _ c a
    delta Num.symMod Num.chartMod
    exact this

theorem below_charted {V : Tower N D.K R} (h : IsTower (wild p _) V) : ∃ top, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Below (D.lev S i.2) top ((D.charted y).obj V i) := by
  have st := ok.ring
  obtain ⟨b, w⟩ := h.within
  refine ⟨b, (D.isChart ok).mono fun i c => ⟨fun a => ?_, fun a l => (tensorRight (D.chartMod y i)).map_isZero (w i a (by omega))⟩⟩
  have := (h.mod i a).tensor (c.isMod D.X.odd) (Set.union_subset (D.isLev S i.2).wild ((D.lev_diff S i.2).ge.trans sdiff_le))
  exact ⟨this.smooth, this.at_⟩

variable [∀ j, IsSt p (R' j)]

theorem exists_baseChange_charted {V : Tower N D.K R} {V' : Tower N D.K R'} (b : ∀ i, ComplexBaseChangeData (φ i) (V i) (V' i)) :
    ∀ᶠ i in StageUltrafilter₃, ∃ c : ComplexBaseChangeData (φ i) ((D.charted y).obj V i) ((D.charted (y.map (sqMap φ))).obj V' i),
      ∀ a, An.KosBC.Comm c c ((D.sym y a).app V i) ((D.sym _ a).app V' i) := by
  filter_upwards [D.isChart ok, symMod_eq D ok, symMod_eq D (ok.change φ)] with i h e e'
  have st := ok.ring
  obtain ⟨w, k, -, t⟩ := h.bc (N := N) D.X.odd (φ i) (η' := ((y.map (sqMap φ)).at_ i).poly) fun j => by simp [Datum.poly, Polynomial.map_sum]; rfl
  obtain ⟨c, hc⟩ := baseChange_tensor₂ (b i) w k
  exact ⟨c, fun a => hc (D.symMod y i a) (D.symMod (y.map (sqMap φ)) i a) (by rw [e, e']; exact t _ _)⟩

theorem wild_map (i k a) : D.stageCharacter₂ (y.map (sqMap φ)) i k (part (wild p D.K) a) = φ i (D.stageCharacter₂ y i k (part (wild p D.K) a)) := by
  rw [D.stageCharacter_part_wild ok, D.stageCharacter_part_wild (ok.change φ)]; rfl

theorem eventually_chrs_map : ∀ᶠ i in StageUltrafilter₃, ∀ k a, D.stageCharacter₂ (y.map (sqMap φ)) i k a = φ i (D.stageCharacter₂ y i k a) := (D.isChr ok).mono fun i h k a => by
  let u := Units.map (φ i).toMonoidHom
  rw [Num.stageCharacter₂, FixedFieldPlaces.chr_eq (χ := u.comp (D.stageCharacter₂ y i k))]; rfl
  exact ⟨fun a => congrArg u ((h k).at_ a), (h k).order.imp fun n e => MonoidHom.ext fun a => by simpa using congr(u ($e a)),
    fun a => congrArg u ((h k).wild a), fun v => congrArg u ((h k).ϖ v), fun v => congrArg u ((h k).τ v)⟩

end PatchedBaseChange

namespace Num
open PatchedBaseChange
attribute [local irreducible] patchingFunctor tot chains chartT

variable (S) in
def push {S' : F.Lev} (T : D.Ops N S' R) : D.Ops N S R' := fun i => (T i).push (φ i) _

theorem baseChange_complex_isogeny {ι : Type} (st : ∀ j, IsSt p (R j)) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (V : Tower N D.K R)
    (V' : Tower N D.K R') (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V')) {u : ℕ} (hu : IsUnit (u : A)) (be : ∃ r, Betti (Nat.cast u) ((D.cx S (ultra R) 𝒜).obj V) r)
    (bd : ∃ top, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Below (D.lev S i.2) top (V i)) (h : ∀ᶠ i in StageUltrafilter₃, ∃ b : ComplexBaseChangeData (φ i) (V i) (V' i), ∀ a, An.KosBC.Comm b b (f a i) (f' a i)) :
    ∃ (c : (D.cx S (x.comp (sqMap φ)) 𝒜).obj V ⟶ (D.cx S x 𝒜).obj V') (k : ℕ),
      (Carries c (fun T : D.Ops N S R => (D.op _ 𝒜 T).app _) fun T => (D.op x 𝒜 (D.push S φ T)).app _) ∧
      (Carries c (fun a => (D.cx S _ 𝒜).map (f a)) fun a => (D.cx S x 𝒜).map (f' a)) ∧ Isog ((u : A) ^ k) c := by
  obtain ⟨r, be⟩ := be
  obtain ⟨top, bd⟩ := bd
  obtain ⟨c, he, a, b⟩ := change_patch φ D.X (D.lev S) st ae h𝒜 (𝔅 := fun i => idRel N _ (D.lev S i.2)) (𝔅' := fun i => idRel N _ (D.lev S i.2))
    (fun _ => ExactFreeChains.off_id) (fun _ => ExactFreeChains.off_id) (fun _ _ h => ⟨1, h.2.symm⟩) V V' f f' u top be (by rwa [map_natCast, map_natCast])
    ((bd.and h).mono fun i ⟨k, b, c⟩ => ⟨b, fun a => isInducedBaseChange_idRel _ (b.bc a) (k.1 a), k.2, c⟩)
  exact ⟨c, 0, a, b, isogeny_of_isHomotopyEquivalence he _⟩

variable {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {𝒜 : ℕ → Set (Pos D.K)} {B : Blk N M D.K}
include ok

section
variable [∀ j, IsSt p (R' j)]

theorem nonempty_baseChange_ordWild (i) : Nonempty (ComplexBaseChangeData (φ i) (D.ordWild y i) (D.ordWild (y.map (sqMap φ)) i)) := by
  obtain ⟨w, k, -⟩ := principalSeries_baseChange D.X (fin_wild D S) (ok.ring i.1).nil (smooth_wild D ok i) (φ i) (wild_map D φ ok i)
  exact (An.KosBC.single w k).nonempty

theorem nonempty_baseChange_blkWild (le : B.V ⊆ wild p _) {π π'} (h : IsTower B.V π) (i) (b : ComplexBaseChangeData (φ i) (π i) (π' i)) :
    Nonempty (ComplexBaseChangeData (φ i) ((D.blkWild y B).obj π i) ((D.blkWild (y.map (sqMap φ)) B).obj π' i)) := by
  choose w k e using fun a => parabolicInduction_baseChange D.X (fin_wild D S) (ok.ring i.1).nil (smooth_wild D ok i) (φ i) (wild_map D φ ok i) le (h.mod i a).smooth (b.η a)
  exact ⟨w, fun a c v => Subtype.ext (funext fun g => (e c _ g).trans ((b.d a c _).trans (congrArg ((π' i).d a c).hom (e a v g).symm))), fun a => k a (b.bc a)⟩

variable {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)
include ae h𝒜

theorem change_sharp {u V} {V' : Tower N D.K R'} (h : D.IsFin y u V) (b : ∀ i, ComplexBaseChangeData (φ i) (V i) (V' i))
    (hu : IsUnit (u : A) := by first | assumption | (rw [Nat.cast_pow]; apply IsUnit.pow; assumption) | simp [NeZero.ne]) :
    ∃ (c : (D.cx S (x.comp (sqMap φ)) 𝒜).obj ((D.sharp y).obj V) ⟶ (D.cx S x 𝒜).obj ((D.sharp (y.map (sqMap φ))).obj V')) (k : ℕ),
      (Carries c (fun T : D.Ops N S R => (D.op _ 𝒜 T).app _) fun T => (D.op x 𝒜 (D.push S φ T)).app _) ∧ Isog ((u : A) ^ k) c := by
  obtain ⟨c, k, a, -, e⟩ := D.baseChange_complex_isogeny φ ok.ring ae h𝒜 ((D.sharp y).obj V) ((D.sharp (y.map (sqMap φ))).obj V') Empty.elim Empty.elim hu (h.betti ok isAE_ultra h𝒜)
    ((below_charted D ok (h.isTower ok)).imp fun _ h => h.mono fun i h => by refine Below.cones ?_ _; exact h)
    ((exists_baseChange_charted D φ ok b).mono fun i ⟨c, h⟩ => ⟨Nonempty.some (by fapply nonempty_baseChange_kos; exacts [c, fun a => comm_sub (h a) (y.s a.1 a.2 i)]), (·.elim)⟩)
  exact ⟨c, k, a, e⟩

theorem change_charted {u V} {V' : Tower N D.K R'} (h : D.IsFin y u V) (b : ∀ i, ComplexBaseChangeData (φ i) (V i) (V' i))
    (hu : IsUnit (u : A) := by first | assumption | (rw [Nat.cast_pow]; apply IsUnit.pow; assumption) | simp [NeZero.ne]) :
    ∃ (c : (D.cx S (x.comp (sqMap φ)) 𝒜).obj ((D.charted y).obj V) ⟶ (D.cx S x 𝒜).obj ((D.charted (y.map (sqMap φ))).obj V')) (k : ℕ),
      (Carries c (fun T : D.Ops N S R => (D.op _ 𝒜 T).app _) fun T => (D.op x 𝒜 (D.push S φ T)).app _) ∧
      (Carries c (fun a => (D.cx S _ 𝒜).map ((D.sym y a).app V)) fun a => (D.cx S x 𝒜).map ((D.sym _ a).app V')) ∧ Isog ((u : A) ^ k) c :=
  D.baseChange_complex_isogeny φ ok.ring ae h𝒜 _ _ _ _ hu (h.betti_charted ok isAE_ultra h𝒜) (below_charted D ok (h.isTower ok)) (exists_baseChange_charted D φ ok b)

set_option maxHeartbeats 1600000 in
theorem exists_carries_oop_isog (nb : y.Numbered) (hu : IsUnit (x (sqMap φ y.disc))) : ∃ (c : D.patchedFlagComplex (x.comp (sqMap φ)) 𝒜 y ⟶ D.patchedFlagComplex x 𝒜 (y.map (sqMap φ))) (k : ℕ),
    (Carries c (fun T => D.patchedOperatorEnd _ 𝒜 T y) fun T => D.patchedOperatorEnd x 𝒜 (D.push S φ T) _) ∧ Isog (x (sqMap φ y.disc) ^ k) c := by
  obtain ⟨r, be⟩ := (D.betti_and_perf_ocx ok isAE_ultra h𝒜 nb).1
  have st := ok.ring
  have key (i : StageIndex₂) := isOver_ps (φ := φ i) (δ' := D.stageCharacter₂ (y.map (sqMap φ)) i) D.X (supp_cases h𝒜 i.2) (D.isChar ok i)
  have := (eventually_chrs_map D φ ok).mono fun i e => key i fun k a => e k (part (D.lev S i.2) a)
  have := patF_change_of_rings (u := y.disc) (r := r) φ ae this
  delta patchedOperatorEnd
  delta patchedFlagComplex at be ⊢
  refine (this be hu).imp fun c k => ?_
  exact ⟨0, k.2, isogeny_of_isHomotopyEquivalence k.1 _⟩

theorem exists_carries_bop_isog (nb : y.Numbered) (le : B.V ⊆ wild p _) {π π'} (h : IsTower B.V π) {e : ℕ} (sl : IsSlope p B.V (p ^ e) π) (b : ∀ i, ComplexBaseChangeData (φ i) (π i) (π' i))
    (hu : IsUnit (p * x (sqMap φ y.disc))) :
    ∃ (c : (D.bcx (x.comp (sqMap φ)) 𝒜 y B).obj π ⟶ (D.bcx x 𝒜 (y.map (sqMap φ)) B).obj π') (k : ℕ),
      (Carries c (fun T => (D.blockPatchedOperator _ 𝒜 T y B).app π) fun T => (D.blockPatchedOperator x 𝒜 (D.push S φ T) _ B).app π') ∧ Isog ((p * x (sqMap φ y.disc)) ^ k) c := by
  obtain ⟨r, be⟩ := D.perf_bcx_of_isSlope ok isAE_ultra h𝒜 nb le h sl
  obtain ⟨top, w⟩ := h.within
  obtain ⟨c, he, k, -⟩ := change_patch φ D.X (D.lev S) ok.ring ae h𝒜 (fun i => ExactFreeChains.off_par D.X (D.stageCharacter₂ y i) B) (fun i => ExactFreeChains.off_par D.X (D.stageCharacter₂ (y.map (sqMap φ)) i) B)
    (fun _ _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) π π' Empty.elim Empty.elim (p * y.disc) top be (by simpa only [map_mul, map_natCast] using hu) <| by
    refine (eventually_chrs_map D φ ok).mono fun i e => ⟨b i, fun a => ?_, fun a l => w i a (by omega), (·.elim)⟩
    have c := D.isChar ok i
    obtain ⟨w, k, e⟩ := parabolicInduction_baseChange D.X c.lev.1 c.nil c.smooth (φ i) (fun k _ => e k _) (le.trans c.lev.wild) (h.mod i a).smooth ((b i).η a)
    exact ⟨w.f, k ((b i).bc a), e⟩
  exact ⟨c, 0, k, isogeny_of_isHomotopyEquivalence he _⟩
end

set_option maxHeartbeats 1600000 in
theorem change_level {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {S' : F.Lev} {y' : Datum N (StageRingProduct R) S'} (ok' : y'.Ok) (ex : y'.Extends y)
    {V : Tower N D.K R} (h : IsTower (wild p _) V) : ∃ comm,
    let Z : Kos ({v : Tame S' // v.1.1 ∉ S.primes} × Fin N) (ModuleCat.{0} A) := ⟨(D.cx S x 𝒜).obj ((D.sharp y).obj V),
      fun a => (-1 : A) ^ (a.2.1 + 1) • (D.op x 𝒜 (D.hecke N S R a.1.1 (a.2 + 1))).app _ - x (y'.s a.1 a.2) • 𝟙 _, comm⟩
    ∃ e : (D.cx S' x 𝒜).obj ((D.sharp y').obj V) ≅ kos.obj Z, ∀ T : D.Ops N S' R, ∃ t : Z ⟶ Z,
      t.1 = (D.op x 𝒜 (D.push S (R' := R) (fun _ => .id _) T)).app _ ∧ (D.op x 𝒜 T).app _ ≫ e.hom = e.hom ≫ kos.map t := by
  let f : Tame S ↪ Tame S' := ⟨fun v => ⟨⟨v.1.1, S'.mem_primes.2 (ex.le (S.mem_primes.1 v.1.2))⟩, v.2⟩, fun _ _ e => Subtype.ext (Subtype.ext (congrArg (·.1.1) e))⟩
  have rg (v : Tame S') : v ∈ Set.range f ↔ v.1.1 ∈ S.primes := ⟨by rintro ⟨v, rfl⟩; exact v.1.2, fun m => ⟨⟨⟨_, m⟩, v.2⟩, rfl⟩⟩
  let σ : {v : Tame S' // v.1.1 ∉ S.primes} ⊕ Tame S ≃ Tame S' := .ofBijective (Sum.elim Subtype.val f)
    ⟨Subtype.val_injective.sumElim f.injective fun a b e => a.2 ((rg _).1 ⟨b, e.symm⟩),
      fun v => by_cases (fun m => ((rg v).2 m).imp' .inr fun _ => id) fun m => ⟨.inl ⟨v, m⟩, rfl⟩⟩
  let τ := (Equiv.sumProdDistrib _ _ (Fin N)).symm.trans (σ.prodCongr (.refl _))
  have su (m) := isSupp_of (S := D.lev S m) D.X (supp_cases h𝒜 m)
  refine lowers_kos (S := D.lev S') (T := D.lev S) (𝒜 := 𝒜) D.X ae τ (fun i => (Kos.ofNat (D.symAt y' i) (D.symAt_comm y' i) fun a => y'.s a.1 a.2 i).obj (V i))
    (fun i => (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) fun a => y.s a.1 a.2 i).obj (V i))
    (fun a i => (-1 : R i.1) ^ (a.2.1 + 1) • D.hecke N S R a.1.1 (a.2 + 1) i + (-y'.s a.1 a.2 i) • 1) ?_ _ fun a => patchOp_affine D.X _ su _ _ _ _
  obtain ⟨top, bd⟩ := below_charted D ok h
  have ml : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ v : Tame S', D.pl v i.2 ∈ D.lev S i.2 ↔ v.1.1 ∈ S.primes :=
    ae_snd (Filter.eventually_all.2 fun v : Tame S' => D.mem_lev S v)
  filter_upwards [bd, D.isChart ok', symMod_eq D ok, symMod_eq D ok', ml] with i bd c s s' ml
  have st := ok.ring
  have dr := c.drop (N := N) D.X.odd f fun v n => by simp [Datum.poly, Datum.map, ex.new v (mt (rg v).2 n)]
  rw [show (y'.at_ i).poly ∘ f = (y.at_ i).poly from funext fun v => by simp [Datum.poly, Datum.map, (ex.old v (f v) rfl).1]] at dr
  obtain ⟨e, old, new⟩ := dr
  have nr (v : {v : Tame S' // v.1.1 ∉ S.primes}) := mt (rg v).1 v.2
  refine (lowers_lat (M' := D.chartMod y' i) (M := D.chartMod y i) D.X (D.isLev S' i.2) (D.isLev S i.2) (D.lev_mono S ex.le _) (supp_cases h𝒜 i.2) (V i) ?_ bd.1 e τ
    (D.symMod y' i) (D.symMod y i) (fun a => D.pl a.1.1 i.2) Prod.snd (fun a => ⟨⟨a.1.1, nr a.1, rfl⟩, PatchedBaseChange.norm_eq_one c a.1.1⟩)
    (fun a => by rw [s, s']; exact old a.1 a.2) fun a => by rw [s']; exact new _ (nr a.1) a.2).sub D.X (su _)
    (fun a => y'.s a.1 a.2 i) (fun a => y.s a.1 a.2 i) fun a => congrFun₂ (ex.old a.1 (f a.1) rfl).2 a.2 i
  refine Set.ext fun w => ⟨?_, fun m => ?_⟩
  · rintro ⟨v, n, rfl⟩; exact ⟨⟨_, v.1.2, rfl⟩, fun m => n ((rg v).2 ((ml v).1 m))⟩
  · obtain ⟨v, rfl⟩ := (D.lev_diff S' i.2).subset ⟨m.1, fun k => m.2 ((D.isLev S i.2).wild k)⟩
    exact ⟨v, fun k => m.2 ((ml v).2 ((rg v).1 k)), rfl⟩

end ArtinAllFields.EF.Sh.Num
