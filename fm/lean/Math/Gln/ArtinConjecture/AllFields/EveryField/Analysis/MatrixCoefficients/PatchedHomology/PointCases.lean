import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.FormsOfPoints
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.OrdinaryComplex
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Pat (OO)
attribute [local irreducible] Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {W A Λ : Type} [CommRing A] [CommRing W] [CommRing Λ]

section
variable (Λ) [Algebra W Λ] (U : Std 𝔫) (𝒱 : Weight (n + 1)) (j : ∀ u, NormalClosureIntegers (U.pr u).K →+* W)

def Fam.alg : Fam n Λ U := ⟨fun _ _ a => U.V.alg 𝒱 (U.k 𝒱) fun u => a.comp ((algebraMap W Λ).comp (j u)), fun _ _ _ => U.V.good_alg _ _ _, fun _ _ _ _ _ f _ _ => ⟨LocalMonoidModule.baseChangeRows _ _ _ f⟩⟩

theorem Fam.isRieszModule_alg [IsLocalRing Λ] : IsRieszModule U.V (Fam.alg Λ U 𝒱 j).st :=
  IsRieszModule.alg (R := Sh.TruncatedStageRing Λ) (V := U.V) 𝒱 (U.k 𝒱) fun i u => (algebraMap Λ (Sh.TruncatedStageRing Λ i.1)).comp ((algebraMap W Λ).comp (j u))

theorem Fam.alg_M (a : Λ →+* A) (u) : (Fam.alg Λ U 𝒱 j).M A a u = .rows 𝒱 (U.k 𝒱 u) (a.comp ((algebraMap W Λ).comp (j u))) := rfl

theorem Fam.alg_act [IsLocalRing Λ] (u i) : IsAct (intg _ _) fun g => ((Fam.alg Λ U 𝒱 j).st i u).A g := by
  rw [Fam.st, Fam.alg_M]; exact LocalMonoidModule.isAct_rows ..

def Fam.crit (w : Λ) : Fam n Λ U := ⟨fun _ _ a => U.V.crit 𝒱 (U.k 𝒱) (fun u => a.comp ((algebraMap W Λ).comp (j u))) (a w), fun _ _ _ nil => U.V.good_crit _ _ _ two_lt nil _,
  fun _ _ _ _ _ f nil _ => (LocalMonoidModule.exists_baseChange_critical_action _ _ _ _ two_lt nil _ f rfl).nonempty⟩

def Fam.piece (Q : ∀ u, Piece (U.pr u).K (U.s u) 𝒱) (lo : ∀ u (f : Crit (U.pr u).K (U.s u) 𝒱), (.X : (NormalClosureIntegers (U.pr u).K)[X]) • f ∈ (Q u).lo) : Fam n Λ U :=
  ⟨fun _ _ a u => .of (Q u).ρ (U.k 𝒱 u) (a.comp ((algebraMap W Λ).comp (j u))) 0,
    fun _ _ _ nil => ⟨fun u => LocalMonoidModule.isAct_of _ _ _ (piece_act (Q u)), fun u => basis_lev.mem_iff.1 (LocalMonoidModule.smooth_of _ _ _ nil (piece_smooth (Q u)))⟩,
    fun _ _ _ _ _ f nil u => nonempty_baseChange_piece (Q u) _ _ (piece_free (Q u) (lo u) nil _ _) f⟩
end

variable [EF.IsScal p W] [Algebra ℤ_[p] W]

theorem h_rev (i : Fin (2 * D.b + 1)) : D.h i.rev = -D.h i := by
  show (D.κ : ℤ) * (D.b - i.rev.val) = -(D.κ * (D.b - i.val))
  rw [← mul_neg, Fin.val_rev]; congr 1; omega

theorem StandardTie.par_weights_eq_of_standardTie (t : StandardTie D W) (s o) : (par s t.𝒱 o).twistedWeights = D.h := funext fun i => by rw [Find.par_weights_eq_cond, t.wt, h_rev, neg_neg, Bool.cond_self]

theorem StandardTie.crit_eq (t : StandardTie D W) : t.toTie.crit (2 * D.b) 0 S = (t.𝔫.blkWild (t.fr _ S).y.st (blk _ t.U.V)).obj
    (test (Fam.crit (t.fr _ S).Λ t.U t.𝒱 t.j (.X (t.fr _ S).w)).st (t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1))) := by
  refine (RankInduction₂.InductionComplexes.onBlock_eq t.toTie (zero_add _).le _).trans (congrArg (t.𝔫.blkWild (t.fr _ S).y.st (blk _ t.U.V)).obj (funext fun i => ?_))
  exact congrArg (t.U.V.test ((Fam.crit (t.fr (2 * D.b) S).Λ t.U t.𝒱 t.j (.X (t.fr _ S).w)).st i) 0) (t.roots_eq i)

theorem StandardTie.comp_eq (t : StandardTie D W) : t.toTie.comp (2 * D.b) 0 S = (t.𝔫.blkWild (t.fr _ S).y.st (blk _ t.U.V)).obj fun i => CochainComplex.mappingCone
    (t.U.V.toCrit 0 (t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1) · · i) t.𝒱 (t.U.k t.𝒱) fun u => (algebraMap (t.fr (2 * D.b) S).Λ _).comp ((algebraMap W _).comp (t.j u))) := by
  refine (RankInduction₂.InductionComplexes.onBlock_eq t.toTie (zero_add _).le _).trans (congrArg (t.𝔫.blkWild (t.fr _ S).y.st (blk _ t.U.V)).obj (funext fun i => ?_))
  rw [← t.roots_eq i]; rfl

variable [Algebra (Witt p) W] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [IsAddTorsionFree A] {e : W →+* ℂ_[p]} {dual : Bool}

theorem exists_j {g : RankInduction₂.𝕋 (OO W) D.K n →+* A} (cs : Consts g e) (v : D.B.PrimesAboveP D.K.K) : ∃ j : NormalClosureIntegers v.K →+* W, ∀ a, e (j a) = (a : PadicAlgCl p) := by
  obtain ⟨f, h⟩ : ∃ f : NormalClosureIntegers v.K →+* ℂ_[p], ∀ a : NormalClosureIntegers v.K, (a : PadicAlgCl p) = f a := ⟨algebraMap _ _, fun _ => rfl⟩
  choose j k using cs.ok v
  simp only [h] at k ⊢
  exact ⟨.mk' ⟨⟨j, cs.inj (by simp [k])⟩, fun _ _ => cs.inj (by simp [k])⟩ fun _ _ => cs.inj (by simp [k]), k⟩

theorem pt_w (𝔣 : RankInduction₂.Frame W n S) (g : RankInduction₂.𝕋 (OO W) D.K n →+* A) : pt 𝔣 g (.X 𝔣.w) = g (RankInduction₂.uT _ _ _).w := by rw [pt_apply, 𝔣.ι_X, 𝔣.var_w]; rfl

theorem flat_zero {Q : Type} [CommRing Q] [Algebra A Q] (f : Λ →+* A) (a : Q) : f 0 ^ 0 • a = 0 ↔ ∃ b, a = f 0 • b := by simp

variable (deep : S.IsDeep)
include deep

theorem kind_central (𝔣 : RankInduction₂.Frame W n S) {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) {c : MC.ThetaCoefficientIndex D.K} {c'} (le : 𝔷.X ⊔ S ≤ c.S) (t : c.Terms c') :
    𝔷.seq 𝔣 c' ∈ (centre 𝔫 S (n + 1) (Sh.TruncatedStageRing 𝔣.Λ) : Set (𝔣.Ops 𝔫)) := by
  have mem {T : 𝔣.Ops 𝔫} (h : MC.Central 𝔫 T) : T ∈ (centre 𝔫 S (n + 1) (Sh.TruncatedStageRing 𝔣.Λ) : Set (𝔣.Ops 𝔫)) := h
  have fl {T : 𝔣.Ops 𝔫} (h : MC.Central 𝔫 T) : MC.Central (S := S) 𝔫 fun i => (T i).flip := fun v k =>
    ((Set.finite_le_nat (n + 1)).eventually_all.2 fun k _ => h v k).mono fun i h => MC.OperatorDuality.flip_central (𝔫.isLev S _) ((RankInduction₂.InductionComplexes.frame_datum_valid_of_isDeep 𝔣 deep).ring _).nil h k
  have := MC.Th.central 𝔬 (𝔣 := 𝔣) (MC.Th.isSeq 𝔬 (by cases kind <;> exact le) t)
  refine mem ?_
  cases kind; exacts [this, fl this]

theorem ordinary_top [IsDomain A] {𝔣 : RankInduction₂.Frame W n S} {g : _ →+* A} {θ} (ch : MC.IsOpChar 𝔣 𝔫 g θ) {U : Std 𝔫} {𝒱} (ws : U.HasUnramifiedWeights 𝒱 𝔣.y (pt 𝔣 g)) (j : ∀ u, NormalClosureIntegers (U.pr u).K →+* W)
    (L : Type) [Field L] [Algebra A L] [IsFractionRing A L] : Holds U.V 𝔣.y.st ((algebraMap A L).comp (g.comp 𝔣.x))
      (fun _ => Top (centre 𝔫 S (n + 1) (Sh.TruncatedStageRing 𝔣.Λ) : Set (𝔣.Ops 𝔫)) (algebraMap A L ∘ θ)) (test (Fam.alg 𝔣.Λ U 𝒱 j).st (U.permutedOrdinaryRoots 𝒱 𝔣.y 1)) := by
  have ok' := RankInduction₂.InductionComplexes.frame_datum_valid_of_isDeep 𝔣 deep
  have ae := (RankInduction₂.InductionComplexes.frame_ae 𝔣 g).comp (algebraMap A L)
  have key {Y : ArtinAllFields.OperatorCalculus.Cx L} {d} (a : 𝔣.Ops 𝔫 → (Y ⟶ Y)) (h : ∀ e : 𝔣.Ops 𝔫 →₀ L, (∀ T ∈ e.support, MC.Central 𝔫 T) →
      Module.End.HasEigenvalue (hmap (Finsupp.linearCombination L a e) d) (Finsupp.linearCombination L (algebraMap A L ∘ θ) e)) :
      Weak (centre 𝔫 S (n + 1) (Sh.TruncatedStageRing 𝔣.Λ) : Set (𝔣.Ops 𝔫)) (algebraMap A L ∘ θ) a := by
    refine ⟨d, fun e s z => ?_⟩
    obtain ⟨v, k⟩ := (h e s).exists_hasEigenvector
    exact (smul_eq_zero_iff_left k.2).1 (k.apply_eq_smul.symm.trans (LinearMap.congr_fun ((homologyMap_linearCombination_eq_word a e).trans z) v))
  have wk := key (𝔣.op (𝔣.ord 𝔫) ((algebraMap A L).comp g)) (ch.occurs L (algebraMap A L))
  replace wk := holdsW_of_frame (fun _ => Weak (centre 𝔫 S (n + 1) (Sh.TruncatedStageRing 𝔣.Λ) : Set (𝔣.Ops 𝔫)) (algebraMap A L ∘ θ)) wk
  replace wk := weak_alg ok' ae (p_unit A L) (U := U) (𝒱 := 𝒱) (fun u i γ a b => (congrArg (algebraMap A L) (ws u i γ a b)).trans (map_one _))
    (fun _ u => (algebraMap 𝔣.Λ _).comp ((algebraMap W _).comp (j u))) wk
  exact Holds.top two_lt ok' ae (p_unit A L) (isChr_of ch le_rfl (algebraMap A L)) (.alg _ _ _) (U.permutedOrdinaryRoots_dvd_pow 𝒱 𝔣.y 1).choose_spec wk

attribute [local irreducible] Fam.alg centre in
set_option maxHeartbeats 600000 in
theorem ordinary_shows [IsDomain A] {𝔣 : RankInduction₂.Frame W n S} {g : _ →+* A} [IsLocalHom g] (cs : Consts g e) {θ} (ch : MC.IsOpChar 𝔣 𝔫 g θ) {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {𝔷 Θ v h}
    (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys 𝔣 θ Θ) (wt : HasCrystallineWeights 𝔣 g v dual h) {j : ∀ v : D.B.PrimesAboveP D.K.K, NormalClosureIntegers v.K →+* W} (hj : ∀ a, e (j v a) = (a : PadicAlgCl p)) [Algebra (NormalClosureIntegers v.K)[X] A]
    [Algebra (NormalClosureIntegers v.K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers v.K)[X] A (𝕆 A)] (al : algebraMap _ A = alg g (j v) (0 : 𝔣.Λ)) :
    ∃ (a : A) (𝒱 : Weight (n + 1)) (Q : Piece v.K 𝔨.s 𝒱) (ϖ q z : _), IsRegular a ∧ IsUnif ϖ q ∧ (par 𝔨.s 𝒱 (inP v == dual)).twistedWeights = h ∧ (∀ f, f ∈ Q.hi ↔ ∃ r, f - Crit.ofRow 𝔨.s 𝒱 r ∈ Q.lo) ∧
      (∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : (NormalClosureIntegers v.K)[X]) • g) ∧ IsCrys (par 𝔨.s 𝒱 (inP v == dual)) ϖ z (chars 𝔣 g v dual) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → ∀ i, Shows (𝔬.M v) (par 𝔨.s 𝒱 (inP v == dual)) Q.ρ 𝒯 (a • push _ π (Θ T)) ϖ q z i := by
  obtain ⟨𝒱, hw⟩ := Weight.exists_of_wt n.succ_pos (w := fun i => cond (inP v == dual) (-h i.rev) (h i)) <| by
    cases inP v == dual; exacts [wt.anti, (wt.anti.comp Fin.rev_strictAnti).neg]
  have gap (a b) : 𝒱.wt a + 1 ≠ 𝒱.wt b := by
    rw [hw]; cases inP v == dual; exacts [wt.gap a b, fun k : -h _ + 1 = -h _ => wt.gap b.rev a.rev (by omega)]
  have wts : (par 𝔨.s 𝒱 (inP v == dual)).twistedWeights = h := funext fun i => by rw [par_weights_eq_cond, hw]; cases inP v == dual <;> simp
  obtain ⟨Q, hi, lo⟩ := Piece.exists_rows v.K 𝔨.s 𝒱
  obtain ⟨U, u, rfl, one⟩ := exists_std 𝔫 v
  have ws : U.HasUnramifiedWeights 𝒱 𝔣.y (pt 𝔣 g) := fun u' i => by rw [one u', hw, U.s_eq]; exact isUnr_of_hasWts wt i
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra A L), IsFractionRing A L := ⟨FractionRing A, inferInstance, inferInstance, inferInstance⟩
  have rz : IsRieszModule U.V (Fam.alg 𝔣.Λ U 𝒱 fun _ => j _).st := Fam.isRieszModule_alg ..
  have top := ordinary_top deep ch ws (fun _ => j _) L
  obtain ⟨a, ra, k⟩ := top.shows (u := u) deep cs gap rz mon_le (Fam.alg_act 𝔣.Λ U 𝒱 (fun u => j (U.pr u)) u) hj al (flat_zero _) Q (fun f => (lo _).2 ⟨f, by rw [pow_one]⟩)
    fun R _ a _ => by rw [a.map_zero, Fam.alg_M]; exact acts_rows Q _ _ hi lo
  refine ⟨a, 𝒱, Q, _, _, _, ra, U.unif u, wts, hi, lo, ws.isCrys u _ _, fun T le 𝒯 π at_ i => k rfl rfl kind sys le (fun c e _ => ?_) at_ i _ rfl (.inr (.inr rfl))⟩
  exact (c.exists_terms (MC.Th.fixedField 𝔫)).imp fun c' t => ⟨t, kind_central deep 𝔣 kind (e ▸ le) t⟩

variable (t : StandardTie D W) {g : RankInduction₂.𝕋 (OO W) D.K (2 * D.b) →+* A} {θ : (t.fr (2 * D.b) S).Ops t.𝔫 → A}

omit deep in
theorem critical_top {Q : Type} [CommRing Q] [Algebra A Q] {word val} (on : (t.fr _ S).CutsOutRankOneEigenmodule (t.toTie.crit _ 0 S) ((algebraMap A Q).comp g) word val) (hθ : ∀ T, algebraMap A Q (θ T) = θ 1 • val T) :
    Holds t.U.V (t.fr _ S).y.st ((algebraMap A Q).comp (g.comp (t.fr _ S).x)) (fun _ => Top .univ (algebraMap A Q ∘ θ))
      (test (Fam.crit (t.fr _ S).Λ t.U t.𝒱 t.j (.X (t.fr _ S).w)).st (t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1))) := by
  have : Top .univ (algebraMap A Q ∘ θ) ((t.fr _ S).op (t.toTie.crit _ 0 S) ((algebraMap A Q).comp g)) := by
    obtain ⟨-, c, pr, h⟩ := on
    rw [show algebraMap A Q ∘ θ = algebraMap A Q (θ 1) • val from funext fun T => (hθ T).trans (Algebra.smul_def ..), ← funext h]
    exact (top_of_proj c.cyc c.cocyc c.one pr.above pr.eq).smul _
  replace this := holdsW_of_frame (fun _ => Top .univ (algebraMap A Q ∘ θ)) this
  rw [t.crit_eq] at this; exact this.holds

theorem companion_top [IsDomain A] (ch : MC.IsOpChar _ t.𝔫 g θ) {k : Type} [Field k] {r : A →+* k} (inj : Function.Injective r) {d} {Z : Set ((t.fr (2 * D.b) S).Ops t.𝔫)} (cen : ∀ T ∈ Z, MC.Central t.𝔫 T)
    (occ : HoldsW (t.fr _ S).y.st ((r.comp g).comp (t.fr _ S).x) (fun _ a => OccursAsMatrixCoefficient ((t.fr _ S).polys Z : Set ((t.fr (2 * D.b) S).Ops t.𝔫)) (r ∘ θ) fun T => hmap (a T) d) (t.toTie.comp _ 0 S))
    (L : Type) [Field L] [Algebra A L] [IsFractionRing A L] : ∃ Q lo u 𝔰 T, IsRieszModule t.U.V (Fam.piece (t.fr (2 * D.b) S).Λ t.U t.𝒱 t.j Q lo).st ∧ insert 𝔰 T ⊆ (cmType (t.U.pr u).K !t.U.s u) ∧
      (Q u).hi = Crit.fil _ t.𝒱 (insert 𝔰 T) ∧ (Q u).lo = Crit.fil _ t.𝒱 T ∧ Holds t.U.V (t.fr _ S).y.st ((algebraMap A L).comp (g.comp (t.fr _ S).x))
        (fun _ => Top ((t.fr _ S).polys Z : Set ((t.fr (2 * D.b) S).Ops t.𝔫)) (algebraMap A L ∘ θ)) (test (Fam.piece (t.fr _ S).Λ t.U t.𝒱 t.j Q lo).st (t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1))) := by
  obtain ⟨f, rfl⟩ : ∃ f : L →+* k, f.comp (algebraMap A L) = r := ⟨IsFractionRing.lift inj, RingHom.ext (IsFractionRing.lift_algebraMap inj)⟩
  have ok := RankInduction₂.InductionComplexes.frame_datum_valid_of_isDeep (t.fr (2 * D.b) S) deep
  have ae := (RankInduction₂.InductionComplexes.frame_ae (t.fr _ S) g).comp (algebraMap A L)
  rw [t.comp_eq] at occ
  obtain ⟨Q, u, 𝔰, T, rz, lo, le, a, b, o⟩ := Holds.piece (V := t.U.V) (r := t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1)) (𝒱 := t.𝒱) (k := t.U.k t.𝒱) (d := d)
    (j := fun _ u => (algebraMap (t.fr (2 * D.b) S).Λ _).comp ((algebraMap W _).comp (t.j u))) two_lt ok (ae.comp f) (by simpa using (p_unit (p := p) A L).map f)
    (isChr_of ch (polys_le cen) (f.comp (algebraMap A L))) (by have := D.two_le; omega) occ.holds
  exact ⟨Q, lo, u, 𝔰, T, rz, le, a, b, Holds.top two_lt ok ae (p_unit A L) (isChr_of ch (polys_le cen) _) rz (t.U.permutedOrdinaryRoots_dvd_pow ..).choose_spec (Holds.point (f := f) o)⟩

end ArtinAllFields.EF.An.Find
