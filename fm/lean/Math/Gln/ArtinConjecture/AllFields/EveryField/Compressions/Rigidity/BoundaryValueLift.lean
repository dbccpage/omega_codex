import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.KatzOperatorLift
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.LimitDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RankOneScalars
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

set_option maxHeartbeats 800000
namespace BoundaryValueLift
open ArtinSoluble (NatHyperfilter)
open MC.Th (idelicThetaOperator Im cls cls_fn adm_cls)

theorem pick {ι : Type} {α : ι → Type*} [∀ i, Nonempty (α i)] {𝔉 : Filter ι} {P Q : ∀ i, α i → Prop} (h : ∀ᶠ i in 𝔉, ∃ a, P i a ∧ Q i a) :
    ∃ a : ∀ i, α i, (∀ᶠ i in 𝔉, P i (a i)) ∧ ∀ᶠ i in 𝔉, Q i (a i) := (Filter.skolem.1 h).imp fun _ => eventually_and.1

theorem push_optionalFlip {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [Algebra ℤ_[p] R] {X : ArtinAllFields.Cx.Side p K} {L} (lev : ArtinAllFields.Cx.IsLev p L) (nil : IsNilpotent (p : R))
    (φ : R →+* A) (T : Oper n R X L) : ∀ d, (fl d T).push φ L = fl d (T.push φ L) | false => rfl | true => Oper.push_flip _ lev nil φ lev le_rfl

theorem exists_limit (u : ℕ → ℤ_[p]) : ∃ v, ∀ {R : Type} [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) → ∀ᶠ m in NatHyperfilter, algebraMap _ R (u m) = algebraMap ℤ_[p] R v := by
  obtain ⟨v, -, h⟩ := isCompact_univ.ultrafilter_le_nhds (.map u NatHyperfilter) (by simp)
  refine ⟨v, @fun R _ _ ⟨k, z⟩ => (Metric.tendsto_nhds.1 h ((p : ℝ) ^ (-k : ℤ)) (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) _)).mono fun m l => ?_⟩
  rw [dist_eq_norm] at l
  simpa [z, sub_eq_zero] using map_dvd (algebraMap _ R) (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 l.le))

theorem nil (𝔣 : RankInduction₂.Frame W n S) (j) : IsNilpotent (p : TruncatedStageRing 𝔣.Λ j) := MC.Th.nil_st _ (MC.Th.p_mem 𝔣) j

theorem commutes [Algebra R W] {a b j} (φ : TruncatedStageRing (MvPowerSeries (Fin a) W) j →ₐ[W] TruncatedStageRing (MvPowerSeries (Fin b) W) j) (r : R) : φ (algebraMap R _ r) = algebraMap R _ r := by
  have e (a) : algebraMap R (TruncatedStageRing (MvPowerSeries (Fin a) W) j) r = algebraMap W _ (algebraMap R W r) :=
    congrArg (algebraMap (MvPowerSeries (Fin a) W) _) (show algebraMap R _ r = algebraMap W _ (algebraMap R W r) by simp [MvPowerSeries.algebraMap_apply])
  rw [e, e, φ.commutes]

variable (𝔷 : ZetaOperatorFamily 𝔱) {T : D.K.Lev}

variable (S) in
def can (n) (U : OpenSubgroup T.LevelClassGroup) (x : (T.LevelClassGroup ⧸ U.toSubgroup) × ℤ) : Option 𝔷.J → (𝔱.fr n S).Ops 𝔱.𝔫
  | some j => fun i => (idelicThetaOperator (𝔷.𝔬 j) (Im p (TruncatedStageRing (𝔱.fr n S).Λ i.1)) n (𝔱.𝔫.lev S i.2) (𝔱.𝔫.lev T i.2) (cls 𝔱.𝔫 U i.2 · = x.1) (MC.LaurentRing₃.coeff x.2)).push (MC.Th.Im.ι p _) _
  | none => fun i => EF.Op.BoundaryOperators.katz (n + 1) _ (𝔱.𝔫.lev T i.2) (cls 𝔱.𝔫 U i.2) (𝔱.𝔫.kr 𝔷.𝒪 i.2) (algebraMap _ _) x

theorem op_eq (n o) (U : OpenSubgroup T.LevelClassGroup) (g) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, 𝔷.op₀ n S ⟨T, U, g, k⟩ o i = can S 𝔷 n U (g, k) o i := MC.Th.ae fun j => by
  have h : MC.ThetaCoefficientIndex.Terms ⟨T, U, g, 0⟩ (ZetaOperatorFamily.terms ⟨T, U, g, 0⟩) := by apply RankOneLetters.terms_spec; exact 𝔱.𝔫
  obtain ⟨c, h, e⟩ : ∃ c, MC.ThetaCoefficientIndex.Terms ⟨T, U, g, 0⟩ c ∧ ∀ k, ZetaOperatorFamily.terms ⟨T, U, g, k⟩ = fun m => { c m with k } := ⟨_, h, fun _ => rfl⟩
  filter_upwards [MC.Th.lev_stages 𝔱.𝔫 h.stages, MC.Th.cls_terms 𝔱.𝔫 h] with m a b k
  cases o <;> rw [ZetaOperatorFamily.op₀, e]
  · refine congrArg (Oper.zeta _ _ _ _) (funext fun x => ?_)
    simp only [b] <;> congr
  · simp only [MC.OperatorMeasure.seq, MC.Th.zet_op_eq_push_raw_op, MC.Th.op_eq, can, a, b]

theorem exists_ready (n o) : ∃ u, ∀ T, 𝔷.X (o, false) ⊔ S ≤ T → ∀ U : OpenSubgroup T.LevelClassGroup, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing (𝔱.fr 0 S).Λ i.1 →ₐ[W] TruncatedStageRing (𝔱.fr n S).Λ i.1,
    EF.Op.BoundaryOperators.Ready u (fun x => can S 𝔷 n U x o i) fun x => Oper.push (can S 𝔷 0 U x o i) φ.toRingHom (𝔱.𝔫.lev S i.2) := by
  obtain _ | o := o
  · choose u H using fun m => EF.Op.BoundaryOperators.ready_katz (n + 1) (𝔱.𝔫.kr 𝔷.𝒪 m)
    obtain ⟨v, a⟩ := exists_limit fun m => (u m).1
    obtain ⟨w, b⟩ := exists_limit fun m => (u m).2
    refine ⟨(v, w), fun T l U => MC.Th.ae fun j => ?_⟩
    filter_upwards [a (nil (𝔱.fr n S) j), b (nil (𝔱.fr n S) j)] with m a b φ
    have le := 𝔱.𝔫.lev_mono _ (le_sup_right.trans l) m
    have r := H m (algebraMap _ _) (nil (𝔱.fr n S) j) (cls_fn 𝔱.𝔫 U m) le (𝔱.𝔫.isLev T m) (𝔱.𝔫.isLev S m)
    simp only [can, EF.Op.BoundaryOperators.push_katz (cls_fn 𝔱.𝔫 U m) le _ _ _ (𝔱.𝔫.isLev T m) (nil (𝔱.fr 0 S) j)]
    rw [show φ.toRingHom.comp (algebraMap 𝔷.W₀ _) = algebraMap _ _ from RingHom.ext fun w => commutes φ w]
    refine ⟨?_, ?_, r.fst, r.snd, r.comm⟩
    · simpa only [Bool.apply_cond (algebraMap ℤ_[p] _), a] using r.left
    · simpa only [Bool.apply_cond (algebraMap ℤ_[p] _), b] using r.right
  obtain ⟨u, H⟩ := EF.Op.BoundaryOperators.ready_theta (𝔷.𝔬 o) n
  obtain ⟨e, H⟩ := (Ultrafilter.eventually_exists_iff (f := NatHyperfilter)).1 (.of_forall fun j => H _ (nil (𝔱.fr n S) j))
  refine ⟨u e, fun T l U => eventually_curry_iff.2 (H.mono fun j H => .of_forall fun m φ => ?_)⟩
  have n0 := MC.Th.Im.nil (nil (𝔱.fr 0 S) j)
  have r := H (MC.Th.Im.ι p _) (φ.toRingHom.comp (MC.Th.Im.ι p _)) (MC.Th.Im.nil (nil (𝔱.fr n S) j)) n0 rfl (RingHom.ext fun w => commutes φ w) (adm_cls (𝔷.𝔬 o) l U 1 m) (cls_fn 𝔱.𝔫 U m)
  refine (congrArg (EF.Op.BoundaryOperators.Ready _ _) (funext fun x => ?_)).mp r
  have a := adm_cls (𝔷.𝔬 o) l U x.1 m
  simp only [can, MC.Th.gop_eq_zop_ker (nil := n0), MC.Th.push_zop_eq_zop_comp (a.isZeta n0 _ 0) a.le _ _ le_rfl]; rfl
end BoundaryValueLift

theorem exists_lifts (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (n s κ) : ∃ u : ℤ_[p], ∀ χ (σ : Scal n S 𝔱), σ.IsCharacterScalars s χ → ∀ c : MC.ThetaCoefficientIndex D.K, 𝔷.X κ ⊔ S ≤ c.S → ∃ G, σ.Times 𝔷 κ c G ∧
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ ω : (Af 𝔱.𝔫.K)ˣ →* (TruncatedStageRing (𝔱.fr n S).Λ i.1)ˣ, IsLocallyConstant ω →
      Lifts ω fun e => algebraMap ℤ_[p] (TruncatedStageRing (𝔱.fr n S).Λ i.1) (cond e u 1) • move s (χ.st i) (G i) := by
  obtain ⟨o, d⟩ := κ
  obtain ⟨u, H⟩ := BoundaryValueLift.exists_ready (S := S) 𝔷 n o
  refine ⟨cond (xor s d) u.2 u.1, fun χ σ is c le => ?_⟩
  have op (n c i) : 𝔷.op n S ((o, d), c) i = fl d (𝔷.op₀ n S c o i) := by cases d <;> simp only [ZetaOperatorFamily.op, cond_true, cond_false, fl, AlgHom.id_apply]
  have key := (is.and ((H c.S le c.U).and (eventually_all.2 fun h : c.S.LevelClassGroup ⧸ c.U.toSubgroup => (BoundaryValueLift.op_eq (S := S) 𝔷 n o c.U h.out).and (BoundaryValueLift.op_eq (S := S) 𝔷 0 o c.U (c.g / h.out)))))
  simp only [QuotientGroup.mk_div, QuotientGroup.out_eq'] at key
  have (i : StageIndex₂) : Nonempty (Oper (n + 1) (TruncatedStageRing (𝔱.fr n S).Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2)) := ⟨0⟩
  refine BoundaryValueLift.pick (P := fun i => Conv atTop _) (Q := fun (i : StageIndex₂) (G : Oper (n + 1) (TruncatedStageRing (𝔱.fr n S).Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2)) =>
    ∀ ω : (Af 𝔱.𝔫.K)ˣ →* (TruncatedStageRing (𝔱.fr n S).Λ i.1)ˣ, IsLocallyConstant ω → Lifts ω fun e => algebraMap ℤ_[p] (TruncatedStageRing (𝔱.fr n S).Λ i.1) (cond e (cond (xor s d) u.2 u.1) 1) • move s (χ.st i) G) ?_
  filter_upwards [key] with i ⟨⟨φ, sc⟩, r, e⟩
  simp only [op, (e _).1, (e _).2]
  exact (r φ).lifts (𝔱.𝔫.isLev S _) (BoundaryValueLift.nil ..) (χ.cls i) s d (c.g, c.k) fun g k r h => sc _ r (by rwa [BoundaryValueLift.push_optionalFlip (𝔱.𝔫.isLev S _) (BoundaryValueLift.nil ..)])

end ArtinAllFields.EF.Rat.CompressionRigidity
