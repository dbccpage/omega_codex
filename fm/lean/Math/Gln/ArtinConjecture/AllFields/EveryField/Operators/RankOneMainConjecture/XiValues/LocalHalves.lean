import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.TaylorExpansion
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionPart02
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LocalConditions
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter
open scoped Det
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation (far ed₀ root evH pts Pts PowerSeriesMaxIdealExtension BB)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.Gal (wildLev)
open ArtinSoluble.L.CharacterCase (IsList resEmb locUniv chainAt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {Λ W G : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ]
  [CommRing W] [IsCNL W] [PComplete p W] [Ints p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {𝔈 : L.Loc.Curve p} {v : B.PrimesAboveP F.K} {M : L.Loc.Model 𝔈 v.K}
  {V : Vec.Vectors M .one} {K : PField p} [FiniteDimensional ℚ_[p] K]

scoped instance instIsCNLSubtypePadicComplexMemSubringWiPadicAlgClPField : IsCNL (CompletedUnramifiedIntegers p K) := {}

theorem exists_log (S : F.Lev) : ∃ d : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p], ∀ g, d (S.toCl g) = unitLog₂ (F.ε g) :=
  ⟨⟨unitLog₂.comp (S.desc F.ε), IsFiniteZpModule.continuous (p := p) _⟩, fun g => congrArg unitLog₂ (Fld.Lev.desc_toCl _ S.has_ε g)⟩

theorem ulog_cycK_art_eq_logNorm {u : Kˣ} (h : ‖u.1‖ = 1) : ((unitLog₂ (fixingCyclotomicCharacter (art K u))).toAdd : ℚ_[p]) = Vec.logNorm u.1 := by
  have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
  exact (Det.coe_unitLog_eq_padicLog _).trans (congrArg P.padicLogarithm ((cyclotomicCharacter_artinMap u).trans (by rw [this]; simp)))

variable (t W V) in
structure Lc extends ExplicitLocalUnit.Loc t W V where
  d : G →* Multiplicative ℤ_[p]
  d_π : ∀ g, d (π g) = unitLog₂ (fixingCyclotomicCharacter g)
  log : IsLog d E
  φ : G →ₜ* (wildLev F).H
  φ_π : ∀ g, φ (π g) = Det.lπ v g
  [loc : IsLocalHom j]
  wi : ∀ w, Ints.e (j w) = w.1
  a_tay : a = tay j φ.toMonoidHom log
  s : Bool → Half v → PadicAbsoluteGaloisGroup₂ p
  list : IsList v.K s
  e_eq : ∀ i, (e i).1 = resEmb v.K (s (!t) i.1)
attribute [instance] Lc.loc

theorem exists_site (π : K.fixingSubgroup →ₜ* G) (d : G →ₜ* Multiplicative ℤ_[p]) (h : ∀ g, d (π g) = unitLog₂ (fixingCyclotomicCharacter g)) (ne : ∃ u : Kˣ, ‖u.1‖ = 1 ∧ Vec.logNorm u.1 ≠ 0) :
    ∃ (E : Edge p G) (S : Vec.Site K E), S.π = onUnits π ∧ IsLog d.toMonoidHom E ∧ ∀ g ∈ E.D, ∃ z : Kˣ, ‖z.1‖ = 1 ∧ S.π z = g := by
  let U : Subgroup Kˣ := ((normHom (α := K)).toMonoidHom.comp (Units.coeHom K)).ker
  have := FiniteDimensional.proper ℚ_[p] K
  have c : IsCompact (U : Set Kˣ) := Units.isEmbedding_val₀.isInducing.isCompact_preimage' (K := {x : K | ‖x‖ = 1})
    (by simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : K) 1) fun x (e : ‖x‖ = 1) => ⟨.mk0 x (norm_ne_zero_iff.1 (e ▸ one_ne_zero)), rfl⟩
  let ℓ : G →ₜ* Multiplicative ℚ_[p] := (ed₀ p).E.ℓ.comp d
  have e (u : Kˣ) (k : ‖u.1‖ = 1) : ℓ (onUnits π u) = 1 ↔ Vec.logNorm u.1 = 0 := by rw [← ulog_cycK_art_eq_logNorm k, ← h]; rfl
  obtain ⟨u, m, ne⟩ := ne
  exact ⟨.of ℓ (U.map (onUnits π).toMonoidHom) (.subgroup _ (c.image (onUnits π).continuous).isClosed) ⟨_, ⟨u, m, rfl⟩, mt (e u m).1 ne⟩,
    ⟨onUnits π, fun u m => ⟨u, m, rfl⟩, e⟩, rfl, fun _ => rfl, fun _ m => m⟩

theorem IsLog.unit {E : Edge p G} {d} (l : IsLog d E) {π : K.fixingSubgroup →ₜ* G} (h : ∀ g, d (π g) = unitLog₂ (fixingCyclotomicCharacter g)) {S : Vec.Site K E} (e : S.π = onUnits π) :
    (∀ u : Kˣ, ‖u.1‖ = 1 → (E.ℓ (S.π u)).toAdd = Vec.logNorm u.1) ∧ Blk.IsLocal E (onUnits π) :=
  have k (u : Kˣ) (m : ‖u.1‖ = 1) : (E.ℓ (S.π u)).toAdd = Vec.logNorm u.1 := by rw [← l, e, onUnits_apply, h, ulog_cycK_art_eq_logNorm m]
  ⟨k, e ▸ CharacterCase.CharacterBoundary.isLocal S 1 fun u m => by simp [k u m]⟩

set_option maxHeartbeats 400000 in
variable (t V) in
theorem nonempty_lc (j : CompletedUnramifiedIntegers p v.K →+* W) (hj : ∀ w, Ints.e (j w) = w.1) : Nonempty (Lc t W V) := by
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  have mu : ∃ ζ : v.K, IsPrimitiveRoot ζ p := Fam.RankOneConditions.exists_root B F.mu v.emb
  obtain ⟨G, _, _, _, ⟨A⟩⟩ := C.Rec.exists_ab (K := v.K) F.odd mu
  obtain ⟨φ, hφ⟩ := A.gal_univ _ ⟨Det.lπ v, Det.continuous_lπ v⟩
  replace hφ (g) : φ (A.gal g) = Det.lπ v g := DFunLike.congr_fun hφ g
  obtain ⟨d, hd⟩ : ∃ d : G →ₜ* Multiplicative ℤ_[p], ∀ g, d (A.gal g) = unitLog₂ (fixingCyclotomicCharacter g) := (exists_log (wildLev F)).elim fun d h =>
    (A.gal_univ _ (d.comp ((wildLev F).toCl.comp (B.loc F.K v.emb)))).imp fun _ e g => (DFunLike.congr_fun e g).trans ((h _).trans (congrArg _ (Det.ε_loc v g)))
  obtain ⟨E, S, eπ, log, un⟩ := exists_site A.gal d hd ⟨Blk.StrictBoundaryNorm.gen v.K, Pow.norm_of_sub_one Blk.StrictBoundaryNorm.gen_lt, by
    have := Fact.mk (wildLev F).isLevel
    have l := Fam.RankOneConditions.isLocal B (toCl F.K.toSubgroup (wildLev F).set) v.emb
    exact norm_ne_zero_iff.1 ((l.norm_ℓ Blk.StrictBoundaryNorm.gen_lt).symm.trans_ne (norm_ne_zero_iff.2 l.gen_ne))⟩
  obtain ⟨Fr⟩ := Blk.nonempty_frame v.K F.odd
  obtain ⟨D⟩ := Blk.nonempty_bd F.odd Fr
  obtain ⟨κ, hκ⟩ := CharacterCase.exists_scales F.odd Fr 𝔈.toRoots
  obtain ⟨b, hb⟩ := CharacterCase.exists_pair B.seven_le mu D hκ V S
  obtain ⟨H⟩ := CharacterCase.nonempty_halves F.odd D (log.unit hd eπ).2 (CharacterCase.CharacterBoundary.unr v.K) (CharacterCase.CharacterBoundary.pt v.K) Subtype.val_injective fun _ => rfl
  obtain ⟨a, -, s, hs⟩ := CharacterCase.CharacterBoundary.exists_list M
  obtain rfl : a = Module.finrank ℚ_[p] v.K / 2 := by simpa [← CohomologyPosition.RankOnePosition.two_card (K := v.K) t] using Fintype.card_congr (hs.equiv t)
  have : IsLocalHom j := ⟨fun x u => C.Rec.IwasawaFamilies.isUnit_iff.2 (not_lt.1 fun h => (Ints.norm_lt_iff (p := p)).1 (by rw [hj]; exact h) u)⟩
  have T := isTay j d.toMonoidHom φ.toMonoidHom
  have of (g) : tay₀ j d.toMonoidHom φ.toMonoidHom (Iwasawa.of _ (A.gal g)) = Det.taut W fixingCyclotomicCharacter (Det.lπ v) g := by
    rw [T.of, show φ.toMonoidHom _ = _ from hφ g, show d.toMonoidHom _ = _ from hd g]; rfl
  refine ⟨⟨⟨G, A.gal, A.gal_surj, A.gal_univ, E, S, eπ, un, Fr, D, κ, hκ, b, hb, H, (Equiv.prodPUnit _).trans (hs.equiv _), tay j φ.toMonoidHom log, fun g => ?_, j, fun w => ?_,
    fun _ m => tay_mem _ _ _ _ (Ideal.mem_map_of_mem _ m), _, T.loc, tay_alg _ _ _, T.alg, of⟩,
    d.toMonoidHom, hd, log, φ, hφ, hj, rfl, s, hs, fun _ => rfl⟩⟩
  · rw [tay_alg, of]
  · rw [IsScalarTower.algebraMap_apply _ (Iwasawa (CompletedUnramifiedIntegers p v.K) G) (E.𝔸 _), tay_alg, (isTay ..).alg, IsScalarTower.algebraMap_apply W (𝕆 W) (𝔸 W _)]; simp [inc]

namespace Lc
variable (l : Lc t W V)

theorem isLocal : Blk.IsLocal l.E (onUnits l.π) := (l.log.unit l.d_π l.π_eq).2
theorem isUnit : IsUnit (l.b t) := by
  obtain ⟨e, u, h⟩ := l.pair.unit
  have := IsUnit.mul_iff.1 (h ▸ u.map (algebraMap _ (l.E.𝔸 (CompletedUnramifiedIntegers p v.K))))
  exact (Bool.forall_bool (p := fun s => IsUnit (l.b s))).2 this.symm t
theorem isOver : (Ring.inverse (l.b t)).IsOver := (l.pair.isOver t).of_mul_eq_one (Ring.mul_inverse_cancel _ l.isUnit)

theorem isPos : IsPos t ((algebraMap _ (Iwasawa (CompletedUnramifiedIntegers p v.K) l.G)).comp (CharacterCase.CharacterBoundary.unr v.K)) (l.a.comp (algebraMap _ _)) (locUniv _ l.π)
    fun i => Form.map l.a ((l.H.c (l.e i)).mapDomain (·, ())) := by
  have k := isPos_halves F.odd l.isLocal l.H (CharacterCase.CharacterBoundary.pt v.K) Subtype.val_injective (fun _ => rfl) l.a (l.a_tay ▸ tay_mem _ _ _)
    (fun g z => by simpa only [l.a_tay, tay_alg, RingHom.map_sub, RingHom.map_one] using (l.log.mem_iff l.j l.φ.toMonoidHom).2 z) t
  obtain ⟨z, u⟩ := k.indep
  rw [← Matrix.det_submatrix_equiv_self l.e] at u
  exact ⟨⟨fun i => k.cycle (l.e i), z ∘ l.e, u⟩, card_half v, fun i => k.form (l.e i)⟩

theorem good : IsPos t ((algebraMap W (𝕀 W (wildLev F).H)).comp Ints.unr) (inc W _) (universalTwist fixingCyclotomicCharacter (Det.lπ v) (cpt (1 : MatRep F.G Unit W) v))
    fun i => Form.map l.a ((l.H.c (l.e i)).mapDomain (·, ())) := by
  have gen {Λ Λ' A : Type} [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] {f : Λ →+* A} {j} {r : MatRep v.K.fixingSubgroup Unit Λ} {c : Half v × Unit → _}
      (k : IsPos t j f r c) {φ : Λ →+* Λ'} (_ : IsLocalHom φ) {f' : Λ' →+* A} (e : f = f'.comp φ) {j' r'} (a : φ.comp j = j') (b : r.map φ = r') : IsPos t j' f' r' c := by
    rw [← a, ← b, show c = fun i => (c i).map (.id A) by ext; simp [Form.map]]
    exact ⟨CohomologyPosition.Fn.cond_map φ (.id A) e k.1, k.card, fun i => CohomologyPosition.Fn.form_map φ (.id A) e (k.form i)⟩
  have T := isTay l.j l.d l.φ.toMonoidHom
  refine gen l.isPos T.loc (RingHom.ext fun a => by rw [l.a_tay]; exact tay_alg ..) (RingHom.ext fun a => ?_) (MonoidHom.ext fun g => Matrix.ext fun _ _ => ?_)
  · have : l.j (CharacterCase.CharacterBoundary.unr v.K a) = Ints.unr a := Ints.inj (p := p) ((l.wi _).trans (Ints.e_unr a).symm)
    simp only [RingHom.comp_apply, T.alg, this, IsScalarTower.algebraMap_apply W W⟦X⟧ (𝕀 W _), PowerSeries.algebraMap_eq]
  · generalize tay₀ l.j l.d l.φ.toMonoidHom = τ at T
    rw [Det.universalTwist_apply]; simp [locUniv, T.of, l.d_π, l.φ_π, Det.taut, cpt]

variable {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsUltrametricDist C] {ι : Λ →+* C} (hι : IsPoint ι)
  (w : CompletedUnramifiedIntegers p v.K →+* Λ) [IsLocalHom w] (hw : ι.comp w = (algebraMap ℂ_[p] C).comp (Subring.subtype _)) (φ : l.G →ₜ* G) {π} (eq : φ.comp l.π = π)
include hw eq

set_option maxHeartbeats 800000 in
theorem dagger : ∃ d, ArtinSoluble.C.Gal.IsLocDet (Iwasawa Λ G) (locUniv Λ π) d ∧ ∃ e : (Iwasawa Λ G)ˣ, ∀ k : ℕ, 1 ≤ k → ∀ δ (χ : _ → Chars G ℂ_[p]), (IsTw l.d δ fun ξ => (χ ξ).comp φ) →
    ∀ᶠ ξ in far p, (∀ σ : Emb p v.K, wt (onUnits ((χ ξ).comp π)) σ = if L.side σ = t then (k : ℂ_[p]) else 0) → ∀ f : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p, (∀ g, (χ ξ (π g) : ℂ_[p]) = f g) →
      ∀ h : Half v → PadicAbsoluteGaloisGroup₂ p → ℂ_[p], (∀ i, ArtinSoluble.C.Rec.IsExp v.K 𝔈.toRoots f (l.s t i) k (h i)) → ∃ x : Half v → C,
        (ArtinSoluble.C.Gal.IsDagger (fun g => algebraMap ℂ_[p] C (χ ξ (π g))) (hι.evHom (χ ξ) ∘ d) (fun i g => algebraMap _ C (h i g.1))
          fun i => x i • chainAt (ι.comp w) (l.H.c (resEmb v.K (l.s (!t) i))) ((χ ξ).comp φ)) ∧ CharacterCase.CharacterBoundary.U V t ⟨2 * ξ.1, 1, onUnits ((χ ξ).comp π)⟩ ≠ 0 ∧
        ∏ i, ((k : ℤ) - 1).toNat.factorial * x i = hι.evHom (χ ξ) e *
          algebraMap _ C (CharacterCase.CharacterBoundary.U V t ⟨2 * ξ.1, 1, onUnits ((χ ξ).comp π)⟩ * l.E.val (CompletedUnramifiedIntegers p v.K).subtype (Ring.inverse (l.b t)) ((χ ξ).comp φ)) := by
  subst eq
  have hs := l.list
  have pt := hι.comp w
  obtain ⟨g, ne⟩ := CharacterCase.CharacterBoundary.exists_tau C l.isLocal
  obtain ⟨d, hd, u, vol⟩ := l.H.exists_det pt hs t
  obtain ⟨γ, sp⟩ := l.H.exists_spans pt (fun _ => by rw [hw]; rfl) l.isLocal F.odd l.scales hs t
  obtain ⟨m, _, hm⟩ : ∃ m : Iwasawa (CompletedUnramifiedIntegers p v.K) l.G →+* Iwasawa Λ G, IsLocalHom m ∧ ∀ a, m a = Iwasawa.push Λ φ (Iwasawa.mapCoeff _ w a) :=
    ⟨(Iwasawa.push Λ φ).toRingHom.comp (Iwasawa.mapCoeff _ w), ⟨fun a u => .of_map (Iwasawa.mapCoeff _ w) _ (.of_map (Iwasawa.push Λ φ) _ u)⟩, fun _ => rfl⟩
  have un : (locUniv _ l.π).map m = locUniv Λ (φ.comp l.π) := MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [locUniv, hm]
  have em (χ : Chars G ℂ_[p]) (a) : hι.evHom χ (m a) = pt.evHom (χ.comp φ) a := by simp only [IsPoint.evHom_apply, hm, hι.ev_push (p := p), ev_mapCoeff (p := p)]
  refine ⟨m ∘ d, un ▸ CharacterCase.HalfMap.locDet_map (.ofChar ((CharacterCase.isCont_univ _).comp l.π.continuous)) hd m, Units.map m.toMonoidHom (u⁻¹ * γ), fun k one δ χ tw => ?_⟩
  obtain ⟨r, -, lt, ball⟩ := Chars.exists_ball (p := p) δ
  have nr := tw.near l.log
  filter_upwards [Op.EulerCycleRatio.KernelInterpolation.tendsto_two.eventually (l.S.far_of 1 (fun u h => by simp [(l.log.unit l.d_π l.π_eq).1 u h])
    ((l.pair.value t).and (l.S.of_far (V.isScalars.ne_zero t 1 .one))) r lt), nr.eventually sp, nr.eventually ne, nr.eventually (vol g), nr.eventually (l.H.val_hAt pt),
    nr.eventually (((CharacterCase.has_val _ (l.pair.isOver t)).mul (CharacterCase.CharacterBoundary.pt v.K) (CharacterCase.has_val _ l.isOver)).eq (CharacterCase.has_one (CharacterCase.CharacterBoundary.pt v.K)) (Ring.mul_inverse_cancel _ l.isUnit))]
    with ξ val sp ne vol du inv wt f hf h exp
  obtain ⟨η, hη⟩ := Vec.exists_unit_roots 𝔈 ξ.2
  obtain ⟨alg, wts⟩ := L.Loc.isAlg_of_wt (χ := onUnits ((χ ξ).comp (φ.comp l.π))) (k := fun σ => if L.side σ = t then k else 0) fun σ => by rw [wt]; simp
  replace val := val (even_two_mul _) δ (fun g _ => ball g trivial) ξ.2 η hη _ alg
  rw [tw.eq l.log] at val
  have pos : M.PosOn t .one _ := CharacterCase.CharacterBoundary.posOn_iff.2 ⟨alg, fun σ h => by simpa [wts, h] using one⟩
  obtain ⟨val, u0⟩ := val fun u _ => by rw [l.π_eq]; rfl
  obtain ⟨x, r, val⟩ := val pos
  rw [← (hs.equiv t).prod_comp, wts] at val
  simp only [show ∀ i, (hs.equiv t i).1 = resEmb v.K (l.s t i) from fun _ => rfl, hs.side, if_true, Finset.prod_mul_distrib, mul_assoc] at val
  replace sp := sp f hf (fun _ => k) h exp x r
  generalize (∏ i, (l.κ (resEmb v.K (l.s t i)) : ℂ_[p]) ^ (k : ℤ)) * x = y at sp val
  rw [show hι.evHom (χ ξ) ∘ m ∘ d = pt.evHom ((χ ξ).comp φ) ∘ d from funext fun _ => em ..]
  refine ⟨Pi.mulSingle (hs.bij.2 v.K.val).choose.2 (pt.evHom ((χ ξ).comp φ) (u⁻¹ * γ).1 * algebraMap _ C y), sp.isDagger hs hd du ne (u.isUnit.map _).ne_zero vol ?_,
    mul_ne_zero (u0 pos) (pow_ne_zero _ (Units.ne_zero _)), ?_⟩
  · rw [Fintype.prod_pi_mulSingle', ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]
  · rw [Finset.prod_mul_distrib, Fintype.prod_pi_mulSingle', CharacterCase.CharacterBoundary.U, val, mul_right_comm (l.E.val _ _ _), inv, one_mul, mul_left_comm, ← em]
    exact congrArg₂ _ rfl (by simp)

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues.Lc
