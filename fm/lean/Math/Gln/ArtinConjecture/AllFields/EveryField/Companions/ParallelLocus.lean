import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.GaloisRepresentation
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.EdgeIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.InnerPoint
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LatticeIsogenyFactor
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Dual
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Point
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Hypotheses
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W] {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} {z : ParallelLocusPoint 𝔣 𝔫 𝔓} {𝔅 : LocalAtP.Bases (OO W) A} {𝔜 : RankInduction₂.Chain (OO W) A}

variable (u) in
theorem has_mu : ∃ ζ : u.K, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup u.K).le fun s => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨c, e⟩ := (dvd_pow_self _ D.a_pos.ne').trans (D.K_mu (D.B.dec u.emb s) (D.B.loc D.K.K u.emb s).2)
  rw [D.B.eps_dec, sub_eq_iff_eq_add] at e
  refine (cyclotomicCharacter.spec p (n := 1) s.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  rw [e, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul, zero_add, map_one,
    ZMod.val_one'' (by simp [(Fact.out : p.Prime).ne_one]), pow_one]

theorem ParallelLocusPoints.kind (𝔬 : FieldChoices 𝔨 𝔫) : ∀ dual, An.IsKind 𝔬 dual (zetaOfOperator 𝔬 dual) | false => .std | true => .dual
theorem ParallelLocusPoints.X_eq (𝔬 : FieldChoices 𝔨 𝔫) : ∀ dual, (zetaOfOperator 𝔬 dual).X = 𝔬.X | false | true => rfl

theorem ParallelLocusPoints.mem_maximalIdeal_of_norm_lt_one {R : Type} [CommRing R] [IsCNL R] [PComplete p R] (j : CompletedUnramifiedIntegers p u.K →+* R) {a : CompletedUnramifiedIntegers p u.K} (h : ‖a.1‖ < 1) : j a ∈ maximalIdeal R := by
  have p0 := NeZero.ne (p : ℂ_[p])
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) h
  obtain ⟨c, e⟩ : (p : CompletedUnramifiedIntegers p u.K) ∣ a ^ n := ⟨⟨(p : ℂ_[p])⁻¹ * a.1 ^ n, (ArtinSoluble.C.Rec.CompletedUnramifiedField p u.K).mul_mem
    (subset_closure (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ _).comp u.K.val, (p : u.K)⁻¹, by rw [map_inv₀, map_natCast]⟩))) (a ^ n).2.1,
    show ‖_‖ ≤ (1 : ℝ) by rw [norm_mul, norm_inv, norm_pow]; exact inv_mul_le_one_of_le₀ l.le (norm_nonneg _)⟩, Subtype.ext (mul_inv_cancel_left₀ p0 _).symm⟩
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
  rw [← map_pow, e, map_mul, map_natCast]; exact Ideal.mul_mem_right _ _ (PComplete.mem_maximalIdeal p R)

namespace ParallelLocusPoint.IsGen
variable (h : z.IsGen)
include h
theorem good (𝔬 : FieldChoices 𝔨 𝔫) (dual) : Good 𝔬.X (𝔬.X ⊔ S) (z.rep dual) := by
  obtain ⟨v, e⟩ := QPlace.exists_char_eq 𝔨.prime.1
  have c : (Place.ofQ p v).char = .const 𝔨.j := e ▸ Place.char_ofSeq _
  refine ⟨z.small h dual le_sup_right ⟨.ofQ p v, (le_sup_left : 𝔬.X ≤ 𝔬.X ⊔ S) ((𝔬.mem_X _).2 ⟨_, by simp, c⟩), fun m => ?_⟩, le_sup_left, Th.X_fixed 𝔬, D.fixed_K⟩
  exact (List.nodup_cons.1 𝔨.ne).1 (List.mem_cons.2 (.inl (Filter.Germ.const_inj.1 (Eq.trans (Eq.symm m) c))))
theorem isSys (𝔬 : FieldChoices 𝔨 𝔫) (dual) (z' : ParallelLocusPoint 𝔣 𝔫 𝔓) : IsOpChar 𝔣 𝔫 z'.g z'.θ ∧ (zetaOfOperator 𝔬 dual).IsSys 𝔣 z'.θ (z'.sys 𝔬 dual) := by
  have c : IsOpChar 𝔣 𝔫 z'.g z'.θ := z'.val.isOpChar h.simple (inferInstanceAs (IsLocalHom z'.g))
  refine ⟨c, Classical.epsilon_spec ?_⟩
  cases dual
  exacts [𝔬.exists_sys h.simple.deep c, (𝔬.exists_sys_dual h.simple.deep c).imp fun _ => And.left]
theorem has_ext (z' : ParallelLocusPoint 𝔣 𝔫 𝔓) (𝔬 : FieldChoices 𝔨 𝔫) (dual) (hu : D.B.place u.emb ∈ D.V) {𝒯 : Torus u.K} {T} (l : 𝔬.X ⊔ S ≤ T) (r : Retr 𝒯 𝔬.X T) :
    Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref z'.R D.h) (Iwasawa.push _ r.φ (z'.sys 𝔬 dual T))) := by
  obtain ⟨_, -, _, -, H⟩ := An.ordinary (C := ℂ_[p]) h.simple.deep z'.consts (h.isSys 𝔬 dual z').1 (ParallelLocusPoints.kind 𝔬 dual) (h.isSys 𝔬 dual z').2 (z'.hasWeights_at_point h hu dual)
  exact (H T (by rwa [ParallelLocusPoints.X_eq]) 𝒯.an r.φ r.isAt).1
theorem hasWts (hu : D.B.place u.emb ∈ D.V) (dual) : An.HasCrystallineWeights 𝔣 z.g u dual D.h ∧ An.Consts z.g Ints.e := ⟨z.hasWeights_at_point h hu dual, z.consts⟩
theorem det_eq (dual g) : (cpt (z.rep dual) u g).det = ∏ i, An.chars 𝔣 z.g u dual i g := by
  obtain ⟨P, ne, e⟩ := h.isog dual
  have := congrArg Matrix.det (e (D.B.loc D.K.K u.emb g))
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at this
  refine (mul_left_cancel₀ ne this).trans (.trans ?_ ((z.det_loc h (cond dual g⁻¹ g)).trans ?_))
  · cases dual <;> simp [dualRep, z.rep_apply h]
  · by_cases c : An.inP u = dual <;> simp only [z.chars_eq h, c, if_true, if_false]
    exact (Equiv.prod_comp Fin.revPerm _).symm
theorem diag_eq {a} {ι : 𝕆 z.R →+* C} (on : z.SpecialisesPrimeAbove (centreOf 𝔅 a S) ι) (g i) :
    restrictToBase ι (cpt (z.rep !An.inP u) u g i i) = restrictToBase ι (An.chars 𝔣 z.g u (!An.inP u) i g) := by
  obtain ⟨𝔯, -, e, l⟩ := on
  refine z.diag_loc h _ (fun j => l (e.ge (ParallelLocusPoints.le_sat' (x := (uP (OO W) D Empty _).w) (e.le ?_) (fun w => h.t j ?_) (Ideal.mem_sup_right (Ideal.subset_span (.zero j trivial)))))) g i
  · change z.sol.w ∈ 𝔯
    rw [z.eqn h .w]; exact 𝔯.zero_mem
  · have := (Ser.ev_X (a := fun _ => (uP (OO W) D Empty (2 * D.b)).t j) (fun _ => Ser.X_mem _) _).symm.trans ((congrArg _ w).trans (map_zero _))
    exact Set.mem_of_eq_of_mem this 𝔓.zero_mem

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_centre (hu : D.B.place u.emb ∈ D.V) (dual) {𝒯 : Torus u.K} {m : Emb p u.K → ℤ} {i} {μ : Chars 𝒯.G ℂ_[p]} (mem : ∀ g, (μ g).1 ∈ CompletedUnramifiedIntegers p u.K)
    (ty : OfType (μ.comp 𝒯.S.π) (m · + D.h i)) : ∃ η : 𝒯.G →* (𝕆 z.R)ˣ, IsCentre m (baseCoefficientHom (z.j u)) η ∧
      ∀ g, η (𝒯.π g) * algebraMap _ (𝕆 z.R) (An.chars 𝔣 z.g u dual i g) = baseCoefficientHom (z.j u) ⟨_, mem (𝒯.π g)⟩ := by
  have s := z.isPlain_sol h
  have one (g) : An.chars 𝔣 z.g u dual i g - 1 ∈ maximalIdeal z.R := by rw [z.chars_eq h]; exact LocalAtP.Pl.uP_mem z.s (.inl (.loc (.par (.δ ..))))
  have wt (s : Blk.weil u.K) (d : Blk.deg s.1 = 0) : An.chars 𝔣 z.g u dual i (weilToGalois s) = padicIntHom p z.R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ D.h i) := by
    rw [(z.hasWeights_at_point h hu dual).eq i _ ((Blk.exists_weil_iff _ 0).1 ⟨s.1, rfl, d⟩), ← padicIntHom_unique (f := (An.scalars z.g).comp (algebraMap ℤ_[p] W))]; rfl
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝒯.G →* z.Rˣ, ∀ g, δ (𝒯.π g) = An.chars 𝔣 z.g u dual i g := by
    refine Torus.exists_desc (𝒯 := 𝒯) (has_mu u) ⟨⟨An.chars 𝔣 z.g u dual i, by simp [z.chars_eq h, z.δ_one h]⟩, fun a b => ?_⟩ ?_ one wt
    · cases dual <;> simp only [z.chars_eq h, cond_true, cond_false, mul_inv_rev, map_mul (ParallelLocusPoints.toDec u), s.δ_mul]
      exact mul_comm _ _
    · change IsCont z.R fun g => An.chars 𝔣 z.g u dual i g
      simp only [z.chars_eq h]
      exact (s.δ_cont _ _).comp ((ParallelLocusPoints.toDec u).continuous.comp (by cases dual; exacts [continuous_id, continuous_inv]))
  let ν : 𝒯.G →* z.Rˣ := ((z.j u).toMonoidHom.comp (((Units.coeHom _).comp μ.toMonoidHom).codRestrict (CompletedUnramifiedIntegers p u.K) mem)).toHomUnits
  obtain ⟨η, e⟩ : ∃ η : 𝒯.G →* z.Rˣ, ∀ g, (η g).1 * δ g = z.j u ⟨_, mem g⟩ := ⟨ν / δ, fun g => congrArg Units.val (div_mul_cancel (ν g) (δ g))⟩
  refine ⟨(Units.map (algebraMap z.R (𝕆 z.R)).toMonoidHom).comp η, ⟨fun g => ?_, fun x a n ha => congrArg (algebraMap z.R (𝕆 z.R)) (?_ : (η _).1 = z.j u a)⟩, fun g => ?_⟩
  · obtain ⟨g, rfl⟩ := 𝒯.onto g
    have := sub_mem (ParallelLocusPoints.mem_maximalIdeal_of_norm_lt_one (z.j u) (a := ⟨_, mem (𝒯.π g)⟩ - 1) (Chars.norm_sub_one_lt μ _)) (Ideal.mul_mem_left _ (η (𝒯.π g)).1 (one g))
    rw [RingHom.map_sub, RingHom.map_one, ← e, hδ, mul_sub_one, sub_sub_sub_cancel_left] at this
    rw [𝕆.maximalIdeal_eq]; simpa using Ideal.mem_map_of_mem (algebraMap z.R (𝕆 z.R)) this
  · obtain ⟨s, rfl⟩ := Blk.recip_surjective x
    have d := ParallelLocusPoints.deg_zero n
    refine (δ (𝒯.S.π (recip s))).isUnit.mul_right_cancel ((e _).trans ?_)
    conv_rhs => rw [𝒯.π_recip, hδ, wt s d, ← padicIntHom_unique (f := (z.j u).comp ((CharacterCase.CharacterBoundary.unr u.K).comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (Blk.Unr p)
      (Algebra.adjoin ℤ_[p] (Blk.digits p)).algebraMap_mem))), RingHom.comp_apply, ← RingHom.map_mul]
    refine congrArg _ (Subtype.ext ((ty _ n).trans ?_))
    rw [ParallelLocusPoints.mono_shift m _ d, Subring.coe_mul, ha]; exact map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) _ _
  · rw [RingHom.comp_apply, ← e, map_mul, hδ]; rfl

theorem exists_map : ∃ d ∉ 𝔓, ∀ z' : ParallelLocusPoint 𝔣 𝔫 𝔓, IsIntegrallyClosed z'.R → z'.s d ≠ 0 → ∃ (φ : z.R →+* z'.R) (_ : IsLocalHom φ), (∀ a, φ (z.s a) = z'.s a) ∧
    ∀ (𝔨 : GlobalChoices₂ D.B) (𝔬 : FieldChoices 𝔨 𝔫) dual (u : D.B.PrimesAboveP D.K.K) (𝒯 : Torus u.K), D.B.place u.emb ∈ D.V → 𝕆.map φ (determinantAtP u (z.rep dual)) = determinantAtP u (z'.rep dual) ∧
      ∀ T ≥ 𝔬.X ⊔ S, ∀ r, 𝒯.E.spec (𝕆.map φ) (z.edge 𝔬 dual 𝒯 T r) = z'.edge 𝔬 dual 𝒯 T r := by
  have nm : LocalAtP.TripodSolutions.IntegralHeckeFunctions.IsNorm 𝔓 z.s := ⟨h.ker, RingHom.Finite.to_isIntegral h.finite, fun r => (h.frac r).imp fun _ => .imp fun _ => .imp_left (mt (h.ker.ge ·))⟩
  obtain ⟨d, d0, den⟩ := ParallelLocusPoints.conductor z.s.toRingHom h.finite h.frac
  refine ⟨d, mt (h.ker.ge ·) d0, fun z' _ ne => ?_⟩
  obtain ⟨φ, e, al⟩ : ∃ φ : z.R →+* z'.R, (∀ a, φ (z.s a) = z'.s a) ∧ ∀ a, φ (algebraMap (OO W) _ a) = algebraMap _ _ a := by
    obtain ⟨φ, e⟩ := nm.ext z'.s z'.val.1 fun β => (den β).imp fun a e => ⟨d, e, .of_ne_zero ne, nm.dvd z'.s.toRingHom z'.val.1 e ne⟩
    exact ⟨φ, AlgHom.congr_fun e, φ.commutes⟩
  have loc := ParallelLocusPoints.local_of_comp z.s.toRingHom nm.int φ fun a u => z'.loc.1 a (e a ▸ u)
  refine ⟨φ, loc, e, fun 𝔨 𝔬 dual u 𝒯 hu => ⟨?_, fun T l r => ?_⟩⟩
  · have this (g : D.K.G) : (z.rep dual g).map φ = z'.rep dual g := by
      rw [z.rep_apply h, z'.rep_apply h, Gal.map_toMat]
      exact congrArg₂ _ (funext fun _ => e _) (by
        have k (g : D.K.G) (i k) : φ ((z.sol.x g).y i k) = (z'.sol.x g).y i k := e (((uP (OO W) D Empty (2 * D.b)).x g).y i k)
        cases dual; exacts [Matrix.ext (k g), Matrix.ext fun i j => k g⁻¹ j i])
    rw [determinantAtP, An.ContinuationRules.map_alg, φ.map_det]; exact congrArg (fun M : Matrix _ _ z'.R => algebraMap z'.R (𝕆 z'.R) M.det) (this _)
  · refine (ParallelLocusPoints.spec_edge r ParallelLocusPoints.anti (h.has_ext z 𝔬 dual hu l r) φ fun a => by rw [z.z2, z'.z2]; exact al _).trans (congrArg _ (CoreGluing.ext_co fun U g k => ?_))
    obtain ⟨c, t⟩ := ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, U, g, k⟩
    rw [CoreGluing.coeff_measureRingMap]
    refine (congrArg φ ((h.isSys 𝔬 dual z).2 _ c (by rwa [ParallelLocusPoints.X_eq]) t)).trans (.trans ?_ ((h.isSys 𝔬 dual z').2 _ c (by rwa [ParallelLocusPoints.X_eq]) t).symm)
    refine ParallelLocusPoints.val_rel h.simple z.val z'.val φ e ?_
    cases dual
    exacts [𝔬.central (𝔬.isSeq (c := ⟨T, U, g, k⟩) l t), 𝔬.central_dual (𝔬.isSeq (c := ⟨T, U, g, k⟩) l t)]

theorem fracs {𝔶 𝔮} (L : ParallelLocusPoints.Leg A 0 S 𝔶 𝔮 𝔓) (a : MC.Simple 𝔣 𝔫 (RankInduction₂.hecke (RankInduction₂.Cond.locus {} 𝔶 S))) : ParallelLocusPoints.Fracs (RankInduction₂.hecke (RankInduction₂.Cond.locus {} 𝔶 S)) z.θ z.g :=
  have := h.normal
  ParallelLocusPoints.fracs z.val a h.simple ((Ideal.comap_mono L.inner.ge).trans (ParallelLocusPoints.hecke_eq L.lifts).le) <| by
    have := L.reg₀ a.noeth
    rwa [(ParallelLocusPoints.hecke_eq L.lifts).trans (congrArg _ h.ker.symm)] at this
end ParallelLocusPoint.IsGen

theorem ParallelLocusPoints.simples (inp : Inputs) (un : 𝔅.Under 𝔜) (a n) : ∀ᶠ S in RankInduction₂.high A, ∃ 𝔮, Leg A 0 S (𝔜.pt a n) 𝔮 (𝔅.P a n 0 S) ∧
    ∀ (𝔣 : RankInduction₂.Frame W n S) 𝔫, ∀ Y ≤ 𝔮, RankInduction₂.Cond.locus {} (𝔜.pt a n) S ≤ Y → Y.IsPrime → MC.Simple 𝔣 𝔫 (RankInduction₂.hecke Y) := by
  filter_upwards [exists_leg un a n 0, simple_sheet inp (𝔜.base a n) (𝔅.isBase a n) (fun _ => .inl) (un a n) 0] with S ⟨𝔮, L⟩ H
  exact ⟨𝔮, L, fun 𝔣 𝔫 Y l l' q => H.2 𝔣 𝔫 _ ⟨Ideal.comap_mono l', (Ideal.comap_mono l).trans (hecke_eq L.lifts).le⟩ (q.comap _)⟩

variable (𝔫) in
theorem exists_gen (inp : Inputs) (un : 𝔅.Under 𝔜) (a) : ∀ᶠ S in RankInduction₂.high A, ∀ 𝔣 : RankInduction₂.Frame W _ S, ∃ z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S), z.IsGen := by
  filter_upwards [ParallelLocusPoints.simples inp un a (2 * D.b)] with S ⟨𝔮, L, sim⟩ 𝔣
  replace sim := sim 𝔣 𝔫 𝔮 le_rfl L.inner.ge L.inner.prime
  generalize 𝔅.P a (2 * D.b) 0 S = 𝔓 at L
  rw [ParallelLocusPoints.hecke_eq L.lifts] at sim
  have pr := L.prime
  have := (LocalAtP.Lo.std (D := D) (n := 2 * D.b)).isCNL_quotient_plainSolutionIdeal₂ (O := OO W) (S := S)
  have cnl : IsCNL (_ ⧸ 𝔓) := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective (le_sup_left.trans L.sol))
  obtain ⟨R, _, _, nor, _, s, nm, fin⟩ := LocalAtP.TripodSolutions.IntegralHeckeFunctions.exists_isNorm (p := p) pr cnl
  have := isCNL_of_finite_of_isDomain (Ideal.Quotient.lift 𝔓 s.toRingHom nm.ker.ge) (.of_comp_finite (f := Ideal.Quotient.mk 𝔓) fin)
  have loc : IsLocalHom s := ⟨fun _ u => by_contra fun n => (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ nm.int (maximalIdeal _))).ge n u⟩
  have : PComplete p R := .of_mem (maximalIdeal R) fun u => (IsScal.p_mem : (p : OO W) ∈ _) (by simpa using (loc.1 p (by rwa [map_natCast])).map (Ser.const (OO W)))
  have : CharZero R := RankInduction₂.Purity₃.TowerConstituents.charZero (padicIntHom p R) fun e => L.char (nm.ker.le ((map_natCast s p).trans e))
  let := (((MC.const W R).comp (algebraMap (ArtinSoluble.L.Op.Witt p) W)).comp (algebraMap (Z2 p) _)).toAlgebra
  obtain ⟨θ, v⟩ := MC.Simple.exists_val (h := (plainDataHom (OO W) D _).toRingHom) (s := s.toRingHom) sim pr (by convert L.reg; exact nm.ker)
  exact ⟨⟨R, fun _ => rfl, s, loc, θ, v⟩, nm.ker, fin, nor, fun r => (nm.frac r).imp fun _ => .imp fun _ => .imp_left (mt (nm.ker.le ·)), sim, L.sol, L.t⟩

theorem gen_isSel (inp : Inputs) (un : 𝔅.Under 𝔜) (𝔬 : FieldChoices 𝔨 𝔫) (dual a) (wit : HasWitness (𝔅.pt a (2 * D.b)) ∧ MC.HasSum A (𝔅.pt a (2 * D.b))) :
    ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V → ∀ (𝒯 : Torus u.K) T, (𝔬.X ⊔ S).DeepLE T → IsSel 𝔨.s (𝔬.X ⊔ S) (z.j u) (z.rep dual) (z.edge 𝔬 dual 𝒯 T) := by
  have pos : 0 < 2 * D.b := by have := D.two_le; omega
  filter_upwards [ParallelLocusPoints.simples inp un a (2 * D.b), 𝔬.main inp pos (𝔜.base a _) (𝔅.isBase a _) (fun _ => .inl) (un a _) wit.1 wit.2,
    𝔬.main_dual inp pos (𝔜.base a _) (𝔅.isBase a _) (fun _ => .inl) (un a _) wit.1 wit.2, RankInduction₂.high_le (LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b)))]
    with S ⟨𝔮, L, sim⟩ m m' U 𝔣 z h u hu 𝒯 T dp
  replace sim := sim 𝔣 𝔫 _ L.inner.ge le_rfl L.prime₀
  obtain ⟨s, l, ge⟩ := L.lift z.R z.s z.val.1
  have hg : s.toRingHom.comp (RankInduction₂.data _ _ _).toRingHom = z.g := congrArg AlgHom.toRingHom
    (show s.comp (RankInduction₂.data _ _ _) = z.s.comp (plainDataHom _ D _) by rw [← LocalAtP.JetLifting.plainToLadder_data, ← AlgHom.comp_assoc, l.eq, AlgHom.comp_assoc]; exact congrArg _ ParallelLocusPoints.toK_comp_dataP)
  have val : (zetaOfOperator 𝔬 dual).IsSheetEigenvalueAt (𝔜.pt a _) S s (z.sys 𝔬 dual) :=
    ⟨𝔣, z.θ, ParallelLocusPoints.Fracs.isVal (by rw [hg]; exact h.fracs L sim) sim L.prime₀ (L.inner.ge.trans ge), (h.isSys 𝔬 dual z).2⟩
  have rep : solRep s = z.rep false := congrArg asHom (ParallelLocusPoints.mat_eq l.eq)
  have hj : (z.j u).comp (CharacterCase.CharacterBoundary.unr u.K) = (MC.const W z.R).comp Ints.unr :=
    RingHom.ext fun a => congrArg (MC.const W z.R) (Ints.inj (p := p) ((Big.e_j u _).trans (Ints.e_unr a).symm))
  have le := (U.mono LocalAtP.Lo.par_blk (LocalAtP.Lo.blk_core.trans U.core) LocalAtP.JetLifting.par_nil LocalAtP.JetLifting.empty_cond_ideal_le).trans z.val.1
  have sm (dual) := (h.good 𝔬 dual).toSmall.mono dp.le
  obtain ⟨P, ne, e⟩ := h.isog dual
  have := h.normal
  refine isSel_of_sim ⟨sm dual, le_sup_left.trans dp.le, Th.X_fixed 𝔬, D.fixed_K⟩ ?_ ne e le_sup_right ?_ (h.has_ext z 𝔬 dual hu dp.le) ParallelLocusPoints.anti
  · cases dual
    exacts [sm _, ⟨(sm false).1.dual, fun g i k => by rw [← Matrix.transpose_one]; exact (sm false).2 g⁻¹ k i, (sm false).3⟩]
  · rw [hj, ← rep]
    cases dual
    exacts [m z.R s z.s _ l.loc z.loc le l.eq val T dp.le, m' z.R s z.s _ l.loc z.loc le l.eq val T dp.le]

set_option maxHeartbeats 600000 in
theorem zero_of_bad (inp : Inputs) (un : 𝔅.Under 𝔜) (𝔱 : RankInduction₂.ComplexChoices W D) (hj : ∀ u a, Ints.e (𝔱.j u a) = ((a : PadicAlgCl p) : ℂ_[p])) (𝔷 : RankInduction₂.Purity₃.ZetaOperatorFamily 𝔱)
    {κ : Bool → 𝔷.J} (hs : ∀ s, (𝔷.𝔨 (κ s)).s = s) (a) : letI 𝔨 s := 𝔷.𝔨 (κ s); letI 𝔬 s := 𝔷.𝔬 (κ s)
    ∀ᶠ S in RankInduction₂.high A, ∀ z : ParallelLocusPoint (𝔱.fr _ S) 𝔱.𝔫 (𝔅.P a _ 0 S), z.IsGen →
    ∀ 𝔭 : Ideal _, 𝔭.IsPrime → (RankInduction₂.blk D 0).locus (𝔜.pt a _) S ≤ 𝔭 → LocalAtP.Lifts 𝔭 (𝔅.P a (2 * D.b) 0 S) →
    ¬ 𝔱.NotBad (2 * D.b) 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔭 → ∀ C : CompleteFieldOverPadicComplex p,
    ∃ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V ∧ let s := An.inP u; ∃ 𝔰 ∉ cmType u.K (𝔨 s).s, ∃ d ≠ (0 : z.R), ∀ 𝒯 : Torus u.K, ∀ T, ((𝔬 s).X ⊔ S).DeepLE T →
      ∀ r (R : FiniteBanachAlgebra C) (ι : 𝕆 z.R →+* R), IsPt p ι → (∀ c, restrictToBase ι (MC.const W _ c) = algebraMap ℂ_[p] R (Ints.e c)) →
        CompZero (𝔨 s).s C ((𝔬 s).M u) D.h (determinantAtP u (z.rep !s)) (algebraMap _ (𝕆 z.R) d • z.edge (𝔬 s) (!s) 𝒯 T r) (An.bound D.h) 𝔰 ι
          fun g => restrictToBase ι (An.chars (𝔱.fr _ S) z.g u (!s) ⊤ g) := by
  filter_upwards [ParallelLocusPoints.simples inp un a (2 * D.b), (𝔜.base a (2 * D.b)).unram] with S ⟨𝔮, L, sim⟩ unram z h 𝔭 _ _ lifts bad C
  have s₀ := sim (𝔱.fr _ S) 𝔱.𝔫 _ L.inner.ge le_rfl L.prime₀
  have s₁ := sim (𝔱.fr _ S) 𝔱.𝔫 _ L.nice.ge L.le L.prime₁
  have rdy : RankInduction₂.Purity₃.Ready 𝔱 A _ S := ⟨𝔜.base a _, L.level, L.large, L.unob, s₀.isLine, unram⟩
  let 𝔞 : RankInduction₂.Purity₃.LevelAlphabet 𝔱 S := ⟨↥{l : 𝔷.Kind × ThetaCoefficientIndex D.K | (𝔷.X l.1 ⊔ S).DeepLE l.2.S ∧ CommGroup.torsion l.2.S.LevelClassGroup ≤ l.2.U.toSubgroup},
    fun n l => 𝔷.op n S l.1, fun n l => RankInduction₂.Purity₃.ZetaOperatorFamily.isLetter (𝔷 := 𝔷) s₀.deep l.2.1.le⟩
  rw [show 𝔷.free _ S = 𝔞.set (2 * D.b) from Set.image_eq_range ..] at bad
  replace bad : 𝔞.Bad _ 0 𝔮 := not_not.1 fun n => bad (ParallelLocusPoints.misses_congr s₁ L.prime₁ L.flag (Set.forall_mem_range.2 (𝔞.letter _)) L.nice (L.reg₁ s₁.noeth)
    ((ParallelLocusPoints.hecke_eq lifts).trans (ParallelLocusPoints.hecke_eq L.lifts).symm) (RankInduction₂.Purity₃.LevelAlphabet.notBad (𝔞 := 𝔞) rdy { L.inner with ge := L.nice.ge } s₁.isLine n))
  have cen (l) : Central 𝔱.𝔫 (𝔞.op (2 * D.b) l) := fun v k => by
    obtain ⟨P, rfl⟩ := Sh.FieldType₂.under_surjective _ v
    exact ((𝔞.letter (2 * D.b) l).comm (D.K.prime (.ofQ p P)) k).mono fun i c => by rw [← 𝔱.𝔫.gen_const P i.2]; exact c
  have ch := (h.isSys (𝔷.𝔬 (κ true)) true z).1
  obtain ⟨k, _, q, inj, j, y, ℓ, occ⟩ := ParallelLocusPoints.matrixCoeff_eq_theta_of_bad rdy L.inner.toNice ch (h.fracs L s₀) (fun _ m => z.val.1 ((ParallelLocusPoints.hecke_eq L.lifts).le m)) cen bad
  obtain ⟨u, hu, 𝔰, mv, d, d0, H⟩ := An.companion (C := C) s₀.deep 𝔱 z.consts hj (z.rel h) ch inj ℓ (Set.forall_mem_range.2 cen) occ
  have side {σ : Emb p u.K} (m : σ ∈ cmType u.K !An.inP u) : σ ∉ cmType u.K (𝔷.𝔨 (κ (An.inP u))).s := by
    rw [hs]; revert m; simp +contextual [cmType]
  refine ⟨u, hu, 𝔰, side mv, d, d0, fun 𝒯 T dp r R ι pt fits m γ hb cp e => ?_⟩
  let det := (Matrix.detMonoidHom.comp (cpt (z.rep !An.inP u) u)).toHomUnits
  have hω (w : Blk.weil u.K) (e : (recip w).val = p) : (det (art u.K primeUnit₂)).1 = ∏ i, An.chars (𝔱.fr _ S) z.g u (!An.inP u) i (weilToGalois w) := by
    rw [← h.det_eq, show primeUnit₂ = recip w from Units.ext e.symm]
    exact ParallelLocusPoints.det_artin_reciprocity _ (fun i k => ((h.good (𝔷.𝔬 (κ true)) _).1.1.2 i k).comp (D.B.loc D.K.K u.emb).continuous) w
  have terms (s) (dp : ((𝔷.𝔬 (κ s)).X ⊔ S).DeepLE T) (c : ThetaCoefficientIndex D.K) (e : c.S = T) (t : ∀ a, IsOfFinOrder a → a ∈ c.U) : ∃ c', c.Terms c' ∧ (zetaOfOperator (𝔷.𝔬 (κ s)) !s).seq (𝔱.fr _ S) c' ∈ 𝔞.set (2 * D.b) := by
    have := Classical.epsilon_spec (ThetaCoefficientIndex.exists_terms D.fixed_K { c with k := 0 })
    exact ⟨RankInduction₂.Purity₃.ZetaOperatorFamily.terms c, ⟨this.1, fun _ => rfl, this.3⟩, ⟨((some (κ s), !s), c), by rw [e]; exact dp, t⟩, by cases s <;> rfl⟩
  obtain ⟨f, ⟨x, α, v, hv, -, sc, ct⟩, zero⟩ := H _ (𝔷.𝔬 (κ (An.inP u))) _ _ (hs _) (ParallelLocusPoints.kind _ _) (h.isSys _ _ z).2 T (by rw [ParallelLocusPoints.X_eq]; exact dp.le) (terms _ dp) 𝒯.an r.φ r.isAt
    ⟨R, ι, pt⟩ (fun a => (congrArg _ (z.scalars_eq a)).trans (fits a)) _ hω
  obtain rfl : v = primeUnit₂ := Units.ext hv
  refine ⟨f, ?_, zero γ.χ m hb cp.one.le (fun σ a => cp.le σ (side (by rwa [hs] at a))) fun w => ?_⟩
  · rw [ParallelLocusPoint.edge, ParallelLocusPoints.smul_edge r ParallelLocusPoints.anti (h.has_ext z _ _ hu dp.le r) x _ (algebraMap_smul _ d _).symm]
    rw [An.ContinuationRules.comp_reference (j := algebraMap z.R (𝕆 z.R)) fun _ => rfl] at sc
    exact ext_of_cont pt sc (by first | exact ct | (rw [determinantAtP, algebraMap_smul]; exact ct)) hb
  · have := e w
    rw [show D.h ⊤ = -D.h 0 from D.h_rev 0, ← 𝒯.π_recip, ← 𝒯.π₀] at this
    exact this

end ArtinAllFields.EF.Companions₂
