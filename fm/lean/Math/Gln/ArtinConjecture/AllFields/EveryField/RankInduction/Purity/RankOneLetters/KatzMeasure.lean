import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzLowering
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzInitial
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Shift
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open IsLocalRing Filter ArtinSoluble.Iwasawa
open ArtinSoluble (Iwasawa IsFiniteZpModule NatHyperfilter PComplete)
open ArtinSoluble.CA (IsCNL)
open Pat (OO StageIndex₂ StageUltrafilter₃)
open Sh (StageRingProduct)
open MC MC.MainConjecturePropagation
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {T : F.Lev} {A : Type} [CommRing A] [IsCNL A]

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]
include hG

theorem primitive_of {ζ : Iwasawa ℤ_[p] G} (h : ζ ∉ Ideal.span {(p : Iwasawa ℤ_[p] G)} ⊔ tors ℤ_[p] G) : IsPrimitive ζ := by
  have := KatzOperator.closed_torsion (p := p) (Γ := G)
  refine (isPrimitive_iff (p := p) (KatzOperator.toFree G) fun g => (QuotientGroup.eq_one_iff g).1).2 fun z => h ?_
  have m := (ker_mapCoeff (p := p) (residue ℤ_[p]) (IsNoetherian.noetherian _)).le z
  rw [ker_residue, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton'] at m
  obtain ⟨a, e⟩ := m
  obtain ⟨a, rfl⟩ := push_surjective (p := p) (φ := KatzOperator.toFree G) QuotientGroup.mk_surjective a
  have k : RingHom.ker (push ℤ_[p] (KatzOperator.toFree G)) = tors ℤ_[p] G := (ker_push (p := p) (KatzOperator.toFree G)).trans (congrArg _ (Set.ext QuotientGroup.eq_one_iff))
  exact Ideal.mem_span_singleton_sup.2 ⟨a, ζ - a * p, k.le (by rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, e, sub_self]), add_sub_cancel _ _⟩

theorem co_zero {θ : 𝔸 A G} : (∀ U a k, co θ U a k = 0) ↔ θ = 0 := by simpa using (MC.mem_map_iff (p := p) (J := ⊥) (θ := θ)).symm

theorem primitive_co [PComplete p A] {ζ : Iwasawa A G} (h : IsPrimitive ζ) {μ : 𝔸 A G}
    (e : ∀ U (a : G) k, residue A (co μ U a k) = residue A (if k = 0 then (proj U ζ).coeff a else 0)) : IsPrimitive μ := by
  have : IsLocalHom (algebraMap A (𝕆 A)) := ⟨fun a u => by_contra fun n => 𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ n) u⟩
  have c (r : A) (k) : 𝕆.coeff k (algebraMap A _ r) = if k = 0 then r else 0 := by
    rw [← 𝕆.of_C, 𝕆.coeff_of, PowerSeries.coeff_C]; split_ifs <;> first | rfl | omega
  suffices mapCoeff G (residue _) μ = mapCoeff G (residue _) (mapCoeff G (algebraMap A (𝕆 A)) ζ) by
    rw [IsPrimitive, this]; exact (isPrimitive_mapCoeff (algebraMap A (𝕆 A))).2 h
  refine ArtinSoluble.Iwasawa.ext fun U => ?_
  ext q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [coeff_proj_mapCoeff]
  refine Ideal.Quotient.eq.2 (𝕆.maximalIdeal_eq.ge (𝕆.mem_map_iff.2 fun k => ?_))
  rw [(show IsLinearMap A (𝕆.coeff k : 𝕆 A → A) from 𝕆.isLinear_coeff k).map_sub, c]; exact Ideal.Quotient.eq.1 (e U a k)

theorem letter_quot (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → A) : CyclicPatchedModules.IsLetter fun g : G => c g := fun n => ⟨U, fun g h m => by
  simp [(QuotientGroup.eq_one_iff (N := U.toSubgroup) h).2 m]⟩

theorem integ_ind (μ : Iwasawa A G) (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) : CyclicPatchedModules.conv μ (fun g : G => if ↑g = q then 1 else 0) 1 = (proj U μ).coeff q := by
  simp only [CyclicPatchedModules.conv, one_mul]
  refine (sub_eq_zero.1 (Adic.eq_zero (maximalIdeal A) fun n =>
    (letter_quot U (if · = q then 1 else 0)).integ_spec μ n U (if · = q then 1 else 0) (by simp))).trans ?_
  rw [Finsupp.sum_eq_single q] <;> simp +contextual
end

theorem nonempty_katzPoint (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra (ArtinSoluble.L.Op.Witt p) B] (nil : IsNilpotent (p : B)) : Nonempty (D.X.KroneckerData B) := by
  let := Zeta.ZetaKatzMeasure.wittAlg (p := p)
  have := Zeta.ZetaKatzMeasure.witt_coef (p := p)
  have : Algebra (ArtinSoluble.Z.K.Witt p) B := ‹Algebra (ArtinSoluble.L.Op.Witt p) B›
  exact (KatzOperator.exists_zetaKernel_eq_of_isNilpotent ((D.exists_isEventuallySameKernel (Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily E F.odd).choose).choose 0) nil).nonempty

theorem nilradical_st (h : ¬ IsUnit (p : A)) (j) : nilradical (Sh.TruncatedStageRing A j) ^ (j + 1) = ⊥ := by
  have st := Sh.isSt_st h j
  have := st.isLocal
  rw [show nilradical (Sh.TruncatedStageRing A j) = maximalIdeal _ from Ideal.ext (Sh.FixedFieldPlaces.nil_iff st), ← map_maximalIdeal_of_surjective (algebraMap A (Sh.TruncatedStageRing A j)) Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _

variable {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)
include l

theorem approx_ind (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup) :
    D.Approx x (fun g : T.LevelClassGroup => if ↑g = q then 1 else 0) fun i a => if Th.cls D U i.2 a = q then 1 else 0 := by
  refine ⟨fun i => Pat.cls_comp (Th.cls_fn D U i.2) (if · = q then 1 else 0), fun a => ?_⟩
  have t (g : ℕ → T.LevelClassGroup) : ∀ᶠ j in NatHyperfilter, (g j : T.LevelClassGroup ⧸ U.toSubgroup) = (limUnder NatHyperfilter g : T.LevelClassGroup) :=
    (tendsto_nhds_limUnder (g := g) ⟨_, (NatHyperfilter.map g).le_nhds_lim⟩).eventually ((ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen').eventually_eq _)
  replace t := t fun j => D.limCl T fun m => a (j, m)
  generalize limUnder NatHyperfilter (fun j => D.limCl T fun m => a (j, m)) = g at t ⊢
  have e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Th.cls D U i.2 (a i) = g := Pat.eventually_stageUltrafilter_iff.2 (t.mono fun j e => e ▸ Th.cls_lim D U fun m => a (j, m))
  rw [← x.map_one, ← x.map_zero, ← apply_ite x]
  exact l.congr (e.mono fun i e => by simp only [e]; split_ifs <;> rfl)

theorem exists_katz {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] (𝒪 : OrdTh E W) (st : ∀ j, Sh.IsSt p (R j))
    (nil : ∀ j, nilradical (R j) ^ (j + 1) = ⊥) (dp : T.IsDeep) (am : T.Ample) (h : IsPrimitive T.zeta) {k : ∀ i : StageIndex₂, D.X.KroneckerData (R i.1)}
    (hk : ∀ i, Zeta.kernel (k i) 1 1 = Sh.StageRingComparison.ker 1 (R i.1) (D.kr 𝒪 i.2)) : ∃ ζ : Iwasawa A T.LevelClassGroup, IsPrimitive ζ ∧
      ∀ U q, (proj U ζ).coeff q = x fun i => Zeta.zetaOne (k i) (D.lev T i.2) fun a => if Th.cls D U i.2 a = q then 1 else 0 := by
  have lo (j : ℕ) := (st j).isLocal
  have : IsCNL (T.𝔸 (OO W) 1) := {}
  have ok : (⟨1, 0, 0⟩ : Sh.Datum 1 (StageRingProduct R) T).Ok := ⟨dp, st, fun i => ⟨fun _ _ => by simp [Sh.Datum.map], fun _ _ => not_isUnit_zero⟩⟩
  obtain ⟨δ, un, -⟩ := ok.exists_under W l nil
  have : IsLocalHom δ := ⟨fun a u => by_contra fun n => by
    obtain ⟨φ, -, e⟩ := un
    obtain ⟨a, h, rfl⟩ := (Sh.FixedFieldPlaces.mem_max (Pat.isLim (W := W) (Γ := T.Tor 1)) (Sh.Datum.ok_iw_of_isDeep W dp (.id (T.Tor 1))).ring a).1 n
    exact (Sh.FixedFieldPlaces.mem_max l st _).2 ⟨_, fun i => (h i).map (φ i), (e a).symm⟩ u⟩
  have : IsLocalHom (padicIntHom p (OO W)) := ⟨fun a u => notMem_maximalIdeal.1 fun m => by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
    exact ArtinSoluble.PComplete.mem_maximalIdeal p (OO W) (isUnit_of_dvd_unit (by simpa using map_dvd (padicIntHom p (OO W)) m) u)⟩
  obtain ⟨u, e⟩ := 𝒪.real.imports.ample_zeta am
  rw [← isPrimitive_mapCoeff (padicIntHom p (OO W)), ← e, isPrimitive_mul] at h
  refine ⟨_, (isPrimitive_mapCoeff δ).2 (CyclicPatchedModules.PolarWords.primitive_shift (T.glob (0 : Fin 1)) _ h.1), fun U q => ?_⟩
  have a := (KatzOperator.IsSec.approx_down (D := D) (ψ := fun _ => 1) (j := 0) (y := ⟨1, 0, 0⟩) (la := fun i a => if Th.cls D U i.2 a = q then 1 else 0)
    ⟨fun _ => Pat.cls_const 1, fun _ => .of_forall fun _ => rfl⟩ l un (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec hk (letter_quot U (if · = q then 1 else 0))
    (by simpa only [Function.comp_def, apply_ite δ, RingHom.map_one, RingHom.map_zero] using approx_ind D l U q)).lim fun _ => 1
  simp only [one_mul, MonoidHom.one_apply, Units.val_one, mul_one] at a
  rw [a, show D.limCl T (fun _ => 1) = 1 from MonoidHom.map_one _, tendsto_const_nhds.limUnder_eq, Function.comp_apply, coeff_proj_mapCoeff]
  exact congrArg δ (integ_ind _ U q).symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
