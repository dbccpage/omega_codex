import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.FarValuesOnShell
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.UnitExistence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Existence
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical PowerSeries Topology
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankOneMainConjecture
open Gal (wildLev)
open ArtinSoluble.L.Op (Witt)
open ArtinSoluble.L.Loc (Z2)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv un)
open scoped Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one) {W : Type} [CommRing W] [IsCNL W] [PComplete p W] [Algebra (Z2 p) W] [Fact (7 ≤ p)] (v : B.PrimesAboveP F.K)
set_option maxHeartbeats 800000

def atV : v.Kˣ →ₜ* (wildLev F).H := L.onUnits ⟨Det.lπ v, Det.continuous_lπ v⟩
def idV : v.Kˣ →ₜ* (Af 𝔫.fld)ˣ := letI := 𝔬.alg; 𝔬.𝔰.X.inc v
def logV : v.Kˣ →* Multiplicative ℤ_[p] := unitLog₂.comp ((ArtinAllFields.Cx.eps p .univ ℤ_[p]).comp (idV 𝔬 v).toMonoidHom)
def spotAtPlace : KernelInterpolation.Spot (logV 𝔬 v) := letI := 𝔬.alg; KernelInterpolation.spot 𝔬.𝔰 v

abbrev IsUnitAt (u : 𝔸 W (wildLev F).H) : Prop := KernelInterpolation.RankOneShellValues.IsExplicitLocalUnit 𝔨.s (V v) (MC.inc W (wildLev F).H) ((algebraMap W⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap (Z2 p) W)))
  (fun z => algebraMap W⟦X⟧ _ (onePow W (logV 𝔬 v z))) (fun z => Iwasawa.of _ (atV v z)) u

variable (W) in
theorem exists_unitAt : ∃ u : 𝔸 W _, IsUnitAt 𝔬 V v u := KernelInterpolation.RankOneShellValues.exists_localUnit _ _ W (spotAtPlace 𝔬 v) _

theorem toS_lπ (g) : Det.toS (wildLev F) S (Det.lπ v g) = S.toCl (B.loc F.K v.emb g) :=
  (congrArg (Det.toS (wildLev F) S) (congrFun Det.coe_lπ g)).trans (Det.toS_loc (Gal.wildLev_le S) (B.place_mem _) (Det.dec_mem g))

theorem glob_push (X : F.Lev) (b) : glob X S (Det.pu (𝕆 W) ((wildLev F).mapH X le_rfl) b) = glob (wildLev F) S b := (Iwasawa.push_push ..).trans <| congrArg (Iwasawa.push _ · b) <|
  ContinuousMonoidHom.ext fun a => congrArg S.art (Fld.Lev.levelNormHom_levelNormHom _ _ _ le_rfl le_rfl (fun _ m => Gal.wildLev_le X m.1) a)

open ArtinAllFields.Cx.Lc in
theorem reciprocity_localIdele (fx : ∀ w ∈ S, w.IsFixed) (u) : rc 𝔫 S (idV 𝔬 v u) = Det.toS _ S (atV v u) := by
  let _ := 𝔬.alg
  obtain ⟨P, w, i, l⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_symbol B (g := toAbsoluteGalois p v.emb) (𝔬.𝔰.X.homeo v) (fun x => by rw [← 𝔬.π_eq, 𝔬.𝔰.X.π_eq]; rfl) u
  obtain ⟨x, hx, i⟩ : ∃ x : ((un 𝔫 P).adicCompletion 𝔫.fld)ˣ, ArtinSoluble.Z.PadicHeckeCharacter.recip 𝔫.fld P w = x ∧ idV 𝔬 v u = ArtinSoluble.L.Op.idele (un 𝔫 P) x := ⟨_, rfl, (𝔬.𝔰.X.inc_eq ..).trans i⟩
  have pt : ArtinAllFields.Cx.part {un 𝔫 P} (idV 𝔬 v u) = idV 𝔬 v u := by rw [i, RatioDeterminant.part_eq, RatioDeterminant.evU_idele]
  by_cases c : un 𝔫 P = 𝔬.𝔰.X.pl v
  · rw [← pt, (RatioDeterminant.of_weil 𝔫 fx ((𝔫.isLev S 0).2 (c ▸ KernelInterpolation.place_mem_wild₂ 𝔬.𝔰 v)) (hx.trans (by rw [i, RatioDeterminant.evU_idele]))).2.2]
    refine .trans ?_ (toS_lπ v (L.art _ u)).symm
    refine (cl_coe (RatioDeterminant.weil 𝔫 w)).symm.trans (.trans ?_ (cl_coe (B.loc F.K v.emb _)))
    show ArtinSoluble.cl F.G S.set (ofAbsGaloisRat p w.1) = ArtinSoluble.cl F.G S.set (B.dec v.emb (L.art _ u).1)
    obtain ⟨g, e, -⟩ := B.dec₀_spec (L.art _ u).1
    rw [show w.1 = B.toZ.loc (toAbsoluteGalois p v.emb) (L.art v.K u) by rw [l], ← ArtinSoluble.System.cl_conj (g := (ofAbsGaloisRat p (toAbsoluteGalois p v.emb))⁻¹ * v.emb)
      (𝔫.eq.ge (show toAbsoluteGalois p _ ∈ 𝔫.fld.fixingSubgroup by simp)) (B.dec v.emb _), L.Op.CentralCharacterReciprocity.loc_eq, B.dec_apply, e]
    simp [mul_assoc]
  have : idV 𝔬 v u = 1 := by rw [← pt, idV, ← RatioDeterminant.part_inc, ArtinAllFields.Cx.part_part, Set.singleton_inter_eq_empty.2 (by simpa)]; simp
  obtain rfl : u = 1 := Units.ext (by
    have e := KernelInterpolation.proj_wildComponentIdele 𝔬.𝔰 (Pi.mulSingle v u) v
    rw [KernelInterpolation.wildComponentIdele, Fintype.prod_eq_single v fun _ n => by rw [Pi.mulSingle_eq_of_ne n, map_one], Pi.mulSingle_eq_same] at e
    exact e.symm.trans ((congrArg (𝔬.𝔰.X.π v ·.1) this).trans (map_one _)))
  simp only [map_one]

variable {𝔬 V v}
theorem IsUnitAt.ev {u : 𝔸 W _} (h : IsUnitAt 𝔬 V v u) {O : Type} [CommRing O] [IsCNL O] [PComplete p O] [Algebra (Z2 p) O] (i : W →+* O) [IsLocalHom i]
    (hi : ∀ z : Z2 p, i (algebraMap _ W z) = algebraMap _ O z) {ψ : S.LevelClassGroup →* Oˣ} (sm : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal O) :
    KernelInterpolation.RankOneShellValues.IsExplicitLocalUnit 𝔨.s (V v) (𝕆.of O) (PowerSeries.C.comp (algebraMap (Z2 p) O)) (fun z => onePow O (logV 𝔬 v z)) (fun z => .C (ψ (Det.toS _ S (atV v z))).1)
      (((evAt ψ).comp (measureRingMap i)).comp (glob (wildLev F) S) u) := by
  obtain ⟨Ψ, _, a, b : ∀ g, _ = PowerSeries.C (ψ (Det.toS (wildLev F) S g)).1⟩ := Det.exists_hom (p := p) (PowerSeries.map i) (by simp)
    ((Units.map PowerSeries.C.toMonoidHom).comp (ψ.comp (Det.toS (wildLev F) S).toMonoidHom)) fun g u => sm (Det.toS _ S g) (by simpa using u.map PowerSeries.constantCoeff)
  have s (g) : algebraMap O (𝕆 O) (ψ g) - 1 ∈ maximalIdeal _ := by simpa only [map_sub, map_one] using 𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ (sm g))
  have a' (r) : ((evAt ψ).comp (measureRingMap i)).comp (glob (wildLev F) S) (algebraMap (𝕆 W) _ r) = 𝕆.map i r := by simp [glob, measureRingMap, evAt]
  have b' (g) : ((evAt ψ).comp (measureRingMap i)).comp (glob (wildLev F) S) (Iwasawa.of _ g) = algebraMap O _ (ψ (Det.toS _ S g)) := by
    have := Det.small p (χ := (Units.map (algebraMap O (𝕆 O)).toMonoidHom).comp ψ) s
    refine .trans (congrArg (evAt ψ) (a₂ := Iwasawa.of _ (Det.toS _ S g)) (by simp [glob, measureRingMap])) ?_
    apply Pt.ofChr_of; exact this
  generalize ((evAt ψ).comp (measureRingMap i)).comp (glob (wildLev F) S) = Φ at a' b'
  have : IsLocalHom Φ := Det.isLocal (p := p) (fun g => b' g ▸ s _) (by simp [a'])
  exact KernelInterpolation.RankOneShellValues.IsExplicitLocalUnit.map h Ψ Φ (Det.hom_ext (p := p) (fun g => by simpa only [RingHom.comp_apply, MC.inc, Iwasawa.mapCoeff_of, b'] using s _) (by simp [MC.inc, a, a']) (by simp [MC.inc, b, b']))
    (by simp [a, hi]) (fun _ _ => by rw [a, Det.map_onePow]) fun _ _ => b _

variable (𝔬) in
def dil : (Af 𝔫.fld)ˣ := letI := 𝔬.alg; (KernelInterpolation.wildComponentIdele 𝔬.𝔰 fun _ => KernelInterpolation.localPrimeUnit _)⁻¹

theorem test_eq {R : Type} [CommRing R] (ψ : S.LevelClassGroup →* Rˣ) (a) : RankOneMainConjecture.test (𝔫 := 𝔫) (fun g => (ψ g).1) a = KernelInterpolation.RankOneShellValues.onShell (lv 𝔫 S) (ψ.comp (rc 𝔫 S)) a := by
  ext; simp only [RankOneMainConjecture.test, KernelInterpolation.RankOneShellValues.onShell, MonoidHom.comp_apply]

theorem vals_cube [Algebra (Witt p) W] [Ints p W] [IsWittCompatible p W] {l : 𝕆 W} {c : List (RankOneSiteVertex 𝔬) → 𝕆 W} {y : List (RankOneSiteVertex 𝔬) → KernelInterpolation.RootOfUnityPoint p → ℂ_[p]} (h : ∀ r, KernelInterpolation.Vals (l * c r) (y r)) :
    KernelInterpolation.Vals (l * cube 𝔬 c) fun ξ => cube 𝔬 (y · ξ) := by unfold cube; exact KernelInterpolation.RankOneShellValues.vals_kuhn h _

theorem interp [Ints p W] (z2 : ∀ z : Z2 p, Ints.e (algebraMap _ W z) = ((z : PadicAlgCl p) : ℂ_[p])) {u : B.PrimesAboveP F.K → 𝔸 W _} (h : ∀ v, IsUnitAt 𝔬 V v (u v)) (md : Mod 𝔬.X S) (k)
    (x : OneSidedWeightCharacter k 𝔨 S W) (T) (hT : IsCocycleOnClassicalVectors k 𝔬 S T) (a) (ha : ArtinAllFields.Cx.part (lv 𝔫 S) a = 1) : x.Has (x.ev (glob _ S (∏ v, u v)) * piece 𝔬 x a) fun n χ y =>
      scal 𝔬 V n χ * y = cube 𝔬 fun r => T r (RankOneMainConjecture.test (fun g => (χ g).1) (a * ArtinAllFields.Cx.part (wild p 𝔫.fld) (dil 𝔬) ^ n)) := by
  let _ := 𝔬.alg
  have : IsWittCompatible p x.O := ⟨Fits.e_witt⟩
  obtain ⟨_, _⟩ := KernelInterpolation.exists_agree p x.O
  have hz (z : Z2 p) : KernelInterpolation.ee p x.O (algebraMap _ x.O z) = ((z : PadicAlgCl p) : ℂ_[p]) := by rw [← EF.Op.WittRing.alg_alg, KernelInterpolation.ee, IsWittCompatible.eq, EF.Op.WittRing.coe_alg]
  have hS : 𝔬.𝔰.IsModulus (lv 𝔫 S) := ⟨(𝔫.isLev S 0).1, by rw [𝔬.j_eq]; exact 𝔬.wild_lt.trans_subset (𝔫.lev_mono _ md.1 0)⟩
  let w (σ : L.Op.AllEmbeddings fun v : B.PrimesAboveP F.K => v.K) : ℤ := if L.side σ.2 = 𝔨.s then k else 0
  have wt : ∀ᶠ a in 𝓝 1, KernelInterpolation.ee p x.O (x.ψ.comp (rc 𝔫 S) a) = L.Op.Cl.algebraicIdeleCharacter 𝔬.𝔰.X w a := x.wt.elim fun χ h =>
    RatioDeterminant.eventually_eq_algebraicCharacter 𝔫 𝔬.𝔰 md.2 𝔬.π_eq le_rfl h.1 ((KernelInterpolation.ee p x.O).toMonoidHom.comp ((Units.coeHom _).comp x.ψ)) h.2
  choose t ht using fun v => KernelInterpolation.exists_isTestFunctionVector (F := 𝔬.M v) (s := 𝔨.s) (𝒱 := .one) (w := (w ⟨v, ·⟩)) fun i => by
    have := x.big
    show 1 ≤ 0 + ite ..
    rw [if_pos ((𝔬.M v).side_emb _ _)]; omega
  have eq (v z) : x.ψ.comp (Det.toS _ S).toMonoidHom (atV v z) = x.ψ.comp (rc 𝔫 S) (𝔬.𝔰.X.inc v z) := congrArg x.ψ (reciprocity_localIdele 𝔬 v md.2 z).symm
  have loc (v) := KernelInterpolation.RankOneShellValues.IsExplicitLocalUnit.values (spotAtPlace 𝔬 v) (atV v) hz (ht v) (ψ := x.ψ.comp (Det.toS _ S).toMonoidHom) (fun _ => x.small _)
    ((((𝔬.𝔰.X.inc v).continuous.tendsto' 1 1 (𝔬.𝔰.X.inc v).map_one).eventually wt).mono fun z e => by rw [eq]; exact e.trans (congrArg _ (Op.EulerCycleRatio.LocallyAlgebraicSpan.algCharacter_inc 𝔬.𝔰 v z)))
    (IsUnitAt.ev (h v) x.i (fun z => Ints.inj (((x.e_i _).trans (z2 z)).trans (hz z).symm)) x.small)
  simp only [eq] at loc
  choose m z C ez nul has inv using loc
  rw [← 𝔬.s_eq] at ht
  have ok (r) := (KernelInterpolation.RankOneShellValues.shell_mem hS wt ha _ fun Y t => KernelInterpolation.RankOneShellValues.pure_mem_farValueSubmodule hS (w := w) (u := fun v => x.ev (glob _ S (u v))) ht m (by rw [𝔬.s_eq]; exact ez) nul has t a⁻¹ r).2
  choose y val ey using ok
  obtain ⟨b, e, ⟨c, m, o⟩, val⟩ : KernelInterpolation.Vals (x.ev (glob _ S (∏ v, u v)) * piece 𝔬 x a) fun ξ => cube 𝔬 (y · ξ) := by
    rw [map_prod, map_prod, piece, test_eq]; exact vals_cube val
  rw [← e]
  refine ⟨⟨c, m, o ()⟩, ?_⟩
  filter_upwards [eventually_comap.1 (val.and (eventually_all.2 inv)), eventually_gt_atTop 0] with n val pos ζ χ at_
  obtain ⟨ρ, rfl⟩ := KernelInterpolation.exists_root 𝔨.𝔈 pos at_.root
  obtain ⟨val, inv⟩ := val (n, ρ) rfl
  have ec (c) : (χ.toMonoidHom.comp (rc 𝔫 S) c).1 = KernelInterpolation.evH x.O (n, ρ) (cyclotomicTwistIdele p x.O c).1 * KernelInterpolation.ee p x.O (x.ψ.comp (rc 𝔫 S) c) := by
    obtain ⟨g, (e : S.toCl g = _)⟩ := ArtinSoluble.toCl_surjective F.G S.set (rc 𝔫 S c)
    have := at_.eq g
    rw [← RatioDeterminant.eps_eq 𝔫 e.symm, e] at this; exact this
  have ev (v : B.PrimesAboveP F.K) (z) : B.comp v.emb (χ.comp S.toCl) z = χ.toMonoidHom.comp (rc 𝔫 S) (𝔬.𝔰.X.inc v z) := congrArg χ ((reciprocity_localIdele 𝔬 v md.2 z).trans (toS_lπ v (L.art _ z))).symm
  refine (congrArg _ (val ())).trans (Eq.trans (b := cube 𝔬 fun r => scal 𝔬 V n χ * y r (n, ρ)) ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun _ _ => mul_smul_comm ..))
    (congrArg _ (funext fun r => .trans ?_ (congrArg (T r) ((KernelInterpolation.RankOneShellValues.tw_shell hS ec a).trans (test_eq χ.toMonoidHom _).symm)))))
  rw [ey r _ (hT r), map_smul, ← mul_assoc, scal, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
  rw [L.CharacterCase.CharacterBoundary.U, mul_right_comm, inv v _ fun z => (congrArg _ (ev v z)).trans (ec _), one_mul, Nat.mul_div_cancel_left _ two_pos, ← ev]; rfl

end ArtinAllFields.EF.MC.ExplicitLocalUnit
