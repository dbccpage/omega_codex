import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneValue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneTwist
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

theorem exists_reads_tw_amap_one (𝔬 : FieldChoices 𝔨 𝔫) (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] (nil : IsNilpotent (p : A)) (st : Sh.IsSt p R) (φ : A →+* R)
    (md : Mod 𝔬.X T) (le : V ⊆ 𝔫.lev T 0) (full : Full V) (U : OpenSubgroup T.LevelClassGroup) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ} (ch : IsChar p V δ) (sm : ∀ a, IsNilpotent ((δ 0 a).1 - 1)) :
    ∃ m : FiniteClassGroupRing R U, (∀ g k, IsScalar δ ((𝔬.raw.op A 0 V ⟨T, U, g, k⟩).push φ V) (cf m g k)) ∧
      ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C) (χ : T.LevelClassGroup →* Cˣ),
        (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → Extends V z (δ 0) χ → Reads z m (tw χ (measureRingMap f (𝔬.one W T))) := by
  have ok : Zeta.RankOneChains.Ok p V (δ 0) := ⟨ch.lev, ch.nil, fun _ => ch.smooth 0⟩
  let π (U : OpenSubgroup T.LevelClassGroup) (a : (Af 𝔫.K)ˣ) : T.LevelClassGroup ⧸ U.toSubgroup := 𝔫.limCl T fun _ => a
  have ad (U g) : Th.Adm 𝔬 V (𝔫.lev T 0) (π U · = g) := ⟨ch.lev, le, (𝔫.isLev _ 0).finite, 𝔫.lev_mono _ md.le 0, Th.cls_comp (Th.cls_fixed 𝔫 md.fixed U) (· = g)⟩
  have zt (U g) := (ad U g).isZeta nil (𝔬.nonempty_cyc A nil).some 0
  have op (U) (g : T.LevelClassGroup) (k) : 𝔬.raw.op A 0 V ⟨T, U, g, k⟩ = Th.idelicThetaOperator 𝔬 A 0 V (𝔫.lev T 0) (π U · = g) (LaurentRing₃.coeff k) :=
    (Th.op_eq ..).trans (congrArg (Th.idelicThetaOperator 𝔬 A 0 V _ · _) (funext fun _ => propext (QuotientGroup.eq_iff_div_mem (N := U.toSubgroup)).symm))
  choose s zero eig sc using fun g k => RankOneTheta.exists_scalar (zt U g) ch.lev le (φ.toAddMonoidHom.comp (LaurentRing₃.coeff k)) (RankOneTheta.rigid 𝔫.X ok st full sm)
  have pole (g) : ∀ᶠ k in atBot, s g k = 0 := by
    obtain ⟨n, a, y, e⟩ := (zt U g).finite (Pat.RankOne₂.isOrd 𝔫.X le (𝔫.isLev _ 0) (δ 0)) (Zeta.RankOneChains.gen 𝔫.X V (δ 0) 1 [default])
    have this (a : LaurentSeries A) : ∀ᶠ k in atBot, LaurentRing₃.coeff k a = 0 := (eventually_lt_atBot a.order).mono fun _ => HahnSeries.coeff_eq_zero_of_lt_order
    refine (eventually_all.2 fun i => this (a i)).mono fun k h => zero g k ?_
    rw [RankOneTheta.act_zop_eq_coeff_one (zt U g) le, e]
    exact Finset.sum_eq_zero fun i _ => by rw [AddMonoidHom.comp_apply, h, AddMonoidHom.map_zero, zero_smul]
  obtain ⟨m, hm⟩ : ∃ m : FiniteClassGroupRing R U, ∀ g k, cf m g k = s g k := ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => HahnSeries.ofSuppBddBelow (s g)
    ((eventually_atBot.1 (pole g)).imp fun _ h k n => le_of_not_ge (n ∘ h k))), fun _ _ => rfl⟩
  refine ⟨m, fun g k => by rw [op, Th.gop_eq_zop_ker nil, Th.push_zop_eq_zop_comp (zt U g) le _ _ le_rfl, hm]; exact sc g k, fun C _ _ _ _ f _ z χ w ex g k => ?_⟩
  obtain ⟨_⟩ : Nonempty (Algebra ℤ_[p] C) := ⟨(f.comp (algebraMap _ _)).toAlgebra⟩
  obtain ⟨μ, dn⟩ := RankOneTheta.exists_dens 𝔫.X ok (z := z) (ψ := χ.comp ((𝔫.limCl T).comp (Pi.constMonoidHom ℕ _))) ex.cls ex.eq
  obtain ⟨U', t, -, con, mem, sum⟩ := RankOneTheta.exists_split ex.small (.id C) { artinian := ‹_›, isLocal := inferInstance, nil := by simpa using ch.nil.map z } U g 0
  refine .trans ?_ (sum _ g k rfl).symm
  obtain ⟨P, hP⟩ : ∃ P : Oper 1 A 𝔫.X V →+ Oper 1 R 𝔫.X V, ∀ Z, Z.push φ V = P Z := ⟨(Sh.Oper.pushHom φ le_rfl).toAddMonoidHom, fun _ => rfl⟩
  rw [hm, ← eig g k C z μ ⟨dn.big, dn.one, fun v => ⟨_, (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal).2 (ex.small _), dn.hk ok v⟩⟩, ← Th.push_zop_eq_zop_comp (zt U g) le _ _ le_rfl, ← Th.gop_eq_zop_ker nil,
    show (π U · = g) = (π U' · ∈ t) from funext fun _ => propext (mem _), (ad U g).sum nil _ (Th.cls_fixed 𝔫 md.fixed U'), hP, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have one := RankOneTheta.map_ms_raw_op_eq_of_one 𝔬 nil (c := ⟨T, U', y.out, k⟩) md ch.lev le (z.comp φ) f w
  rw [op, QuotientGroup.out_eq', Th.gop_eq_zop_ker nil] at one
  rw [← hP, Th.gop_eq_zop_ker nil, Th.push_zop_eq_zop_comp (zt U' y) le _ _ le_rfl, dn.const (zt U' y) le _ (χ y.out) fun x n => con _ _ ((of_not_not fun e => n (if_neg e) : π U' x = y).trans y.out_eq.symm),
    RankOneTheta.operatorMass_zetaOperator_map ch.lev nil (zt U' y) le, Th.coeff_measureRingMap_eq_map]
  exact congrArg _ one

theorem exists_one (𝔬 : FieldChoices 𝔨 𝔫) (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] (nil : IsNilpotent (p : A)) (st : Sh.IsSt p R) (φ : A →+* R)
    (md : Mod 𝔬.X T) (le : V ⊆ 𝔫.lev T 0) (full : Full V) (U : OpenSubgroup T.LevelClassGroup) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ} (ch : IsChar p V δ) (sm : ∀ a, IsNilpotent ((δ 0 a).1 - 1)) :
    ∃ m : FiniteClassGroupRing R U, (∀ g k, IsScalar δ ((𝔬.patchedTheta.op A 0 V ⟨T, U, g, k⟩).push φ V) (cf m g k)) ∧
      ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C) (χ : T.LevelClassGroup →* Cˣ),
        (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → Extends V z (δ 0) χ → Reads z m (tw χ (measureRingMap f (𝔬.one W T))) := by
  obtain ⟨m, a, b⟩ := exists_reads_tw_amap_one 𝔬 W (Th.Im.nil (p := p) nil) st (φ.comp (Th.Im.ι p A)) md le full U ch sm
  refine ⟨m, fun g k => ?_, b⟩
  have z := (Th.adm_fixed 𝔬 (c := ⟨T, U, g, k⟩) md ch.lev le).isZeta (Th.Im.nil nil) (𝔬.nonempty_cyc _ (Th.Im.nil nil)).some 0
  have := a g k
  rw [Th.op_eq, Th.gop_eq_zop_ker (Th.Im.nil nil), Th.push_zop_eq_zop_comp z le _ _ le_rfl] at this
  rw [Th.op_eq_zop_witt_image 𝔬 (c := ⟨T, U, g, k⟩) nil md ch.lev le, Th.push_zop_eq_zop_comp z le _ _ le_rfl]
  exact this

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
