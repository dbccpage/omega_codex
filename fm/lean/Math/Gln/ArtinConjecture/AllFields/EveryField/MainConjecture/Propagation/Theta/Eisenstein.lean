import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Face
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

theorem eis (𝔬 : FieldChoices 𝔨 𝔫) (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] (θ₁ : Sys F W)
    (one : ∀ (A R : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] V T, IsNilpotent (p : A) → Sh.IsSt p R → ∀ φ : A →+* R,
    Mod 𝔬.patchedTheta.X T → V ⊆ 𝔫.lev T 0 → Full V → ∀ (U : OpenSubgroup T.LevelClassGroup) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ}, IsChar p V δ → (∀ a, IsNilpotent ((δ 0 a).1 - 1)) →
    ∃ m : FiniteClassGroupRing R U, (∀ g k, IsScalar δ ((𝔬.patchedTheta.op A 0 V ⟨T, U, g, k⟩).push φ V) (cf m g k)) ∧
      ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C) (χ : T.LevelClassGroup →* Cˣ),
        (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → Extends V z (δ 0) χ → Reads z m (tw χ (measureRingMap f (θ₁ T)))) : Eis 𝔬.patchedTheta θ₁ where
  hecke A _ _ _ nil V c lev md le := by
    replace nil := Th.Im.nil nil
    have z := (adm c.U lev md le (· = QuotientGroup.mk c.g)).isZeta nil (𝔬.nonempty_cyc _ nil).some 0
    dsimp only [FieldChoices.patchedTheta]
    rw [Th.op_eq, Th.gop_eq_zop_ker nil, limCl_div_mem_eq_ideleClassQuotientHom_eq, Th.push_zop_eq_zop_comp z le _ _ le_rfl]
    exact Th.null_zop_commutator_hecke z le _ lev
  one := one
  face n b := by
    obtain ⟨w, un, H⟩ := exists_bdIs 𝔬 n 0 b
    refine ⟨fun e => algebraMap (𝕆 W) _ (algebraMap W _ (algebraMap _ W (w e))) * 𝔬.unit (algebraMap (Witt p) W) n 0 1 1,
      fun e => ((((un e).map _).map _).map _).mul ((((isUnit_kap 𝔬 n 0).map _).map _).map _), fun A _ _ _ nil => ?_⟩
    obtain ⟨e, τ, H⟩ := H _ (Th.Im.nil nil)
    refine ⟨e, fun R _ _ φ V T md le U δ ch => ?_⟩
    rw [show (fun _ : Fin (0 + 1) => δ (.last _)) = δ ∘ Fin.natAdd (n + 1) from funext (Fin.forall_fin_one.2 rfl)]
    refine ⟨_, (H R (φ.comp (Th.Im.ι p A)) V T md le U δ ch).theta_boundary_value ch.lev md le nil, fun C _ _ _ _ f _ z wi one => ?_⟩
    have := (reads_unit (z := z) 𝔬 (Th.Im.nil nil) τ (φ.comp (Th.Im.ι p A)) md U (subChar ch (Fin.castAdd 1)) (subChar ch (Fin.natAdd (n + 1))) (f.comp (algebraMap (Witt p) W)) wi (ω₁ := 1) (ω₂ := 1)
      (by simp) (by simp [one]) (by simp [one])).smul (φ (algebraMap _ _ (w e)))
    refine (congrArg _ ?_).mp this
    rw [map_mul, map_mul, wi]
    refine congrArg₂ _ ?_ (congrArg _ ?_)
    · simp [measureRingMap, glob, BoundaryRing₂.mapAlg]
    · rw [FieldChoices.unit, FieldChoices.unit, show MonoidHom.coprod 1 1 = (1 : _ →* Cˣ) by ext; simp, show MonoidHom.coprod 1 1 = (1 : _ →* Wˣ) by ext; simp, Det.tw_one, Det.tw_one]
      simp only [RingHom.id_apply, measureRingMap, Iwasawa.push_mapCoeff, Iwasawa.mapCoeff_mapCoeff]
      exact congrArg (Iwasawa.mapCoeff _ · _) (RingHom.ext fun x => (𝕆.map_map _ _ x).symm)

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
