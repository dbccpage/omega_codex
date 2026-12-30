import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eisenstein
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)
  (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]

theorem hasFace (a a') : HasFace a a' 𝔬.patchedTheta W := fun b => by
  obtain ⟨w, un, H⟩ := exists_bdIs 𝔬 a a' b
  refine ⟨fun e => algebraMap (𝕆 W) _ (algebraMap W _ (algebraMap _ W (w e))) * 𝔬.unit (algebraMap (Witt p) W) a a' 1 1,
    fun e => ((((un e).map _).map _).map _).mul ((((isUnit_kap 𝔬 a a').map _).map _).map _), fun A _ _ _ nil => ?_⟩
  obtain ⟨e, τ, H⟩ := H _ (Th.Im.nil nil)
  refine ⟨e, fun R _ _ φ V T md le U δ ch => ⟨_, (H R (φ.comp (Th.Im.ι p A)) V T md le U δ ch).theta_boundary_value ch.lev md le nil, fun C _ _ _ _ f _ z wi one => ?_⟩⟩
  have := (reads_unit (z := z) 𝔬 (Th.Im.nil nil) τ (φ.comp (Th.Im.ι p A)) md U (subChar ch (Fin.castAdd (a' + 1))) (subChar ch (Fin.natAdd (a + 1)))
    (f.comp (algebraMap (Witt p) W)) wi (ω₁ := 1) (ω₂ := 1) (by simp) (by simp [one]) (by simp [one])).smul (φ (algebraMap _ _ (w e)))
  refine (congrArg _ ?_).mp this
  rw [map_mul, map_mul, wi]
  refine congrArg₂ _ ?_ (congrArg _ ?_)
  · simp [measureRingMap, glob, BoundaryRing₂.mapAlg]
  · rw [FieldChoices.unit, FieldChoices.unit, show MonoidHom.coprod 1 1 = (1 : _ →* Cˣ) by ext; simp, show MonoidHom.coprod 1 1 = (1 : _ →* Wˣ) by ext; simp, Det.tw_one, Det.tw_one]
    simp only [RingHom.id_apply, measureRingMap, Iwasawa.push_mapCoeff, Iwasawa.mapCoeff_mapCoeff]
    exact congrArg (Iwasawa.mapCoeff _ · _) (RingHom.ext fun x => (𝕆.map_map _ _ x).symm)

theorem eis_dual : Eis 𝔬.patchedTheta.dual (𝔬.one W) true := (eis 𝔬 W (𝔬.one W) fun _ _ _ _ _ _ _ _ _ => exists_one 𝔬 W).dual (hasFace 𝔬 W 0)

theorem desc_inv {M : Type} [CommGroup M] (T : F.Lev) (χ : F.G →* M) : (T.desc χ⁻¹)⁻¹ = T.desc χ := by
  have e : T.Has ⇑χ⁻¹ ↔ T.Has χ := forall₂_congr fun _ _ => inv_eq_one
  ext a
  by_cases h : T.Has χ
  · rw [MonoidHom.inv_apply, ← T.toCl_out a, T.desc_toCl h, T.desc_toCl (e.2 h)]; exact inv_inv _
  · rw [show T.desc χ = 1 from dif_neg h, show T.desc χ⁻¹ = 1 from dif_neg (e.not.2 h)]; exact inv_one (G := M)

variable {𝔬 W} in
theorem Splits.dual {R : Type} [CommRing R] [IsCNL R] [Algebra (OO W) R] {𝔣 : RankInduction₂.Frame W n S} {θ : 𝔣.Ops 𝔫 → R} {κ 𝔯 χ}
    (h : Splits 𝔬.patchedTheta.dual (𝔬.one W) 𝔣 true κ 𝔯 χ θ) : 𝔬.Splits 𝔣 κ 𝔯 (fun i g => χ i g⁻¹) fun Z => θ (OperatorDuality.ops Z) := by
  intro A _ _ _ _ f _ z χ' S' fin lz le sc st ch lim c sq
  have := h A f z (fun m i => (χ' m i)⁻¹) S' fin lz le sc st (ch.mono fun m h i => ⟨fun g k => inv_eq_one.2 ((h i).1 g k),
    fun g => by rw [MonoidHom.inv_apply, ← map_inv]; exact (h i).2.1 _, fun w a g b => inv_eq_one.2 ((h i).2.2 w a g b)⟩) (fun i s a b => ?_) c sq
  · simpa only [cond_true, desc_inv, OperatorDuality.seq_dual] using this
  refine .trans (congrArg (fun g => z (χ i g)) (Subtype.ext (by simp))) ((lim i s⁻¹ (by simpa using a) (by simpa using b)).trans (congrArg _ (funext fun k => ?_)))
  rw [MonoidHom.inv_apply, ← map_inv]; exact congrArg (fun g => (χ' k.2 i g).1) (Subtype.ext (by simp))

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
