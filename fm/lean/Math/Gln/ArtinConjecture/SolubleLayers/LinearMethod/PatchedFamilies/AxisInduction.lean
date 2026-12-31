import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerPolynomialDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeVertices
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
open scoped Classical
open Iwasawa
open scoped Classical
open Iwasawa
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G : Ground Δ c} {Bz : Z.Base B.p}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.ArtinSoluble.L.PatchedFamilies.EulerAxis.axis_char (M : G.Model Bz) (f : Iwasawa M.Y.O M.S.W →+* Qp B.p) (hO : ∀ o, f (algebraMap _ _ o) = CrystallineBoundaryPoints.toQ M o) (n : ℕ) (h : ∀ g, f (of _ g) ^ B.p ^ n = 1) :
    ∃ (η : G.A.Wax →* (Qp B.p)ˣ) (e : _), (∀ x, ∃ y, M.toAxisHom y = x ∧ ((η : G.A.Wax →* (Qp B.p)ˣ) x).1 = f (of _ y)) ∧ G.A.EvI (c := c) η e ∧ (∀ g, η g ^ B.p ^ n = 1) ∧ (∀ t, e (G.axis.α t) = f (M.Y.axis (M.e.symm t))) ∧
      ∀ g, f (M.Y.ind g 0 0) = if toAbsoluteGalois B.p g ∈ grpM G then psiEta η (toAbsoluteGalois B.p g) else 0 := by
  let i : G.A.Wax →ₜ* M.S.W := ⟨⟨⟨fun x => .ofAdd fun i => x.toAdd (Fin.cast M.fits.d i), rfl⟩, fun _ _ => rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩
  have inv : i.comp M.toAxisHom = .id _ := DFunLike.ext _ _ fun x => Multiplicative.toAdd.injective (funext (M.toWax_apply x))
  refine ⟨((f.toMonoidHom.comp (of _)).comp i.toMonoidHom).toHomUnits, f.comp ((mapCoeff _ M.eO.symm.toRingHom).comp (push _ i).toRingHom),
    fun x => ⟨i x, Multiplicative.toAdd.injective (funext fun k => M.toWax_apply (i x) (Fin.cast M.fits.d.symm k)), rfl⟩,
    ⟨fun o => by simp [hO, CrystallineBoundaryPoints.toQ], fun g => by simp⟩, fun g => Units.ext (h _), M.e.surjective.forall.2 fun t => congrArg f ?_, fun g => ?_⟩
  · change mapCoeff _ _ (push _ i _) = _
    rw [← M.axis, push_push, inv, push_id, mapCoeff_mapCoeff, M.eO.symm_toRingHom_comp_toRingHom, mapCoeff_id, M.e.symm_apply_apply]
  have m := (M.fits.K g).1 g.2
  have r : toAbsoluteGalois B.p g ∈ grpM G ↔ M.S.rot g = 0 := by
    rw [← mem_M_iff le_rfl m, mem_sup, G.A.hM, M.fits.rot _ (M.S.K_le_F g.2)]
    exact ⟨(·.2.2), (⟨m, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK m, ·⟩)⟩
  change f (if 0 = M.S.act g 0 then algebraMap _ _ (M.Y.ψ 0 g).val * of _ (M.S.ξ 0 g) else 0) = _
  rw [apply_ite f]
  refine if_ctx_congr (by rw [r, R.Setting.act, mul_zero, add_zero, eq_comm]) (fun k => ?_) fun _ => f.map_zero
  rw [f.map_mul, hO, (CrystallineBoundaryPoints.psi_eq M g (r.1 k)).1, psiEta, psi, G.initialFamilyOf.1,
    show M.S.ξ 0 g = i (G.A.xi (toAbsoluteGalois B.p g)) from Multiplicative.toAdd.injective (funext (M.fits.ξ g g.2 (r.1 k)))]
  rfl


end ArtinSoluble.Main.LayerFamilies

namespace ArtinSoluble.L.PatchedFamilies.EulerAxis
open Main.LayerFamilies Fam.Tr Filter
open DworkFamily.St (Gal)
open PadicHodge (Qp)

theorem exists_eta {p d : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I] (x : I → Multiplicative (Fin d → ℤ_[p])) {F : Set (Qp p)} (fin : F.Finite) :
    ∃ (η : Multiplicative (Fin d → ℤ_[p]) →* (Qp p)ˣ) (n : ℕ), (∀ g, η g ^ p ^ n = 1) ∧ ∀ i, (η (x i)).1 ∈ F → x i = 1 := by
  classical
  obtain ⟨t, ht⟩ := not_forall.1 (mt MvPolynomial.funext (Finset.prod_ne_zero_iff (s := {i | x i ≠ 1}) (f := fun i => ∑ k, MvPolynomial.C ((x i).toAdd k) * .X k).2 fun i m z =>
    (Finset.mem_filter.1 m).2 (Multiplicative.toAdd.injective (funext fun k => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single k 1)) z))))
  replace ht : ∀ i, x i ≠ 1 → (x i).toAdd ⬝ᵥ t ≠ 0 := by simpa [Finset.prod_eq_zero_iff, dotProduct] using ht
  have ev (y : ℤ_[p]) : ∀ᶠ n in atTop, y.toZModPow n = 0 → y = 0 := (eventually_gt_atTop y.valuation).mono fun n l z =>
    by_contra fun ne => l.not_ge ((PadicInt.mem_span_pow_iff_le_valuation y ne n).1 ((PadicInt.ker_toZModPow n).le z))
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => fin.eventually_all.2 fun z _ => ev (orderOf z • ((x i).toAdd ⬝ᵥ t))).exists
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ n)
  let χ := AddChar.zmodChar (p ^ n) h.pow_eq_one
  have pw (a) : χ a ^ p ^ n = 1 := by rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, χ.map_zero_eq_one]
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun g => χ ((g.toAdd ⬝ᵥ t).toZModPow n), by simp⟩, by simp [χ.map_add_eq_mul]⟩, n, fun g => Units.ext (pw _), fun i m => by_contra fun ne => ?_⟩
  refine smul_ne_zero (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, pw _⟩).orderOf_pos.ne' (ht i ne) (hn i (χ _) m ?_)
  rw [← (AddChar.zmodChar_primitive_of_primitive_root _ h).zmod_char_eq_one_iff, map_nsmul, AddChar.map_nsmul_eq_pow]
  exact pow_orderOf_eq_one _

theorem exists_ev {p : ℕ} [Fact p.Prime] {O W : Type} [CommRing O] [CommGroup W] [TopologicalSpace W] [IsTopologicalGroup W] (j : O →+* Qp p) (η : W →* (Qp p)ˣ) (c : Continuous η) {n : ℕ}
    (pw : ∀ g, η g ^ p ^ n = 1) : ∃ f : Iwasawa O W →+* Qp p, (∀ o, f (algebraMap _ _ o) = j o) ∧ ∀ g, f (Iwasawa.of _ g) = η g := by
  let U : OpenSubgroup W := ⟨(η.codRestrict (rootsOfUnity (p ^ n) _) pw).ker, (isOpen_discrete ({1} : Set (rootsOfUnity (p ^ n) (Qp p)))).preimage (c.subtype_mk pw)⟩
  have h : ∀ g ∈ U, η g = 1 := fun _ h => congrArg Subtype.val h
  exact ⟨(Iwasawa.evalLevel j η U h).comp (Iwasawa.proj U).toRingHom, by simp [Iwasawa.evalLevel], fun g => by simp [Iwasawa.evalLevel] <;> rfl⟩

end ArtinSoluble.L.PatchedFamilies.EulerAxis
