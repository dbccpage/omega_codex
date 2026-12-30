import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ChartToSheet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Linearisation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.WittScalars
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.PatchedLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Points
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Multivectors.Germ
open Filter IsLocalRing
open Fam hiding Generic decompositionEmbedding₂
section
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {T T' Λ Λ' R A : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsDomain Λ] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [PComplete p T] [IsAdicComplete (maximalIdeal T) T]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[p]) A]
  [FiniteDimensional (Ultra ℂ_[p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) A]
  [NormedAlgebra (PadicAlgCl p) (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) (Ultra ℂ_[p]) A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [Module.Free R A]

end

open Main.LayerFamilies (pl place_surjective₃ natCast_mem_place_iff)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : ArtinGalois.Fam.Loci D c} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0}
  {B : Base J.p} {L : LimitField J.p} [B.Over L.toSubgroup] {R A : Type} [NormedCommRing R] [Nontrivial R] [NormedCommRing A] [Algebra R A]
  [NormedAlgebra (Ultra ℂ_[J.p]) A] {g : 𝓕.TT →+* R}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Chart.exists_sheet (U : Chart 𝓕) (hF : Main.FamilyTheorems) (ho : 𝓕.χ0.IsOrigin) (fits : B.toZ.Fits) (hL : ∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup)
    {Y : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension} (hY : Y.IsClassicalPointFamily 𝓕) (hg : IsGerm 𝓕 g) (κ : 𝓕.HeckeRingScalarExtension →+* A) (comp : ∀ t, κ (𝓕.toW t) = algebraMap R A (g t))
    {i : (Tr.coef c).WW ≃+* c.WW} (hi : ∀ w, (i w).1 = w.1) (lin : ∀ w, κ (𝓕.sW (algebraMap _ _ (i w))) = algebraMap _ A w.1)
    {α : B.PrimesAboveP L → Fin (Basic.N ⟨J.b, J.κ⟩) → Rˣ}
    (euler : ∀ v : B.PrimesAboveP L, EulerAt 𝓕 g (pl _ ((toAbsoluteGalois J.p v.emb)⁻¹ • B.v₀)) (∏ i, (1 - .C (α v i).1 * .X))) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsDomain Λ) (X : Z.Family B.toZ L Λ) (P : _) (ι : Λ →+* A) (q : 𝓕.HeckeRingScalarExtension →+* Λ),
      q.Finite ∧ ι.comp q = κ ∧ (∀ x ∈ P, RingHom.comp x q ∈ Y.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsConj 1 (Y.π (RingHom.comp x q) m)) ∧ IsSheet _ X P ι α := by
  rw [← U.K_eq] at hL
  obtain ⟨X, hX⟩ := (spectralFunctionsAnalytic_of_familyTheorems B hF fits _ _ _ _ U.fam L hL ‹_›).1
  have loc := X.isLocalRing
  have u := hg.unit _ U.ne
  obtain ⟨f, e⟩ := U.lift hg.wt u
  have := U.overW hF
  obtain ⟨j, fin, hj, lift⟩ := this
  have := lift A κ ((algebraMap R A).comp f) fun t => (comp t).trans (congrArg _ (RingHom.congr_fun e t).symm)
  obtain ⟨ι, ιj, ιT⟩ := this
  have := exists_wittScalar_cover U.fam hF hi (ne_zero_of_map (f := f) ((RingHom.congr_fun e _).trans_ne u.ne_zero))
  obtain ⟨m, wt, cov, wC, wX⟩ := this
  have mem {v : QPlace} (h : v.char = J.p) : ↑J.p ∈ v.ideal := (v.natCast_mem_iff _).2 h.dvd
  refine ⟨_, _, loc, (hF.f8_0 _ _ _ _ _ U.fam).1, X, {y | U.fam.ClW y ∧ _}, ι, j, fin, ιj, fun _ => U.conj hF hX hY hj, fun _ m => hX.pts.ge m.1,
    Partner.lims U.fam hF fits hL hX U.unr, Partner.patched U.fam hF fits hL hX U.max,
    ⟨_, m, wt, cov, fun w => (congrArg ι ((wC w).trans (hj.2 _).symm)).trans ((RingHom.congr_fun ιj _).trans (lin w)), fun k => ?_⟩, fun y m => ?_, fun s emb v k => ?_⟩
  · obtain ⟨d, h⟩ := wX k
    have h : ι.comp wt _ = algebraMap R A _ := (congrArg ι h).trans (ιT _)
    have := (U.nil ho hg e d).map (algebraMap R A)
    rwa [RingHom.map_sub, ← h, (ι.comp wt).map_add, (ι.comp wt).map_one, (algebraMap R A).map_one, add_sub_cancel_left] at this
  · have := (Ideal.finite_factors (I := Ideal.span {(J.p : NumberField.RingOfIntegers U.D₂.K)}) (by simp [NeZero.ne])).eventually_all (l := NatHyperfilter)
      (p := fun w m => ∀ u, pl _ u = w → (X.π y m).Unr u)
    exact (this.2 (place_surjective₃.forall.2 fun v h => (U.eulerW hF hX hg e (natCast_mem_place_iff.1 (Ideal.dvd_span_singleton.1 h))).1 y m)).mono
      fun _ h v k => h _ (Ideal.dvd_span_singleton.2 (natCast_mem_place_iff.2 (mem k))) v rfl
  have := (U.eulerW hF hX hg e (mem (by rw [Par.place_eq]; exact B.toZ.char_inducedPlace _))).2 _ (euler v) (fun m => (s v m)⁻¹ • B.v₀)
    ((LimitFieldTwists.near_coset (emb v)).mono fun m ⟨x, h⟩ => Main.LayerFamilies.Pol.place_eq_iff_exists_smul₂.2 ⟨_, inv_mem ((hL _).1 x.2), by rw [h, map_mul, mul_inv_rev, mul_smul]⟩) k
  obtain ⟨n, a, n0, fa, l⟩ := this
  exact ⟨n, _, n0, (ιT a).trans (by rw [RingHom.comp_apply, fa, map_mul, map_natCast]), l fits⟩

end ArtinSoluble.L.Multivectors.Germ
