import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ThetaOverconvergent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Approximation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Expansions.RankOne
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]

theorem Jet.takes_of_unr [IsDomain Λ] (𝔰 : Source B) (hW : 0 < W.κ) (J : Jet X R A)
    (unr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → (X.π x m).Unr v)
    (scal : ∀ x ∈ X.pts, ∀ t, (𝔰.values W).scal t (cen B L (X.π x)) = (𝔰.values W).scal t J.ϰ)
    (sharp : ∃ c : ℕ, ∀ (k : ℕ) (a : Λ), (∀ x ∈ X.pts, ‖x a‖ ≤ (p : ℝ)⁻¹ ^ (k + c)) → (p : Λ) ^ k ∣ a)
    (consts : ∀ c : ℕ → Z.WittSubring p, ∃ a, ∀ x ∈ X.pts, Ultra.HasLim (fun m => (c m).1) (x a))
    (euler : ∀ v, Place.ofSeq p v ∉ X.S₀ → ∀ i, ∃ a, ∀ x ∈ X.pts, Ultra.HasLim (fun m => ((X.π x m).H B.ι (v m)).coeff i) (x a))
    (has : ∀ S [Fact (IsLevel L.toSubgroup S)], X.S₀ ⊆ S → (𝔰.values W).HasΘ X 1 S) : J.Takes (𝔰.values W) 1 := by
  refine fun S _ sub _ => ⟨has S sub, fun t => ?_⟩
  choose y hy lim using fun x : X.pts => X.lim x x.2
  obtain ⟨x₀⟩ : Nonempty X.pts := by_contra fun n => one_ne_zero (X.dense 1 fun x m => (n ⟨x, m⟩).elim)
  have := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  have := x₀.1.charZero
  obtain ⟨st, ap, -⟩ := exists_approx B W S .one (lim x₀).level 0
  obtain ⟨Q, h0, aux⟩ := Fam.Approx.exists_aux (X := X) ap euler fun n g => by simpa using consts (n ·)
  obtain ⟨c, m, P, c0, far, ex⟩ := UniformOverconvergence.exists_expands L S 𝔰 hW t
  choose bs ex using fun x => ex st _ _ _ ap (lim x) (unr x x.2)
  have th (x : X.pts) := (has S sub).out x x.2 t
  generalize (𝔰.values W).Θ X 1 S t = Θ at th ⊢
  choose b ser using fun x => (ex x).isSeries far ap (𝔰.laws hW) .one (lim x) h0 (by rw [hy]; exact aux x x.2) (Θ := Θ) (by rw [hy]; exact th x)
  obtain ⟨e, sharp⟩ := sharp
  have hJ : ∀ a (s : X.pts → ℕ → ℂ_[p]), (∀ i, Ultra.HasLim (s i) ((y i).x a)) → J.Has s (J.ι a) := by simp only [hy]; exact J.has
  obtain ⟨o, val⟩ := UniformOverconvergence.has_val J.toLimit y J.point hJ (e := e) (by simpa only [hy, Subtype.forall] using sharp) c0 ser
  obtain ⟨u, hu⟩ := (isUnit_eul (E := edge B L S) h0).exists_right_inv
  have oQ : (eul (edge B L S) Q (edge B L S).γ).IsOver := Bdry.isOver_algebraMap _
  have ou := oQ.of_mul_eq_one hu
  replace o := ou.mul o
  rw [← mul_assoc, mul_comm u, hu, one_mul] at o
  have near : ∀ᶠ χ in (edge B L S).near ℂ_[p], ∃ u : Aˣ, J.Has (fun x m => (st m).aux (X.π x m) χ) u ∧
      Edge.val _ J.ι (eul _ Q (edge B L S).γ * Θ) χ = u * Edge.val _ J.ι Θ χ := by
    filter_upwards [Edge.val_mul _ J.point oQ o, Edge.val_mul _ J.point oQ ou, Edge.val_one _ J.point, Edge.val_algebraMap _ J.point] with χ a b c d
    rw [hu, c] at b
    refine ⟨.mkOfMulEqOne _ _ b.symm, ?_, a⟩
    rw [Units.val_mkOfMulEqOne, eul, d]
    refine UniformOverconvergence.has_ev _ y J.point hJ fun x => ?_
    rw [UniformOverconvergence.ev_aeval (ι := (y x).x) ((y x).C.isPoint_ultralimitRing.comp _), hy]; exact aux x x.2 χ
  refine ⟨o, (far.and ((far_of_near (val.and near)).and ((𝔰.isU hW).scal_ne_zero t J.fix .one))).mono ?_⟩
  rintro n δ - ⟨hP, k, ne⟩ ζ χ eχ χ' w S' l cr hS
  specialize k ζ; specialize ne ζ
  rw [← eχ] at k ne
  obtain ⟨val, u, hu, e⟩ := k
  refine ⟨_, u, hu, ?_⟩
  have := J.smul ((𝔰.values W).scal t J.ϰ n (tw 1 χ))
    (val (fun x m => (st m).aux (X.π x m) χ * lvals (𝔰.values W) X t S' χ' x m / (𝔰.values W).scal t J.ϰ n (tw 1 χ)) fun x => ?_)
  · simpa only [e, mul_smul_comm, mul_div_cancel₀ _ (ne ⟨χ', w, l, cr⟩)] using this
  filter_upwards [(ex x).2, ap.lift _ _ _ l, l.alg _ ap.field, ap.field.unique (lim x).field, ap.cen _ _ _ (lim x), hS.unique ap.level] with j k e wt g c T
  have := k n δ hP ζ χ eχ.symm ⟨e.1, w, wt.congr e.2, cr⟩
  rw [Stage.target, twist_congr (e.2.mono g.le)] at this
  rw [← scal x x.2]
  simpa only [c, Values.scal, lvals, T] using this

end ArtinSoluble.L.Multivectors
