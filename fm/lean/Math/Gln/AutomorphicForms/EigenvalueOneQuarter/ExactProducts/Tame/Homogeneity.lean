import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.LogVolumes
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.BoundedRays
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.DepthLimit

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {X : Family K}

theorem Bdd.img_field {I : Type} {G : I → ℕ → X.thin.place.Sub κ} (h : Bdd X.degreeAtScale G)
    {t : Matrix ρ κ K} (ht : t.mulVec.Surjective) : Bdd X.degreeAtScale fun i n => ExactProducts.img t (G i n) := by
  classical
  have ex : ∃ s : Matrix κ ρ K, t * s = 1 := mulVec_surjective_iff_exists_right_inverse.1 ht
  obtain ⟨s, eq⟩ : ∃ s : Matrix κ ρ K, ∀ A : X.thin.place.Sub κ,
      ExactProducts.img t A = A.mapSup t ((X.thin.place.ball 0 ρ).infComap s A) :=
    ⟨ex.choose, fun A => dite_eq_left ex⟩
  obtain ⟨a, t', ne, ht'⟩ := t.exists_mapAlgebraMap_eq_algebraMap_smul (O := 𝓞 K)
  obtain ⟨b, s', ne', hs'⟩ := s.exists_mapAlgebraMap_eq_algebraMap_smul (O := 𝓞 K)
  have unit : IsUnit (algebraMap (𝓞 K) K a) := by simpa using ne
  have unit' : IsUnit (algebraMap (𝓞 K) K b) := by simpa using ne'
  refine (h.mapSup t' ((bdd_ball (ι := ρ) fun _ => 0).infComap s' h)).congr fun i n => ?_
  rw [eq, ← Sub.mapSup_smul_of_isUnit unit (G i n) t, ← Sub.infComap_smul_of_isUnit unit' _ s,
    ← ht', ← hs', mul_zero]

variable (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι)

theorem Family.sideVol_nsmul (X : Family K) (s : Bool) {v : Matrix ρ κ K}
    (hv : v.mulVec.Surjective) (n m : ℕ) (p : κ → ProfileWithHeight) :
    sideVol X.thin.toIsConvexDegree s (evenSiteLattice _ (X.ray w) ((n + 1) * m)) v (((n + 1 : ℕ) : ℝ≥0) • p) =
      (n + 1) * sideVol X.thin.toIsConvexDegree s (evenSiteLattice _ (X.ray w) m) v p := by
  let E (q : ProfileWithHeight) (_ : Unit) (n : ℕ) : X.thin.place.Sub ι :=
    side X.thin.toIsConvexDegree s (evenSiteLattice _ (X.ray w) ((n + 1) * m)) (((n + 1 : ℕ) : ℝ≥0) • q)
  have hE (q) : Bdd X.degreeAtScale (E q) := (rayBdd_eval X.degreeAtScale w).side s (fun _ => m) fun _ => q
  have hP : Bdd X.degreeAtScale fun u n => colPi fun i => E (p i) u n := Bdd.pi _ fun i => hE (p i)
  obtain ⟨C, -, h₁⟩ := hP.img_field (onRows_surjective (ι := ι) hv)
  obtain ⟨C', -, h₀⟩ := hE 0
  have e₁ := X.near_val_scale (h₁ ()) n
  have e₀ := X.near_val_scale (h₀ ()) n
  simp only [E, smul_zero, zero_add, one_mul, Nat.cast_one, one_smul] at e₁ e₀
  simp only [sideVol, Pi.smul_apply]
  rw [e₁, e₀]
  ring

theorem Family.piece_nsmul (X : Family K) (s : Bool) {v : Matrix ρ κ K} (hv : v.mulVec.Surjective)
    (n : ℕ) (p : κ → ProfileWithHeight) :
    piece X.thin.toIsConvexDegree (X.ray w) s v (((n + 1 : ℕ) : ℝ≥0) • p) =
      (n + 1) * piece X.thin.toIsConvexDegree (X.ray w) s v p := by
  have lim (q) := tendsto_sideVol_atTop X.thin.toIsConvexDegree (X.ray w) X.tail s hv q
  have deep : Tendsto (fun m : ℕ => (n + 1) * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m n.succ_pos) tendsto_id
  exact tendsto_nhds_unique (((lim _).comp deep).congr fun m => X.sideVol_nsmul w s hv n m p)
    ((lim p).const_mul _)

end ExactProducts
