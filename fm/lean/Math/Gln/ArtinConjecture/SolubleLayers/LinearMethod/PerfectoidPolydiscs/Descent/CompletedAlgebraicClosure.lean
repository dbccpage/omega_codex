import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.Basic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}

theorem Desc.pt_unique {H L : Type} [NontriviallyNormedField H] [CompleteSpace H] [IsUltrametricDist H] [NormedField L] [NormedAlgebra H L]
    [Algebra.IsAlgebraic H L] [Algebra ℂ_[p] L] (y : Pt p L) (h : ∀ a, y (algebraMap H L a) = ‖a‖) (a) : y a = ‖a‖ :=
  (spectralNorm_unique_field_norm_ext (K := H) (f := ⟨⟨y, map_mul y⟩, y.nonneg, fun _ => map_eq_zero y, map_add_le_add y⟩) h a).trans
    (NormedAlgebra.norm_eq_spectralNorm H a).symm

namespace Pt
variable (x : Pt p R)
def Bar : Geo p := (Geo.exists_closure p x.H).choose
instance : NormedAlgebra x.H x.Bar := (Geo.exists_closure p x.H).choose_spec.choose
instance : IsScalarTower ℂ_[p] x.H x.Bar := (Geo.exists_closure p x.H).choose_spec.choose_spec.1
def Alg : Type := algebraicClosure x.H x.Bar
instance : NormedField x.Alg := inferInstanceAs (NormedField (algebraicClosure x.H x.Bar))
instance : NormedAlgebra x.H x.Alg where
  toAlgebra := inferInstanceAs (Algebra x.H (algebraicClosure x.H x.Bar))
  norm_smul_le c a := norm_smul_le c a.1
instance : NormedAlgebra ℂ_[p] x.Alg where
  toAlgebra := inferInstanceAs (Algebra ℂ_[p] (algebraicClosure x.H x.Bar))
  norm_smul_le c a := norm_smul_le c a.1
instance : IsScalarTower ℂ_[p] x.H x.Alg := inferInstanceAs (IsScalarTower ℂ_[p] x.H (algebraicClosure x.H x.Bar))
instance : IsAlgClosure x.H x.Alg := algebraicClosure.isAlgClosure x.H x.Bar
instance : IsAlgClosed x.Alg := IsAlgClosure.isAlgClosed x.H
instance : IsUltrametricDist x.Alg := .of_normedAlgebra x.H
instance : IsGalois x.H x.Alg := ⟨⟩
def toBar : x.Alg →ₐ[ℂ_[p]] x.Bar := (algebraicClosure x.H x.Bar).val.restrictScalars ℂ_[p]
theorem norm_toBar (a) : ‖x.toBar a‖ = ‖a‖ := rfl
theorem dense_toBar : DenseRange x.toBar :=
  (Geo.exists_closure p x.H).choose_spec.choose_spec.2.mono fun c h => ⟨⟨c, mem_algebraicClosure_iff.2 h⟩, rfl⟩
def bar : R →ₐ[ℂ_[p]] x.Bar := x.toBar.comp ((IsScalarTower.toAlgHom ℂ_[p] x.H x.Alg).comp x.ev)
@[simp] theorem of_bar : of x.bar = x := by ext; simp [bar, norm_toBar]

variable {x} {Ω : Geo p}
theorem bar_ext {i j : x.Bar →ₐ[ℂ_[p]] Ω} (hi : ∀ a, ‖i a‖ = ‖a‖) (hj : ∀ a, ‖j a‖ = ‖a‖) (h : ∀ a, i (x.toBar a) = j (x.toBar a)) : i = j :=
  DFunLike.coe_injective (x.dense_toBar.equalizer (AddMonoidHomClass.isometry_of_norm i hi).continuous
    (AddMonoidHomClass.isometry_of_norm j hj).continuous (funext h))
theorem bar_extend (σ : x.Alg →ₐ[ℂ_[p]] Ω) (h : ∀ a, ‖σ (algebraMap x.H _ a)‖ = ‖a‖) :
    ∃ i : x.Bar →ₐ[ℂ_[p]] Ω, (∀ a, ‖i a‖ = ‖a‖) ∧ ∀ a, i (x.toBar a) = σ a := by
  have n : ∀ a, ‖σ a‖ = ‖a‖ := Desc.pt_unique (of σ) h
  have u := (AddMonoidHomClass.isometry_of_norm x.toBar.toRingHom x.norm_toBar).isUniformInducing
  have c := (AddMonoidHomClass.isometry_of_norm σ.toRingHom n).uniformContinuous
  let i := IsDenseInducing.extendRingHom u x.dense_toBar c
  have e : ∀ a, i (x.toBar a) = σ a := uniformly_extend_of_ind u x.dense_toBar c
  have k : Continuous i := (uniformContinuous_uniformly_extend u x.dense_toBar c).continuous
  exact ⟨⟨i, fun r => by simpa using e (algebraMap _ _ r)⟩,
    congrFun (x.dense_toBar.equalizer k.norm continuous_norm (funext fun a => (congrArg norm (e a)).trans (n a))), e⟩

variable (x)
theorem exists_gal : ∃ ρ : Gal(x.Alg/x.H) →* x.Bar →ₐ[ℂ_[p]] x.Bar, (∀ σ a, ‖ρ σ a‖ = ‖a‖) ∧ ∀ σ a, ρ σ (x.toBar a) = x.toBar (σ a) := by
  choose ρ n e using fun σ : Gal(x.Alg/x.H) => bar_extend (x.toBar.comp (σ.toAlgHom.restrictScalars ℂ_[p])) (by simp [norm_toBar])
  exact ⟨⟨⟨ρ, bar_ext (n 1) (fun _ => rfl) (e 1)⟩, fun a b => bar_ext (n _) (by simp [n]) (by simp [e])⟩, n, e⟩
def gal : Gal(x.Alg/x.H) →* x.Bar →ₐ[ℂ_[p]] x.Bar := x.exists_gal.choose
@[simp] theorem norm_gal (σ a) : ‖x.gal σ a‖ = ‖a‖ := x.exists_gal.choose_spec.1 σ a
@[simp] theorem gal_toBar (σ a) : x.gal σ (x.toBar a) = x.toBar (σ a) := x.exists_gal.choose_spec.2 σ a

theorem isCover_bar : IsCover x.gal x.bar {of (.id ℂ_[p] x.Bar)} {x} := by
  refine Desc.isCover ⟨fun σ => Set.mapsTo_singleton.2 (ext (x.norm_gal σ)), fun V le _ s ε pos => ?_⟩
    ⟨Set.mapsTo_singleton.2 x.of_bar, fun _ _ _ => ((Set.finite_singleton _).inter_of_left _).isCompact⟩
    (fun _ _ => ⟨_, le_rfl, isCompact_singleton, self_mem_nhdsWithin⟩) (fun σ => by ext; simp [bar]) (fun Ω φ m => ?_) fun Ω ψ ψ' m m' q => ?_
  · obtain ⟨a, l⟩ := x.dense_toBar.exists_dist_lt s pos
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := x.H) a).mem_nhds (one_mem _)] with σ (k : σ a = a) y m
    obtain rfl := le m
    rw [of_apply, AlgHom.id_apply, show x.gal σ s - s = x.gal σ (s - x.toBar a) + -(s - x.toBar a) by simp [k]]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rwa [norm_gal, norm_neg, max_self, ← dist_eq_norm])
  · let _ := algebraH φ m
    have : IsScalarTower ℂ_[p] x.H Ω := .of_algHom (liftH φ m)
    obtain ⟨i, n, e⟩ := bar_extend ((IsAlgClosed.lift : x.Alg →ₐ[x.H] Ω).restrictScalars ℂ_[p]) (by simp)
    exact ⟨i, ext n, AlgHom.ext fun r => (e _).trans (((IsAlgClosed.lift : x.Alg →ₐ[x.H] Ω).commutes _).trans (liftH_ev φ m r))⟩
  · have n : ∀ a, ‖ψ a‖ = ‖a‖ := DFunLike.congr_fun m
    have n' : ∀ a, ‖ψ' a‖ = ‖a‖ := DFunLike.congr_fun m'
    let b := x.toBar.comp (IsScalarTower.toAlgHom ℂ_[p] x.H x.Alg)
    have e : ψ.comp b = ψ'.comp b := H_ext (by simp [n, b, norm_toBar]) (by simp [n', b, norm_toBar]) (AlgHom.congr_fun q)
    let _ := (ψ.comp b).toRingHom.toAlgebra
    let _ := (ψ.comp x.toBar).toRingHom.toAlgebra
    have : IsScalarTower x.H x.Alg Ω := .of_algebraMap_eq' rfl
    let τ : x.Alg →ₐ[x.H] Ω := ⟨(ψ'.comp x.toBar).toRingHom, AlgHom.congr_fun e.symm⟩
    have k : ∀ a, ψ (x.toBar (τ.restrictNormal' x.Alg a)) = ψ' (x.toBar a) := τ.restrictNormal_commutes x.Alg
    refine ⟨τ.restrictNormal' x.Alg, bar_ext (by simp [n]) n' (by simpa using k), fun σ l => AlgEquiv.ext fun a => (ψ.comp x.toBar).injective ?_⟩
    simpa [k] using AlgHom.congr_fun l (x.toBar a)
end Pt
end ArtinSoluble.L.BerkovichSpaces
