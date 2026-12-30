import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CanonicalLift
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
namespace Lift
open CompactSupportDeRham
variable {K : PField p} {N : ℕ} {k : ℤ} {Γ : Type} [Group Γ] {ZB : Set (Pt p R)} {φ : AlexanderSpanierDeRhamCochain p R}

theorem isProper_act {ρ : Γ →* R →ₐ[ℂ_[p]] R} (h : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z Z) (γ) : IsProper (ρ γ) Z Z := by
  have e (γ a) : ρ γ (ρ γ⁻¹ a) = a := by rw [← AlgHom.mul_apply, ← map_mul]; simp
  refine .of_bijective (Function.bijective_iff_has_inverse.2 ⟨ρ γ⁻¹, fun a => by simpa using e γ⁻¹ a, e γ⟩) fun x => ⟨fun m => ?_, fun m => h γ m⟩
  have : (x.comap (ρ γ)).comap (ρ γ⁻¹) = x := Pt.ext fun a => by simp [e]
  exact this ▸ h γ⁻¹ m

def rep {ρ : Γ →* R →ₐ[ℂ_[p]] R} (h : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z Z) (ω : Γ →* ℂ_[p]) : Representation ℂ_[p] Γ (CompactSupportDeRham Z k) where
  toFun γ := ω γ • CompactSupportDeRham.map k (isProper_act h γ)
  map_one' := LinearMap.ext fun a => ((a.is_out.map (isProper_act h 1)).smul (ω 1)).unique (by
    rw [map_one, map_one, one_smul, show (1 : R →ₐ[ℂ_[p]] R) = .id _ _ from rfl, AlexanderSpanierDeRhamCochain.map_id]; exact a.is_out)
  map_mul' γ δ := LinearMap.ext fun a => ((a.is_out.map (isProper_act h (γ * δ))).smul (ω _)).unique (by
    have := (((a.is_out.map (isProper_act h δ)).smul (ω δ)).map (isProper_act h γ)).smul (ω γ)
    rw [map_smul (AlexanderSpanierDeRhamCochain.map _), AlexanderSpanierDeRhamCochain.map_map, smul_smul] at this
    rw [map_mul, map_mul]; exact this)

theorem is_rep {ρ : Γ →* R →ₐ[ℂ_[p]] R} (h : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z Z) (ω : Γ →* ℂ_[p]) {a : CompactSupportDeRham Z k} (i : RepresentsClass₃ φ a) (γ) :
    RepresentsClass₃ (ω γ • AlexanderSpanierDeRhamCochain.map (ρ γ) φ) (rep h ω γ a) := (i.map (isProper_act h γ)).smul _

structure Acts (act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R) (Z ZB : Set (Pt p R)) : Prop where
  one : act 1 1 = .id _ _
  comp : ∀ g h g' h', (act g h).comp (act g' h') = act (g' * g) (h * h')
  space : IsSpace Z
  closed : ClosedIn ZB Z
  maps : ∀ g h, Set.MapsTo (Pt.comap (act g h)) Z Z
  mapsB : ∀ d d', Set.MapsTo (Pt.comap (act (diag d) (diag d'))) ZB ZB
  cont : ∀ V ⊆ Z, IsCompact V → ∀ s, ∀ ε > 0, ∀ᶠ γ : GG K N in 𝓝 1, ∀ x ∈ V, x (act γ.1⁻¹ γ.2 s - s) < ε

variable {act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R} {u : Fin N → Fin N → Kˣ} {L : List (Fin N × Fin N × ℤ)}

theorem is_delta (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) {τ : Representation ℂ_[p] (TT K N) (CompactSupportDeRham Z k)}
    (h : ∀ φ a, RepresentsClass₃ φ a → ∀ t, RepresentsClass₃ (detChar ϑ (inc t) • AlexanderSpanierDeRhamCochain.map (act (diag t.1)⁻¹ (diag t.2)) φ) (τ t a)) {a : CompactSupportDeRham Z k} (i : RepresentsClass₃ φ a) :
    RepresentsClass₃ (delta (fun g h => (AlexanderSpanierDeRhamCochain.map (act g h)).toLinearMap) u L φ) (τ.asAlgebraHom (Delta u L) a) := by
  induction L with
  | nil => simpa [delta, Delta] using i
  | cons x L ih =>
    have := ((h _ _ ih (theta x.1 x.2.1 (u x.1 x.2.1))).smul (Multivectors.modul (u x.1 x.2.1 : K) ^ x.2.2)).sub ih
    rw [detChar_theta, one_smul, ← map_inv, show (theta x.1 x.2.1 (u x.1 x.2.1)).1⁻¹ = Pi.mulSingle x.1 (u x.1 x.2.1) from inv_inv _] at this
    rw [Delta, List.map_cons, List.prod_cons, map_mul, map_sub, map_smul, Representation.asAlgebraHom_of, map_one]
    exact this

theorem upper_inv {g : GL (Fin N) K} (h : Multivectors.Upper g 1) : Multivectors.Upper g⁻¹ 1 := by
  have t : (g⁻¹).1.BlockTriangular id := by
    let _ := g.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular h.1
  refine ⟨t, fun k => ?_⟩
  have := congrFun₂ g.inv_mul k k
  rw [Matrix.mul_apply, Fintype.sum_eq_single k fun j n => ?_, h.2] at this
  · simpa using this
  · rcases n.lt_or_gt with l | l
    · rw [t l, zero_mul]
    · rw [h.1 l, mul_zero]

theorem upper_det {g : GL (Fin N) K} {d} (h : Multivectors.Upper g d) : g.det = ∏ k, d k :=
  Units.ext (by simp [Matrix.det_of_upperTriangular h.1, h.2])

theorem detChar_unip (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) {g g' : GL (Fin N) K} (h : Multivectors.Upper g 1) (h' : Multivectors.Upper g' 1) : detChar ϑ (g, g') = 1 := by
  simp [detChar_apply, upper_det h, upper_det h']

namespace Acts
variable (A : Acts act Z ZB) (hB : IsBruhat act Z ZB k u L) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ)

def hom : GG K N →* R →ₐ[ℂ_[p]] R where
  toFun g := act g.1⁻¹ g.2
  map_one' := A.one
  map_mul' g h := by rw [Prod.fst_mul, mul_inv_rev]; exact (A.comp ..).symm

theorem stable (γ) : Set.MapsTo (Pt.comap (A.hom γ)) Z Z := A.maps _ _
theorem stableB (t) : Set.MapsTo (Pt.comap (A.hom.comp inc t)) ZB ZB := by
  have := A.mapsB t.1⁻¹ t.2
  rw [map_inv] at this; exact this

variable [FiniteDimensional ℚ_[p] K] (hϑ : IsLocallyConstant ϑ)
def res : Res (CompactSupportDeRham Z k) (CompactSupportDeRham ZB k) (Delta u L) where
  ρ := rep A.stable (detChar ϑ)
  τ := rep A.stableB ((detChar ϑ).comp inc)
  r := CompactSupportDeRham.res k A.closed
  smooth a := by
    have l : ∀ᶠ g : GG K N in 𝓝 1, detChar ϑ g = detChar ϑ (1 : GG K N) := ((hϑ.comp Units.val).comp_continuous
      ((Matrix.GeneralLinearGroup.continuous_det.comp continuous_fst.inv).mul (Matrix.GeneralLinearGroup.continuous_det.comp continuous_snd))).eventually_eq 1
    have := FiniteDimensional.proper ℚ_[p] K
    have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    have : TotallyDisconnectedSpace (Matrix (Fin N) (Fin N) K) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → K))
    have : LocallyCompactSpace (Matrix (Fin N) (Fin N) K) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → K))
    have : TotallyDisconnectedSpace (GL (Fin N) K) := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
    filter_upwards [l, IsAction.smooth (ρ := A.hom) ⟨A.stable, A.cont⟩ A.space a.is_out.1] with g h1 h2
    exact ((is_rep _ _ a.is_out g).eq_iff a.is_out).1 (by rwa [h1, map_one, one_smul])
  equiv t a := ((is_rep A.stable _ a.is_out (inc t)).res A.closed).unique (is_rep A.stableB ((detChar ϑ).comp inc) (a.is_out.res A.closed) t)
  triv g g' h h' a := (((is_rep A.stable _ a.is_out (g, g')).res A.closed).eq_iff (a.is_out.res A.closed)).1 (by
    rw [detChar_unip ϑ h h', one_smul]; exact hB.triv _ (a.is_out.res A.closed).1 _ _ (upper_inv h) h')
  coker b := by
    obtain ⟨ψ, c, e⟩ := hB.coker _ b.is_out.1
    exact ⟨_, (((is c).res A.closed).eq_iff (is_delta (act := act) ϑ (fun _ _ => is_rep A.stableB ((detChar ϑ).comp inc)) b.is_out)).1 e⟩
  ker a h := by
    obtain ⟨n, g, g', ψ, c, e⟩ := hB.ker _ a.is_out.1 ((a.is_out.res A.closed).exact_iff.2 h)
    rw [((is_delta (act := act) (τ := tor (rep A.stable (detChar ϑ))) ϑ (fun _ _ i t => is_rep A.stable (detChar ϑ) i (inc t)) a.is_out).eq_iff
      (RepresentsClass₃.sum .univ fun i => (is_rep A.stable (detChar ϑ) (is (c i).2.2) ((g i)⁻¹, g' i)).sub (is (c i).2.2))).1 (by
        simp only [detChar_unip ϑ (upper_inv (c _).1) (c _).2.1, one_smul]; exact e)]
    exact sum_mem fun i _ => Jacquet.sub_mem_co (by exact ⟨upper_inv (c i).1, (c i).2.1⟩) _

theorem is_ρ {a} (i : RepresentsClass₃ φ a) (g : GG K N) : RepresentsClass₃ (detChar ϑ g • AlexanderSpanierDeRhamCochain.map (act g.1⁻¹ g.2) φ) ((A.res hB ϑ hϑ).ρ g a) := is_rep A.stable _ i g
theorem is_τ {a} (i : RepresentsClass₃ φ a) (t : TT K N) : RepresentsClass₃ (detChar ϑ (inc t) • AlexanderSpanierDeRhamCochain.map (act (diag t.1)⁻¹ (diag t.2)) φ) ((A.res hB ϑ hϑ).τ t a) :=
  is_rep A.stableB ((detChar ϑ).comp inc) i t
theorem is_r {a} (i : RepresentsClass₃ φ a) : RepresentsClass₃ φ ((A.res hB ϑ hϑ).r a) := i.res A.closed

theorem isHom {act' : GL (Fin N) K → GL (Fin N) K → S →ₐ[ℂ_[p]] S} {ZB'} (A' : Acts act' Z' ZB') (hB' : IsBruhat act' Z' ZB' k u L)
    (h : IsProper f Z' Z) (h' : IsProper f ZB' ZB) (c : ∀ g g', (act' g g').comp f = f.comp (act g g')) :
    (A.res hB ϑ hϑ).IsHom (A'.res hB' ϑ hϑ) (CompactSupportDeRham.map k h) (CompactSupportDeRham.map k h') where
  ρ g a := ((A.is_ρ hB ϑ hϑ a.is_out g).map h).unique (by
    rw [map_smul, AlexanderSpanierDeRhamCochain.map_map, ← c, ← AlexanderSpanierDeRhamCochain.map_map]; exact A'.is_ρ hB' ϑ hϑ (a.is_out.map h) g)
  τ g a := ((A.is_τ hB ϑ hϑ a.is_out g).map h').unique (by
    rw [map_smul, AlexanderSpanierDeRhamCochain.map_map, ← c, ← AlexanderSpanierDeRhamCochain.map_map]; exact A'.is_τ hB' ϑ hϑ (a.is_out.map h') g)
  r a := (A'.is_r hB' ϑ hϑ (a.is_out.map h)).unique ((A.is_r hB ϑ hϑ a.is_out).map h')
end Acts
end ArtinSoluble.L.BerkovichSpaces.Lift
