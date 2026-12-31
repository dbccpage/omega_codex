import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CochainOperators.CommuteOffLevel
import Gln.ArtinConjecture.GaloisFields.NumberFields.FieldChains.PlacePrimeToP
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalSumsCommute

theorem cochain_right_invariant_maximalCompact {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx}
    (D : Lev G) {w : RamanujanSelberg.Pl G.K} (hw : w ∉ auxiliaryObject₂ G.K G.S) (f : EquivariantFunctions₃ D.U D.ρ) :
    ∀ k ∈ RamanujanSelberg.KO w G.N, ∀ g, f.1 (g * finitePlaceInclusion₂ w k) = f.1 g := by
  obtain ⟨J, J', hJ, hmax, hTF, hU, hκ⟩ := D.lev
  have hw' : w ∉ auxiliaryObject₂ G.K (G.S \ Mx) := fun ⟨v, hv, h⟩ => hw ⟨v, hv.1, h⟩
  have hp := ArtinGaloisProofs.CochainHeckeOperator.not_p_mem B G.K G.mod hw
  have hJw : J w = RamanujanSelberg.KO w G.N := hmax w hw'
  have hkU : ∀ k ∈ RamanujanSelberg.KO w G.N, finitePlaceInclusion₂ w k ∈ D.U := fun k hk => (hU _).2 fun v => by
    by_cases e : v = w
    · subst e; rw [ArtinGaloisProofs.CochainHeckeOperator.placeComponent_placeEmbedding_self, hJw]; exact hk
    · rw [ArtinGaloisProofs.CochainHeckeOperator.placeComponent_placeEmbedding_of_ne e]; exact one_mem _
  have hρ : ∀ k (hk : k ∈ RamanujanSelberg.KO w G.N) x, D.ρ ⟨finitePlaceInclusion₂ w k, hkU k hk⟩ x = x := fun k hk x => by
    obtain ⟨hV, V₀, hV₀⟩ := ArtinGaloisProofs.CochainHeckeOperator.V_trivial G.lat hp k
    have hk1 : D.κ ⟨_, hkU k hk⟩ = 1 := hκ _ fun v hv => by
      rw [ArtinGaloisProofs.CochainHeckeOperator.placeComponent_placeEmbedding_of_ne (fun e : v = w => hw' (e ▸ hv))]
      exact one_mem _
    have h1 := D.coef ⟨_, hkU k hk⟩ V₀ (hV₀.trans hV.symm) x
    have h0 := D.coef 1 V₀ hV₀ x
    rw [map_one D.ρ, map_one D.κ] at h0
    rw [h1, hk1]
    exact h0.symm
  intro k hk g
  have hu : (⟨finitePlaceInclusion₂ w k, hkU k hk⟩ : D.U)⁻¹ = ⟨finitePlaceInclusion₂ w k⁻¹, hkU _ (inv_mem hk)⟩ :=
    Subtype.ext (ArtinGaloisProofs.CochainHeckeOperator.placeEmbedding_inv w k).symm
  have e := f.2 ⟨finitePlaceInclusion₂ w k, hkU k hk⟩ g
  rw [hu, hρ _ (inv_mem hk)] at e
  exact e

theorem mat_eq {R : Type} [CommRing R] {m n : ℕ} {P Q : Matrix (Fin m) (Fin n) R} (h : ∀ x, P *ᵥ x = Q *ᵥ x) :
    P = Q :=
  Matrix.ext_of_mulVec_single fun _ => h _

theorem coord {R : Type} [CommRing R] {rk : ℕ → ℕ} (C : MatrixComplex₂ R rk) (X : C.cc ⟶ C.cc) (h : Homotopy X 0)
    (T : GradedMatrixEnd rk R) (hX : ∀ i (x : Fin (rk i) → R), (X.f i).hom x = T i *ᵥ x) (i : ℕ) (A : Type) [Field A]
    (y : R →+* A) (u : Fin (rk i) → A) (hu : (C.d i).map y *ᵥ u = 0) : (T i).map y *ᵥ u ∈ C.Bd y i := by
  let Hm : ∀ a b, Matrix (Fin (rk b)) (Fin (rk a)) R := fun a b => LinearMap.toMatrix' (h.hom a b).hom
  have hH : ∀ a b (x : Fin (rk a) → R), (h.hom a b).hom x = Hm a b *ᵥ x :=
    fun a b x => (LinearMap.toMatrix'_mulVec _ x).symm
  have hd : ∀ a, LinearMap.toMatrix' (C.cc.d a (a + 1)).hom = C.d a := fun a => by
    simp only [MatrixComplex₂.cc, CochainComplex.of_d, ModuleCat.hom_ofHom]
    rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hT : ∀ i, T i = LinearMap.toMatrix' (X.f i).hom := fun i => mat_eq fun x => by
    exact (hX i x).symm.trans (LinearMap.toMatrix'_mulVec _ x).symm
  have hc := h.comm i
  cases i with
  | zero =>
    rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex] at hc
    have e : T 0 = Hm 1 0 * C.d 0 := by
      rw [hT 0, hc]
      simp only [ModuleCat.hom_comp, HomologicalComplex.zero_f, add_zero]
      exact (LinearMap.toMatrix'_comp _ _).trans (congrArg₂ (· * ·) rfl (hd 0))
    show _ ∈ (⊥ : Submodule A _)
    rw [e, Matrix.map_mul, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex] at hc
    have e : T (n + 1) = Hm (n + 2) (n + 1) * C.d (n + 1) + C.d n * Hm (n + 1) n := by
      rw [hT (n + 1), hc]
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, HomologicalComplex.zero_f, add_zero]
      exact (map_add LinearMap.toMatrix' _ _).trans (congrArg₂ (· + ·)
        ((LinearMap.toMatrix'_comp _ _).trans (congrArg₂ (· * ·) rfl (hd (n + 1))))
        ((LinearMap.toMatrix'_comp _ _).trans (congrArg₂ (· * ·) (hd n) rfl)))
    rw [e, Matrix.map_add _ (map_add y), Matrix.map_mul, Matrix.map_mul, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
end ArtinGaloisProofs.SphericalSumsCommute
