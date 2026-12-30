import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
include P

theorem Split.exists_rows (hX : HeckeLaws X) (hl : Y.relabel.lam = 1) (s b) (hk : Kills (θ s b)) {S} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
    (hS : D.IsLarge S) (hc : D.CStable S) (x : PrimeSpectrum (BoundaryRing D X.Λbar)) (hx : D.MemOpenSet (under x))
    (hh : ((under x).asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1) (m : ℕ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) :
    ∃ m' ≥ m, ∃ (L : D.Layer) (Q : _), L.Admissible X.n ∧ UnramOutside D.K L.U S ∧ (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) ∧
      L.Sufficient (under x) Q ∧
      ∀ (C : Type) [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] (f : Level (BoundaryRing D X.Λ) U →ₐ[Iwasawa X.Λ D.Γ] C),
        f (algebraMap _ _ ((boundaryRingReduction X).u ^ m)) = 0 → (∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (f (algebraMap _ _ t))) →
        ∀ η : D.GK →* Cˣ, (∀ g, η g = f (R.Divides.eta _ b U g)) →
        FittLe (Y.rels true L Q m' η) (rk D.toR - 1) ⊥ ∧
        (∃ l l' : Fin (rk D.toR) → Q → C,
          Y.rels false L Q m' η ≤ Y.rels true L Q m' η ⊔ (.span C (.range l) ⊔ .span C (.range l')) ∧
          FittLe (Y.rels true L Q m' η ⊔ .span C (.range l)) 0 (.span {f (proj U ((θ s b).meas S))})) ∧
        ((∀ w ∈ S \ D.pR, ¬ General D w → ∀ g ∈ w.I, cl D.K S g ∈ U) → ∀ w ∈ S \ D.pR, ¬ General D w → ∀ φ, w.IsFrob D.K φ →
          FittLe (Y.rels true L Q m' η) (rk D.toR) (.span {f (proj U ((θ s b).euler S w φ))})) := by
  obtain ⟨m', le, L, Q, hL, hin, hU, hQ, H⟩ := P.exists_minors hX hl s b hk hS hc x hx hh m U
  replace hQ := hQ L hin
  refine ⟨m', le, L, Q, hL, hin.unram, hU, hQ, fun C _ _ f hm hf η hη => ?_⟩
  obtain rfl : η = (f.toRingHom.toMonoidHom.comp (R.Divides.eta _ b U)).toHomUnits := MonoidHom.ext fun g => Units.ext (hη g)
  let _ := Fintype.ofFinite (D.GK ⧸ L.sub)
  let _ := (f.toRingHom.comp (algebraMap (BoundaryRing D X.Λ) _)).toAlgebra
  have : IsScalarTower (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ) C := .of_algebraMap_eq fun a => (f.commutes a).symm
  have n := Rows.near (b := b) f.toRingHom (fun _ => rfl) hm hf hU le
  have key {z : Q → Q ⊕ Q → D.GK ⧸ L.sub → BoundaryRing D X.Λ} {t J a} (ht : (boundaryRingReduction X).π t ∉ x.asIdeal)
      (h : t • R.Divides.minor b U (R.Divides.ofRows (L := L) z) J ∈ Ideal.span {a, algebraMap _ _ ((boundaryRingReduction X).u ^ m)}) :
      R.Divides.complementaryMinor (.of fun q => Free.blk (f.toRingHom.toMonoidHom.comp (R.Divides.eta _ b U)) (z q)) (Charts.sel J) ∈
        Ideal.span {f a} := by
    obtain ⟨c, d, e⟩ := Ideal.mem_span_pair.1 h
    replace e := congrArg f e
    rw [Algebra.smul_def, map_add, map_mul, map_mul, map_mul, hm, mul_zero, add_zero, Rows.minor_eq hU] at e
    refine Ideal.mem_span_singleton.2 (((hf t ht).dvd_mul_left.1 (Dvd.intro_left _ e)).trans (dvd_of_eq ?_))
    exact (R.Divides.map_complementaryMinor f.toRingHom _ _).trans
      (congrArg (R.Divides.complementaryMinor · _) (Matrix.ext fun q i => Rows.map_blk f.toRingHom (fun _ => rfl) (z q) i))
  refine ⟨Rows.fittLe_bot P hl hL hQ f.toRingHom f.commutes hm hU le,
    Rows.exists_gens P hl hL hQ n s fun z hz => (H z hz).elim fun t h => key h.1 h.2.1, fun hI w hw ng φ hφ => ?_⟩
  obtain ⟨L₀, h₀, l₀, u₀⟩ := Rows.exists_allowed (Cube.allowed hx) hQ.splits hU (fun v hv k =>
    have np : v ∉ pPlaces p := fun h => k (.inl h)
    have ng : ¬ General D v := fun h => k (h.harmless (hS.good v hv np) (hS.deep v hv np) x)
    hI v ⟨hv, fun h => h.elim np fun h => ng (D.R_ell v h)⟩ ng) hS.toIsGoodModulus hc
  exact Rows.fittLe_rk P hl hL hQ n s h₀ l₀ (fun g k => (congrArg f (R.Divides.eta_eq_one u₀ k)).trans (map_one f))
    fun z hz J => (H z hz).elim fun t h => key h.1 (h.2.2 w hw (hI w hw ng) φ hφ J)

end ArtinSoluble.L.Rep
