import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.EqualityAtPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.GeneralizedEigenclassMatrices
open ArtinGalois.Z ArtinGalois.ZZ

section main
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} {𝒯 : Tower G}
  (H : Hida 𝒯)

abbrev Kx (G : Geo B star Mx) : Type := {t : QPlace × RamanujanSelberg.Pl G.K × ℕ // t.1 ∉ G.S ∧ Under G.K t.1 t.2.1 ∧ t.2.2 ≤ G.N}

def LiftedOperatorMatrix (n : ℕ) (k : Kx G) : Matrix (Fin (G.rk n)) (Fin (G.rk n)) H.Λ :=
  liftM H (fun j => (𝒯.D j).Tm k.1.2.1 k.1.2.2 n) (fun j => 𝒯.hT j _ _ _)

def hk (k : Kx G) : H.Λ := Classical.choose (H.hecke k.1.1 k.2.1 k.1.2.2)

def μk (k : Kx G) : H.Λ :=
  (-1) ^ k.1.2.2 * (Ideal.absNorm k.1.2.1.asIdeal : H.Λ) ^ (k.1.2.2 * (G.N - k.1.2.2) / 2) * hk H k

theorem μk_val (k : Kx G) {x : H.Λ →+* ℂ_[p]} (hx : x ∈ H.pts) :
    x (μk H k) = (-1) ^ k.1.2.2 * (Ideal.absNorm k.1.2.1.asIdeal : ℂ_[p]) ^ (k.1.2.2 * (G.N - k.1.2.2) / 2) *
      ((H.π x).H B.ι k.1.1).coeff k.1.2.2 := by
  simp only [μk, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hk, Classical.choose_spec (H.hecke k.1.1 k.2.1 k.1.2.2) x hx]

theorem main' (hL : HeckeLev) (hC : Core) (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (n : ℕ)
    (hPt : ∀ x ∈ H.pts, (𝒯.D (H.j x)).IsCoefficientAlgebraMap (RingHom.id ℂ_[p]) (H.y x))
    (hN : ∀ x ∈ H.pts, (H.π x).N = G.N)
    (hocc : ∀ x ∈ H.pts, ∃ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n (H.y x) (H.π x),
      u ∉ (𝒯.D (H.j x)).C.Bd (H.y x) n)
    (hact : ∀ x ∈ H.pts, ∃ s : ℂ_[p], ∀ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n
      (H.y x) (H.π x), (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) n *ᵥ u - s • u ∈ (𝒯.D (H.j x)).C.Bd (H.y x) n)
    (r0 : ℕ) (D0 : Matrix (Fin (G.rk n)) (Fin r0) H.Λ)
    (hBd : ∀ x ∈ H.pts, LinearMap.range (D0.map x).mulVecLin = (𝒯.D (H.j x)).C.Bd (H.y x) n)
    (hDD : liftM H (fun j => (𝒯.D j).C.d n) (fun j => 𝒯.hd j n) * D0 = 0)
    (hT0 : ∀ k : Kx G, ∃ T0 : Matrix (Fin r0) (Fin r0) H.Λ, LiftedOperatorMatrix H n k * D0 = D0 * T0)
    (hM0 : ∃ M0 : Matrix (Fin r0) (Fin r0) H.Λ, liftScalarMatrix H e he n * D0 = D0 * M0) :
    ∃ a : H.Λ, ∀ x ∈ H.pts, ∀ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n (H.y x) (H.π x),
      (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) n *ᵥ u - x a • u ∈ (𝒯.D (H.j x)).C.Bd (H.y x) n := by
  set D1 := liftM H (fun j => (𝒯.D j).C.d n) (fun j => 𝒯.hd j n) with hD1
  set s : (H.Λ →+* ℂ_[p]) → ℂ_[p] := fun x => if hx : x ∈ H.pts then Classical.choose (hact x hx) else 0 with hs
  have hsx : ∀ x (hx : x ∈ H.pts), s x = Classical.choose (hact x hx) := fun x hx => by simp [hs, hx]
  have key : ∀ x ∈ H.pts, ∀ u, u ∈ GeneralizedEigencycles x D0 D1 (LiftedOperatorMatrix H n) (μk H) ↔
      u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n (H.y x) (H.π x) := by
    intro x hx u
    simp only [GeneralizedEigencycles, Eig, Set.mem_ofPred_eq, hD1, liftM_map H _ _ hx, ← hBd x hx, hN x hx]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun v hv w hw j hj => ?_⟩
      obtain ⟨m, hm⟩ := h2 ⟨(v, w, j), hv, hw, hj⟩
      refine ⟨m, ?_⟩
      rw [μk_val H _ hx] at hm
      simpa [LiftedOperatorMatrix, liftM_map H _ _ hx] using hm
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k => ?_⟩
      obtain ⟨m, hm⟩ := h2 k.1.1 k.2.1 k.1.2.1 k.2.2.1 k.1.2.2 k.2.2.2
      refine ⟨m, ?_⟩
      rw [μk_val H k hx]
      simpa [LiftedOperatorMatrix, liftM_map H _ _ hx] using hm
  have chainT : ∀ k : Kx G, (∃ T0 : Matrix (Fin r0) (Fin r0) H.Λ, LiftedOperatorMatrix H n k * D0 = D0 * T0) ∧
      ∃ T2 : Matrix (Fin (G.rk (n + 1))) (Fin (G.rk (n + 1))) H.Λ, D1 * LiftedOperatorMatrix H n k = T2 * D1 := by
    intro k
    refine ⟨hT0 k, liftM H (fun j => (𝒯.D j).Tm k.1.2.1 k.1.2.2 (n + 1)) (fun j => 𝒯.hT j _ _ _), ?_⟩
    apply mat_eq_of_pts H
    intro x hx
    have h := congrArg (fun P => P.map (H.y x)) ((hL p B star Mx G (𝒯.D (H.j x)) k.1.1 k.1.1 k.1.2.1 k.1.2.1
      k.1.2.2 k.1.2.2 k.2.1 k.2.1 k.2.2.1 k.2.2.1 k.2.2.2 k.2.2.2).1 n)
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_mul, Matrix.map_mul, hD1, LiftedOperatorMatrix, liftM_map H _ _ hx, liftM_map H _ _ hx, liftM_map H _ _ hx]
    exact h
  have hM1 : ∃ M2 : Matrix (Fin (G.rk (n + 1))) (Fin (G.rk (n + 1))) H.Λ, D1 * liftScalarMatrix H e he n = M2 * D1 := by
    refine ⟨liftScalarMatrix H e he (n + 1), mat_eq_of_pts H fun x hx => ?_⟩
    rw [Matrix.map_mul, Matrix.map_mul, hD1, liftM_map H _ _ hx, liftScalarMatrix_map H e he _ hx, liftScalarMatrix_map H e he _ hx]
    exact ((he.2 (H.j x)).2.1 ℂ_[p] (H.y x) (hPt x hx)) n
  have comm : ∀ x ∈ H.pts, ∀ k l u, D1.map x *ᵥ u = 0 →
      (LiftedOperatorMatrix H n k * LiftedOperatorMatrix H n l - LiftedOperatorMatrix H n l * LiftedOperatorMatrix H n k).map x *ᵥ u ∈ LinearMap.range (D0.map x).mulVecLin := by
    intro x hx k l u hu
    rw [hD1, liftM_map H _ _ hx] at hu
    have h := (hL p B star Mx G (𝒯.D (H.j x)) k.1.1 l.1.1 k.1.2.1 l.1.2.1 k.1.2.2 l.1.2.2 k.2.1 l.2.1 k.2.2.1 l.2.2.1
      k.2.2.2 l.2.2.2).2 n ℂ_[p] (H.y x) u hu
    rw [hBd x hx]
    have e1 : (LiftedOperatorMatrix H n k * LiftedOperatorMatrix H n l - LiftedOperatorMatrix H n l * LiftedOperatorMatrix H n k).map x =
        (x.mapMatrix) (LiftedOperatorMatrix H n k * LiftedOperatorMatrix H n l - LiftedOperatorMatrix H n l * LiftedOperatorMatrix H n k) := rfl
    have e2 : ((𝒯.D (H.j x)).Tm k.1.2.1 k.1.2.2 n * (𝒯.D (H.j x)).Tm l.1.2.1 l.1.2.2 n -
        (𝒯.D (H.j x)).Tm l.1.2.1 l.1.2.2 n * (𝒯.D (H.j x)).Tm k.1.2.1 k.1.2.2 n).map (H.y x) =
        ((H.y x).mapMatrix) ((𝒯.D (H.j x)).Tm k.1.2.1 k.1.2.2 n * (𝒯.D (H.j x)).Tm l.1.2.1 l.1.2.2 n -
        (𝒯.D (H.j x)).Tm l.1.2.1 l.1.2.2 n * (𝒯.D (H.j x)).Tm k.1.2.1 k.1.2.2 n) := rfl
    rw [e2, map_sub, map_mul, map_mul] at h
    rw [e1, map_sub, map_mul, map_mul]
    simpa only [RingHom.mapMatrix_apply, LiftedOperatorMatrix, liftM_map H _ _ hx] using h
  have occ : ∀ x ∈ H.pts, ∃ v ∈ GeneralizedEigencycles x D0 D1 (LiftedOperatorMatrix H n) (μk H), v ∉ LinearMap.range (D0.map x).mulVecLin := by
    intro x hx
    obtain ⟨u, hu, hu'⟩ := hocc x hx
    exact ⟨u, (key x hx u).2 hu, by rw [hBd x hx]; exact hu'⟩
  have acts : ∀ x ∈ H.pts, ∀ v ∈ GeneralizedEigencycles x D0 D1 (LiftedOperatorMatrix H n) (μk H),
      (liftScalarMatrix H e he n).map x *ᵥ v - s x • v ∈ LinearMap.range (D0.map x).mulVecLin := by
    intro x hx u hu
    rw [liftScalarMatrix_map H e he n hx, hBd x hx, hsx x hx]
    exact Classical.choose_spec (hact x hx) u ((key x hx u).1 hu)
  obtain ⟨a, ha⟩ := hC H.Λ ℂ_[p] H.pts H.dense r0 (G.rk n) (G.rk (n + 1)) D0 D1 (Kx G) (LiftedOperatorMatrix H n) (μk H)
    (liftScalarMatrix H e he n) s hDD chainT hM0 hM1 comm occ acts
  exact ⟨a, fun x hx u hu => by rw [ha x hx, hsx x hx]; exact Classical.choose_spec (hact x hx) u hu⟩

theorem main (hL : HeckeLev) (hC : Core) (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (n : ℕ)
    (hPt : ∀ x ∈ H.pts, (𝒯.D (H.j x)).IsCoefficientAlgebraMap (RingHom.id ℂ_[p]) (H.y x))
    (hN : ∀ x ∈ H.pts, (H.π x).N = G.N)
    (hocc : ∀ x ∈ H.pts, ∃ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n (H.y x) (H.π x),
      u ∉ (𝒯.D (H.j x)).C.Bd (H.y x) n)
    (hact : ∀ x ∈ H.pts, ∃ s : ℂ_[p], ∀ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n
      (H.y x) (H.π x), (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) n *ᵥ u - s • u ∈ (𝒯.D (H.j x)).C.Bd (H.y x) n) :
    ∃ a : H.Λ, ∀ x ∈ H.pts, ∀ u ∈ Eig B.ι (RingHom.id ℂ_[p]) G.S (𝒯.D (H.j x)).C (𝒯.D (H.j x)).Tm n (H.y x) (H.π x),
      (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) n *ᵥ u - x a • u ∈ (𝒯.D (H.j x)).C.Bd (H.y x) n := by
  cases n with
  | zero =>
    refine main' H hL hC e he 0 hPt hN hocc hact 0 (0 : Matrix (Fin (G.rk 0)) (Fin 0) H.Λ) (fun x _ => ?_)
      (Matrix.mul_zero _) (fun _ => ⟨0, by simp⟩) ⟨0, by simp⟩
    have h0 : ((0 : Matrix (Fin (G.rk 0)) (Fin 0) H.Λ).map x).mulVecLin = 0 := by
      ext u i
      simp
    rw [h0, LinearMap.range_zero]
    rfl
  | succ i =>
    refine main' H hL hC e he (i + 1) hPt hN hocc hact (G.rk i) (liftM H (fun j => (𝒯.D j).C.d i) (fun j => 𝒯.hd j i))
      (fun x hx => by rw [liftM_map H _ _ hx]; rfl) ?_ (fun k => ⟨LiftedOperatorMatrix H i k, ?_⟩) ⟨liftScalarMatrix H e he i, ?_⟩
    · apply mat_eq_of_pts H
      intro x hx
      rw [Matrix.map_mul, liftM_map H _ _ hx, liftM_map H _ _ hx, ← Matrix.map_mul, (𝒯.D (H.j x)).C.dd i]
      simp
    · apply mat_eq_of_pts H
      intro x hx
      have h := congrArg (fun P => P.map (H.y x)) ((hL p B star Mx G (𝒯.D (H.j x)) k.1.1 k.1.1 k.1.2.1 k.1.2.1
        k.1.2.2 k.1.2.2 k.2.1 k.2.1 k.2.2.1 k.2.2.1 k.2.2.2 k.2.2.2).1 i)
      simp only [Matrix.map_mul] at h
      rw [Matrix.map_mul, Matrix.map_mul, LiftedOperatorMatrix, LiftedOperatorMatrix, liftM_map H _ _ hx, liftM_map H _ _ hx, liftM_map H _ _ hx]
      exact h.symm
    · apply mat_eq_of_pts H
      intro x hx
      rw [Matrix.map_mul, Matrix.map_mul, liftM_map H _ _ hx, liftScalarMatrix_map H e he _ hx, liftScalarMatrix_map H e he _ hx]
      exact (((he.2 (H.j x)).2.1 ℂ_[p] (H.y x) (hPt x hx)) i).symm

end main

theorem generalizedEigenclasses_of_heckeLev_of_core (hL : HeckeLev) (hC : Core) : ScalarTowerHidaElementExists := by
  intro p _ B star Mx G 𝒯 H e he
  obtain ⟨a, ha⟩ := main H hL hC e he G.q (fun x hx => (H.occ x hx).1) (fun x hx => (H.occ x hx).2.1.1.2.1)
    (fun x hx => (H.occ x hx).2.2) (fun x hx => (he.2 (H.j x)).2.2 (H.y x) (H.π x) (H.occ x hx))
  exact ⟨a, fun x hx => ha x hx⟩
end ArtinGalois.GeneralizedEigenclassMatrices
