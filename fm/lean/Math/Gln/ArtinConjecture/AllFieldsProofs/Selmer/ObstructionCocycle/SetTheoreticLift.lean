import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Pushout
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DeterminantLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.PrescribedDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.ArtinRees
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.IntegerUnits
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.JacobsonRadical
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

section
variable {E₁ : ImagQuad p} {F : Fld E₁} {R : Type} [CommRing R]

def liftProductDefect (x : F.G → Mat n R) (g h : F.G) : Mat n R := x g * x h - x (g * h)

open Classical in
def wildFrameDefect (x : F.G → Mat n R) (j : WildPrime F → Mat n R) (c : Cmp F n R) (v : WildPrime F) (g : F.G) : Mat n R :=
  if h : g ∈ Dec v.1 then x g * j v - j v * c v ⟨g, h⟩ else 0

def tameChartDefect (x : F.G → Mat n R) (η : TamePrime F → Fin (n + 1) → R) (v : TamePrime F) : Mat n R :=
  x (tau v.1) - 1 - ∑ i, η v i • (x (frob v.1) - 1) ^ i.1

structure LiftData (L : Dom E) (c : Cmp F n L) (S : F.Lev) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (x : F.G → Mat n (MvPowerSeries (Fin m) L)) (j : WildPrime F → Mat n (MvPowerSeries (Fin m) L))
    (η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L) : Prop where
  x_map : ∀ g, (x g).map π = (uSol c S).x g
  j_map : ∀ v, (j v).map π = (uSol c S).j v
  η_map : ∀ v i, π (η v i) = (uSol c S).η v i
  η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → η v = 0
  unr : ∀ a b, ∀ u ∈ inertiaOff F.G S.set, x (a * u * b) = x (a * b)
  one : x 1 = 1
  one_off : ∀ g ∈ inertiaOff F.G S.set, x g = 1

theorem uSol_alg (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)] :
    (∀ g h, (uSol c S).x (g * h) = (uSol c S).x g * (uSol c S).x h) ∧
    (∀ g ∈ inertiaOff F.G S.set, (uSol c S).x g = 1) ∧
    (∀ (v : WildPrime F) (g : Dec v.1), (uSol c S).x ↑g * (uSol c S).j v = (uSol c S).j v * (uSol c S).c v g) := by
  classical
  have hnt : Nontrivial (U c S) := inferInstance
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 hnt
  have hQ := (univ L c hc S hne).2.2 ⊥ bot_ne_top
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := fun a b h => by
    rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h; exact h
  have hm : Function.Injective (fun M : Mat n (U c S) => M.map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))) :=
    Matrix.map_injective hinj
  refine ⟨fun g h => hm ?_, fun g hg => hm ?_, fun v g => hm ?_⟩
  · show ((uSol c S).x (g * h)).map _ = ((uSol c S).x g * (uSol c S).x h).map _
    rw [Matrix.map_mul]
    simpa using hQ.rep.mul g h
  · show ((uSol c S).x g).map _ = (1 : Mat n (U c S)).map _
    rw [show (1 : Mat n (U c S)).map (Ideal.Quotient.mk (⊥ : Ideal (U c S))) = 1 from by
      rw [← RingHom.mapMatrix_apply, map_one]]
    simpa using hQ.unr g hg
  · show ((uSol c S).x ↑g * (uSol c S).j v).map _ = ((uSol c S).j v * (uSol c S).c v g).map _
    rw [Matrix.map_mul, Matrix.map_mul]
    simpa using hQ.frame v g

theorem res1_of_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {M : Mat n R} (h : IsResiduallyTrivial (M.map f)) : IsResiduallyTrivial M := by
  intro i k hu
  apply h i k
  have e : (M.map f - 1) i k = f ((M - 1) i k) := by
    rw [← RingHom.mapMatrix_apply, ← map_one f.mapMatrix, ← map_sub, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [e]; exact hu.map f

theorem uSol_res (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)] :
    (∀ g, IsResiduallyTrivial ((uSol c S).x g)) ∧ (∀ v i, ¬ IsUnit ((uSol c S).η v i)) ∧ (∀ v, IsResiduallyTrivial ((uSol c S).j v)) := by
  classical
  have hnt : Nontrivial (U c S) := inferInstance
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 hnt
  have hQ := (univ L c hc S hne).2.2 ⊥ bot_ne_top
  refine ⟨fun g => res1_of_map (Ideal.Quotient.mk ⊥) (hQ.rep.res g), fun v i hu => hQ.η_res v i (hu.map _),
    fun v => res1_of_map (Ideal.Quotient.mk ⊥) (hQ.j_res v)⟩

theorem exists_lift (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπ : Function.Surjective π)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t)
    (hN : ¬ p ∣ n + 1) (χ : F.G → MvPowerSeries (Fin m) L) (hχm : ∀ g h, χ (g * h) = χ g * χ h)
    (hχc : IsCont (MvPowerSeries (Fin m) L) χ) (hχπ : ∀ g, π (χ g) = ((uSol c S).x g).det)
    (hχu : ∀ g ∈ inertiaOff F.G S.set, χ g = 1) :
    ∃ (x : F.G → Mat n (MvPowerSeries (Fin m) L)) (j : WildPrime F → Mat n (MvPowerSeries (Fin m) L))
      (η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L), LiftData L c S π x j η ∧ (∀ g, (x g).det = χ g) ∧
      IsCont (MvPowerSeries (Fin m) L) x ∧
      IsCont (U c S ⧸ 𝔓) (fun gh : F.G × F.G => (liftProductDefect x gh.1 gh.2).map t) ∧
      (∀ v : WildPrime F, IsCont (U c S ⧸ 𝔓) fun g : Dec v.1 =>
        (wildFrameDefect x j (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t) ∧
      ∀ (B : Type) [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] (ψ : MvPowerSeries (Fin m) L →ₐ[L] B),
        IsLocalHom (ψ : MvPowerSeries (Fin m) L →+* B) → IsCont B (fun g => (x g).map ψ) := by
  classical
  have hPc : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) L)) (MvPowerSeries (Fin m) L) :=
    ArtinSoluble.CA.isAdicComplete_mvPowerSeries (Fin m)
  have hπl : IsLocalHom π := Function.Surjective.isLocalHom π hπ
  obtain ⟨hmul, hunr, hframe⟩ := uSol_alg L c hc S
  obtain ⟨hres, -, -⟩ := uSol_res L c hc S
  have hnt : Nontrivial (U c S) := inferInstance
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 hnt
  have hQ := (univ L c hc S hne).2.2 ⊥ bot_ne_top
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := fun a b h => by
    rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h; exact h
  have hxc : IsCont (U c S) (uSol c S).x := by
    have h0 := hQ.rep.cont
    have : Nontrivial (U c S ⧸ (⊥ : Ideal (U c S))) := Ideal.Quotient.nontrivial_iff.2 bot_ne_top
    have : IsLocalRing (U c S ⧸ (⊥ : Ideal (U c S))) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk ⊥) Ideal.Quotient.mk_surjective
    let e := RingEquiv.quotientBot (U c S)
    have : IsLocalHom (e : U c S ⧸ (⊥ : Ideal (U c S)) →+* U c S) :=
      Function.Surjective.isLocalHom _ e.surjective
    have h1 := ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isCont_map_local h0 (e : U c S ⧸ (⊥ : Ideal (U c S)) →+* U c S)
    refine h1.congr fun g => ?_
    ext i k
    simp [Sol.map, e]
  have hXr : ∀ g i k, (uSol c S).x g i k - (1 : Mat n (U c S)) i k ∈ maximalIdeal (U c S) := fun g i k => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← Matrix.sub_apply]; exact hres g i k
  have hNu : IsUnit (((n + 1 : ℕ)) : MvPowerSeries (Fin m) L) :=
    ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isUnit_natCast_of_p p (n + 1) Fact.out hN (ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.p_mem_max L m)
  obtain ⟨Fs, hF1, hFpt, hFc⟩ := ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.exists_scaled π hπ n hNu
  have hxpt : ∀ g, (Fs ((uSol c S).x g) (χ g)).map π = (uSol c S).x g ∧ (Fs ((uSol c S).x g) (χ g)).det = χ g :=
    fun g => hFpt _ _ (hχπ g) (hXr g)
  have hx : IsCont (MvPowerSeries (Fin m) L) fun g => Fs ((uSol c S).x g) (χ g) :=
    hFc (uSol c S).x χ hxc hχc hχπ hXr
  have hx1U : (uSol c S).x 1 = 1 := by
    have hd := ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.det_res _ (hXr 1)
    have hu : IsUnit ((uSol c S).x 1).det := by
      by_contra h'
      have h3 : ((uSol c S).x 1).det ∈ maximalIdeal (U c S) := h'
      have h2 := sub_mem h3 hd
      rw [sub_sub_cancel] at h2
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h2)
    have hsq : (uSol c S).x 1 * (uSol c S).x 1 = (uSol c S).x 1 := by rw [← hmul, one_mul]
    have h4 := congrArg (fun A => ((uSol c S).x 1)⁻¹ * A) hsq
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul] at h4
    exact h4
  have hχ1 : χ 1 = 1 := by
    have hu : IsUnit (χ 1) := by
      apply isUnit_of_map_unit π
      rw [hχπ, hx1U, Matrix.det_one]; exact isUnit_one
    exact hu.mul_left_cancel (by rw [mul_one, ← hχm, one_mul])
  have hoff : ∀ a b u, u ∈ inertiaOff F.G S.set → (uSol c S).x (a * u * b) = (uSol c S).x (a * b) ∧
      χ (a * u * b) = χ (a * b) := fun a b u hu => by
    refine ⟨?_, ?_⟩
    · rw [hmul, hmul, hmul, hunr u hu, mul_one]
    · rw [hχm, hχm, hχm, hχu u hu, mul_one]
  let σ : U c S → MvPowerSeries (Fin m) L := Function.surjInv hπ
  have hσ : ∀ a, π (σ a) = a := Function.surjInv_eq hπ
  have hη0 : ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, (uSol c S).η v i = 0 := fun v hv i => by
    have h5 := congrFun (hQ.η_zero v hv) i
    apply hinj
    simpa [Sol.map] using h5
  have hjac := ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.map_max_jacobson ((Ideal.Quotient.mk 𝔓).comp π) (Ideal.Quotient.mk_surjective.comp hπ)
  have hCl : IsLocalHom (MvPowerSeries.C (σ := Fin m) (R := L)) :=
    ⟨fun a h => by simpa using h.map (MvPowerSeries.constantCoeff (σ := Fin m) (R := L))⟩
  refine ⟨fun g => Fs ((uSol c S).x g) (χ g), fun v => (uSol c S).j v |>.map σ,
    fun v i => if v.1 ∈ S.primes then σ ((uSol c S).η v i) else 0,
    ⟨fun g => (hxpt g).1, fun v => ?_, fun v i => ?_, fun v hv => ?_, fun a b u hu => ?_, ?_, fun g hg => ?_⟩,
    fun g => (hxpt g).2, hx, ?_, fun v => ?_, fun B _ _ _ ψ hψ => ?_⟩
  · ext i k; simp [Matrix.map_apply, hσ]
  · by_cases hv : v.1 ∈ S.primes
    · simp [hv, hσ]
    · simp [hv, hη0 v hv i]
  · funext i; simp [hv]
  · show Fs _ _ = Fs _ _
    rw [(hoff a b u hu).1, (hoff a b u hu).2]
  · show Fs _ _ = 1
    rw [hx1U, hχ1, hF1]
  · show Fs _ _ = 1
    rw [hunr g hg, hχu g hg, hF1]
  · apply ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isCont_thru _ hjac _ ht
    · exact IsCont.sub (IsCont.mul (hx.comp continuous_fst) (hx.comp continuous_snd))
        (hx.comp continuous_mul)
    · intro gh i k
      rw [RingHom.mem_ker]
      have h6 : (liftProductDefect (fun g => Fs ((uSol c S).x g) (χ g)) gh.1 gh.2).map π = 0 := by
        show π.mapMatrix (_ * _ - _) = 0
        rw [map_sub, map_mul]
        simp only [RingHom.mapMatrix_apply, (hxpt _).1]
        rw [hmul, sub_self]
      have h7 := congrFun (congrFun h6 i) k
      simpa using h7
  · have hW : ∀ g : Dec v.1, wildFrameDefect (fun g => Fs ((uSol c S).x g) (χ g)) (fun v => (uSol c S).j v |>.map σ)
        (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g =
        Fs ((uSol c S).x ↑g) (χ ↑g) * ((uSol c S).j v).map σ - ((uSol c S).j v).map σ * (c v g).map MvPowerSeries.C := by
      intro g
      simp [wildFrameDefect, g.2, cmpMap]
    have hcv : IsCont (MvPowerSeries (Fin m) L) fun g : Dec v.1 => (c v g).map (MvPowerSeries.C (σ := Fin m) (R := L)) :=
      ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isCont_map_local (hc v).cont _
    have hcont : IsCont (MvPowerSeries (Fin m) L) fun g : Dec v.1 =>
        Fs ((uSol c S).x ↑g) (χ ↑g) * ((uSol c S).j v).map σ - ((uSol c S).j v).map σ * (c v g).map MvPowerSeries.C :=
      IsCont.sub (IsCont.mul (hx.comp continuous_subtype_val) (IsCont.const _)) (IsCont.mul (IsCont.const _) hcv)
    refine (ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isCont_thru _ hjac _ ht hcont ?_).congr fun g => ?_
    · intro g i k
      rw [RingHom.mem_ker]
      have h6 : (Fs ((uSol c S).x ↑g) (χ ↑g) * ((uSol c S).j v).map σ - ((uSol c S).j v).map σ *
          (c v g).map MvPowerSeries.C).map π = 0 := by
        have hjm : (((uSol c S).j v).map σ).map π = (uSol c S).j v := by ext i k; simp [hσ]
        have hcm : ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))).map π = (uSol c S).c v g := by
          ext i k; simp [hπC, uSol, solOf, cmpMap]
        show π.mapMatrix (_ * _ - _ * _) = 0
        rw [map_sub, map_mul, map_mul]
        simp only [RingHom.mapMatrix_apply, (hxpt _).1, hjm, hcm]
        rw [hframe, sub_self]
      have h7 := congrFun (congrFun h6 i) k
      simpa using h7
    · rw [hW]
  · have := hψ
    exact ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical.isCont_map_local hx (ψ : MvPowerSeries (Fin m) L →+* B)
end

end ArtinAllFieldsProofs.CorrectedLiftSolution
