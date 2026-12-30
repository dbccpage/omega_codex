import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CriticalValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DistinctLegs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaineExistence
namespace ArtinSoluble.L.BerkovichSpaces
open Loc Lift
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}

theorem exists_multivector (Λ : Legs F) (hp : p ≠ 2) : ∃ Fr : Blk.Frame K, IsFrame Λ Fr ∧ ∀ (N : ℕ) (𝒱 : Weight N), HasMultivector F 𝒱 Fr := by
  obtain ⟨Fr, hFr, apart⟩ := exists_frame_interpolates Λ hp
  refine ⟨Fr, hFr, fun N 𝒱 A _ _ _ _ _ _ _ _ _ η hη gen m hm β hβ => ?_⟩
  obtain rfl := hm.unique (isGreatest_high 𝒱)
  have : NeZero N := hm.1.choose.neZero
  have : NeZero F.a := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨𝔅⟩ := nonempty_farguesFontaineRing Λ
  obtain ⟨ε, u, a, hε, hΔ⟩ := exists_eps hη gen (π := .mk0 _ Λ.U.ne) Λ.U.lt Λ.U.max
  obtain ⟨D, hΔ⟩ : ∃ D : Lift.Data 𝔅 N, IsUnit (MonoidAlgebra.lift ℂ_[p] _ _ (torusPairCharacter₂ η) (Delta D.u D.L)) := by
    obtain ⟨L, hL, hY, hX⟩ := 𝔅.bruhat u
    exact ⟨⟨u, L, hY, fun h => hX _ h.1 h.2⟩, hΔ L hL⟩
  obtain ⟨J⟩ : Nonempty (Lift.Proj ε) := by
    have := FiniteDimensional.proper ℚ_[p] K
    exact Jacquet.nonempty_projector (K := K) Λ.U.ne Λ.U.lt Λ.U.max (fun k => (hε k).comp Units.val) fun k => (hε k).comp (·⁻¹.1)
  obtain ⟨c, hc⟩ := Multivectors.hasBasis_cong.mem_iff.1 J.level.mem_nhds_one
  obtain ⟨H, le, hH⟩ := Lift.exists_level F 𝒱 c
  have le : ∀ g ∈ H, g ∈ J.level.prod J.level := fun g m => ⟨hc (le g m).1, hc (le g m).2⟩
  obtain ⟨rels, hr⟩ := exists_rels F 𝒱 c
  obtain ⟨c₁, hb⟩ := 𝔅.exists_diag hε
  choose! b hb using hb
  obtain ⟨c₀, hκ⟩ := exists_kappa F 𝒱
  choose x hx using fun u : LegIndex F N → Kˣ => exists_hecke J H (Lift.inc (blockProd u, 1))
  choose T hT using fun u : LegIndex F N → Kˣ => Lift.exists_op F 𝒱 (∏ j, u j) ((vl true (blockProd u)⁻¹ * algHom (fun _ => high 𝒱) (∏ j, u j)) • x u)
  obtain ⟨n, pos, z, I, hz⟩ := apart N F.a (Multivectors.EndValuedBanachSpace F 𝒱) ε (high 𝒱) rels T (D.v 𝒱 J b)
    ⟨hε, D.v_bounded 𝒱 J hb hε, fun χ h h' σ u => (hr _ _).2 ((hH _ _).2 fun g m => D.v_fixed 𝒱 J b ⟨h, h'⟩ σ u g (le g m)),
      fun χ h h' σ u u' => by rw [hT, map_smul]; exact D.v_mul 𝒱 J b ⟨h, h'⟩ le σ u u' (hx u), fun χ h => D.v_swap 𝒱 J hb h⟩
    A β fun k u h => by rw [hβ, a k u h, Algebra.smul_def, map_mul, mul_comm]
  simp only [hr] at I hz
  have forms {χ : Chars Kˣ ℂ_[p]} {Z} (hZ : Z ∈ etaForms F 𝒱 η χ) (α) (h : Multivectors.Level χ c α) (u : LegIndex F N → Kˣ) :
      Z (Chars.poly (T u) χ α) = (∏ j, (Blk.twist (β j.1) (.id _) χ (u j) : A)) * Z α := by
    have e : vl true (blockProd u)⁻¹ • torusPairCharacter₂ η (blockProd u, 1) = ∏ j, (η j.1 (u j) : A) := by
      rw [torusPairCharacter_apply, inv_one, map_one, mul_one, bor_eq_smul_prod, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, Fintype.prod_prod_type]
      simp only [blockProd, map_prod, Units.coe_prod]
    rw [hT, map_smul, map_smul, map_smul, form_hecke hZ a J (hx u) ((hH _ _).1 h)]
    simp only [Blk.twist_apply, hβ, Algebra.smul_def, Finset.prod_mul_distrib, ← e, map_mul, map_prod, Units.coe_prod, ContinuousMonoidHom.id_toFun]
    ring
  refine ⟨c, fun χ Z => algebraMap ℂ_[p] A c₀ • z χ Z, ⟨fun χ h Z hZ y k i i' n e => ?_, fun χ h U hU m => ?_⟩, n, pos, fun s Φ hΦ => ?_⟩
  · rw [MultilinearMap.smul_apply, I.alt χ h Z (forms hZ) y k i i' n e, smul_zero]
  · obtain ⟨g, h1, h2, h3⟩ := I.hol χ h U hU m
    refine ⟨g, h1, h2, fun s hs => ?_⟩
    obtain ⟨l, r, t, h4, h5⟩ := h3 s hs
    refine ⟨l, fun k => algebraMap ℂ_[p] A c₀ * r k, t, h4, fun ψ m => ⟨(h5 ψ m).1, fun Z hZ => ?_⟩⟩
    rw [MultilinearMap.smul_apply, smul_comm, (h5 ψ m).2 Z (forms hZ)]
    simp only [smul_eq_mul, Finset.mul_sum, mul_assoc]
  · obtain ⟨κ, c', ne, hκ⟩ := hκ s
    obtain ⟨ζ, uζ, hζ⟩ := D.crit J hε a hΔ hb hκ hΦ
    refine ⟨ζ * algebraMap ℂ_[p] A c', fun h => (uζ h).mul (ne.isUnit.map _), fun χ h Z hZ => ?_⟩
    rw [hζ χ ⟨h.1, h.2⟩ Z hZ, hz χ ⟨h.1, (allPos_high ⟨h.1, h.2⟩).2, h.3⟩ Z (forms hZ), MultilinearMap.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, weightFactorial]
    ring
end ArtinSoluble.L.BerkovichSpaces
