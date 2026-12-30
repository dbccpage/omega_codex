import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.HeckeCoefficientBaseChange
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a
section
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)

theorem step1 (hAlg : Alg) (hR113 : SplitFrobeniusRootsExist) (hL : 𝓦.Laws) (hCong : 𝓦.Cong) (hEq : 𝔰.CharPolyConjugationIdentity)
    {w : Place p} {g : (𝓦.D 𝔰.i).GK} {α β : ZMod p → Hat (𝓦.ax 𝔰.i 𝔰.k).P} {l : ZMod p}
    {x : Hat (𝓦.ax 𝔰.i 𝔰.k).P} (hw : Spl (𝓦.D 𝔰.i) w) (hg : w.IsFrob (𝓦.D 𝔰.i).K g)
    (hR : Roots (𝓦.ax 𝔰.i 𝔰.k) w g α β) (hx : x * β l = α l) (hin : 𝔰.C.Inert w) :
    ∃ a0 : Hat 𝔰.a'.P, 𝔰.γh a0 = a0 ∧ (p : Hat (𝓦.ax 𝔰.i 𝔰.k).P) ^ 𝔰.n * 𝔰.bh a0 = x ^ p ^ 𝔰.n - 1 := by
  have hE := hL.ext 𝔰.h
  obtain ⟨fr, hrd⟩ := frob hE 𝔰.cuts hw hin hg
  set g' : (𝓦.D 𝔰.i').GK := ⟨(g : 𝔾 p) ^ p ^ 𝔰.n, fr.1⟩ with hg'
  obtain ⟨α', β', hR'⟩ := hR113 hAlg p (𝓦.D 𝔰.i) (𝓦.D 𝔰.i') (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i') (𝓦.Y 𝔰.i' 𝔰.k)
    (𝓦.ρ 𝔰.i' 𝔰.k) 𝔰.a' (hL.lev _ _) (hL.r01 _ _) w hw g' fr
  have hcong := hCong 𝔰.i' 𝔰.k (𝓦.D 𝔰.i) 𝔰.a' w hw g' fr α' β' hR' 𝔰.n (pow_dvd_norm_sub_one hw g.2 fr)

  obtain ⟨hlA, hdA, hinjA, huA, -⟩ := hatFacts hAlg (𝓦.Y 𝔰.i 𝔰.k) (𝓦.ax 𝔰.i 𝔰.k).P (prime_mem_axisPrime _)
  obtain ⟨hlA', hdA', hinjA', huA', -⟩ := hatFacts hAlg (𝓦.Y 𝔰.i' 𝔰.k) 𝔰.a'.P (prime_mem_axisPrime _)
  have hcz := charZeroK 𝔰 hAlg
  have hnp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Fintype.card (Fin p) = Fintype.card (ZMod p) := by simp [ZMod.card]
  have hfpos : 0 < p ^ 𝔰.n := pow_pos (Fact.out : p.Prime).pos _
  have hbh : (𝔰.Φ.e.comp (toHat _)).comp (𝓦.bc 𝔰.h 𝔰.k).b = (𝔰.Φ.e.comp 𝔰.bh).comp (toHat _) := by
    ext t; simp [𝔰.hbh.2]
  have mprod : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (a : ZMod p → R),
      (∏ i, (1 - C (a i) * X)).map φ = ∏ i, (1 - C (φ (a i)) * X) := by
    intro R S _ _ φ a; simp [Polynomial.map_prod]
  have hne : ∀ (a : ZMod p → Hat (𝓦.ax 𝔰.i 𝔰.k).P), (∀ i, IsUnit (a i)) → ∀ i, 𝔰.Φ.e (a i) ≠ 0 :=
    fun a ha i => ((ha i).map 𝔰.Φ.e).ne_zero
  have hinj : ∀ (a : ZMod p → Hat (𝓦.ax 𝔰.i 𝔰.k).P), (∀ i j, i ≠ j → IsUnit (a i - a j)) →
      Function.Injective fun i => 𝔰.Φ.e (a i) := by
    intro a ha i j e
    by_contra hij
    have := (ha i j hij).ne_zero
    exact this (sub_eq_zero.2 (𝔰.Φ.inj e))
  obtain ⟨γ0, h1, h2⟩ := (𝓦.bc 𝔰.h 𝔰.k).pow w hw.1 (by rw [hL.lev]; exact fun h => h)
    (by rw [hL.lev]; exact fun h => h) (p ^ 𝔰.n) hrd 𝔰.Φ.𝕂 𝔰.Φ.eT
  have hH : ((𝓦.Y 𝔰.i 𝔰.k).H w).map 𝔰.Φ.eT = ∏ i, (1 - C (𝔰.Φ.e (α i)) * X) := by
    rw [Frame.eT, ← Polynomial.map_map, hR.H, mprod]
  have hpow := prod_pow_of_prod (h1.symm.trans hH) (hinj α fun i j h => (hR.dist i j h).1)
    (hne α fun i => (hR.unit i).1) hcard (p ^ 𝔰.n)
  have hH' : ∏ i, (1 - C ((𝔰.Φ.e.comp 𝔰.bh) (α' i)) * X) =
      (((𝓦.Y 𝔰.i' 𝔰.k).H w).map (𝓦.bc 𝔰.h 𝔰.k).b).map 𝔰.Φ.eT := by
    rw [← mprod, ← hR'.H, Polynomial.map_map, Polynomial.map_map, Frame.eT, hbh]
  obtain ⟨m, hm⟩ := root_of_prod (hH'.trans (h2.trans hpow)) l (pow_ne_zero _ (hne α (fun i => (hR.unit i).1) l))
  have hm2 : 𝔰.bh (α' m) = α l ^ p ^ 𝔰.n := 𝔰.Φ.inj (by rw [map_pow]; exact hm)
  have hP : ((𝓦.ρ 𝔰.i 𝔰.k).poly g).map 𝔰.Φ.eT = ∏ i, (1 - C (𝔰.Φ.e (β i)) * X) := by
    rw [Frame.eT, ← Polynomial.map_map, hR.P, mprod]
  have hdp := det_pow (𝓦.ρ 𝔰.i 𝔰.k) 𝔰.Φ.eT g (fun i => 𝔰.Φ.e (β i)) hP (p ^ 𝔰.n) hfpos
  have hrho := hL.rho 𝔰.h 𝔰.k g' (g ^ p ^ 𝔰.n) (by simp [g'])
  have hP' : ∏ i, (1 - C ((𝔰.Φ.e.comp 𝔰.bh) (β' i)) * X) =
      ((𝓦.ρ 𝔰.i 𝔰.k).poly (g ^ p ^ 𝔰.n)).map 𝔰.Φ.eT := by
    rw [← mprod, ← hR'.P, ← hrho, Polynomial.map_map, Polynomial.map_map, Frame.eT, hbh]
  obtain ⟨m', hm'⟩ := root_of_prod (hP'.trans hdp) l (pow_ne_zero _ (hne β (fun i => (hR.unit i).2) l))
  have hm2' : 𝔰.bh (β' m') = β l ^ p ^ 𝔰.n := 𝔰.Φ.inj (by rw [map_pow]; exact hm')

  have hmm : m = m' := by
    by_contra hne'
    have n1 : ¬ IsUnit (α' m - β' m) := hR'.cong m
    have n2 : ¬ IsUnit (α' m - β' m') := by
      intro h
      have h' := h.map 𝔰.bh
      rw [map_sub, hm2, hm2'] at h'
      exact hR.cong l (isUnit_of_dvd_unit (sub_dvd_pow_sub_pow _ _ _) h')
    have u := (hR'.dist m m' hne').2
    have e : β' m - β' m' = (α' m - β' m') - (α' m - β' m) := by ring
    rw [e] at u
    exact nonunit_sub n2 n1 u
  subst hmm
  have hfix : ∀ (a : ZMod p → Hat 𝔰.a'.P) (q : (𝓦.Y 𝔰.i' 𝔰.k).T[X]), q.map (toHat _) = ∏ i, (1 - C (a i) * X) →
      q.map 𝔰.γ.toRingHom = q → IsUnit (a m) → (∀ i j, i ≠ j → IsUnit (a i - a j)) → 𝔰.γh (a m) = a m := by
    intro a q hq hγq hu hd
    refine fixed_root 𝔰.γh a ?_ m hu fun i hi => ?_
    · rw [← mprod, ← hq, Polynomial.map_map]
      have : 𝔰.γh.comp (toHat 𝔰.a'.P) = (toHat 𝔰.a'.P).comp 𝔰.γ.toRingHom := RingHom.ext fun t => 𝔰.hγ.2 t
      rw [this, ← Polynomial.map_map, hγq]
    · have e : a m - 𝔰.γh (a i) = (a m - a i) - (𝔰.γh (a i) - a i) := by ring
      rw [e]
      exact unit_sub (hd m i hi.symm) (not_isUnit_gammaHat_sub_self 𝔰 hAlg hlA' (a i))
  obtain ⟨hh, hhK, hτw⟩ := exists_smul_eq_of_inert hE 𝔰.cuts hw hin 𝔰.τ.2
  have hnw := not_mem_badPlaces_of_split hE hw
  have hαf : 𝔰.γh (α' m) = α' m := by
    refine hfix α' _ hR'.H ?_ (hR'.unit m).1 fun i j h => (hR'.dist i j h).1
    rw [𝔰.gam.H w hnw, hτw, (𝓦.Y 𝔰.i' 𝔰.k).H_smul w (by rw [hL.lev]; simpa using hnw) hh hhK]
  have hβf : 𝔰.γh (β' m) = β' m := by
    refine hfix β' _ hR'.P ?_ (hR'.unit m).2 fun i j h => (hR'.dist i j h).2
    obtain ⟨h0, h0K, ι, hι, e, hn⟩ := conjFrob hE 𝔰.cuts hw hin 𝔰.τ.2 fr
    have hg'' : (𝔰.τ : 𝔾 p) * g' * (𝔰.τ : 𝔾 p)⁻¹ ∈ (𝓦.D 𝔰.i').K := (conj_mem_K_extension_iff hE 𝔰.cuts 𝔰.τ.2 _).2 g'.2
    rw [hEq g' ⟨_, hg''⟩ rfl]
    have e2 : (⟨_, hg''⟩ : (𝓦.D 𝔰.i').GK) = (⟨h0, h0K⟩ * g' * ⟨h0, h0K⟩⁻¹) * ⟨ι, hι.2⟩ := Subtype.ext e
    rw [e2, (hL.r01 _ _).rho.lev _ _ (mem_levelKer _ hn hι), ArtinSoluble.Det.poly_conj]

  obtain ⟨c, hc⟩ := hcong m
  obtain ⟨u, hu⟩ := (hR'.unit m).2
  have hcz' : CharZero (Hat 𝔰.a'.P) := charZero_of_injective_ringHom
    (f := ((toHat 𝔰.a'.P).comp (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) _)).comp MvPowerSeries.C)
    ((hinjA'.comp (𝓦.Y 𝔰.i' 𝔰.k).cover.2.2.2.2).comp MvPowerSeries.C_injective)
  have hp0 : ((p : Hat 𝔰.a'.P) ^ 𝔰.n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hcf : 𝔰.γh c = c := by
    refine mul_left_cancel₀ hp0 ?_
    have := congrArg 𝔰.γh hc
    rw [map_sub, hαf, hβf, map_mul, map_pow, map_natCast] at this
    rw [← this, hc]
  have huf : 𝔰.γh (↑u⁻¹ : Hat 𝔰.a'.P) = ↑u⁻¹ := by
    have h1 : 𝔰.γh (↑u : Hat 𝔰.a'.P) = ↑u := by rw [hu]; exact hβf
    calc 𝔰.γh (↑u⁻¹ : Hat 𝔰.a'.P) = 𝔰.γh ↑u⁻¹ * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = 𝔰.γh (↑u⁻¹ * ↑u) * ↑u⁻¹ := by rw [map_mul, h1]; ring
      _ = ↑u⁻¹ := by rw [Units.inv_mul, map_one, one_mul]
  refine ⟨c * ↑u⁻¹, by rw [map_mul, hcf, huf], ?_⟩
  have hb : 𝔰.bh ↑u * 𝔰.bh ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [hu, hm2'] at hb
  have h3 : (p : Hat (𝓦.ax 𝔰.i 𝔰.k).P) ^ 𝔰.n * 𝔰.bh c = α l ^ p ^ 𝔰.n - β l ^ p ^ 𝔰.n := by
    have := congrArg 𝔰.bh hc
    rw [map_sub, hm2, hm2', map_mul, map_pow, map_natCast] at this
    exact this.symm
  have hxa : α l ^ p ^ 𝔰.n = x ^ p ^ 𝔰.n * β l ^ p ^ 𝔰.n := by rw [← hx, mul_pow]
  rw [map_mul, ← mul_assoc, h3, hxa]
  linear_combination (x ^ p ^ 𝔰.n - 1) * hb
end
end ArtinGaloisProofs.r15_1a
