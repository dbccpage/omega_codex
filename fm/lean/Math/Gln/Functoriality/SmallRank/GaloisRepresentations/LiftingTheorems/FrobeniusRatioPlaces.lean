import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace AuxiliaryPlaceCoefficients
open PolarisedDeformation
open PolarisedDeformation.th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem exists_large_coefficientField_of_split {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R' ∅) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P)
    (hsp : ∀ P ∈ T, Spl K P) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Res (kp K) K T E (red R') ∧
      (Big K (red R') → IsAdequateWithEigenvalues K E (red R')) ∧ ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := sm_red_of_isRep rep
  have img := fin_img fdK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E, le, fE, lar, sub⟩ := exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => RingHom.mem_range.2 (sub h)
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩)
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩)
  refine ⟨E, le, fE, ⟨hk.fd.1, hk.odd, fE, hT, hne, hO, hsp, ⟨hom, sm, ent⟩, pol_red E hk.pol,
    fun P hP hOut _ g hg => ?_, hk.irr⟩,
    fun hB => ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩))⟩
  have := hk.unr P hP (by simp) (hO P hP hOut) g hg
  simp [red, this]

theorem ex_place (K : Fld) [NumberField K] (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ (l : Zb) ∉ P ∧ Spl K P := by
  obtain ⟨P, m, o, d⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place K (Finset.filter Nat.Prime (insert l B))
    (fun p hp => (Finset.mem_filter.1 hp).2)
  refine ⟨P, m, fun p hp pp => o p (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hp, pp⟩),
    o l (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, Fact.out⟩), fun g hg => d hg.1⟩

lemma ex_prime {P : Ideal Zb} (h : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P :=
  have := h; CharactersWithLocalConditions.exists_prime_under P

lemma dv3 {K : Fld} [NumberField K] {P₃ : Ideal Zb} (fd : Fd K) (m : P₃.IsMaximal) (s : Spl K P₃) (n : (l : Zb) ∉ P₃) :
    IsSplitPlaceSetAwayFromEll l K {P | Same (kp K) P₃ P} := by
  obtain ⟨p, hp, hm⟩ := ex_prime m
  refine ⟨?_, ?_, ?_, ⟨{p}, ?_⟩, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact WeilDeligneTheory.A.max_smul m _
  · rintro _ ⟨g, hg, rfl⟩
    exact PolarisedDeformation.kb.split_smul_of_mem_gal_maximalReal fd hg s
  · intro P h hl
    exact n (Same.nat h.symm hl)
  · intro P h ho
    exact ho p (by simp) hp (Same.nat h hm)
  · intro P h g hg
    exact h.trans ⟨g, hg, rfl⟩

lemma root_mem {S : Multiset ℂ} {c z : ℂ} (h : ((S.map fun α => X - C (c * α)).prod).IsRoot z) :
    ∃ α ∈ S, z = c * α := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at h
  simp only [Multiset.mem_map] at h
  obtain ⟨_, ⟨α, hα, rfl⟩, e⟩ := h
  exact ⟨α, hα, by simpa [sub_eq_zero] using e⟩

theorem noRatio (hE : BaseChangeAndInduction.LocalExponentBounds) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin a)}
    {R : Rep a (Ol l)} (ha : 0 < a) (u : π.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (hs : Sph π P)
    (f : UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf a) P hP)) {φ : G} (hφ : IsFrob K P φ) (α β : Ql l)
    (hα : (gen R φ⁻¹).val.charpoly.IsRoot α) (hβ : (gen R φ⁻¹).val.charpoly.IsRoot β) :
    α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
  intro e
  obtain ⟨_, sp⟩ := hs
  obtain ⟨-, fr⟩ := f
  have c := fr φ hφ
  have r1 : ((gen R φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι α) := hα.map
  have r2 : ((gen R φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι β) := hβ.map
  rw [c] at r1 r2
  obtain ⟨x, hx, ex⟩ := root_mem r1
  obtain ⟨y, hy, ey⟩ := root_mem r2
  have bd := ((hE K a π (pt K P hP).v ha u).1 sp).1
  obtain ⟨x1, -⟩ := bd x hx
  obtain ⟨-, y2⟩ := bd y hy
  have hN : SymplecticTransfer.qv (pt K P hP).v = ((GaloisComparison.qq K P : ℕ) : ℝ) := by
    have hc := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP)
    exact_mod_cast hc.symm
  replace x1 : ‖x‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) := lt_of_lt_of_eq x1 hN
  replace y2 : ‖y⁻¹‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) := lt_of_lt_of_eq y2 hN
  have Npos : (0 : ℝ) < (GaloisComparison.qq K P : ℕ) := lt_of_le_of_lt (by positivity) x1
  have q0 : ((GaloisComparison.qq K P : ℕ) : ℂ) ≠ 0 := by
    have : GaloisComparison.qq K P ≠ 0 := by intro h; simp [h] at Npos
    exact_mod_cast this
  have hc : ((GaloisComparison.qq K P : ℕ) : ℂ) ^ hf a ≠ 0 := zpow_ne_zero _ q0
  have e2 : ι α = ((GaloisComparison.qq K P : ℕ) : ℂ) * ι β := by
    rw [e, map_mul, map_natCast]; rfl
  have hxy : x = ((GaloisComparison.qq K P : ℕ) : ℂ) * y := by
    apply mul_left_cancel₀ hc
    rw [← ex, e2, ey]; ring
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff _).2 (Units.isUnit _) (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hβ)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hβ0 (by simpa using ey)
  have n1 : ‖x‖ * ‖y⁻¹‖ = ((GaloisComparison.qq K P : ℕ) : ℝ) := by
    rw [hxy, norm_mul, Complex.norm_natCast, norm_inv, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), mul_one]
  have n2 : ‖x‖ ^ 2 * ‖y⁻¹‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) * ((GaloisComparison.qq K P : ℕ) : ℝ) :=
    mul_lt_mul'' x1 y2 (by positivity) (by positivity)
  rw [← mul_pow, n1] at n2
  nlinarith

end AuxiliaryPlaceCoefficients
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace AuxiliaryPlaceCoefficients
open PolarisedDeformation
open PolarisedDeformation.th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem loc3 (hSm : T.SmoothUnramifiedPoint) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld}
    (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {ρb : Rep a (kl l)} (ov : Over E (loc K P) ρb) (ur : Unram K P ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (I : Ideal Rv.R), IsUniv E (loc K P) ρb Rv ρv ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ (a ^ 2 : ℕ) ∧ IsGeometricallyIrreducibleSet Rv (V Rv I) ∧
      ∀ (y : Pt Rv) (σ : Rep a (Ol l)), IsPt (loc K P) ρv (y : Rv.R →+* Ql l) σ → Unram K P σ → y ∈ V Rv I ∧
        ∀ φ, IsFrob K P φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α → (gen σ φ⁻¹).val.charpoly.IsRoot β →
          α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β) → ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → y ∈ V Rv 𝔭 → I ≤ 𝔭 := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨I, k, g, w⟩ := hSm l a E K P ρb Rv ρv ⟨fK, hP, hl⟩ fE u ur
  exact ⟨Rv, ρv, I, u, k, g, w⟩

theorem core0 (hPA : GaloisPatchingTheorem) (hSY : SystemSmallAuxiliaryLevel) (hSV : T.SuppV) (hSm : T.SmoothUnramifiedPoint) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hE : BaseChangeAndInduction.LocalExponentBounds)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R' ∅) (hb : IsDefiniteUnitaryBaseField l a K) (hB : Big K (red R')) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P)) (R₀ : Rep a (Ol l)) :
    (∀ P ∈ T, (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
    (R₀ ∈ Lifts (Gal K) (red R') → Pol (kp K) K (eps l) (gen R₀) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R₀) →
      (∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R₀ R') →
      ∃ π, Out ι π' π R₀ ∅ {P | Same (kp K) P₃ P} ∅) := by
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have ha : 0 < a := by have := hk.one; omega
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with rfl | h
    exacts [s3, hk.ell P (hTm P hP).1 h]
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hC P hP).1 h).2
  have unrR' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R' :=
    fun P hP hl => hk.unr P hP (by simp) hl
  have hnr : ∀ P ∈ T, (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ α β, (gen R' φ⁻¹).val.charpoly.IsRoot α →
      (gen R' φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
    intro P hP hl φ hφ α β h1 h2
    obtain rfl := (hTm P hP).2.resolve_right hl
    exact noRatio hE ha hk.w0.1.1 m3 (hk.sph P (by assumption) (by simp)) f3 hφ α β h1 h2
  obtain ⟨E₀, f₀, hE₀⟩ := hSY l a K ι π' R' P₃ T hk hb m3 s3 n3 hC
  obtain ⟨E, le, fE, hres, hadq, lar⟩ := exists_large_coefficientField_of_split hk hT hO hsp ⟨P₃, h3⟩ E₀ f₀
  have hadq := hadq hB
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, hout⟩ := hE₀ E le hres
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → TameTaylorWilesSystems.Box a (a - 1) K P.1 σ) J ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → Box Rv J I e ∧ IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 (eta l a)) I ∧
        ∀ y ∈ V Rv I, IsGeometricallyIrreducibleSet Rv (Comp Rv I y)) ∧
      ((l : Zb) ∉ P.1 → IsGeometricallyIrreducibleSet Rv (V Rv I) ∧
        ∀ (y : Pt Rv) (σ : Rep a (Ol l)), IsPt (loc K P.1) ρv (y : Rv.R →+* Ql l) σ → Unram K P.1 σ →
          y ∈ V Rv I ∧ ∀ φ, IsFrob K P.1 φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α →
            (gen σ φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P.1 : Ql l) * β) →
            ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → y ∈ V Rv 𝔭 → I ≤ 𝔭) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, J, I, u, cu, bx, kd, q, gi⟩ :=
        localDeformation_at_ell hBR hBE hDL (fun _ _ _ _ _ s q => th2.compIrr s.at' s.fd s.univ q) fE fdK (hTm P hP).1 hl
          (lar P hP hl) ov
      exact ⟨Rv, ρv, J, I, _, u, cu, kd, by simp [hl], fun _ => ⟨bx, q, gi⟩, fun h => (h hl).elim⟩
    · have ur : Unram K P (red R') := fun g hg => by
        have := unrR' P (hTm P hP).1 hl g hg
        simp [red, this]
      obtain ⟨Rv, ρv, I, u, kd, gi, w⟩ := loc3 hSm fE fdK (hTm P hP).1 hl ov ur
      exact ⟨Rv, ρv, ⊥, I, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, kd,
        by simp [hl], fun h => (hl h).elim, fun _ => ⟨gi, w⟩⟩
  choose Rv ρv J I e hu hcu hkd he hLl hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hT (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, hk.pol,
      fun P hP hO' _ g hg => hk.unr P hP (by simp) ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have SL := hSV l E T Rv g R f x h d φ (ψ ()) J I e y' fE hcop (hmod ()).1 hsum (hmod ()).2 yV
    (fun v 𝔭 hp hJ hl hy => by
      by_cases h' : (l : Zb) ∈ v.1
      · exact (hLl v h').1 𝔭 hp hJ hl
      · have := (hTm _ v.2).1
        obtain ⟨φ', hφ'⟩ := exists_frob K v.1
        exact Or.inl (((hD v h').2 _ R' (py' v) (unrR' _ this h')).2 φ' hφ' (hnr _ v.2 h' φ' hφ') 𝔭 hp hy))
    hkd
  have c1 := SL.1
  have cl1 : ∀ P : T, (l : Zb) ∈ P.1 →
      PadicHodge.D.cris a l K P.1 R' ∧ PadicHodge.D.dR a l K P.1 R' (eta l a) := fun P hl =>
    let s := (((hLl P hl).2.1).pts (y'.comp (f P)) R' (py' P)).1 (c1 P); ⟨s.2, s.1⟩
  refine ⟨fun P hP hl => cl1 ⟨P, hP⟩ hl, fun hL polarization_condition hunr hsim => ?_⟩
  have gR : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R₀ :=
    ⟨hL, polarization_condition, fun P hP hO' _ g hg => hunr P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y, py, ey⟩ := hpts R₀ gR
  have yV' : y ∈ V R (RingHom.ker (ψ ())) := SL.2 y fun P => by
    by_cases hl : (l : Zb) ∈ P.1
    · exact ⟨(hLl P hl).2.2 _ (c1 P), compL ⟨fdK, (hTm _ P.2).1, hl⟩ fE (hu P) (hLl P hl).2.1
        ⟨hL.1.mono loc_le, fun g hg => hL.2 g (loc_le hg)⟩
        ⟨hk.att.1.mono loc_le, fun _ _ => rfl⟩ (py P) (py' P) (cl1 P hl).1 (cl1 P hl).2
        (hsim P.1 P.2 hl)⟩
    · obtain ⟨gi, w⟩ := hD P hl
      have eq : Comp _ (I P) (y'.comp (f P)) = V _ (I P) := Set.Subset.antisymm
        (fun z ⟨Z, zI, _, _, hz⟩ => zI hz) (fun z hz => ⟨V _ (I P), subset_rfl, gi, c1 P, hz⟩)
      rw [eq]
      exact ⟨gi, (w _ R₀ (py P) (hunr _ (hTm _ P.2).1 hl)).1⟩
  obtain ⟨z, hz⟩ := (ey ()).1 yV'
  obtain ⟨π, o1, o2, o3, o4⟩ := hout z
  exact ⟨π, o1, o2.iso hL.1 hz.symm, o3, o4⟩

end AuxiliaryPlaceCoefficients
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace AuxiliaryPlaceCoefficients
open PolarisedDeformation
open PolarisedDeformation.th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem exists_automorphic_of_target_at_place (hPA : GaloisPatchingTheorem) (hSY : SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hE : BaseChangeAndInduction.LocalExponentBounds)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R' ∅) (hb : IsDefiniteUnitaryBaseField l a K) (hB : Big K (red R')) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P)) (R : Rep a (Ol l))
    (hR : Tgt K R R' ∅) (hsim : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R R') :
    ∃ π, Out ι π' π R ∅ {P | Same (kp K) P₃ P} ∅ := by
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  obtain ⟨Xb, hXb⟩ := hR.iso
  obtain ⟨X, hX⟩ := gl_lift Xb
  have hL : cj X R ∈ Lifts (Gal K) (red R') := ⟨isRep_conjRep₂ hR.rep X, fun g hg => by
    rw [red_conjRep₂, hX, hXb g hg]; rfl⟩
  have polarization_condition : Pol (kp K) K (eps l) (gen (cj X R)) := fun s hs hsL g hg => by
    rw [trace_gen_conjRep, trace_gen_conjRep]; exact hR.pol s hs hsL g hg
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (cj X R) :=
    fun P hP hl g hg => by simp [cj, hR.unr P hP (by simp) hl g hg]
  have hsim' : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P (cj X R) R' := fun P hP hl =>
    BreuilKisin.deformationRing_hypotheses_holds.res fdK le_rfl ((iso_conjRep₂ X R).mono loc_le) (Iso.refl _ _) (hsim P hP hl)
  obtain ⟨π, o1, o2, o3, o4⟩ := (core0 hPA hSY hSV hSm hBR hBE hDL hE hk hb hB m3 s3 n3 f3 hT hC h3 hTm
    (cj X R)).2 hL polarization_condition hunr hsim'
  exact ⟨π, o1, o2.iso hR.rep (iso_conjRep₂ X R).gen.symm, o3, o4⟩

lemma exists_place_representatives {K : Fld} [NumberField K] (fd : Fd K) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal) (s3 : Spl K P₃)
    (n3 : (l : Zb) ∉ P₃) (T₀ : Finset (Ideal Zb)) (h₀ : ∀ P ∈ T₀, P.IsMaximal ∧ (l : Zb) ∈ P)
    (hT₀ : ∀ P ∈ T₀, ∀ P' ∈ T₀, Same (kp K) P P' → P = P') :
    ∃ T : Finset (Ideal Zb), T₀ ⊆ T ∧ P₃ ∈ T ∧ GreenbergWilesCohomology.Reps (kp K) T ∧ Cov l K T {P | Same (kp K) P₃ P} ∧
      ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P) := by
  obtain ⟨T, hs, hT, hC, hm⟩ := exists_representatives_cover_ell (l := l) fd.1.fd (dv3 fd m3 s3 n3) (insert P₃ T₀)
    (fun P h => by
      rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨m3, Or.inl (Same.refl _ _)⟩
      · exact ⟨(h₀ P h).1, Or.inr (h₀ P h).2⟩)
    (fun P h P' h' s => by
      rcases Finset.mem_insert.1 h with rfl | h1 <;> rcases Finset.mem_insert.1 h' with rfl | h2
      · rfl
      · exact (n3 (Same.nat s.symm (h₀ P' h2).2)).elim
      · exact (n3 (Same.nat s (h₀ P h1).2)).elim
      · exact hT₀ P h1 P' h2 s)
  refine ⟨T, (Finset.subset_insert _ _).trans hs, hs (Finset.mem_insert_self _ _), hT, hC,
    fun P hP => ⟨(hm P hP).1, ?_⟩⟩
  rcases (hm P hP).2 with h | h
  · exact Or.inl (hT.2 P hP P₃ (hs (Finset.mem_insert_self _ _)) (Same.symm h))
  · exact Or.inr h

end AuxiliaryPlaceCoefficients

open PolarisedDeformation PolarisedDeformation.th2 AuxiliaryPlaceCoefficients in
theorem minimalLiftingOddRank_of (hPA : PolarisedDeformation.GaloisPatchingTheorem) (hSY : AutomorphyLifting.SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hCI : PolarisedDeformation.C.CopIrr)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hAt : PolarisedDeformation.K.At) (hE : BaseChangeAndInduction.LocalExponentBounds)
    (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.MinimalLiftingOddRank := by
  clear hCI hG
  intro l a _ K _ ι π' R' T₁ hk hb hB hR1 hl1 hc1
  have ha : 0 < a := by have := hk.one; omega
  obtain ⟨-, B, hAtt⟩ := hk.att
  obtain ⟨P₃, m3, o3, n3, s3⟩ := ex_place (l := l) K B
  obtain ⟨p, pp, hp3⟩ := ex_prime m3
  obtain ⟨P₄, m4, o4, n4, s4⟩ := ex_place (l := l) K (insert p B)
  have f3 := (hAtt P₃ m3 o3).2
  have f4 := (hAtt P₄ m4 fun q hq => o4 q (Finset.mem_insert_of_mem hq)).2
  have far : ∀ P, Same (kp K) P₃ P → Same (kp K) P₄ P → False := fun P h h' =>
    o4 p (Finset.mem_insert_self _ _) pp (Same.nat (Same.symm h') (Same.nat h hp3))
  refine ⟨fun P hP hl => ?_, fun R hR hsim => ?_⟩
  · obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives hk.fd m3 s3 n3 {P}
      (fun P' h => by rw [Finset.mem_singleton.1 h]; exact ⟨hP, hl⟩)
      (fun P₁ h₁ P₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])
    exact (core0 hPA hSY hSV hSm hBR hBE hDL hE hk hb hB m3 s3 n3 f3 hT hC h3 hTm R').1 P
      (hs (Finset.mem_singleton_self P)) hl
  · have key : ∀ {Q : Ideal Zb} (mQ : Q.IsMaximal), Spl K Q → (l : Zb) ∉ Q →
        UnramifiedWithFrobeniusCharpoly ι K Q R' (hp π' (hf a) Q mQ) → ∃ π, Out ι π' π R ∅ {P | Same (kp K) Q P} ∅ := by
      intro Q mQ sQ nQ fQ
      obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives hk.fd mQ sQ nQ T₁
        (fun P hP => ⟨hR1.1 P hP, hl1 P hP⟩) hR1.2
      exact exists_automorphic_of_target_at_place hPA hSY hSV hSm hBR hBE hDL hE hk hb hB mQ sQ nQ fQ hT hC h3 hTm R hR
        fun P hP hl => by
          obtain ⟨P', hP', s⟩ := hc1 P (hTm P hP).1 hl
          rw [← hT.2 P' (hs hP') P hP s]; exact hsim P' hP'
    obtain ⟨π₁, w₁, a₁, p₁, -⟩ := key m3 s3 n3 f3
    obtain ⟨π₂, w₂, a₂, p₂, -⟩ := key m4 s4 n4 f4
    have e : π₂ = π₁ := (hAt l a K ι π₁ (hf a) R ha w₁.1.1 a₁).2.2.2.2.2.1 π₂ w₂.1.1 a₂
    subst e
    refine ⟨π₂, w₁, a₁, fun P hP _ _ => ?_, fun P h => (Set.notMem_empty P h).elim⟩
    by_cases h : Same (kp K) P₃ P
    · exact p₂ P hP (by simp) fun h' => far P h h'
    · exact p₁ P hP (by simp) h
end AutomorphyLifting

end
end
