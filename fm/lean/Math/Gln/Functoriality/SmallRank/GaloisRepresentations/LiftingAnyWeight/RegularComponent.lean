import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CoefficientField
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.FrobeniusRatioPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LocalData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace RegularityFromDimension
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients AutomorphyLifting.E.LiftingCoefficientField
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem two_half (a : ℕ) : 2 * (a * (a - 1) / 2) + a = a ^ 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self a
  rw [hk]
  have : a * (a - 1) + a = a ^ 2 := by
    cases a with
    | zero => simp
    | succ n => simp; ring
  omega

theorem inv_card {M : Multiset ℤ} (h : M.card = a) :
    PerfectRingCohomology.inv M ≤ a * (a - 1) / 2 ∧ (a * (a - 1) / 2 ≤ PerfectRingCohomology.inv M → M.Nodup) := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep M
  have hL : L.length = a := by simpa using h
  subst hL
  have e : ((L : Multiset ℤ)) = Finset.univ.val.map L.get := by
    rw [Fin.univ_val_map, List.ofFn_get]
  obtain ⟨h1, h2⟩ := PerfectRingCohomology.CrystallineLiftingDimension.inv_le L.get
  rw [Fintype.card_fin] at h1 h2
  have t := two_half L.length
  change PerfectRingCohomology.inv (L : Multiset ℤ) ≤ _ ∧ (_ ≤ PerfectRingCohomology.inv (L : Multiset ℤ) → (L : Multiset ℤ).Nodup)
  rw [← e] at h1 h2 
  refine ⟨by omega, fun c => Multiset.coe_nodup.2 (List.nodup_iff_injective_get.2 (h2.1 (by omega)))⟩

theorem regular_of_deRham_of_full_dimension {K : Fld} {P : Ideal Zb} (t : At l K P) {σ : Rep a (Ol l)} {h : HodgeTateWeightFamily l}
    (r : IsRep (loc K P) σ) (d : PadicHodge.D.dR a l K P σ h)
    (hd : a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) ≤ PerfectRingCohomology.dm a K P h) : Regular a P h := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have fin := TotallyRealModularity.FontaineLaffaille.c.emb_fin (l := l) t.1 P
  unfold PerfectRingCohomology.dm PerfectRingCohomology.deg at hd
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card _ fin] at hd
  have spec : ∀ τ ∈ fin.toFinset, Induces (PerfectRingCohomology.ext K P τ) P ∧ ∀ x : K, PerfectRingCohomology.ext K P τ x = τ x := fun τ hτ => by
    obtain ⟨j, hj⟩ := (Set.Finite.mem_toFinset fin).1 hτ
    exact Classical.epsilon_spec (p := fun j : Qb →+* Ql l => Induces j P ∧ ∀ x : K, j x = τ x) ⟨j, hj⟩
  have ub : ∀ τ ∈ fin.toFinset, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext K P τ)) ≤ a * (a - 1) / 2 := fun τ hτ =>
    (inv_card (PolarisedDeformation.kf.card_clause d _ (spec τ hτ).1)).1
  intro j hj
  refine ⟨by_contra fun c => ?_, PolarisedDeformation.kf.card_clause d j hj⟩
  let τ : K →+* Ql l := j.comp (algebraMap K Qb)
  have hτ : τ ∈ fin.toFinset := (Set.Finite.mem_toFinset fin).2 ⟨j, hj, fun _ => rfl⟩
  have e : h j = h (PerfectRingCohomology.ext K P τ) := Q.L.dep a l K P σ h t r d j _ hj (spec τ hτ).1
    fun x hx => ((spec τ hτ).2 ⟨x, hx⟩).symm
  have lt : PerfectRingCohomology.inv (h (PerfectRingCohomology.ext K P τ)) < a * (a - 1) / 2 := by
    refine lt_of_not_ge fun g => c ?_
    rw [e]
    exact (inv_card (PolarisedDeformation.kf.card_clause d _ (spec τ hτ).1)).2 g
  have := Finset.sum_lt_sum ub ⟨τ, hτ, lt⟩
  rw [Finset.sum_const, smul_eq_mul] at this
  omega

theorem mem_component_of_crystalline_regular {E : Cf l} {K : Fld} {P : Ideal Zb} {ρb : Rep a (kl l)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R}
    {I : Ideal R.R} {h₀ : HodgeTateWeightFamily l} (t : At l K P) (fE : FiniteDimensional ℚ_[l] E) (u : IsUniv E (loc K P) ρb R ρ)
    (q : IsQuot (loc K P) R ρ (PadicHodge.D.S K K P h₀) I) (hr : Regular a P h₀) {ρ₁ ρ₂ : Rep a (Ol l)}
    (l₁ : ρ₁ ∈ Lifts (loc K P) ρb) (l₂ : ρ₂ ∈ Lifts (loc K P) ρb) {y₁ y₂ : Pt R}
    (p₁ : IsPt (loc K P) ρ (y₁ : R.R →+* Ql l) ρ₁) (p₂ : IsPt (loc K P) ρ (y₂ : R.R →+* Ql l) ρ₂)
    (c₂ : PadicHodge.D.cris a l K P ρ₂) (d₂ : PadicHodge.D.dR a l K P ρ₂ h₀)
    (s : simB PadicHodge.D a l K P ρ₁ ρ₂) : y₁ ∈ Comp R I y₂ := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  obtain ⟨-, -, X, -, h2⟩ := (Q.si a l K P ρ₁ ρ₂).1 s
  obtain ⟨h, k', le, fk, c⟩ := h2 t.2.2
  have e : ∀ g ∈ loc K P, red (cj 1 ρ₂) g = red ρ₁ g := fun g hg => by
    rw [conjRep_one₂, l₂.2 g hg, l₁.2 g hg]
  have c' := Conn.choice Q.a g (fun σ Y r s => Q.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen le fk s) c e
  rw [conjRep_one₂] at c'
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c'
  have heta : ∀ j, Induces j P → h₀ j = h j :=
    (Q.L.uniq a l K P ρ₂ h₀ h t l₂.1 d₂).1 (z2 ρ₂ z5).1
  have reg : Regular a P h := fun j hj => by rw [← heta j hj]; exact hr j hj
  have SZ : ∀ σ ∈ Z, PadicHodge.D.S K K P h₀ σ := fun σ hσ =>
    ⟨(Q.L.uniq a l K P σ h h₀ t (z1 hσ).1 (z2 σ hσ).1).2 fun j hj => (heta j hj).symm,
     ((connEq Q.a Q.gl Q.lg Q.K) a l K k' P h σ ρ₂ t le fk (Conn.of z1 z2 z3 hσ z5)).2
       reg c₂⟩
  let Zp : Set (Pt R) := {x | ∃ σ ∈ Z, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ}
  have u' : IsUniv E (loc K P) (red ρ₁) R ρ := u.congr fun g hg => (l₁.2 g hg).symm
  have RI := regIff Q.a l a E (loc K P) (red ρ₁) R ρ fE g u'
  have key : ∀ σ ∈ Z, ∃ x ∈ Zp, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ := fun σ hσ =>
    let ⟨x, hx, _⟩ := RI.1 σ (z1 hσ); ⟨x, ⟨σ, hσ, hx⟩, hx⟩
  refine ⟨Zp, fun x ⟨σ, hσ, hx⟩ => (q.pts x σ hx).2 (SZ σ hσ), ⟨⟨y₁, ρ₁, z4, p₁⟩, fun c d hcd => ?_⟩,
    ⟨ρ₂, z5, p₂⟩, ⟨ρ₁, z4, p₁⟩⟩
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, hx, px⟩ := key σ hσ
    rw [ef x σ px, ef' x σ px]; exact hcd x hx) with w | w
  · left; rintro x ⟨σ, hσ, px⟩; rw [← ef x σ px]; exact w σ hσ
  · right; rintro x ⟨σ, hσ, px⟩; rw [← ef' x σ px]; exact w σ hσ

theorem exists_coefficientField_adequate_large {K : Fld} [NumberField K] {R' : Rep a (Ol l)} (two : l ≠ 2) (one : 1 < a) (bf : IsDefiniteUnitaryBaseField l a K)
    (rep : IsRep (Gal K) R') (pol : Pol (kp K) K (eps l) (gen R')) (irr : Irr (Gal K ⊓ Gal (cyc l)) (red R'))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T)
    (hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P)
    (hU : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Unram K P R')
    (hsp : ∀ P ∈ T, Spl K P) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ RankTwoModularityLifting.LI.Res (kp K) K T E (red R') ∧
      (Big K (red R') → IsAdequateWithEigenvalues K E (red R')) ∧ ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fdK : FiniteDimensional ℚ K := bf.fd.1.fd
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
  refine ⟨E, le, fE, ⟨bf.fd.1, (by omega), two, fE, hT, hne, hO, hsp, ⟨hom, sm, ent⟩, pol_red E pol,
    fun P hP hOut _ g hg => ?_, irr⟩,
    fun hB => ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩))⟩
  have := hU P hP hOut g hg
  simp [red, this]

end RegularityFromDimension
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace RegularityFromDimension
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients AutomorphyLifting.E.LiftingCoefficientField PolarisedDeformation.ca1
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem coreW (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS : MinimalSystemAnyWeightDeepLevel) (hB : HodgeBoxRingLocalType) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hE : BaseChangeAndInduction.LocalExponentBounds)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (two : l ≠ 2) (rg : Rg π') (w : π'.Wt wt) (bf : IsDefiniteUnitaryBaseField l a K) (att : IsAttachedHalfExponent π' ι (hf a) R') (big : Big K (red R'))
    (sph : ∀ P : Ideal Zb, P.IsMaximal → Sph π' P) (pol : Pol (kp K) K (eps l) (gen R'))
    (unrR' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R')
    {lo hi : ℤ} {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P))
    (bx : CongruentFormsCrystallineInBox K ι wt (red R') T lo hi) {R₀ : Rep a (Ol l)}
    (hL : R₀ ∈ Lifts (Gal K) (red R')) (polarization_condition : Pol (kp K) K (eps l) (gen R₀))
    (hunr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R₀)
    (hsim : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R₀ R') :
    ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) R₀ := by
  have fdK : FiniteDimensional ℚ K := bf.fd.1.fd
  have ha : 0 < a := by have := rg.one; omega
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with rfl | h
    exacts [s3, (bf.ell P (hTm P hP).1 h).1]
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hC P hP).1 h).2
  have hnr : ∀ P ∈ T, (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ α β, (gen R' φ⁻¹).val.charpoly.IsRoot α →
      (gen R' φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
    intro P hP hl φ hφ α β h1 h2
    obtain rfl := (hTm P hP).2.resolve_right hl
    exact noRatio hE ha rg.conjSelfDual₂.1 m3 (sph P (by assumption)) f3 hφ α β h1 h2
  obtain ⟨E₀, f₀, hE₀⟩ := hS l a K ι wt π' R' {P | Same (kp K) P₃ P} T lo hi rg w bf att
    (big.1.mono inf_le_left) (dv3 bf.fd m3 s3 n3) ⟨P₃, Same.refl _ _⟩ (fun P hP _ => sph P hP) hC bx
  obtain ⟨E, le, fE, hres, hadq, lar⟩ := exists_coefficientField_adequate_large two rg.one bf att.1 pol big.1 hT hO
    (fun P hP h => unrR' P hP (hO P hP h)) hsp ⟨P₃, h3⟩ E₀ f₀
  have hadq := hadq big
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, hout⟩ := hE₀ E le hres
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → IsCrystallineWeightsIn a lo hi K P.1 σ) J ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → PerfectRingCohomology.UniversalLiftingRingData K P.1 E (red R') Rv ρv) ∧
      ∀ y ∈ V Rv J, IsPt (loc K P.1) ρv (y : Rv.R →+* Ql l) R' → ∃ I : Ideal Rv.R, quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧
        y ∈ V Rv I ∧ (∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → J ≤ 𝔭 → (l : Rv.R) ∉ 𝔭 → y ∈ V Rv 𝔭 → I ≤ 𝔭) ∧
        ((l : Zb) ∈ P.1 → ∃ h, IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 h) I) ∧
        ((l : Zb) ∉ P.1 → IsGeometricallyIrreducibleSet Rv (V Rv I) ∧ ∀ (y₂ : Pt Rv) (σ : Rep a (Ol l)),
          IsPt (loc K P.1) ρv (y₂ : Rv.R →+* Ql l) σ → Unram K P.1 σ → y₂ ∈ V Rv I) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · have Q := BreuilKisin.deformationRing_hypotheses_holds
      obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) (red R') fE (Q.good fdK (hTm P hP).1) ov
      have sit : PerfectRingCohomology.UniversalLiftingRingData K P E (red R') Rv ρv := ⟨⟨fdK, (hTm P hP).1, hl⟩, fE, lar P hP hl, u⟩
      obtain ⟨J, cu, -, hy⟩ := hB a l K P E (red R') Rv ρv lo hi sit
      refine ⟨Rv, ρv, J, _, u, fun σ γ y s => cu σ γ y (s hl), by simp [hl]; rfl, fun _ => sit, fun y yJ _ => ?_⟩
      obtain ⟨h, I, q, yI, kI, w⟩ := hy y yJ
      exact ⟨I, kI, yI, fun 𝔭 a b c e => w 𝔭 a b c e, fun _ => ⟨h, q⟩, fun h => (h hl).elim⟩
    · have ur : Unram K P (red R') := fun g hg => by
        have := unrR' P (hTm P hP).1 hl g hg
        simp [red, this]
      obtain ⟨Rv, ρv, I, u, kd, gi, w⟩ := loc3 hSm fE fdK (hTm P hP).1 hl ov ur
      refine ⟨Rv, ρv, ⊥, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, by simp [hl],
        fun h => (hl h).elim, fun y _ py => ?_⟩
      have := (hTm P hP).1
      obtain ⟨φ', hφ'⟩ := exists_frob K P
      have ww := w y R' py (unrR' P (hTm P hP).1 hl)
      exact ⟨I, kd, ww.1, fun 𝔭 a _ _ e => ww.2 φ' hφ' (hnr P hP hl φ' hφ') 𝔭 a e,
        fun h => (hl h).elim, fun _ => ⟨gi, fun y₂ σ p r => (w y₂ σ p r).1⟩⟩
  choose Rv ρv J e hu hcu he hSit hy using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hT (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨att.1, fun _ _ => rfl⟩, pol,
      fun P hP hO' _ g hg => unrR' P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have yJ := fun v => mem_V.1 ((hmod ()).2.trans yV) v
  choose I hkd yI hI hq hD using fun v => hy v _ (yJ v) (py' v)
  have := RingHom.ker_isPrime y'
  obtain ⟨p, hp', hpy⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker y') yV
  obtain ⟨k1, k2⟩ := (C.supp l E R h d φ (ψ ()) fE (hmod ()).1).2.1 p hp'
  have h0 : ∀ v, (l : (Rv v).R) ∉ p.comap (f v) := fun v => by simpa using k2
  have hcm : ∀ v, I v ≤ p.comap (f v) := fun v => hI v _ (hp'.isPrime.comap (f v))
    (loI_le_iff_le_comap.1 ((hmod ()).2.trans hp'.le) v) (h0 v) fun r hr => hpy hr
  have hdim : ∀ v, (e v : WithBot ℕ∞) ≤ quotientKrullDim _ (I v ⊔ lam _) := fun v =>
    (count fE hcop hsum hp'.isPrime (le_kd_sup_lam_of_succ_le fE hp'.isPrime k1.ge)
      (fun v => (quotientKrullDim_antitone (sup_le_sup_right (hcm v) _)).trans (hkd v)) v).trans
      (quotientKrullDim_antitone (sup_le_sup_right (hcm v) _))
  have SL := hSV l E T Rv g R f x h d φ (ψ ()) J I e y' fE hcop (hmod ()).1 hsum (hmod ()).2 yV
    (fun v 𝔭 hp hJ hl hy => Or.inl (hI v 𝔭 hp hJ hl hy)) hkd
  have cl : ∀ (P : T) (hl : (l : Zb) ∈ P.1), ∃ h₀, IsQuot (loc K P.1) (Rv P) (ρv P) (PadicHodge.D.S K K P.1 h₀) (I P) ∧
      Regular a P.1 h₀ ∧ PadicHodge.D.cris a l K P.1 R' ∧ PadicHodge.D.dR a l K P.1 R' h₀ := fun P hl => by
    obtain ⟨h₀, q⟩ := hq P hl
    have s := (q.pts (y'.comp (f P)) R' (py' P)).1 (yI P)
    have t : At l K P.1 := ⟨fdK, (hTm _ P.2).1, hl⟩
    have dl := (PerfectRingCohomology.dimLe a l K P.1 E _ _ _ h₀ (I P) (hSit P hl) q).1
    have c := (hdim P).trans dl
    have c' : e P ≤ PerfectRingCohomology.dm a K P.1 h₀ := by exact_mod_cast c
    rw [he P, if_pos hl] at c'
    exact ⟨h₀, q, regular_of_deRham_of_full_dimension t (att.1.mono loc_le) s.1 c', s.2, s.1⟩
  have gR : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R₀ :=
    ⟨hL, polarization_condition, fun P hP hO' _ g hg => hunr P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y, py, ey⟩ := hpts R₀ gR
  have yV' : y ∈ V R (RingHom.ker (ψ ())) := SL.2 y fun P => by
    by_cases hl : (l : Zb) ∈ P.1
    · obtain ⟨h₀, q, rg₀, c₀, d₀⟩ := cl P hl
      have t : At l K P.1 := ⟨fdK, (hTm _ P.2).1, hl⟩
      exact ⟨compIrr t fE (hu P) q _ (yI P), mem_component_of_crystalline_regular t fE (hu P) q rg₀
        ⟨hL.1.mono loc_le, fun g hg => hL.2 g (loc_le hg)⟩
        ⟨att.1.mono loc_le, fun _ _ => rfl⟩ (py P) (py' P) c₀ d₀ (hsim P.1 P.2 hl)⟩
    · obtain ⟨gi, w⟩ := hD P hl
      have eq : Comp _ (I P) (y'.comp (f P)) = V _ (I P) := Set.Subset.antisymm
        (fun z ⟨Z, zI, _, _, hz⟩ => zI hz) (fun z hz => ⟨V _ (I P), subset_rfl, gi, yI P, hz⟩)
      rw [eq]
      exact ⟨gi, w _ R₀ (py P) (hunr _ (hTm _ P.2).1 hl)⟩
  obtain ⟨z, hz⟩ := (ey ()).1 yV'
  obtain ⟨π, c, wπ, o⟩ := hout z
  exact ⟨π, c, wπ, isAttachedHalfExponent_congr_iso o hL.1 hz.symm⟩

end RegularityFromDimension
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients RegularityFromDimension in
theorem l1W (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS : MinimalSystemAnyWeightDeepLevel) (hB : HodgeBoxRingLocalType) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint)
    (hG : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (hE : BaseChangeAndInduction.LocalExponentBounds) : L1W := by
  intro l a _ K _ ι wt π' R' T₁ lo hi two rg w bf att big sph rl bx R hR hsim
  have ha : 0 < a := by have := rg.one; omega
  have fdK : FiniteDimensional ℚ K := bf.fd.1.fd
  have irK : Irr (Gal K) (gen R') := TensorProductLifting.irr_gen (big.1.mono inf_le_left)
  have cm := (hG l a K ι π' ha bf.fd rg.conjSelfDual₂ rg.ra).2 R' att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  have fr : ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι K P R' (hp π' (hf a) P hP) :=
    fun P hP hl => ((cm.2 P hP hl).1 (sph P hP))
  obtain ⟨P₃, m3, -, n3, s3⟩ := ex_place (l := l) K ∅
  obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives bf.fd m3 s3 n3 T₁
    (fun P hP => ⟨rl.1.1 P hP, rl.2.1 P hP⟩) rl.1.2
  have same : ∀ P ∈ T, (l : Zb) ∈ P → P ∈ T₁ := fun P hP hl => by
    obtain ⟨P', hP', s⟩ := rl.2.2 P (hTm P hP).1 hl
    rw [← hT.2 P' (hs hP') P hP s]; exact hP'
  have bxT : CongruentFormsCrystallineInBox K ι wt (red R') T lo hi := fun π σ c1 c2 c3 c4 c5 P hP hl =>
    bx π σ c1 c2 c3 c4 c5 P (same P hP hl) hl
  obtain ⟨Xb, hXb⟩ := hR.iso
  obtain ⟨X, hX⟩ := gl_lift Xb
  have hL : cj X R ∈ Lifts (Gal K) (red R') := ⟨isRep_conjRep₂ hR.rep X, fun g hg => by
    rw [red_conjRep₂, hX, hXb g hg]; rfl⟩
  have polarization_condition : Pol (kp K) K (eps l) (gen (cj X R)) := fun s hs hsL g hg => by
    rw [trace_gen_conjRep, trace_gen_conjRep]; exact hR.pol s hs hsL g hg
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (cj X R) :=
    fun P hP hl g hg => by simp [cj, hR.unr P hP (by simp) hl g hg]
  have hsim' : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P (cj X R) R' := fun P hP hl =>
    BreuilKisin.deformationRing_hypotheses_holds.res fdK le_rfl ((iso_conjRep₂ X R).mono loc_le) (Iso.refl _ _) (hsim P (same P hP hl))
  obtain ⟨π, c, wπ, o⟩ := coreW hPA hS hB hSV hSm hE two rg w bf att big sph cm.1
    (fun P hP hl => (fr P hP hl).1) m3 s3 n3 (fr P₃ m3 n3) hT hC h3 hTm bxT hL polarization_condition hunr hsim'
  exact ⟨π, c, wπ, LiftingCoefficientField.isAttachedHalfExponent_congr_iso o hR.rep (iso_conjRep₂ X R).gen.symm⟩


open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients AutomorphyLifting.E.LiftingCoefficientField PolarisedDeformation.ca1 RegularityFromDimension in
theorem l1A (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS : MinimalSystemAnyWeightDeepLevel) (hC : E.CrystallineWeightZeroEveryRank) (hT : TameLiftingRingDimension) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hG : E.GaloisRepresentationExistsEveryRank) : L1A := by
  intro l a _ K _ ι π' R' D two rg w bf att big dv dne triv sph P₀ m₀ l₀
  have ha : 0 < a := by have := rg.one; omega
  have fdK : FiniteDimensional ℚ K := bf.fd.1.fd
  have irK : Irr (Gal K) (gen R') := TensorProductLifting.irr_gen (big.1.mono inf_le_left)
  have irr : Irr (Gal K) (red R') := big.1.mono inf_le_left
  have cm := (hG l a K ι π' ha bf.fd rg.conjSelfDual₂ rg.ra).2 R' att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  obtain ⟨T, hs, hTr, hCv, hTm⟩ := exists_representatives_cover_ell fdK dv {P₀} (fun P h => by
      rw [Finset.mem_singleton.1 h]; exact ⟨m₀, .inr l₀⟩)
    (fun P₁ h₁ P₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])
  have h₀T : P₀ ∈ T := hs (Finset.mem_singleton_self P₀)
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hCv P hP).1 h).2
  have unrO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Unram K P R' := fun P hP h =>
    ((cm.2 P hP (hO P hP h)).1 (sph P hP ((hCv P hP).1 h).1)).1
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with h | h
    exacts [dv.spl P h, (bf.ell P (hTm P hP).1 h).1]
  have bx : CongruentFormsCrystallineInBox K ι 0 (red R') T 0 ((a - 1 : ℕ) : ℤ) := fun π σ c1 c2 c3 c4 c5 P hP hl =>
    hC l a K ι π σ c1 c2 (by exact bf) c3 (fun V st => irr V fun g hg v hv => by
      rw [← c4.2 g hg]; exact st g hg v hv) P (hTm P hP).1 hl (c5 P (hTm P hP).1 hl)
  obtain ⟨E₀, f₀, hE₀⟩ := hS l a K ι 0 π' R' D T 0 ((a - 1 : ℕ) : ℤ) rg w bf att irr dv dne sph hCv bx
  obtain ⟨E, le, fE, hres, hadq, lar⟩ := exists_coefficientField_adequate_large two rg.one bf att.1 cm.1 big.1 hTr hO unrO hsp ⟨P₀, h₀T⟩ E₀ f₀
  have hadq := hadq big
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, -⟩ := hE₀ E le hres
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → IsCrystallineWeightsIn a 0 ((a - 1 : ℕ) : ℤ) K P.1 σ) J ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → Box Rv J I e ∧ quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧ IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 (eta l a)) I) ∧
      ((l : Zb) ∉ P.1 → ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → (l : Rv.R) ∉ 𝔭 → quotientKrullDim Rv (𝔭 ⊔ lam Rv) ≤ e) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, J, I, u, cu, b, k, q, -⟩ :=
        localDeformation_at_ell hBR hBE hDL (fun _ _ _ _ _ s q => th2.compIrr s.at' s.fd s.univ q) fE fdK (hTm P hP).1 hl
          (lar P hP hl) ov
      exact ⟨Rv, ρv, J, I, _, u, cu, by simp [hl], fun _ => ⟨b, k, q⟩, fun h => (h hl).elim⟩
    · obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) (red R') fE (Q.good fdK (hTm P hP).1) ov
      have hD : P ∈ D := (hTm P hP).2.resolve_right hl
      exact ⟨Rv, ρv, ⊥, ⊥, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, by simp [hl],
        fun h => (hl h).elim, fun _ 𝔭 p c => hT l a E K P (red R') Rv ρv ⟨fdK, (hTm P hP).1, hl⟩ fE u
          (triv P hD) 𝔭 p c⟩
  choose Rv ρv J I e hu hcu he hLl hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → IsCrystallineWeightsIn a 0 ((a - 1 : ℕ) : ℤ) K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hTr (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨att.1, fun _ _ => rfl⟩, cm.1, fun P hP hO' _ g hg => unrO P hP hO' g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have := RingHom.ker_isPrime y'
  obtain ⟨p, hp', hpy⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker y') yV
  obtain ⟨k1, k2⟩ := (C.supp l E R h d φ (ψ ()) fE (hmod ()).1).2.1 p hp'
  have h0 : ∀ v, (l : (Rv v).R) ∉ p.comap (f v) := fun v => by simpa using k2
  have hJ : ∀ v, J v ≤ p.comap (f v) := fun v => loI_le_iff_le_comap.1 ((hmod ()).2.trans hp'.le) v
  have small : ∀ v, quotientKrullDim _ (p.comap (f v) ⊔ lam _) ≤ e v := fun v => by
    by_cases hl : (l : Zb) ∈ v.1
    · obtain ⟨b, k, -⟩ := hLl v hl
      exact (b _ (hp'.isPrime.comap (f v)) (hJ v) (h0 v)).elim
        (fun c => (quotientKrullDim_antitone (sup_le_sup_right c _)).trans k) le_of_lt
    · exact hD v hl _ (hp'.isPrime.comap (f v)) (h0 v)
  have cnt := count fE hcop hsum hp'.isPrime (le_kd_sup_lam_of_succ_le fE hp'.isPrime k1.ge) small ⟨P₀, h₀T⟩
  obtain ⟨b, -, q⟩ := hLl ⟨P₀, h₀T⟩ l₀
  have hI := (b _ (hp'.isPrime.comap (f _)) (hJ _) (h0 _)).resolve_right cnt.not_gt
  have s := (q.pts (y'.comp (f ⟨P₀, h₀T⟩)) R' (py' _)).1 fun r hr => hpy (hI hr)
  exact ⟨s.2, s.1⟩

end AutomorphyLifting.X

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients AutomorphyLifting.E.LiftingCoefficientField PolarisedDeformation.ca1 RegularityFromDimension in
theorem crystallineDistinctWeightsAnyLevel_of_TDim0 (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS : MinimalSystemAnyWeightDeepLevel) (hB : HodgeBoxRingLocalType) (hC : CrystallineWeightBounds) (hT : TameLiftingRingDimension) (hG : E.GaloisRepresentationExistsEveryRank) : CrystallineDistinctWeightsAnyLevel := by
  intro l a _ K _ ι π' R' D two rg bf att big dv dne triv sph P₀ m₀ l₀
  obtain ⟨wt, w⟩ := rg.ra
  obtain ⟨lo, hi, hCB⟩ := hC l a K ι wt
  have ha : 0 < a := by have := rg.one; omega
  have fdK : FiniteDimensional ℚ K := bf.fd.1.fd
  have irK : Irr (Gal K) (gen R') := TensorProductLifting.irr_gen (big.1.mono inf_le_left)
  have irr : Irr (Gal K) (red R') := big.1.mono inf_le_left
  have cm := (hG l a K ι π' ha bf.fd rg.conjSelfDual₂ rg.ra).2 R' att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  obtain ⟨T, hs, hTr, hCv, hTm⟩ := exists_representatives_cover_ell fdK dv {P₀} (fun P h => by
      rw [Finset.mem_singleton.1 h]; exact ⟨m₀, .inr l₀⟩)
    (fun P₁ h₁ P₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])
  have h₀T : P₀ ∈ T := hs (Finset.mem_singleton_self P₀)
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hCv P hP).1 h).2
  have unrO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Unram K P R' := fun P hP h =>
    ((cm.2 P hP (hO P hP h)).1 (sph P hP ((hCv P hP).1 h).1)).1
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with h | h
    exacts [dv.spl P h, (bf.ell P (hTm P hP).1 h).1]
  have bx : CongruentFormsCrystallineInBox K ι wt (red R') T lo hi := fun π σ c1 c2 c3 c4 c5 P hP hl =>
    hCB π σ rg.one c1.conjSelfDual₂ c2 c3 (fun V st => irr V fun g hg v hv => by
      rw [← c4.2 g hg]; exact st g hg v hv) P (hTm P hP).1 hl (c5 P (hTm P hP).1 hl)
  obtain ⟨E₀, f₀, hE₀⟩ := hS l a K ι wt π' R' D T lo hi rg w bf att irr dv dne sph hCv bx
  obtain ⟨E, le, fE, hres, hadq, lar⟩ := exists_coefficientField_adequate_large two rg.one bf att.1 cm.1 big.1 hTr hO unrO hsp ⟨P₀, h₀T⟩ E₀ f₀
  have hadq := hadq big
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, -⟩ := hE₀ E le hres
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → IsCrystallineWeightsIn a lo hi K P.1 σ) J ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → PerfectRingCohomology.UniversalLiftingRingData K P.1 E (red R') Rv ρv ∧ quotientKrullDim Rv (J ⊔ lam Rv) ≤ e ∧ ∀ y ∈ V Rv J, ∃ h I,
        IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 h) I ∧ y ∈ V Rv I ∧
        ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → J ≤ 𝔭 → (l : Rv.R) ∉ 𝔭 → y ∈ V Rv 𝔭 → I ≤ 𝔭) ∧
      ((l : Zb) ∉ P.1 → ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → (l : Rv.R) ∉ 𝔭 → quotientKrullDim Rv (𝔭 ⊔ lam Rv) ≤ e) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) (red R') fE (Q.good fdK (hTm P hP).1) ov
    by_cases hl : (l : Zb) ∈ P
    · have sit : PerfectRingCohomology.UniversalLiftingRingData K P E (red R') Rv ρv := ⟨⟨fdK, (hTm P hP).1, hl⟩, fE, lar P hP hl, u⟩
      obtain ⟨J, cu, kJ, hy⟩ := hB a l K P E (red R') Rv ρv lo hi sit
      refine ⟨Rv, ρv, J, _, u, fun σ γ y s => cu σ γ y (s hl), by simp [hl],
        fun _ => ⟨sit, kJ, fun y yJ => ?_⟩, fun h => (h hl).elim⟩
      obtain ⟨h, I, q, yI, -, w⟩ := hy y yJ
      exact ⟨h, I, q, yI, w⟩
    · have hD : P ∈ D := (hTm P hP).2.resolve_right hl
      exact ⟨Rv, ρv, ⊥, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, by simp [hl],
        fun h => (hl h).elim, fun _ 𝔭 p c => hT l a E K P (red R') Rv ρv ⟨fdK, (hTm P hP).1, hl⟩ fE u
          (triv P hD) 𝔭 p c⟩
  choose Rv ρv J e hu hcu he hLl hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hTr (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨att.1, fun _ _ => rfl⟩, cm.1, fun P hP hO' _ g hg => unrO P hP hO' g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have := RingHom.ker_isPrime y'
  obtain ⟨p, hp', hpy⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker y') yV
  obtain ⟨k1, k2⟩ := (C.supp l E R h d φ (ψ ()) fE (hmod ()).1).2.1 p hp'
  have h0 : ∀ v, (l : (Rv v).R) ∉ p.comap (f v) := fun v => by simpa using k2
  have hJ : ∀ v, J v ≤ p.comap (f v) := fun v => loI_le_iff_le_comap.1 ((hmod ()).2.trans hp'.le) v
  have small : ∀ v, quotientKrullDim _ (p.comap (f v) ⊔ lam _) ≤ e v := fun v => by
    by_cases hl : (l : Zb) ∈ v.1
    · exact (quotientKrullDim_antitone (sup_le_sup_right (hJ v) _)).trans (hLl v hl).2.1
    · exact hD v hl _ (hp'.isPrime.comap (f v)) (h0 v)
  have cnt := count fE hcop hsum hp'.isPrime (le_kd_sup_lam_of_succ_le fE hp'.isPrime k1.ge) small ⟨P₀, h₀T⟩
  have yJ : (y'.comp (f ⟨P₀, h₀T⟩)) ∈ V _ (J ⟨P₀, h₀T⟩) :=
    mem_V.1 ((hmod ()).2.trans yV) ⟨P₀, h₀T⟩
  obtain ⟨sit, -, hy⟩ := hLl ⟨P₀, h₀T⟩ l₀
  obtain ⟨h₀, I, q, yI, mn⟩ := hy _ yJ
  have hI := mn _ (hp'.isPrime.comap (f _)) (hJ _) (h0 _) fun r hr => hpy hr
  have s := (q.pts (y'.comp (f ⟨P₀, h₀T⟩)) R' (py' _)).1 yI
  have t : At l K P₀ := ⟨fdK, m₀, l₀⟩
  have dl := (PerfectRingCohomology.dimLe a l K P₀ E _ _ _ h₀ I sit q).1
  have c := (cnt.trans (quotientKrullDim_antitone (sup_le_sup_right hI _))).trans dl
  have c' : e ⟨P₀, h₀T⟩ ≤ PerfectRingCohomology.dm a K P₀ h₀ := by exact_mod_cast c
  rw [he ⟨P₀, h₀T⟩, if_pos l₀] at c'
  exact ⟨s.2, h₀, s.1, regular_of_deRham_of_full_dimension t (att.1.mono loc_le) s.1 c'⟩

end AutomorphyLifting.X
end
end
