import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CompletedRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.HenselSplitting
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.OneVariableSubstitution
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.ReflectProductPolynomial

theorem det_poly {G n A : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] (ρ : Det G n A) (g : G) :
    (ρ.poly g).coeff 0 = 1 ∧ (ρ.poly g).natDegree ≤ Fintype.card n := by
  obtain ⟨A₀, B, _, _, i, f, r, P, hi, h2, h3⟩ := ρ.exists_rep
  have hc : (P g).coeff 0 = 1 := by
    apply hi; rw [map_one, ← coeff_map, h2, coeff_zero_eq_eval_zero, eval_charpolyRev]
  have hd : (P g).natDegree ≤ Fintype.card n := by
    rw [← natDegree_map_eq_of_injective hi, h2, ← reverse_charpoly]
    refine (reverse_natDegree_le _).trans ?_
    rcases subsingleton_or_nontrivial B with hB | hB
    · simp [Subsingleton.elim ((r g).charpoly) 0]
    · rw [charpoly_natDegree_eq_dim]
  rw [← h3]
  exact ⟨by rw [coeff_map, hc, map_one], natDegree_map_le.trans hd⟩

theorem charpolyRev_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (d : n → R) :
    (diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  have : (1 : Matrix n n R[X]) - (X : R[X]) • (diagonal d).map C = diagonal fun i => 1 - C (d i) * X := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, map_apply, diagonal_apply_eq, diagonal_apply_eq, smul_eq_mul, mul_comm]
    · rw [Matrix.sub_apply, one_apply_ne h, Matrix.smul_apply, map_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h, map_zero,
        smul_zero, sub_zero]
  rw [charpolyRev, this, det_diagonal]

theorem reflect_prod' {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (a : ZMod p → R) :
    reflect p (∏ b, (1 - C (a b) * X)) = ∏ b, (X - C (a b)) := by
  have h := reflect_prod (Finset.univ : Finset (ZMod p)) a
  rw [Finset.card_univ, ZMod.card] at h
  rw [← h, reflect_reflect]


theorem core (hAlg : Alg) {p : ℕ} [Fact p.Prime] {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {Y : Fam D k m}
    {ρ : Det D.GK (ZMod p) Y.T} (a : AxOn D₀ Y ρ) (hlev : Y.lev = ∅) (w : Place p) (hw : Spl D₀ w)
    (g : D.GK) (hg : w.IsFrob D.K g) : ∃ α β, Roots a w g α β := by
  obtain ⟨hSIn, hExc, hB, hFin, hFlatFrameAtMovingPoint, hFr, hR10, hyp263, hV⟩ := hAlg
  let A := MvPowerSeries (Fin D₀.d) (ResidueField k.O)
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hι : Function.Injective ι := IsFractionRing.injective A L
  have hg1 : (g : 𝔾 p) ∈ D₀.K1 := hw.2 ⟨hg.mem_D, D₀.K_le_F (a.hK g.2)⟩
  let c : ZMod p → A := fun b => MvPowerSeries.map (residue k.O) (a.θ (D₀.ξ b g) : WeightAlgebra k D₀.d)
  have hcne : ∀ b, ι (c b) ≠ 0 := fun b => by
    rw [ne_eq, map_eq_zero_iff ι hι]
    exact ((a.θ (D₀.ξ b g)).isUnit.map (MvPowerSeries.map (residue k.O))).ne_zero
  have hdiag : a.r ⟨g, a.hK g.2⟩ = diagonal fun b =>
      MvPowerSeries.C (a.ψ b g : k.O) * (a.θ (D₀.ξ b g) : WeightAlgebra k D₀.d) := by
    ext i j
    rw [a.hr, D₀.act_K1 hg1]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, diagonal_apply_eq]
    · rw [if_neg h, diagonal_apply_ne _ h]
  have hpoly : ((a.r ⟨g, a.hK g.2⟩).charpolyRev).map (MvPowerSeries.map (residue k.O)) =
      ∏ b, (1 - C (c b) * X) := by
    rw [hdiag, charpolyRev_diagonal, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hψ : residue k.O (a.ψ b g : k.O) = 1 := by
      rw [← sub_eq_zero, ← map_one (residue k.O), ← map_sub, residue_eq_zero_iff]
      exact a.ψ_one b g (a.hK g.2)
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, map_mul,
      MvPowerSeries.map_C, hψ, map_one, one_mul]
    rfl
  have hH : (Y.H w).map a.red = ∏ b, (1 - C (c b) * X) := by
    rw [AxOn.red, ← Polynomial.map_map, a.F2 w hw.1 g hg, hpoly]
  have hP : (ρ.poly g).map a.red = ∏ b, (1 - C (c b) * X) := by
    rw [AxOn.red, ← Polynomial.map_map, a.rho g, hpoly]
  have hDL : w.D ⊓ ((D.K ⊓ D₀.K1 : LimitField p) : Subgroup (𝔾 p)) = w.D ⊓ (D.K : Subgroup (𝔾 p)) := by
    ext x
    simp only [Subgroup.mem_inf, OpenSubgroup.mem_toSubgroup]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hw.2 ⟨h.1, D₀.K_le_F (a.hK h.2)⟩⟩⟩
  have hfrobL : w.IsFrob ((D.K ⊓ D₀.K1 : LimitField p) : Subgroup (𝔾 p)) g := by
    obtain ⟨hgK, φ₀, hφ₀, hI⟩ := hg
    refine ⟨⟨hgK, hg1⟩, φ₀, hφ₀, ?_⟩
    unfold Place.resDeg; rw [hDL]; exact hI
  have hξ : Function.Injective fun j => D₀.ξ j (g : 𝔾 p) := a.dist w g _ hw inf_le_right hfrobL
  have hc : Function.Injective c := by
    intro b b' h
    apply hξ
    have e : MvPowerSeries.map (residue k.O) (a.θ (D₀.ξ b g * (D₀.ξ b' g)⁻¹) : WeightAlgebra k D₀.d) =
        MvPowerSeries.map (residue k.O) (a.θ (D₀.ξ b' g * (D₀.ξ b' g)⁻¹) : WeightAlgebra k D₀.d) := by
      rw [map_mul a.θ, map_mul a.θ, Units.val_mul, Units.val_mul, map_mul, map_mul]
      exact congrArg (· * _) h
    rw [mul_inv_cancel, map_one, Units.val_one, map_one] at e
    exact mul_inv_eq_one.1 ((hyp263 p k.O D₀.d a.θ a.univ).2 _ e)
  have : Module.Finite (WeightAlgebra k m) Y.T := Y.cover.2.2.2.1
  have : IsNoetherianRing Y.T := Algebra.FiniteType.isNoetherianRing (WeightAlgebra k m) Y.T
  obtain ⟨hcnl, -, -, -, huniv, -⟩ := hB Y.T a.P
  obtain ⟨-, hloc, hcomp⟩ := hcnl
  have hCNL : IsCompleteNoetherianLocal₆ L := ⟨inferInstance, inferInstance, by
    have hb : maximalIdeal L = ⊥ := Ideal.eq_bot_of_prime _
    rw [hb]; infer_instance⟩
  obtain ⟨G, ⟨hLocalGLSubgroup, hGe⟩, -⟩ := huniv L hCNL (ι.comp a.red) fun t => by
    rw [isUnit_iff_ne_zero, RingHom.comp_apply, ne_eq, map_eq_zero_iff ι hι]
    simp [AxOn.P, RingHom.mem_ker]
  have hGc : G.comp (toHat a.P) = ι.comp a.red := RingHom.ext hGe
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    have : (p : A) = MvPowerSeries.C (p : ResidueField k.O) := (map_natCast _ p).symm
    rw [← map_natCast ι, this, residue_p p k.O, map_zero, map_zero])
  have hd0 : 0 < D₀.d := by have := D₀.le_d; have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨n, hn⟩ := a.wt (thS (m := m) a.θ ⟨0, hd0⟩) (isUniv_thetaSubst a.θ a.univ _)
  let K' : Subfield L := Subfield.closure (Set.range (ι.comp a.red))
  have hmemK : ∀ t, ι (a.red t) ∈ K' := fun t => Subfield.subset_closure ⟨t, rfl⟩
  let φ : Y.T →+* K' := (ι.comp a.red).codRestrict K' hmemK
  have hK' : ∀ b, ι (c b) ∈ K' := by
    intro b
    obtain ⟨y, hy⟩ := hn (D₀.ξ b g)
    have hpow : ι (c b) ^ p ^ n = ι (a.red (algebraMap (WeightAlgebra k m) Y.T (thS a.θ ⟨0, hd0⟩ y))) := by
      rw [AxOn.red, RingHom.comp_apply, hy, map_pow a.θ, Units.val_pow_eq_pow_val, map_pow, map_pow]
    have hgp : ((reflect p ((Y.H w).map φ)).map K'.subtype) = ∏ j, (X - C (ι (c j))) := by
      have : K'.subtype.comp φ = ι.comp a.red := rfl
      rw [← reflect_map, Polynomial.map_map]
      rw [this, ← Polynomial.map_map, hH, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
      exact reflect_prod' _
    refine mem_of_pow_mem p K' (reflect p ((Y.H w).map φ)) (ι (c b)) ?_ ?_ n (hpow ▸ hmemK _)
    · rw [hgp, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    · rw [hgp]; exact eval_derivative_prod (fun j => ι (c j)) (hι.comp hc) b
  have hts : ∀ b, ∃ t s, a.red s ≠ 0 ∧ a.red t = a.red s * c b := by
    intro b
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hK' b)
    have hcl : Subring.closure (Set.range (ι.comp a.red)) ≤ (ι.comp a.red).range :=
      Subring.closure_le.2 (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    obtain ⟨t, rfl⟩ := hcl hy
    obtain ⟨s, rfl⟩ := hcl hz
    have hs : a.red s ≠ 0 := by
      intro h0
      rw [RingHom.comp_apply, RingHom.comp_apply, h0, map_zero, div_zero] at hyz
      exact hcne b hyz.symm
    refine ⟨t, s, hs, hι ?_⟩
    have hs' : ι (a.red s) ≠ 0 := by rw [ne_eq, map_eq_zero_iff ι hι]; exact hs
    rw [map_mul, ← hyz]
    simp only [RingHom.comp_apply]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hs']
  have hrange : ∀ b, ∃ x, G x = ι (c b) := by
    intro b
    obtain ⟨t, s, hs, he⟩ := hts b
    have hu : IsUnit (toHat a.P s) := (isUnit_iff G _).2 (by
      rw [hGe, RingHom.comp_apply, ne_eq, map_eq_zero_iff ι hι]; exact hs)
    refine ⟨toHat a.P t * ((hu.unit⁻¹ : (Hat a.P)ˣ) : Hat a.P), ?_⟩
    have hs' : ι (a.red s) ≠ 0 := by rw [ne_eq, map_eq_zero_iff ι hι]; exact hs
    rw [map_mul, map_units_inv, IsUnit.unit_spec, hGe, hGe]
    simp only [RingHom.comp_apply]
    rw [he, map_mul]
    rw [mul_comm (ι (a.red s)), mul_assoc, mul_inv_cancel₀ hs', mul_one]
  have hroots : ∀ h : Y.T[X], h.coeff 0 = 1 → h.natDegree ≤ p → h.map a.red = ∏ b, (1 - C (c b) * X) →
      ∃ α : ZMod p → Hat a.P, h.map (toHat a.P) = ∏ b, (1 - C (α b) * X) ∧ ∀ b, G (α b) = ι (c b) := by
    intro h h0 hd hm
    have h0' : (h.map (toHat a.P)).coeff 0 = 1 := by rw [coeff_map, h0, map_one]
    have hd' : (h.map (toHat a.P)).natDegree ≤ p := natDegree_map_le.trans hd
    have hf := reflect_monic h0' hd'
    have hfd : (reflect p (h.map (toHat a.P))).natDegree = Fintype.card (ZMod p) := by
      rw [ZMod.card]
      refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl hd')) (le_natDegree_of_ne_zero ?_)
      rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0']; exact one_ne_zero
    have hmap : (reflect p (h.map (toHat a.P))).map G = ∏ b, (X - C (ι (c b))) := by
      rw [← reflect_map, Polynomial.map_map, hGc, ← Polynomial.map_map, hm, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
      exact reflect_prod' _
    obtain ⟨α, hα, hGα⟩ := hensel_split G _ hf hfd (fun b => ι (c b)) (hι.comp hc) hmap hrange
    refine ⟨α, ?_, hGα⟩
    rw [← reflect_reflect (N := p) (h.map (toHat a.P)), hα]
    have := reflect_prod (Finset.univ : Finset (ZMod p)) α
    rwa [Finset.card_univ, ZMod.card] at this
  obtain ⟨α, hα, hGα⟩ := hroots (Y.H w) (Y.H_deg w hw.1 (by simp [hlev])).1 (Y.H_deg w hw.1 (by simp [hlev])).2 hH
  obtain ⟨β, hβ, hGβ⟩ := hroots (ρ.poly g) (det_poly ρ g).1 (by simpa using (det_poly ρ g).2) hP
  have hRed : ∀ (x : Hat a.P) b, G x = ι (c b) → a.Red x (D₀.ξ b g) := by
    intro x b hx
    obtain ⟨t, s, hs, he⟩ := hts b
    refine ⟨t, s, by simpa [AxOn.P, RingHom.mem_ker] using hs, (not_isUnit_iff G _).2 ?_, he⟩
    rw [map_sub, map_mul, hx, hGe, hGe]
    simp only [RingHom.comp_apply]
    rw [he, map_mul, mul_comm, sub_self]
  refine ⟨α, β, hα, hβ, fun i => hRed _ i (hGα i), fun i => hRed _ i (hGβ i), fun i => ⟨?_, ?_⟩,
    fun i j hij => ⟨?_, ?_⟩, fun i => (not_isUnit_iff G _).2 (by rw [map_sub, hGα, hGβ, sub_self])⟩
  · exact (isUnit_iff G _).2 (by rw [hGα]; exact hcne i)
  · exact (isUnit_iff G _).2 (by rw [hGβ]; exact hcne i)
  · exact (isUnit_iff G _).2 (by rw [map_sub, hGα, hGα, sub_ne_zero]; exact fun h => hij (hc (hι h)))
  · exact (isUnit_iff G _).2 (by rw [map_sub, hGβ, hGβ, sub_ne_zero]; exact fun h => hij (hc (hι h)))

end ArtinGaloisProofs.ReflectProductPolynomial
