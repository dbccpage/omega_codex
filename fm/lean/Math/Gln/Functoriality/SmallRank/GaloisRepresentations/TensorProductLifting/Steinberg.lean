import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergLocus

open scoped Matrix NumberField

namespace TensorProductLifting.ST
open GaloisComparison
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

theorem exp_sub_one_pow {A : Type} [Ring A] [Algebra ℚ A] {M : A} {m j : ℕ} (h0 : M ^ m = 0)
    (h : M ^ j ≠ 0) : (IsNilpotent.exp M - 1) ^ j ≠ 0 := by
  let Y : A := ∑ i ∈ Finset.range m, ((i + 1 + 1).factorial : ℚ)⁻¹ • M ^ i
  have c : Commute M Y := Commute.sum_right _ _ _ fun i _ => ((Commute.refl M).pow_right i).smul_right _
  have e : IsNilpotent.exp M - 1 = M * (1 + M * Y) := by
    rw [IsNilpotent.exp_eq_sum (k := m + 1 + 1) (by rw [pow_succ, pow_succ, h0]; simp),
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Y, mul_add, Finset.mul_sum, mul_smul_comm, ← pow_succ']
    simp [add_comm]
  have u : IsUnit (1 + M * Y) := (c.isNilpotent_mul_right ⟨m, h0⟩).isUnit_one_add
  rw [e, Commute.mul_pow ((Commute.one_right M).add_right ((Commute.refl M).mul_right c))]
  exact fun z => h ((u.pow _).mul_left_eq_zero.1 z)

theorem cyclotomicCharacter_eq_one_of_mem_inertia₃ {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {g : G} (hg : g ∈ Ine P) : cyclotomicCharacter Qb l g.toRingEquiv = 1 := by
  have hp : l.Prime := Fact.out
  refine Units.ext ((PadicInt.ext_of_toZModPow).1 fun n => ?_)
  rw [cyclotomicCharacter.toZModPow, Units.val_one, map_one]
  symm
  refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
  have hz : (t : Qb) ^ l ^ n = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
  let y : Zb := ⟨t, IsIntegral.of_pow (pow_pos hp.pos n) (hz ▸ isIntegral_one)⟩
  have : g (t : Qb) = t := congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) (r := l ^ n)
    (fun c => hl (hP.isPrime.mem_of_pow_mem n (by simpa using c)))
    (NumberField.RingOfIntegers.ext hz) hg)
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
  exact this

variable {m : ℕ} {W : World m} {Q : ℕ → ℕ}

theorem st_irr (C : W.GaloisRepCompatibility) (L : MaassForm.ExplicitHypotheses.CitedLocalFacts W) : ∀ F E₀ π, W.RC F E₀ π →
    ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) (N : Fld), P.IsMaximal → (l : Zb) ∉ P → W.st π P →
    FiniteDimensional ℚ N → F ⊔ E₀ ≤ N → Irr (Gal N) (gen (W.r π l ι)) := by
  intro F E₀ π h l _ ι P N hP hl hs hN hle V hV
  have hr := C.isRep h ι
  obtain ⟨σ, hσ, n1, n2⟩ := L.special_regular l _ P _ h.fd hP hl (hr.mono loc_le)
    (C.sp h ι hP hs fun a => absurd a hl)
  let e := Matrix.toLinAlgEquiv' (R := Ql l) (n := Fin m)
  let r : Gal (F ⊔ E₀) →* Module.End (Ql l) (Fin m → Ql l) :=
    { toFun := fun g => e (gen (W.r π l ι) g).val
      map_one' := by simp [hr.1.gen.one]
      map_mul' := fun a b => by simp [hr.1.gen a a.2 b b.2] }
  have st : ∀ (p : Submodule (Ql l) (Fin m → Ql l)) g, p.map (r g) ≤ p ↔
      ∀ v ∈ p, (gen (W.r π l ι) g).val *ᵥ v ∈ p := fun p g => by
    rw [Submodule.map_le_iff_le_comap]; rfl
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ResidualImage.steinberg_liftingRing_properties.2.2.2.2.2.2.1 _ (Ql l) _ r ⟨σ, hσ.2⟩ 1 (r ⟨σ, hσ.2⟩) ((Gal N).subgroupOf _)
    Subgroup.FiniteIndex.index_ne_zero (fun p hp => ?_) (one_smul _ _).symm ?_ ?_ V
    fun g hg => (st V g).2 (hV g hg)
  · obtain ⟨p', a, b⟩ := L.ss π h.pol l ι p fun g hg => (st p ⟨g, h.fld ▸ hg⟩).1 (hp _)
    exact ⟨p', fun g => (st p' g).2 (a g (by rw [h.fld]; exact g.2)), b⟩
  · have := n1.map e
    rwa [map_sub, map_one] at this
  · intro z
    refine n2 (e.injective ?_)
    rw [map_pow, map_sub, map_one, map_zero]
    rwa [Module.finrank_fin_fun] at z

theorem st_lift (hm : 1 ≤ m) (hK : Kummer) (L : MaassForm.ExplicitHypotheses.CitedLocalFacts W) : ∀ (l : ℕ) [Fact l.Prime] (k : Fld)
    (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → loc k P ≤ Gal (cyc l) →
    ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧ (∀ g ∈ loc k P, red ρ g = 1) ∧ W.sp l k P ρ := by
  classical
  intro l _ k P hk hP hl hc
  obtain ⟨κ, c1, c2, c3, σ, hσ, c4⟩ := hK l k P hk hP hl
  let ε₀ : G →* ℤ_[l]ˣ := (cyclotomicCharacter Qb l).comp (MulSemiringAction.toRingAut G Qb)
  let ε : loc k P →* ℚ_[l] := (PadicInt.Coe.ringHom (p := l)).toMonoidHom.comp
    ((Units.coeHom _).comp (ε₀.comp (loc k P).subtype))
  obtain ⟨a, ρ, d1, d2, -, -, d5, d6, d7⟩ := ResidualImage.steinberg_liftingRing_properties.2.2.2.2.2.2.2 (loc k P) l m ε (fun g => κ g)
    (by
      have h := Units.continuous_val.comp ((cyclotomicCharacter.continuous l ℚ Qb).comp
        (continuous_subtype_val (p := (· ∈ loc k P))))
      exact continuous_subtype_val.comp h)
    (continuousOn_iff_continuous_domRestrict.1 c1)
    (fun g => by
      have h1 : PadicInt.toZMod ((ε₀ g : ℤ_[l]) - 1) = 0 := by
        rw [map_sub, map_one, sub_eq_zero]
        exact congrArg Units.val (modCyclotomicCharacter_one (hc g.2))
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
        PadicInt.mem_nonunits] at h1
      exact h1)
    (fun g => c2 g) fun g h => c3 g g.2 h h.2
  let f := algebraMap ℚ_[l] (Ql l)
  have nf : ∀ x, ‖f x‖ = ‖x‖ := fun x => norm_algebraMap' _ x
  have n1 : ∀ i j, ‖(1 : Matrix (Fin m) (Fin m) ℚ_[l]) i j‖ ≤ 1 := fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have int : ∀ g i j, f (ρ g i j) ∈ Ol l := fun g i j => mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [nf, ← sub_add_cancel (ρ g i j) ((1 : Matrix (Fin m) (Fin m) ℚ_[l]) i j)]
    exact (Padic.nonarchimedean _ _).trans (max_le (d2 g i j).le (n1 i j)))
  let ρO : loc k P →* Matrix (Fin m) (Fin m) (Ol l) :=
    { toFun := fun g => Matrix.of fun i j => ⟨f (ρ g i j), int g i j⟩
      map_one' := by
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun g h => by
        ext i j; simp [Matrix.mul_apply] }
  let R : Rep m (Ol l) := fun g => if h : g ∈ loc k P then ρO.toHomUnits ⟨g, h⟩ else 1
  have hR : ∀ g : loc k P, (gen R g).val = (ρ g).map f := fun g => by
    ext i j; simp [gen, R, ρO]
  have rep : IsRep (loc k P) R := ⟨fun g hg h hh => by
      simp only [R, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), ← map_mul]; rfl,
    continuousOn_iff_continuous_domRestrict.2 (by
      have : (loc k P : Set G).domRestrict (fun g => (gen R g).val) = fun g => (ρ g).map f :=
        funext hR
      rw [this]
      exact d1.matrix_map (continuous_algebraMap _ _))⟩
  have hI : ∀ σ ∈ Ine P ⊓ Gal k, σ ∈ loc k P := fun σ hσ => ⟨Ine_le_Dec P hσ.1, hσ.2⟩
  have e1 : ∀ σ (hσ : σ ∈ Ine P ⊓ Gal k), ε ⟨σ, hI σ hσ⟩ = 1 := fun σ hσ => by
    change ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]).1 = 1
    rw [cyclotomicCharacter_eq_one_of_mem_inertia₃ hP hl hσ.1]; rfl
  have nil : ∀ σ, (κ σ • (l : ℚ_[l]) ^ a • ResidualImage.regularNilpotent ℚ_[l] m) ^ m = 0 := fun σ => by
    rw [smul_pow, smul_pow, d7]; simp
  refine ⟨R, rep, fun g hg => ?_, L.sp_of l k P R hk hP hl rep (fun s hs => ?_) ⟨σ, hσ, ?_⟩⟩
  · ext i j
    have := res_zero (x := (R g).val i j - (1 : Matrix _ _ (Ol l)) i j) (by
      have := d2 ⟨g, hg⟩ i j
      rw [← nf] at this
      convert this using 2
      by_cases h : i = j <;> simp [R, dif_pos hg, ρO, Matrix.one_apply, h])
    rw [map_sub, sub_eq_zero] at this
    simpa [red, Matrix.one_apply, apply_ite] using this
  · have := (IsNilpotent.isNilpotent_exp_sub_one ⟨m, nil s⟩).map f.mapMatrix
    rw [← d5 _ (e1 s hs), map_sub, map_one] at this
    rwa [hR ⟨s, hI s hs⟩]
  · have := exp_sub_one_pow (j := m - 1) (nil σ)
      (by rw [smul_pow]; exact smul_ne_zero (pow_ne_zero _ c4) (d6 hm))
    rw [← d5 _ (e1 σ hσ)] at this
    rw [hR ⟨σ, hI σ hσ⟩]
    intro z
    refine this (Matrix.map_injective f.injective ?_)
    change f.mapMatrix _ = f.mapMatrix 0
    rw [map_pow, map_sub, map_one, map_zero]
    exact z

theorem commute_exp {A : Type} [Ring A] [Algebra ℚ A] {g M : A} (h : Commute g M) :
    Commute g (IsNilpotent.exp M) :=
  Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem two_le_residueCard_of_isMaximal {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) :
    2 ≤ qq k P := by
  have := nf k
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.under _ P).ne_top
  exact Finite.one_lt_card

theorem steinberg_of_simB₂ (hm : 1 ≤ m) (C : W.GaloisRepCompatibility) (T : W.AutomorphyTheorems) (L : MaassForm.ExplicitHypotheses.CitedLocalFacts W) (hG : SteinbergDeformationData W) :
    ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) ρ, P.IsMaximal →
    (l : Zb) ∉ P → W.sp l (F ⊔ E₀) P ρ → W.simB l (F ⊔ E₀) P (W.r π l ι) ρ → W.st π P := by
  intro F E₀ π h l _ ι P ρ hP hl hs hb
  obtain ⟨𝒲, deg, φ, τ, E, A, _, _, _, ρ₀, x, x', ψ, u, X, X', 𝔭, -, hφ, d1, d0, -, hx', sp, ss, sm,
    hu, hψ, fam, p1, p2, p3⟩ := hG l _ P ρ _ h.fd hP hl hs hb
  have hq := two_le_residueCard_of_isMaximal h.fd hP
  have : CharZero E := (algebraMap E (Ql l)).charZero
  obtain ⟨a, a0, ha⟩ := ResidualImage.steinberg_liftingRing_properties.2.2.2.1 𝒲 E A (Ql l) m _ deg φ τ ρ₀ x ψ u hq d1 sp ss
    (sm fun f e => (ResidualImage.steinberg_liftingRing_properties.2.2.1 E m _ _ _ hq sp f e).2) hu hψ fam 𝔭 p1 p2 x' p3
  have cp : ∀ w : 𝒲, (gen (W.r π l ι) w).val.charpoly = ∏ i : Fin m, (Polynomial.X -
      Polynomial.C ((a * ((qq (F ⊔ E₀) P : Ql l) ^ (i : ℕ))⁻¹) ^ (deg w).toAdd)) := fun w => by
    rw [← ha w]
    simp only [hx' w, Units.val_mul, Matrix.coe_units_inv]
    exact (Matrix.charpoly_units_conj X' _).symm
  obtain ⟨N, t, w, nN, hI, ⟨σ₀, hσ₀, t0⟩, rel, pu⟩ := L.pure F E₀ π h l ι P φ hP hl hφ
  have nt : ∀ σ, IsNilpotent (t σ • N) := fun σ => nN.smul _
  have ex : ∀ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), (gen (W.r π l ι) σ).val = IsNilpotent.exp (t σ • N) := by
    intro σ hσ
    obtain ⟨g, n, n0, g1, c, e⟩ := hI σ hσ
    obtain ⟨m1, m2⟩ := d0 σ hσ
    have := cp ⟨σ, m1⟩
    rw [m2, e] at this
    rw [e, ResidualImage.steinberg_liftingRing_properties.2.2.2.2.2.1 (Ql l) m n g _ n0 g1 (commute_exp (c.smul_right _))
      (IsNilpotent.isNilpotent_exp_sub_one (nt σ)) (by simpa using this), one_mul]
  have reg : N ^ (m - 1) ≠ 0 := by
    intro z
    refine (ResidualImage.steinberg_liftingRing_properties.2.2.2.2.1 _ m _ _ _ w (ι a⁻¹) hq hm (by simpa using a0) ?_ ?_ pu).1 ?_
    · have := cp φ⁻¹
      rw [map_inv, toAdd_inv, d1] at this
      rw [Matrix.charpoly_toLin']
      refine (Matrix.charpoly_map _ ι.toRingHom).trans ?_
      rw [show ((φ : G)⁻¹) = ((φ⁻¹ : 𝒲) : G) from rfl, this]
      simp [Polynomial.map_prod, mul_comm]
    · have := congrArg (fun M => Matrix.toLin' (M.map ι)) rel
      simp only [Matrix.map_mul] at this
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
        this, ← map_smul]
      congr 1
      ext i j; simp [Matrix.mul_apply]
    · rw [← Matrix.toLin'_pow]
      have : N.map ι ^ (m - 1) = 0 := by
        have := congrArg ι.toRingHom.mapMatrix z
        rwa [map_pow, map_zero] at this
      rw [this, map_zero]
  refine T.sp_st π h.pol l ι P hP hl ?_
  rw [h.fld]
  obtain ⟨k, hk⟩ := nt σ₀
  refine L.sp_of l _ P _ h.fd hP hl ((C.isRep h ι).mono loc_le)
    (fun σ hσ => ex σ hσ ▸ IsNilpotent.isNilpotent_exp_sub_one (nt σ)) ⟨σ₀, hσ₀, ?_⟩
  rw [ex σ₀ hσ₀]
  exact exp_sub_one_pow hk (by rw [smul_pow]; exact smul_ne_zero (pow_ne_zero _ t0) reg)

end TensorProductLifting.ST
