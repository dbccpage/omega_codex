import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.FarTwistExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}


theorem farReg (hT : MC.Small T x) (A : FiniteBanachAlgebra C) [IsLocalRing A] {ι₀ : 𝕆 R →+* A} (pt₀ : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι₀) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
      Regular (atU (pt₀.point.evHom y.2)) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  obtain ⟨M0, hM0⟩ := pt₀.point.bdd
  obtain ⟨M1, ρ1, hρ0, hρ1, hφ⟩ := pt₀.point.comp (algebraMap R (𝕆 R))
  set M : ℝ := max (max M0 M1) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨ka, hka⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (8 * M) by positivity) hρ1
  obtain ⟨kb, hkb⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (8 * M) by positivity) (inv_lt_one_of_one_lt₀ p1)
  set k := ka + kb with hk
  have bound1 : M1 * ρ1 ^ (k + 1) ≤ 1 / 8 := by
    have h1 : ρ1 ^ (k + 1) ≤ ρ1 ^ ka := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    have h2 : M1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    calc M1 * ρ1 ^ (k + 1) ≤ M * ρ1 ^ ka := mul_le_mul h2 h1 (by positivity) hMpos.le
      _ ≤ M * (1 / (8 * M)) := mul_le_mul_of_nonneg_left hka.le hMpos.le
      _ = 1 / 8 := by field_simp
  have bound2 : M0 * ((p : ℝ)⁻¹) ^ (k + 1) ≤ 1 / 8 := by
    have h1 : ((p : ℝ)⁻¹) ^ (k + 1) ≤ ((p : ℝ)⁻¹) ^ kb :=
      pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ p1).le (by omega)
    have h2 : M0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    calc M0 * ((p : ℝ)⁻¹) ^ (k + 1) ≤ M * ((p : ℝ)⁻¹) ^ kb := mul_le_mul h2 h1 (by positivity) hMpos.le
      _ ≤ M * (1 / (8 * M)) := mul_le_mul_of_nonneg_left hkb.le hMpos.le
      _ = 1 / 8 := by field_simp
  obtain ⟨g0, hg0⟩ := 𝒯.onto 𝒯.E.γ
  set g := (g0 ^ (p - 1)) ^ (p ^ k) with hg
  have hγ : Multiplicative.toAdd (𝒯.E.ℓ 𝒯.E.γ) ≠ 0 := fun h =>
    𝒯.E.ℓ_γ (by rw [← ofAdd_toAdd (𝒯.E.ℓ 𝒯.E.γ), h, ofAdd_zero])
  have hℓ : Multiplicative.toAdd (𝒯.E.ℓ (𝒯.π g)) ≠ 0 := by
    simp only [hg, map_pow, hg0, toAdd_pow]
    exact smul_ne_zero (pow_ne_zero _ hp.ne_zero) (smul_ne_zero (by have := hp.two_le; omega) hγ)
  have hle : 𝒯.far 𝔈 t C m ≤ ⨆ r : ℝ, ⨆ (_ : r < 1), comap (fun x : Vec.Pt u.K × Chars 𝒯.G C.C => x.1.n) atTop ⊓
      𝓟 {y | ∀ (g : 𝒯.G), ‖((y.2 g : C.C)) - (algebraMap ℂ_[p] C.C) (Vec.ex 𝔈 (Multiplicative.toAdd (𝒯.E.ℓ g) / (p : ℚ_[p]) ^ y.1.n))‖ ≤ r} := by
    unfold ArtinAllFields.EF.Companions₂.Torus.far
    exact inf_le_left.trans inf_le_right
  have hfar : ∀ᶠ y in 𝒯.far 𝔈 t C m, (1 : ℝ) / 2 < ‖((y.2 (𝒯.π g) : C.C)) - 1‖ := by
    refine Filter.Eventually.filter_mono hle ?_
    refine eventually_iSup.2 fun r => eventually_iSup.2 fun hr => ?_
    rw [eventually_inf_principal]
    have hex := FarRegAux.ex_far 𝔈 hℓ (s := max r (1 / 2)) (max_lt hr (by norm_num))
    filter_upwards [tendsto_comap.eventually hex] with y hy hS
    have h1 := hS (𝒯.π g)
    set z : C.C := algebraMap ℂ_[p] C.C (Vec.ex 𝔈 (Multiplicative.toAdd (𝒯.E.ℓ (𝒯.π g)) / (p : ℚ_[p]) ^ y.1.n)) with hz
    have hz1 : ‖z - 1‖ = ‖Vec.ex 𝔈 (Multiplicative.toAdd (𝒯.E.ℓ (𝒯.π g)) / (p : ℚ_[p]) ^ y.1.n) - 1‖ := by
      rw [hz, ← map_one (algebraMap ℂ_[p] C.C), ← map_sub, norm_algebraMap']
    have hu := IsUltrametricDist.norm_add_le_max (z - ((y.2 (𝒯.π g) : C.C))) (((y.2 (𝒯.π g) : C.C)) - 1)
    rw [sub_add_sub_cancel] at hu
    have hmr := le_max_left r (1 / 2)
    have hmh := le_max_right r (1 / 2)
    have h2 : ‖z - (y.2 (𝒯.π g) : C.C)‖ ≤ r := by rw [norm_sub_rev]; exact h1
    rcases le_max_iff.1 hu with h | h
    · linarith
    · linarith
  filter_upwards [hfar] with y hy
  set f := atU (pt₀.point.evHom y.2) with hf
  set s : C.C := (y.2 (𝒯.π g) : C.C) with hs
  set ρ := cpt x u with hρ
  have fA : ∀ a : R, f (algebraMap R _ a) = ι₀ (algebraMap R (𝕆 R) a) := by
    intro a
    show ev ι₀ (Iwasawa.mapCoeff _ (algebraMap R (𝕆 R)) (algebraMap R _ a)) y.2 = _
    rw [ev_mapCoeff, ev_algebraMap]
    rfl
  have fO : ∀ γ, f (Iwasawa.of R γ) = algebraMap C.C A (y.2 γ) := by
    intro γ
    show ev ι₀ (Iwasawa.mapCoeff _ (algebraMap R (𝕆 R)) (Iwasawa.of R γ)) y.2 = _
    rw [ev_mapCoeff, ev_of]
  have fB : ∀ z, ‖f z‖ ≤ M0 := fun z => norm_ev_le hM0 _ _
  have e1 : ∀ g i j, (locTw 𝒯.π ρ g).map f i j = f (Iwasawa.of R (𝒯.π g)) * f (algebraMap R _ (ρ g i j)) := by
    intro g i j
    simp [locTw, MatRep.twist, MatRep.base]
  have hent : ∀ i j, ‖ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j))‖ ≤ 1 / 8 := by
    intro i j
    have hρh : ∀ i j, (ρ (g0 ^ (p - 1)) - 1) i j ∈ maximalIdeal R := fun i j => hT.one _ i j
    have hmem := FarRegAux.matrix_pow_prime_pow_sub_one_mem_pow hp (PComplete.mem_maximalIdeal p R) _ hρh k i j
    rw [hg, map_pow]
    exact (hφ (k + 1) _ hmem).trans bound1
  have heps : ‖f (padicIntHom p _ (fixingCyclotomicCharacter g : ℤ_[p])) - 1‖ ≤ 1 / 8 := by
    obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], ((fixingCyclotomicCharacter g : ℤ_[p]ˣ) : ℤ_[p]) - 1 = z * (p : ℤ_[p]) ^ (k + 1) := by
      set c := fixingCyclotomicCharacter g0 with hc
      have hw : ((c : ℤ_[p]) ^ (p - 1)) - 1 ∈ maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one,
          ZMod.pow_card_sub_one_eq_one ((c.isUnit.map PadicInt.toZMod).ne_zero), sub_self]
      have hpm : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
      have := SModEq.pow_pow_add_one hpm (SModEq.sub_mem.2 hw) k
      rw [one_pow, SModEq.sub_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton'] at this
      obtain ⟨z, hz⟩ := this
      refine ⟨z, ?_⟩
      rw [hg, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact hz.symm
    have e : padicIntHom p (Iwasawa R 𝒯.G) (fixingCyclotomicCharacter g : ℤ_[p]) - 1 = padicIntHom p _ z * (p : Iwasawa R 𝒯.G) ^ (k + 1) := by
      rw [← map_one (padicIntHom p (Iwasawa R 𝒯.G)), ← map_sub, hz, map_mul, map_pow, map_natCast]
    have hpA : ‖(p : A)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℂ_[p] A), norm_algebraMap', ArtinSoluble.L.Pow.norm_p p ℂ_[p]]
    rw [← map_one f, ← map_sub, e, map_mul, map_pow, map_natCast]
    calc ‖f (padicIntHom p _ z) * (p : A) ^ (k + 1)‖ ≤ ‖f (padicIntHom p _ z)‖ * ‖(p : A)‖ ^ (k + 1) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
      _ ≤ M0 * (p : ℝ)⁻¹ ^ (k + 1) := by
          rw [hpA]; exact mul_le_mul_of_nonneg_right (fB _) (by positivity)
      _ ≤ 1 / 8 := bound2
  have hs1 : 1 / 2 < ‖s - 1‖ := hy
  have hsne : s - 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  set sA : A := algebraMap C.C A s with hsA
  set tA : A := algebraMap C.C A (s - 1) with htA
  set cA : A := algebraMap C.C A (s - 1)⁻¹ with hcA
  have htc : cA * tA = 1 := by rw [hcA, htA, ← map_mul, inv_mul_cancel₀ hsne, map_one]
  have htA' : tA = sA - 1 := by rw [htA, hsA, map_sub, map_one]
  have hinv : ‖s - 1‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hcn : ‖cA‖ ≤ 2 := by rw [hcA, norm_algebraMap', norm_inv]; exact hinv
  have hcs : ‖cA * sA‖ ≤ 3 := by
    rw [hcA, hsA, ← map_mul, norm_algebraMap', norm_mul, norm_inv]
    have hsn : ‖s‖ ≤ ‖s - 1‖ + 1 := by
      calc ‖s‖ = ‖(s - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖s - 1‖ + ‖(1 : C.C)‖ := norm_add_le _ _
        _ = ‖s - 1‖ + 1 := by rw [norm_one]
    calc ‖s - 1‖⁻¹ * ‖s‖ ≤ ‖s - 1‖⁻¹ * (‖s - 1‖ + 1) := mul_le_mul_of_nonneg_left hsn (by positivity)
      _ = 1 + ‖s - 1‖⁻¹ := by field_simp
      _ ≤ 3 := by linarith
  have hrg : ∀ i j, (locTw 𝒯.π ρ g).map f i j = sA * (ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j)) + (1 : Matrix (Fin N) (Fin N) A) i j) := by
    intro i j
    rw [e1, fO, fA, Matrix.sub_apply, map_sub, map_sub, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [hsA, hs]
  have hone : ∀ i j, ‖(1 : Matrix (Fin N) (Fin N) A) i j‖ ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  set e := f (padicIntHom p _ (fixingCyclotomicCharacter g : ℤ_[p])) with he
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · set F0 : Matrix (Fin N) (Fin N) A := fun i j => sA * ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j)) with hF0
    have hQe : (locTw 𝒯.π ρ g).map f - 1 = tA • (1 : Matrix (Fin N) (Fin N) A) + F0 := by
      ext i j
      rw [Matrix.sub_apply, hrg, Matrix.add_apply, Matrix.smul_apply, htA', hF0, smul_eq_mul]
      ring
    have hQ := FarRegAux.isUnit_smul_add tA cA htc F0 (η := 3 / 8) (by norm_num) (by norm_num) fun i j => by
      rw [hF0, ← mul_assoc]
      calc ‖cA * sA * ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j))‖ ≤ ‖cA * sA‖ * ‖ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j))‖ :=
            norm_mul_le _ _
        _ ≤ 3 * (1 / 8) := mul_le_mul hcs (hent i j) (norm_nonneg _) (by norm_num)
        _ = 3 / 8 := by norm_num
    rw [← hQe] at hQ
    exact FarRegAux.mulVec_mem _ hQ v fun i => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact hv g i
  · set F1 : Matrix (Fin N) (Fin N) A := fun i j => sA * ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j)) -
        (e - 1) * (1 : Matrix (Fin N) (Fin N) A) i j with hF1
    have hQe : (locTw 𝒯.π ρ g).map f - e • (1 : Matrix (Fin N) (Fin N) A) = tA • (1 : Matrix (Fin N) (Fin N) A) + F1 := by
      ext i j
      rw [Matrix.sub_apply, hrg, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, htA', hF1, smul_eq_mul, smul_eq_mul]
      ring
    have hQ := FarRegAux.isUnit_smul_add tA cA htc F1 (η := 5 / 8) (by norm_num) (by norm_num) fun i j => by
      rw [hF1, mul_sub, ← mul_assoc, ← mul_assoc]
      calc ‖cA * sA * ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j)) - cA * (e - 1) * (1 : Matrix (Fin N) (Fin N) A) i j‖
          ≤ ‖cA * sA * ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j))‖ + ‖cA * (e - 1) * (1 : Matrix (Fin N) (Fin N) A) i j‖ :=
            norm_sub_le _ _
        _ ≤ ‖cA * sA‖ * ‖ι₀ (algebraMap R (𝕆 R) ((ρ g - 1) i j))‖ + ‖cA‖ * ‖e - 1‖ * ‖(1 : Matrix (Fin N) (Fin N) A) i j‖ :=
            add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        _ ≤ 3 * (1 / 8) + 2 * (1 / 8) * 1 := by
            gcongr <;> first | exact hcs | exact hent i j | exact hcn | exact heps | exact hone i j
        _ = 5 / 8 := by norm_num
    rw [← hQe] at hQ
    exact FarRegAux.vecMul_mem _ hQ v fun i => by
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]; exact hv g i

end ArtinAllFieldsProofs.PowerSeriesAlongArc
