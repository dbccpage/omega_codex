import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.ExistenceAndTwists
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace EssSquareIntegrableRec
variable {x : LF} {n : ℕ}
def chi (x : LF) (t : ℝ) : x.Kˣ →* ℂˣ where
  toFun z := Units.mk0 ((‖(z : x.K)‖ : ℂ) ^ (t : ℂ)) (by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact (norm_ne_zero_iff.2 z.ne_zero) (by exact_mod_cast h.1))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _)
theorem chi_val (t : ℝ) (z : x.Kˣ) : (chi x t z : ℂ) = (‖(z : x.K)‖ : ℂ) ^ (t : ℂ) := rfl
theorem chi_cont (t : ℝ) : Continuous (chi x t) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  show Continuous fun z : x.Kˣ => (‖(z : x.K)‖ : ℂ) ^ (t : ℂ)
  refine Continuous.cpow (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)) continuous_const
    fun z => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 z.ne_zero)
theorem chi_eq {t : ℝ} {χ : x.Kˣ →* ℂˣ} (h : ∀ z, (χ z : ℂ) = (‖(z : x.K)‖ : ℂ) ^ (t : ℂ)) : χ = chi x t :=
  MonoidHom.ext fun z => Units.ext (h z)
theorem chi_artinMap_eq_norm_pow {a : ArtinMapFamily} (hA : IsArt a) (t : ℝ) (w : x.W) : (chi x t (a x w) : ℂ) = nrm (t : ℂ) w := by
  rw [chi_val, (hA x).2.1 w, nrm]
  have e1 : (((x.q : ℝ) ^ deg w : ℝ) : ℂ) ^ (t : ℂ) = ((((x.q : ℝ) ^ ((deg w : ℝ) * t) : ℝ)) : ℂ) := by
    rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_intCast,
      Complex.ofReal_cpow (zpow_nonneg (Nat.cast_nonneg _) _)]
  rw [e1, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl
theorem tw_inv {σ τ : Irr x n} {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ⁻¹ τ) : τ.IsDetCharacterTwist χ σ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [he, LinearEquiv.symm_apply_apply, map_smul, LinearEquiv.symm_apply_apply, smul_smul]
  simp
theorem sum_tw {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {σ τ : Irr x n} {t : ℝ} (h : σ.IsDetCharacterTwist (chi x t) τ) :
    WD.IsSum (fun _ : Unit => r x n σ) (fun _ => (t : ℂ)) (r x n τ) := by
  obtain ⟨X, h1, h2⟩ := hL.2.2.tw x n σ τ _ (chi_cont t) h
  refine ⟨by simp, fun _ => X.val, ?_, fun _ => ⟨h1, fun w => ?_⟩⟩
  · rw [iSup_unique, LinearMap.range_eq_top]
    exact (Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit)
  · rw [h2, chi_artinMap_eq_norm_pow hL.1]
theorem par_tw {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (h2 : PSum) (M : LocalFieldModel x) {σ τ : Irr x n} {t : ℝ}
    (h : σ.IsDetCharacterTwist (chi x t) τ) : M.par (r x n τ) = shift t (M.par (r x n σ)) := by
  have := (h2 x M Unit (fun _ => n) (fun _ => r x n σ) (fun _ => t) n (r x n τ)).1 (sum_tw hL h)
  simpa using this
theorem ess_pos {U : WD x n} {t : ℝ} (h : U.IsEssentiallyDiscreteParameter t) : 0 < n := by
  obtain ⟨⟨m, k, V, hV, e, -⟩, -⟩ := h
  have := hV.1
  rw [e]
  positivity
theorem ex_tw (I : GenericInducedData) (σ : Irr x n) (t : ℝ) : ∃ σ₀ : Irr x n, σ₀.IsDetCharacterTwist (chi x t) σ := by
  have g : (AutomorphicRepresentationsGL.twC σ.rp ((chi x t)⁻¹.comp GeneralLinearGroup.det)).Good :=
    LocalCoefficients.SteinbergJacquetFiltration.good_twist_det (I.good x n σ) (by
      have := (chi_cont (x := x) t).inv
      exact this)
  obtain ⟨σ₀, h⟩ := I.ex x n _ g
  refine ⟨σ₀, tw_inv ((I.tw x n σ σ₀ _).2 ?_)⟩
  rw [h]
  exact ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
end EssSquareIntegrableRec
open EssSquareIntegrableRec
theorem essSquareIntegrableIffRec_of_genericInducedData (I : GenericInducedData) (hM : MOD) (h0 : ModelNonempty) (h1 : PSp) (h2 : PSum) (h3 : Harmonic) : EssSquareIntegrableIffRec := by
  intro a ε r hL x n σ t
  obtain ⟨M⟩ := h0 x
  have hD := (h3 a ε r hL).1
  constructor
  · rintro ⟨hn, σ₀, χ, hl, hχ, hw⟩
    rw [chi_eq hχ] at hw
    obtain ⟨b, hb⟩ := ((h1 x M).2.2 n _ 0).1 ((hD x n σ₀ hn).1 hl)
    refine ((h1 x M).2.2 n _ t).2 ⟨b, ?_⟩
    rw [par_tw hL h2 M hw, hb]
    simp [shift]
  · intro h
    have hn := ess_pos h
    obtain ⟨b, hb⟩ := ((h1 x M).2.2 n _ t).1 h
    obtain ⟨σ₀, hw⟩ := ex_tw I σ t
    refine ⟨hn, σ₀, chi x t, (hD x n σ₀ hn).2 (((h1 x M).2.2 n _ 0).2 ⟨b, ?_⟩), chi_val t, hw⟩
    have e := par_tw hL h2 M hw
    rw [hb] at e
    have e2 := congrArg (shift (-t)) e
    rw [shift_shift] at e2
    simpa [shift] using e2.symm
theorem hta (K : EpsilonFactorProperties) (h1 : EssSquareIntegrableIffRec) (h2 : Further) : HTa := by
  intro a ε r hL
  have hC := (h2.2 a ε r hL).1
  have hP := (h2.2 a ε r hL).2
  have hlang : ∀ (x : LF) {n k : ℕ} {d : Fin k → ℕ} {σ : ∀ i, Irr x (d i)} {π : Irr x n}, IsLanglandsQuotientOnParameters r σ π → IsLanglandsQuotient₂ σ π :=
    fun x _ _ _ σ _ ⟨⟨t, ht, he⟩, hq⟩ => ⟨⟨t, ht, fun i => (h1 a ε r hL x _ (σ i) (t i)).2 (he i)⟩, hq⟩
  have hpos : ∀ (x : LF) {n k : ℕ} {d : Fin k → ℕ} {σ : ∀ i, Irr x (d i)} {π : Irr x n}, IsLanglandsQuotientOnParameters r σ π →
      ∀ i, 0 < d i ∧ (σ i).Generic := fun x _ _ _ σ _ ⟨⟨t, _, he⟩, _⟩ i =>
    ⟨ess_pos (he i), (hC x).2.2 _ (σ i) (t i) (he i)⟩
  have L := hL.2.2
  refine ⟨L.inj, L.surj, fun x D n m π π' U U' Φ hT hU hΦ => ?_, L.tw, L.cc, L.dual⟩
  obtain ⟨k, d, σ, hσ⟩ := (hC x).2.1 n π
  obtain ⟨l, d', τ, hτ⟩ := (hC x).2.1 m π'
  have ex : ∀ i j, ∃ f : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ), GenericPairFactors D (σ i) (τ j) f.1 f.2.1 f.2.2 := fun i j =>
    ((hP x D).1 _ _ (σ i) (τ j) (hpos x hσ i).1 (hpos x hτ j).1 (hpos x hσ i).2 (hpos x hτ j).2).exists
  choose f hf using ex
  obtain ⟨e1, e2, e3⟩ := (hP x D).2 n m k l d d' σ τ π π' (fun i j => (f i j).1) (fun i j => (f i j).2.1)
    (fun i j => (f i j).2.2) U U' Φ hσ hτ hf hT hU hΦ
  exact ⟨k, l, d, d', σ, τ, _, _, _, hlang x hσ, hlang x hτ, hf, e1, e2, e3⟩
end LocalCorrespondence
end
