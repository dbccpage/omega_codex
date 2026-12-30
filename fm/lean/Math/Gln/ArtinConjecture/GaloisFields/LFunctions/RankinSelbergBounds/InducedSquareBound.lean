import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.BaseField
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.DirichletSeriesGrouping
set_option autoImplicit false
open NumberField Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4d
section gen
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def PrimePowerNorm (x : RamanujanSelberg.Pl K × ℕ) : ℕ := Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)
def cx (a : ArtinGalois.Pair.Dat K) (x : RamanujanSelberg.Pl K × ℕ) : ℝ := ‖a x.1 (x.2 + 1)‖ ^ 2 / ((x.2 + 1 : ℝ) * (PrimePowerNorm x : ℝ))

lemma zero_le_cx (a : ArtinGalois.Pair.Dat K) (x : RamanujanSelberg.Pl K × ℕ) : 0 ≤ cx a x := by
  unfold cx; positivity

lemma two_le_absNorm {E : Type} [Field E] [NumberField E] (w : RamanujanSelberg.Pl E) : 2 ≤ Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

lemma two_le_primePowerNorm (x : RamanujanSelberg.Pl K × ℕ) : 2 ≤ PrimePowerNorm x := by
  unfold PrimePowerNorm
  calc 2 ≤ Ideal.absNorm x.1.asIdeal := two_le_absNorm x.1
    _ = Ideal.absNorm x.1.asIdeal ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by have := two_le_absNorm x.1; omega) (by omega)

lemma absNorm_under (w : RamanujanSelberg.Pl K) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (HeightOneSpectrum.under (𝓞 F) w).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 F) w).asIdeal := ⟨rfl⟩
  have := (HeightOneSpectrum.under (𝓞 F) w).isMaximal
  have := w.isMaximal
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (HeightOneSpectrum.under (𝓞 F) w).asIdeal
    (HeightOneSpectrum.under (𝓞 F) w).isPrime (HeightOneSpectrum.under (𝓞 F) w).ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg]

lemma sum_inertia_le (v : RamanujanSelberg.Pl F) (t : Finset (RamanujanSelberg.Pl K)) (ht : ∀ w ∈ t, HeightOneSpectrum.under (𝓞 F) w = v) :
    ∑ w ∈ t, w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank (𝓞 F) (𝓞 K) := by
  haveI : Fintype (v.asIdeal.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  rw [← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  have hmem : ∀ w ∈ t, w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) := fun w hw =>
    ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal (ht w hw)).symm⟩⟩
  let φ : t → v.asIdeal.primesOver (𝓞 K) := fun w => ⟨w.1.asIdeal, hmem w.1 w.2⟩
  have hφ : Function.Injective φ := by
    intro a b h
    apply Subtype.ext
    exact HeightOneSpectrum.ext (congrArg Subtype.val h)
  let G : v.asIdeal.primesOver (𝓞 K) → ℕ := fun q => (q : Ideal (𝓞 K)).ramificationIdx (𝓞 F) * (q : Ideal (𝓞 K)).inertiaDeg (𝓞 F)
  calc ∑ w ∈ t, w.asIdeal.inertiaDeg (𝓞 F) = ∑ w : t, (w : RamanujanSelberg.Pl K).asIdeal.inertiaDeg (𝓞 F) :=
        (Finset.sum_coe_sort t _).symm
    _ ≤ ∑ w : t, G (φ w) := by
        apply Finset.sum_le_sum
        intro w _
        have := (w : RamanujanSelberg.Pl K).isPrime
        have := Ideal.ramificationIdx_pos (w : RamanujanSelberg.Pl K).asIdeal (𝓞 F)
        exact Nat.le_mul_of_pos_left _ this
    _ = ∑ q ∈ Finset.univ.image φ, G q := (Finset.sum_image fun a _ b _ h => hφ h).symm
    _ ≤ ∑ q, G q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

end gen

section gen2
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma ind_sq_le (a : ArtinGalois.Pair.Dat K) (v : RamanujanSelberg.Pl F) (n : ℕ) (hn : 0 < n)
    (hS : Summable fun x : RamanujanSelberg.Pl K × ℕ => if PrimePowerNorm x = Ideal.absNorm v.asIdeal ^ n then cx a x else 0) :
    ‖ArtinGalois.Pair.ind F a v n‖ ^ 2 / ((n : ℝ) * (Ideal.absNorm v.asIdeal : ℝ) ^ n) ≤
      (Module.finrank (𝓞 F) (𝓞 K) : ℝ) * ∑' x : RamanujanSelberg.Pl K × ℕ,
        if HeightOneSpectrum.under (𝓞 F) x.1 = v ∧ PrimePowerNorm x = Ideal.absNorm v.asIdeal ^ n then cx a x else 0 := by
  set Q : ℕ := Ideal.absNorm v.asIdeal with hQ
  set D : ℕ := Module.finrank (𝓞 F) (𝓞 K) with hD
  have hQ2 : 2 ≤ Q := two_le_absNorm v
  have hden : 0 < (n : ℝ) * (Q : ℝ) ^ n := by
    have : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    positivity
  set P : RamanujanSelberg.Pl K × ℕ → Prop := fun x => HeightOneSpectrum.under (𝓞 F) x.1 = v ∧ PrimePowerNorm x = Q ^ n with hP
  have hS' : Summable fun x : RamanujanSelberg.Pl K × ℕ => if P x then cx a x else 0 := by
    refine hS.of_nonneg_of_le (fun x => by split_ifs <;> simp [zero_le_cx]) (fun x => ?_)
    by_cases h : P x
    · rw [if_pos h, if_pos h.2]
    · rw [if_neg h]; split_ifs <;> simp [zero_le_cx]
  have htsum : 0 ≤ ∑' x, if P x then cx a x else 0 := tsum_nonneg fun x => by split_ifs <;> simp [zero_le_cx]
  set f : RamanujanSelberg.Pl K → ℕ := fun w => w.asIdeal.inertiaDeg (𝓞 F) with hf
  set h : RamanujanSelberg.Pl K → ℂ := fun w => ∑ᶠ (_ : w ∈ {w : RamanujanSelberg.Pl K | HeightOneSpectrum.under (𝓞 F) w = v}),
      if f w ∣ n then (f w : ℂ) * a w (n / f w) else 0 with hh
  have hind : ArtinGalois.Pair.ind F a v n = ∑ᶠ w, h w := rfl
  by_cases hfin : (Function.support h).Finite
  swap
  · rw [hind, finsum_of_infinite_support hfin]
    have : (‖(0:ℂ)‖ ^ 2 / ((n:ℝ) * (Q:ℝ) ^ n)) = 0 := by simp
    rw [this]; exact mul_nonneg (Nat.cast_nonneg _) htsum
  set t := hfin.toFinset with ht
  have hsum : ∑ᶠ w, h w = ∑ w ∈ t, h w := finsum_eq_sum h hfin
  have hmem : ∀ w ∈ t, HeightOneSpectrum.under (𝓞 F) w = v := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
    by_contra hc
    exact hw (by simp [h, hc])
  have hval : ∀ w ∈ t, h w = if f w ∣ n then (f w : ℂ) * a w (n / f w) else 0 := by
    intro w hw; simp [h, hmem w hw]
  set y : RamanujanSelberg.Pl K → ℝ := fun w => if f w ∣ n then ‖a w (n / f w)‖ else 0 with hy
  have hnorm : ∀ w ∈ t, ‖h w‖ = (f w : ℝ) * y w := by
    intro w hw; rw [hval w hw, hy]; dsimp only; split_ifs <;> simp
  have step1 : ‖ArtinGalois.Pair.ind F a v n‖ ≤ ∑ w ∈ t, (f w : ℝ) * y w := by
    rw [hind, hsum]
    calc _ ≤ ∑ w ∈ t, ‖h w‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl hnorm
  have step2 : (∑ w ∈ t, (f w : ℝ) * y w) ^ 2 ≤ (∑ w ∈ t, (f w : ℝ)) * ∑ w ∈ t, (f w : ℝ) * y w ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun i _ => Nat.cast_nonneg _)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  have step3 : (∑ w ∈ t, (f w : ℝ)) ≤ D := by
    have := sum_inertia_le (F := F) (K := K) v t hmem
    exact_mod_cast this
  have hy0 : 0 ≤ ∑ w ∈ t, (f w : ℝ) * y w ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have main : ‖ArtinGalois.Pair.ind F a v n‖ ^ 2 ≤ D * ∑ w ∈ t, (f w : ℝ) * y w ^ 2 := by
    calc ‖ArtinGalois.Pair.ind F a v n‖ ^ 2 ≤ (∑ w ∈ t, (f w : ℝ) * y w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) step1 2
      _ ≤ _ := step2
      _ ≤ _ := mul_le_mul_of_nonneg_right step3 hy0
  let g : RamanujanSelberg.Pl K → RamanujanSelberg.Pl K × ℕ := fun w => (w, n / f w - 1)
  set G : RamanujanSelberg.Pl K × ℕ → ℝ := fun x => if P x then cx a x else 0 with hG
  have hterm : ∀ w ∈ t, (f w : ℝ) * y w ^ 2 / ((n : ℝ) * (Q : ℝ) ^ n) = if f w ∣ n then G (g w) else 0 := by
    intro w hw
    by_cases hd : f w ∣ n
    · rw [if_pos hd]
      obtain ⟨j, hj⟩ := hd
      have hf0 : 0 < f w := Nat.pos_of_ne_zero (by rintro h0; rw [h0, zero_mul] at hj; omega)
      have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hj; omega)
      have hdiv : n / f w = j := by rw [hj, Nat.mul_div_cancel_left _ hf0]
      have hPg : P (g w) := by
        refine ⟨hmem w hw, ?_⟩
        show Ideal.absNorm w.asIdeal ^ (n / f w - 1 + 1) = Q ^ n
        rw [hdiv, Nat.sub_add_cancel hj0, absNorm_under (F := F) w, hmem w hw, ← pow_mul, ← hj]
      rw [hG]; dsimp only; rw [if_pos hPg]
      have hN : (PrimePowerNorm (g w) : ℝ) = (Q : ℝ) ^ n := by exact_mod_cast hPg.2
      unfold cx
      rw [hN]
      have hy' : y w = ‖a w j‖ := by rw [hy]; dsimp only; rw [if_pos ⟨j, hj⟩, hdiv]
      rw [hy']
      have hgw2 : (g w).2 = j - 1 := by simp only [g, hdiv]
      have hgw1 : (g w).1 = w := rfl
      rw [hgw2, hgw1, Nat.sub_add_cancel hj0]
      have hcast : ((j - 1 : ℕ) : ℝ) + 1 = j := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hnr : (n : ℝ) = (f w : ℝ) * j := by exact_mod_cast hj
      rw [hnr]
      have hfr : (0:ℝ) < f w := by exact_mod_cast hf0
      have hjr : (0:ℝ) < j := by exact_mod_cast hj0
      have hQr : (0:ℝ) < (Q:ℝ) ^ n := by positivity
      field_simp
    · rw [if_neg hd]
      have : y w = 0 := by rw [hy]; dsimp only; rw [if_neg hd]
      rw [this]; simp
  have hinj : ∀ x ∈ t.filter (fun w => f w ∣ n), ∀ x' ∈ t.filter (fun w => f w ∣ n), g x = g x' → x = x' :=
    fun x _ x' _ e => (Prod.ext_iff.1 e).1
  have step4 : (∑ w ∈ t, (f w : ℝ) * y w ^ 2) / ((n : ℝ) * (Q : ℝ) ^ n) ≤ ∑' x, G x := by
    rw [Finset.sum_div, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    calc ∑ w ∈ t.filter (fun w => f w ∣ n), G (g w) = ∑ x ∈ (t.filter (fun w => f w ∣ n)).image g, G x :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑' x, G x := hS'.sum_le_tsum _ (fun x _ => by rw [hG]; dsimp only; split_ifs <;> simp [zero_le_cx])
  calc ‖ArtinGalois.Pair.ind F a v n‖ ^ 2 / ((n : ℝ) * (Q : ℝ) ^ n) ≤ (D * ∑ w ∈ t, (f w : ℝ) * y w ^ 2) / ((n : ℝ) * (Q : ℝ) ^ n) :=
        div_le_div_of_nonneg_right main hden.le
    _ = D * ((∑ w ∈ t, (f w : ℝ) * y w ^ 2) / ((n : ℝ) * (Q : ℝ) ^ n)) := mul_div_assoc _ _ _
    _ ≤ D * ∑' x, G x := mul_le_mul_of_nonneg_left step4 (Nat.cast_nonneg _)

end gen2
end ArtinGaloisProofs.a4d
