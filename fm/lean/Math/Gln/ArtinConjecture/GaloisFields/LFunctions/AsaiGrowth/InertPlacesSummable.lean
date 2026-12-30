import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.FiniteEulerFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.NonsplitPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AW ArtinGalois.AW.Places

def IsProperPrimePower (n : ℕ) : Prop := ∃ l e : ℕ, l.Prime ∧ 2 ≤ e ∧ n = l ^ e

theorem summable_properPrimePower_rpow_neg {s : ℝ} (hs : 1 / 2 < s) :
    Summable (fun n : ℕ => if IsProperPrimePower n then (n : ℝ) ^ (-s) else 0) := by
  set r : ℝ := (2 : ℝ) ^ (-s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : Summable (fun b : ℕ => ((b + 2 : ℕ) : ℝ) ^ (-(2 * s))) := by
    have := Real.summable_nat_rpow.2 (show -(2 * s) < -1 by linarith)
    exact (summable_nat_add_iff 2).2 this |>.congr fun b => by push_cast; ring_nf
  have hg : Summable (fun e : ℕ => r ^ e) := summable_geometric_of_lt_one hr0 hr1
  have hh : Summable (fun x : ℕ × ℕ => ((x.1 + 2 : ℕ) : ℝ) ^ (-(2 * s)) * r ^ x.2) :=
    Summable.mul_of_nonneg (f := fun b : ℕ => ((b + 2 : ℕ) : ℝ) ^ (-(2 * s))) (g := fun e : ℕ => r ^ e) hb hg
      (fun b => by positivity) (fun e => pow_nonneg hr0 e)
  let rep : ℕ → ℕ × ℕ := fun n => if h : IsProperPrimePower n then (h.choose - 2, h.choose_spec.choose - 2) else (0, 0)
  have rep_spec : ∀ n, IsProperPrimePower n → n = ((rep n).1 + 2) ^ ((rep n).2 + 2) := by
    intro n h
    simp only [rep, dif_pos h]
    obtain ⟨hl, he, hn⟩ := h.choose_spec.choose_spec
    have h2 := hl.two_le
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel he]; exact hn
  have hbound : ∀ n, IsProperPrimePower n → (n : ℝ) ^ (-s) ≤ ((((rep n).1 + 2 : ℕ)) : ℝ) ^ (-(2 * s)) * r ^ (rep n).2 := by
    intro n h
    have e := rep_spec n h
    set b := (rep n).1
    set j := (rep n).2
    have key : ∀ x : ℝ, 2 ≤ x → ∀ j : ℕ, (x ^ (j + 2)) ^ (-s) ≤ x ^ (-(2 * s)) * r ^ j := by
      intro x hx j
      have hx0 : 0 < x := by linarith
      have e1 : (x ^ (j + 2)) ^ (-s) = x ^ (-(2 * s)) * (x ^ (-s)) ^ j := by
        rw [← Real.rpow_natCast x (j + 2), ← Real.rpow_mul hx0.le, ← Real.rpow_natCast (x ^ (-s)) j,
          ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 1; push_cast; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    rw [e]; push_cast
    exact key _ (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]) j
  have hinj : ∀ n ∈ {n : ℕ | IsProperPrimePower n}, ∀ m ∈ {n : ℕ | IsProperPrimePower n}, rep n = rep m → n = m := by
    intro n hn m hm h
    rw [rep_spec n hn, rep_spec m hm, h]
  refine summable_of_sum_le (c := ∑' x : ℕ × ℕ, ((x.1 + 2 : ℕ) : ℝ) ^ (-(2 * s)) * r ^ x.2)
    (fun n => by split_ifs <;> positivity) fun t => ?_
  calc ∑ n ∈ t, (if IsProperPrimePower n then (n : ℝ) ^ (-s) else 0) = ∑ n ∈ t.filter IsProperPrimePower, (n : ℝ) ^ (-s) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ t.filter IsProperPrimePower, ((((rep n).1 + 2 : ℕ)) : ℝ) ^ (-(2 * s)) * r ^ (rep n).2 :=
        Finset.sum_le_sum fun n hn => hbound n (Finset.mem_filter.1 hn).2
    _ = ∑ x ∈ (t.filter IsProperPrimePower).image rep, ((x.1 + 2 : ℕ) : ℝ) ^ (-(2 * s)) * r ^ x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => ((x.1 + 2 : ℕ) : ℝ) ^ (-(2 * s)) * r ^ x.2)
          fun n hn m hm h => hinj n (Finset.mem_filter.1 hn).2 m (Finset.mem_filter.1 hm).2 h).symm
    _ ≤ _ := hh.sum_le_tsum _ (fun x _ => by positivity)

theorem summable_comp_placeNorm {B : Places} (h : B.HasBoundedNormMultiplicity) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable (fun p : B.P => g (nm p)) := by
  obtain ⟨-, M, hM⟩ := h
  refine summable_of_sum_le (c := M * ∑' m : ℕ, g m) (fun p => hg0 _) fun u => ?_
  calc ∑ p ∈ u, g (nm p) = ∑ m ∈ u.image nm, ∑ p ∈ u.filter (fun p => nm p = m), g (nm p) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    _ = ∑ m ∈ u.image nm, ((u.filter (fun p => nm p = m)).card : ℝ) * g m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => g m) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ u.image nm, (M : ℝ) * g m := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (hg0 m)
        have hc : (u.filter (fun p => nm p = m)).card ≤ {p : B.P | nm p = m}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (fun p hp => by simp only [Finset.coe_filter] at hp; exact hp.2) (hM m).1
        exact_mod_cast hc.trans (hM m).2
    _ = M * ∑ m ∈ u.image nm, g m := by rw [Finset.mul_sum]
    _ ≤ M * ∑' m : ℕ, g m := mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun m _ => hg0 m)) (by positivity)

open ArtinGalois.PW DworkFamily.St in
theorem inSum (k : Fld) [NumberField k] [IsCMField k] (s : ℝ) (hs : 1 / 2 < s) :
    Summable fun p : (places k).P => ‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-s) := by
  have hax : (places k).HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  obtain ⟨θ, hθ⟩ := AutomorphicTensorProduct.exists_nonreal (k := k)
  have ne : AutomorphicTensorProduct.cO k θ - θ ≠ 0 := sub_ne_zero.2 hθ
  have fin := Ideal.finite_factors (I := Ideal.span {AutomorphicTensorProduct.cO k θ - θ}) (by simpa using ne)
  set Fs : Set (places k).V := {v | ¬ (places k).split v ∧ (Ideal.absNorm v.1.asIdeal).Prime} with hFs
  have hFfin : Fs.Finite := by
    refine (fin.preimage (f := fun v : (places k).V => v.1) Subtype.val_injective.injOn).subset fun v hv => ?_
    obtain ⟨hns, hp⟩ := hv
    have hc : conjOf v.1 = v.1 := not_not.1 hns
    rw [ArtinGaloisProofs.g1true.conjOf_eq] at hc
    show v.1 ∈ {w : HeightOneSpectrum (𝓞 k) | w.asIdeal ∣ Ideal.span {AutomorphicTensorProduct.cO k θ - θ}}
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact AutomorphicTensorProduct.mem_of_fixed hc hp θ
  set F0 := hFfin.toFinset
  have h1 := summable_S hax F0 (ε := s) (by linarith)
  have h2 := summable_comp_placeNorm hax (fun n => if IsProperPrimePower n then (n : ℝ) ^ (-s) else 0)
    (fun n => by split_ifs <;> positivity) (summable_properPrimePower_rpow_neg hs)
  refine (h1.add h2).of_nonneg_of_le (fun p => by positivity) fun p => ?_
  have t1 : 0 ≤ (if pl p ∈ F0 then ((nm p : ℕ) : ℝ) ^ (-s) else 0) := by split_ifs <;> positivity
  have t2 : 0 ≤ (if IsProperPrimePower (nm p) then ((nm p : ℕ) : ℝ) ^ (-s) else 0) := by split_ifs <;> positivity
  by_cases hmu : ¬ (places k).split (pl p) ∧ Odd (deg p)
  · have hm1 : ‖(mu p : ℂ)‖ = 1 := by unfold mu; rw [if_pos hmu]; simp
    rw [hm1, one_mul]
    by_cases hF : pl p ∈ F0
    · rw [if_pos hF]; linarith
    · have hnp : ¬ (Ideal.absNorm (pl p).1.asIdeal).Prime := fun hp =>
        hF (hFfin.mem_toFinset.2 ⟨hmu.1, hp⟩)
      have := (pl p).1.isMaximal
      obtain ⟨l, f, hf, -, hl, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (pl p).1.asIdeal
      have hf2 : 2 ≤ f := by
        by_contra c
        have : f = 1 := by omega
        rw [this, pow_one] at he
        exact hnp (he ▸ hl)
      have hpp : IsProperPrimePower (nm p) := by
        refine ⟨l, f * deg p, hl, ?_, ?_⟩
        · have := (p.1.2.2).pos
          have hd : 1 ≤ deg p := this
          nlinarith
        · show (places k).q (pl p) ^ deg p = l ^ (f * deg p)
          rw [pow_mul]; congr 1
      rw [if_pos hpp]; linarith
  · have hm0 : ‖(mu p : ℂ)‖ = 0 := by unfold mu; rw [if_neg hmu]; simp
    rw [hm0, zero_mul]; linarith

end ArtinGaloisProofs.a12_as
