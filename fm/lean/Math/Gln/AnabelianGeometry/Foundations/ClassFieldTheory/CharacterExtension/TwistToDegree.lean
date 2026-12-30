import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.TwistLemmas

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_twist_eq_degree_power (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hPsi : PsiEx) (hFin : FunctionFieldDivisorFiniteness)
    {l p : ℕ} [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (M : Finset (B.HPlace ka K)) (th ch0 : Ide ka K →* (PadicAlgCl l)ˣ)
    (hth : IsHecke M th) (hch0 : IsHecke M ch0) (D : ℕ) (hD : 0 < D)
    (hch0D : ∀ x, ch0 x ^ D = 1)
    (hdiv : ∀ x : B.HPlace ka K, x ∉ M → ∀ r : ℕ, ch0 (piE pi (Finsupp.single x 1)) ^ r = 1 →
      th (piE pi (Finsupp.single x 1)) ^ r = 1)
    (x0 : B.HPlace ka K) (hx0 : x0 ∉ M) :
    ∃ i : ℕ, ∃ ze : PadicAlgCl l, ∀ (x : Ide ka K) (E : B.HDiv ka K), IsIdDiv x E →
      (((th * ch0 ^ i) x : (PadicAlgCl l)ˣ) : PadicAlgCl l) = ze ^ E.deg := by
  obtain ⟨g, K0, om, hWD⟩ := hW ka K hK
  obtain ⟨ψ, hψ⟩ := hPsi l ka
  have hEnv : FunctionalEquationEnv g K0 om ψ pi := ⟨hK, hWD, hψ, hpi⟩
  by_contra hno
  push Not at hno
  have hχ : ∀ i : ℕ, IsHecke M (th * ch0 ^ i) := fun i =>
    isHecke_mul hth (isHecke_pow₂ hch0 i)
  have hBp : ∀ i : ℕ, ∃ Bp : Multiset (PadicAlgCl l), ∀ m, 1 ≤ m →
      tS pi (HeckeConductorPlaces M (th * ch0 ^ i)) (fun _ => (1 : PadicAlgCl l)) (th * ch0 ^ i) m = - ps Bp m := by
    intro i
    obtain ⟨Bp, Bm, h1, -, -, -, h5⟩ := hHK l p hp hlp ka K g K0 om ψ pi hEnv M _ (hχ i)
    rcases h5 with h0 | ⟨ze, -, hze⟩
    · refine ⟨Bp, fun m hm => ?_⟩
      rw [(h1 m hm).1, h0, multisetPowerSum_zero, zero_sub]
    · obtain ⟨x, E, hxE, hne⟩ := hno i ze
      exact absurd (hze x E hxE) hne
  choose Bp hBp using hBp
  have hP : DivisorPlaceFiniteness ka K := hFin ka K hK
  set L : ℕ := ∏ x ∈ M, x.deg with hLdef
  have hdeg : ∀ x : B.HPlace ka K, 0 < x.deg := fun x => one_le_place_deg₂ hP x
  have hLpos : 0 < L := Finset.prod_pos fun x _ => hdeg x
  have hL : ∀ x ∈ M, x.deg ∣ L := fun x hx => Finset.dvd_prod_of_mem _ hx
  have hfinP : ∀ n : ℕ, {x : B.HPlace ka K | x.deg ∣ n ∧ 1 ≤ n}.Finite := by
    intro n
    by_cases hn : 1 ≤ n
    · exact (finite_places_deg_dvd₂ hP n hn).subset fun x hx => hx.1
    · have : {x : B.HPlace ka K | x.deg ∣ n ∧ 1 ≤ n} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ h => hn h
      rw [this]; exact Set.finite_empty
  set Pf : ℕ → Finset (B.HPlace ka K) := fun n => (hfinP n).toFinset with hPfdef
  have hPf : ∀ n, 1 ≤ n → ∀ x : B.HPlace ka K, x.deg ∣ n → x ∈ Pf n := by
    intro n hn x hx
    simp only [hPfdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hx, hn⟩
  set pv : B.HPlace ka K → PadicAlgCl l := fun x => (ch0 (piE pi (Finsupp.single x 1)) : PadicAlgCl l)
    with hpvdef
  set c : ℕ → ℕ := fun m => ∑ x ∈ (Pf (L * m)).filter (fun x => x ∉ M ∧ x.deg ∣ L * m),
    x.deg * (if pv x ^ (L * m / x.deg) = 1 then D else 0) with hcdef
  have hLm : ∀ m, 1 ≤ m → 1 ≤ L * m := fun m hm => Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero hLpos.ne' (by omega))
  have hvD : ∀ x, pv x ^ D = 1 := by
    intro x
    simp only [hpvdef]
    rw [← Units.val_pow_eq_pow_val, hch0D, Units.val_one]
  have huv : ∀ x : B.HPlace ka K, x ∉ M → ∀ r : ℕ, pv x ^ r = 1 →
      ((th (piE pi (Finsupp.single x 1)) : PadicAlgCl l)) ^ r = 1 := by
    intro x hx r hr
    simp only [hpvdef] at hr
    rw [← Units.val_pow_eq_pow_val] at hr ⊢
    have hr' : ch0 (piE pi (Finsupp.single x 1)) ^ r = 1 := Units.ext (by rw [hr, Units.val_one])
    rw [hdiv x hx r hr', Units.val_one]
  have hcR : ∀ m, 1 ≤ m → (c m : PadicAlgCl l) =
      ∑ i ∈ Finset.range D, tS pi M (fun _ => (1 : PadicAlgCl l)) (th * ch0 ^ i) (L * m) := by
    intro m hm
    simp_rw [tS_eq_sum_filter_deg_dvd pi M _ _ (L * m) (Pf (L * m)) (hPf _ (hLm m hm))]
    rw [Finset.sum_comm, hcdef]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    simp only [mul_one, coe_mul_pow_ideleCharacter_apply, ← Finset.mul_sum]
    congr 1
    rw [sum_range_mul_rootOfUnity_pow_pow _ (pv x) D hD (hvD x) (huv x hx.2.1)]
  have hcB : ∀ m, 1 ≤ m → (c m : PadicAlgCl l) = - ps (∑ i ∈ Finset.range D,
      ((Bp i).map (fun b => b ^ L) + ∑ x ∈ M \ HeckeConductorPlaces M (th * ch0 ^ i), Multiset.replicate x.deg
        ((((th * ch0 ^ i) (piE pi (Finsupp.single x 1)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) ^
          (L / x.deg)))) m := by
    intro m hm
    rw [hcR m hm, multisetPowerSum_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := heckeTraceSum_remove_places pi (HeckeConductorPlaces M (th * ch0 ^ i)) M (Finset.filter_subset _ _)
      (th * ch0 ^ i) L hL m (Pf (L * m)) (hPf _ (hLm m hm))
    rw [hBp i (L * m) (hLm m hm), ← ps_mapPow] at h1
    rw [multisetPowerSum_add]
    linear_combination -h1
  set v0 := pv x0 with hyp500
  have hfo : IsOfFinOrder v0 := isOfFinOrder_iff_pow_eq_one.mpr ⟨D, hD, hvD x0⟩
  set e := x0.deg * orderOf v0 with hedef
  have he : 0 < e := Nat.mul_pos (hdeg x0) hfo.orderOf_pos
  have hc : ∀ k, 0 < k → 0 < c (k * e) := by
    intro k hk
    have hm : 1 ≤ k * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hk.ne' he.ne')
    have hdv : x0.deg ∣ L * (k * e) := ⟨L * k * orderOf v0, by rw [hedef]; ring⟩
    have hmem : x0 ∈ (Pf (L * (k * e))).filter (fun x => x ∉ M ∧ x.deg ∣ L * (k * e)) :=
      Finset.mem_filter.mpr ⟨hPf _ (hLm _ hm) x0 hdv, hx0, hdv⟩
    have hq : L * (k * e) / x0.deg = orderOf v0 * (L * k) := by
      rw [show L * (k * e) = x0.deg * (orderOf v0 * (L * k)) by rw [hedef]; ring,
        Nat.mul_div_cancel_left _ (hdeg x0)]
    have hterm : 0 < x0.deg * (if pv x0 ^ (L * (k * e) / x0.deg) = 1 then D else 0) := by
      rw [hq, pow_mul, ← hyp500, pow_orderOf_eq_one, one_pow, if_pos rfl]
      exact Nat.mul_pos (hdeg x0) hD
    rw [hcdef]
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun x => x.deg * (if pv x ^ (L * (k * e) / x.deg) = 1 then D else 0))
      (fun _ _ => Nat.zero_le _) hmem)
  exact not_eq_neg_powerSum_of_pos_multiples c e he hc _ hcB

end FunctionFieldLFunctionRoots
end G
end PadicSections
