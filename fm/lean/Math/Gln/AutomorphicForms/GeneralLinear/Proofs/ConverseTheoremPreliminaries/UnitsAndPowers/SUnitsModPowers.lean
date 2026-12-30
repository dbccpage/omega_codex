import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.SUnitLemmas

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SUnitsModuloPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k]

def res (S : Finset (Pl k)) (m : ℕ) (x : k) : S → ZMod m := fun v => ((placeOrder₆ v.1 x : ℤ) : ZMod m)

def rep (S : Finset (Pl k)) (m : ℕ) (r : S → ZMod m) : k :=
  if hr : ∃ x, SU S x ∧ res S m x = r then hr.choose else 1

theorem sUnit_rep (S : Finset (Pl k)) (m : ℕ) (r : S → ZMod m) : SU S (rep S m r) := by
  unfold rep; split_ifs with hr
  · exact hr.choose_spec.1
  · exact sUnit_one S

theorem rep_res (S : Finset (Pl k)) (m : ℕ) (x : k) (hx : SU S x) :
    res S m (rep S m (res S m x)) = res S m x := by
  have hr : ∃ y, SU S y ∧ res S m y = res S m x := ⟨x, hx, rfl⟩
  unfold rep; rw [dif_pos hr]; exact hr.choose_spec.2

end

theorem main : SUnitsModPowersFinite := by
  intro k _ _ S N hN
  obtain ⟨π, hπ⟩ : ∃ π : Pl k → 𝓞 k, ∀ v, v.asIdeal ^ classNumber k = Ideal.span {π v} :=
    ⟨fun v => (exists_gen v).choose, fun v => (exists_gen v).choose_spec⟩
  have hh : 0 < classNumber k := classNumber_pos (K := k)
  haveI : NeZero (N * classNumber k) := ⟨(Nat.mul_pos hN hh).ne'⟩
  obtain ⟨T, hT⟩ := units_fin (k := k) N hN
  refine ⟨Finset.image₂ (· * ·) (Finset.univ.image (rep S (N * classNumber k)))
    (T.image (fun u : (𝓞 k)ˣ => ((u : 𝓞 k) : k))), ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hρ
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hb
    exact sUnit_mul (sUnit_rep S _ r) (sUnit_unit S u)
  · intro x hx
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 = rep S (N * classNumber k) (res S (N * classNumber k) x) := ⟨_, rfl⟩
    have hsu0 : SU S x0 := by rw [hx0]; exact sUnit_rep _ _ _
    have hres : res S (N * classNumber k) x0 = res S (N * classNumber k) x := by
      rw [hx0]; exact rep_res S _ x hx
    have hdiv : ∀ v : S, ∃ q : ℤ, placeOrder₆ v.1 x - placeOrder₆ v.1 x0 = ((N * classNumber k : ℕ) : ℤ) * q := by
      intro v
      have := congrFun hres v
      simp only [res] at this
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
      exact ⟨c, hc⟩
    choose q hq using hdiv
    have hπsu : ∀ v ∈ S, SU S ((π v : 𝓞 k) : k) := by
      intro v hv
      refine ⟨coe_ne _ (gen_ne v _ (hπ v)), fun w hw => ?_⟩
      rw [val_gen v w _ (hπ v), if_neg (fun e => hw (by rw [e]; exact hv))]
    obtain ⟨y1, hy1d⟩ : ∃ y1 : k, y1 = ∏ v ∈ S.attach, ((π v.1 : 𝓞 k) : k) ^ (q v) := ⟨_, rfl⟩
    have hy1 : SU S y1 := by
      rw [hy1d]; exact sUnit_prod _ _ (fun v _ => sUnit_zpow (hπsu v.1 v.2) _)
    obtain ⟨z, hzd⟩ : ∃ z : k, z = x / x0 / y1 ^ N := ⟨_, rfl⟩
    have hz0 : z ≠ 0 := by
      rw [hzd]; exact div_ne_zero (div_ne_zero hx.1 hsu0.1) (pow_ne_zero _ hy1.1)
    have hz : ∀ w : Pl k, w.valuation k z = 1 := by
      intro w
      by_cases hw : w ∈ S
      · have hv1 : w.valuation k y1 = WithZero.exp (-(classNumber k : ℤ)) ^ q ⟨w, hw⟩ := by
          rw [hy1d, map_prod, Finset.prod_eq_single ⟨w, hw⟩]
          · rw [map_zpow₀, val_gen w w _ (hπ w), if_pos rfl]
          · intro b _ hb
            rw [map_zpow₀, val_gen b.1 w _ (hπ b.1), if_neg, one_zpow]
            intro e; exact hb (Subtype.ext e.symm)
          · intro hn; exact absurd (Finset.mem_attach S _) hn
        rw [hzd, map_div₀, map_div₀, map_pow, hv1, val_eq w hx.1, val_eq w hsu0.1,
          ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, ← WithZero.exp_sub,
          WithZero.exp_eq_one]
        have := hq ⟨w, hw⟩
        simp only [smul_eq_mul, nsmul_eq_mul]
        push_cast at this
        linarith
      · rw [hzd, map_div₀, map_div₀, map_pow, hx.2 w hw, hsu0.2 w hw, hy1.2 w hw]
        simp
    obtain ⟨u, hu⟩ := unit_of z hz0 hz
    obtain ⟨t, ht, s, rfl⟩ := hT u
    refine ⟨x0 * ((t : 𝓞 k) : k), Finset.mem_image₂.mpr ⟨x0, ?_, _, Finset.mem_image_of_mem _ ht, rfl⟩,
      y1 * ((s : 𝓞 k) : k), sUnit_mul hy1 (sUnit_unit S s), ?_⟩
    · rw [hx0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hx' : x = x0 * z * y1 ^ N := by
      have h1 := hsu0.1
      have h2 := pow_ne_zero N hy1.1
      rw [hzd]; field_simp
    rw [hx', hu]
    push_cast
    ring

end GeneralLinearForms.Proofs₂.SUnitsModuloPowers
