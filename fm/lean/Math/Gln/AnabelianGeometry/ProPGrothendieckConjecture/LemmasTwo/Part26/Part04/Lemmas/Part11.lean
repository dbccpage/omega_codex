import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (place_algebraMap_mem₂ place_valuation_algebraMap_eq_one₄ place_aeval_mem₂ place_valuation_aeval_eq_one place_mem_of_valuation_sub_const_lt_one)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
  {L L' : IntermediateField (Qb p) F} {s t : F} {W W2 : ResidueDisc₂ F} {ζ : Qb p}

theorem exists_sum_mul_pow_div_eq_sum_mul_pow (z : IsPrimitiveRoot ζ p) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s)
    (dk2 : IsDiscParameter₂ v D L' W2 t) (le : W.A ≤ W2.A) (et : (1 + t) ^ p = 1 + s) :
    ∀ f ∈ W.A, v f = 1 → ∀ b : Fin p → F, (∀ k, b k ∈ W.A) → (∑ k, b k * t ^ k.1) / f ∈ W2.A →
      ∃ b' : Fin p → F, (∀ k, b' k ∈ W.A) ∧ (∑ k, b k * t ^ k.1) / f = ∑ k, b' k * t ^ k.1 := by
  have ac := CurveTowers.T.B.h1_c vc dk
  have dk0 := dk
  have mt : t ∈ W2.A := dk2.sA
  obtain ⟨-, -, -, -, -, -, -, -, -, g2, -⟩ := id dk2
  obtain ⟨pt, un, hA, aW, fr, ms, φ, φs, h1, h2, h3⟩ := dk
  have aL : ∀ {a}, a ∈ W.A → a ∈ L := fun m => ((hA _).1 m).1
  have v1 : ∀ (f : W.A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW _ f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have vs : v s = 1 := v1 ⟨s, ms⟩ 1 (by simp [φs])
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 := fun {c} l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vs, vc] using l)).trans vs
  have ind : ∀ P : F → Prop, (∀ f ∈ W.A, v f = 1 → (∀ c : Qb p, ‖c‖ < 1 → ∀ k, ∀ f' ∈ W.A, f = (s - algebraMap _ _ c) ^ (k + 1) * f' → P f') → P f) → ∀ f ∈ W.A, v f = 1 → P f := fun P h f m o => by
    have dv : ∀ (c : W.A), (∃ d, ‖d‖ < 1 ∧ c.1 = algebraMap (Qb p) _ d) → ∀ (f : W.A) k n, 1 ≤ ‖PowerSeries.coeff n (φ ((⟨s, ms⟩ - c) ^ k * f))‖ → ∃ m, m + k = n ∧ 1 ≤ ‖PowerSeries.coeff m (φ f)‖ := fun c ⟨d, l, e⟩ f k => by
      induction k with
      | zero => exact fun n h => ⟨n, rfl, by simpa using h⟩
      | succ k ih =>
        intro n h
        rw [pow_succ', mul_assoc, map_mul, map_sub, φs, (h1 c).1 d e, sub_mul, map_sub, PowerSeries.coeff_C_mul] at h
        have u : ‖d * PowerSeries.coeff n (φ ((⟨s, ms⟩ - c) ^ k * f))‖ < 1 := by
          rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (((h1 _).2.1.2 ⟨n, rfl⟩).trans (pt.1 _ (aW _ (Subtype.prop _))))
        replace h := (le_max_iff.1 ((h.trans_eq (congrArg _ (sub_eq_add_neg _ _))).trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right (by rw [norm_neg]; exact u.not_ge)
        cases n with
        | zero => norm_num at h
        | succ n =>
          obtain ⟨m, rfl, h'⟩ := ih n (by rwa [PowerSeries.coeff_succ_X_mul] at h)
          exact ⟨m, rfl, h'⟩
    obtain ⟨n, hn⟩ := (h1 ⟨f, m⟩).2.1.1
    replace hn := (hn.trans o).ge
    clear o
    induction n using Nat.strong_induction_on generalizing f with | _ n ih =>
    refine h f m (v1 _ n hn) fun c l k f' m' e => ?_
    obtain ⟨j, rfl, hj⟩ := dv ⟨_, ac c l.le⟩ ⟨c, l, rfl⟩ ⟨f', m'⟩ (k + 1) n (by subst e; exact hn)
    exact ih j (by omega) f' m' hj
  have st : ∀ f ∈ W.A, v f = 1 → W.W.valuation f = 1 ∨ ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation f < 1 := fun f m o => ((W.W.valuation_le_one_iff _).2 (aW _ m)).eq_or_lt.imp_right fun l => by
    by_contra! H
    exact inv_not_mem_of_valuation_lt_one _ (v.ne_zero_iff.1 (o ▸ one_ne_zero)) l (aW _ ((hA _).2 ⟨inv_mem (aL m), by rw [map_inv₀, o, inv_one], fun V h =>
      not_not.1 fun n => (H V h).not_gt (valuation_lt_one_of_inv_not_mem _ n)⟩))
  refine ind _ fun f m o ih b mb ha => ?_
  have f0 : f ≠ 0 := v.ne_zero_iff.1 (o ▸ one_ne_zero)
  obtain l | ⟨V, sz, l⟩ := st f m o
  · have fi := inv_mem_disc_ring_of_valuation_eq_one dk0 m l
    exact ⟨fun k => b k * f⁻¹, fun k => mul_mem (mb k) fi, by
      rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring⟩
  obtain ⟨c, c1, c2⟩ := sz.2 s ms
  have cl := c2 un.2.1
  obtain ⟨-, k2⟩ := h3 V c sz c1
  have π0 : s - algebraMap _ F c ≠ 0 := v.ne_zero_iff.1 (by rw [t1 cl]; exact one_ne_zero)
  have mf' : f / (s - algebraMap _ F c) ∈ W.A := by
    obtain ⟨d, -, d1, d2⟩ := k2 ⟨f, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) d1
    simpa using d2
  choose β hβ using fun k => k2 ⟨b k, mb k⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 + c) hp.out.pos
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero] at hr
    have : c = -1 := by linear_combination -hr
    rw [this, norm_neg, norm_one] at cl
    exact lt_irrefl _ cl
  have key : ∀ j : Fin p, eval (ζ ^ j.1 * r - 1) (∑ k : Fin p, C (β k) * X ^ k.1) = 0 := fun j => by
    have xp : (ζ ^ j.1 * r) ^ p = 1 + c := by
      rw [mul_pow, ← pow_mul, mul_comm j.1, pow_mul, z.pow_eq_one, one_pow, one_mul, hr]
    have hcj : ‖ζ ^ j.1 * r - 1‖ < 1 := AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by rw [xp, add_sub_cancel_left]; exact cl)
    obtain ⟨V', sz', l'⟩ := g2 _ hcj
    have pl' := sz'.1
    have tV : t ∈ V' := mem_of_Sz_of_mem_disc dk2 sz' mt
    have AV : ∀ {a}, a ∈ W.A → a ∈ V' := fun h => mem_of_Sz_of_mem_disc dk2 sz' (le h)
    by_contra hne
    have h5 := place_valuation_aeval_eq_one pl' l' _ hne
    have hπ : V'.valuation (s - algebraMap _ F c) < 1 := by
      have e1 : s - algebraMap _ F c = (1 + t) ^ p - (algebraMap _ F (ζ ^ j.1 * r)) ^ p := by
        rw [et, ← map_pow, xp, map_add, map_one]; ring
      rw [e1, ← (Commute.all _ _).mul_geom_sum₂, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' ((V'.valuation_le_one_iff _).2 (sum_mem fun i _ =>
        mul_mem (pow_mem (add_mem (one_mem _) tV) _) (pow_mem (place_algebraMap_mem₂ pl' _) _)))) ?_
      have e2 : 1 + t - algebraMap _ F (ζ ^ j.1 * r) = t - algebraMap _ F (ζ ^ j.1 * r - 1) := by
        rw [map_sub, map_one]; ring
      rw [e2]; exact l'
    have eB : aeval t (∑ k : Fin p, C (β k) * X ^ k.1) = (s - algebraMap _ F c) * ((∑ k, b k * t ^ k.1) / f * (f / (s - algebraMap _ F c))
        - ∑ k, ((b k - algebraMap _ F (β k)) / (s - algebraMap _ F c)) * t ^ k.1) := by
      have e3 : (s - algebraMap _ F c) * ((∑ k, b k * t ^ k.1) / f * (f / (s - algebraMap _ F c))) = ∑ k, b k * t ^ k.1 := by
        field_simp
      simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
      rw [mul_sub, e3, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      ring
    rw [eB, map_mul] at h5
    have h6 : V'.valuation ((∑ k, b k * t ^ k.1) / f * (f / (s - algebraMap _ F c))
        - ∑ k, ((b k - algebraMap _ F (β k)) / (s - algebraMap _ F c)) * t ^ k.1) ≤ 1 := (V'.valuation_le_one_iff _).2 (sub_mem (mul_mem (mem_of_Sz_of_mem_disc dk2 sz' ha) (AV mf'))
      (sum_mem fun k _ => mul_mem (AV (hβ k).2.2) (pow_mem tV k.1)))
    exact absurd h5 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' h6) hπ))
  have B0 : (∑ k : Fin p, C (β k) * X ^ k.1) = 0 :=
    eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ) (v := fun j : Fin p => ζ ^ j.1 * r - 1)
      (fun a _ b _ h => Fin.ext (z.pow_inj a.2 b.2 (mul_right_cancel₀ r0 (sub_left_inj.1 h))))
      (by simpa using degree_sum_fin_lt β) (fun j _ => key j)
  have β0 : ∀ k, β k = 0 := fun k => by
    have := congrArg (fun q => q.coeff k.1) B0
    simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  have e4 : (∑ k, b k / (s - algebraMap _ F c) * t ^ k.1) / (f / (s - algebraMap _ F c)) = (∑ k, b k * t ^ k.1) / f := by
    have : ∑ k, b k / (s - algebraMap _ F c) * t ^ k.1 = (∑ k, b k * t ^ k.1) / (s - algebraMap _ F c) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, div_div_div_cancel_right₀ π0]
  obtain ⟨b', mb', e'⟩ := ih c cl 0 _ mf' (by rw [zero_add, pow_one, mul_div_cancel₀ _ π0]) (fun k => b k / (s - algebraMap _ F c))
    (fun k => by have := (hβ k).2.2; rwa [β0, map_zero, sub_zero] at this) (by rw [e4]; exact ha)
  exact ⟨b', mb', by rw [← e4]; exact e'⟩

theorem isIntegral_discRing_of_root_one_add (z : IsPrimitiveRoot ζ p) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s)
    (dk2 : IsDiscParameter₂ v D L' W2 t) (le : W.A ≤ W2.A) (et : (1 + t) ^ p = 1 + s)
    (rep : ∀ a ∈ L', ∃ b : Fin p → L, a = ∑ i, (b i).1 * t ^ i.1 ∧ ∀ i, v (b i) ≤ v a) : ∀ a ∈ W2.A, IsIntegral W.A a := by
  intro a ma
  obtain ⟨b, eb, vb⟩ := rep a (dk2.mL ma)
  have va : v a ≤ 1 := dk2.le ma
  have cl := exists_sum_mul_pow_div_eq_sum_mul_pow z na vc dk dk2 le et
  obtain ⟨pt, un, hA, aW, fr, ms, φ, φs, h1, h2, h3⟩ := dk
  have aL : ∀ {a}, a ∈ W.A → a ∈ L := fun m => ((hA _).1 m).1
  have sat : ∀ {a}, a ∈ W.A → ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ W.A := fun m c o => (hA _).2 ⟨L.smul_mem (aL m), o, fun V h => by
    rw [Algebra.smul_def]; exact mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c) (((hA _).1 m).2.2 V h)⟩
  choose e he using fun k => (fr (b k) (b k).2).1
  have me : ∏ k, e k ∈ W.A := prod_mem fun k _ => (he k).1
  have e0 : ∏ k, e k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (he k).2.1
  have mbe : ∀ k, (b k).1 * ∏ k, e k ∈ W.A := fun k => by
    rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ k), ← mul_assoc]
    exact mul_mem (he k).2.2 (prod_mem fun j _ => (he j).1)
  obtain ⟨i, hi⟩ := (h1 ⟨_, me⟩).2.1.1
  have hi' : ‖PowerSeries.coeff i (φ ⟨_, me⟩)‖ = v (∏ k, e k) := hi
  obtain ⟨c, hc⟩ : ∃ c : Qb p, ‖c‖ * v (∏ k, e k) = 1 :=
    ⟨(PowerSeries.coeff i (φ ⟨_, me⟩))⁻¹, by rw [norm_inv, hi', inv_mul_cancel₀ (v.ne_zero e0)]⟩
  have vf : v (c • ∏ k, e k) = 1 := by rw [abv_smul_eq_norm_mul vc, hc]
  have f0 : c • ∏ k, e k ≠ 0 := v.ne_zero_iff.1 (vf ▸ one_ne_zero)
  have mb1 : ∀ k, c • ((b k).1 * ∏ k, e k) ∈ W.A := fun k => sat (mbe k) c (by
    rw [abv_smul_eq_norm_mul vc, map_mul, mul_left_comm, hc, mul_one]; exact (vb k).trans va)
  have ea : a = (∑ k, c • ((b k).1 * ∏ k, e k) * t ^ k.1) / (c • ∏ k, e k) := by
    rw [eq_div_iff f0, eb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]; ring
  obtain ⟨b', mb', e'⟩ := cl _ (sat me c vf.le) vf _ mb1 (ea ▸ ma)
  have isI : ∀ {x : F}, x ∈ W.A → IsIntegral W.A x := fun {x} h => isIntegral_algebraMap (R := W.A) (x := ⟨x, h⟩)
  have h1t : IsIntegral W.A (1 + t) := IsIntegral.of_pow hp.out.pos (by rw [et]; exact isI (add_mem (one_mem _) ms))
  have ht : IsIntegral W.A t := by
    have := h1t.sub isIntegral_one
    simpa using this
  rw [ea, e']
  exact IsIntegral.sum _ fun k _ => (isI (mb' k)).mul (ht.pow _)

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
