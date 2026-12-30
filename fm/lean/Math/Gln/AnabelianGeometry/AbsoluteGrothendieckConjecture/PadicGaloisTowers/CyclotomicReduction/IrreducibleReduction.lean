import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RootsOfUnityReduction.MinimalPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RootsOfUnityReduction.RootsOfUnityDifferences

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.Red

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red Polynomial

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem norm_coeff_mul_le_one₄ {f g : (PadicAlgCl p)[X]} (hf : ∀ i, ‖f.coeff i‖ ≤ 1)
    (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (n : ℕ) : ‖(f * g).coeff n‖ ≤ 1 := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem coeff_one_le (n : ℕ) : ‖(1 : (PadicAlgCl p)[X]).coeff n‖ ≤ 1 := by
  rw [coeff_one]; split_ifs <;> simp

theorem norm_coeff_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → (PadicAlgCl p)[X])
    (hf : ∀ j ∈ s, ∀ i, ‖(f j).coeff i‖ ≤ 1) (n : ℕ) : ‖(∏ j ∈ s, f j).coeff n‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => rw [Finset.prod_empty]; exact coeff_one_le n
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_coeff_mul_le_one₄ (hf a (Finset.mem_insert_self a s))
      (fun i => ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) i) n

theorem coeff_X_sub_C_le {a : PadicAlgCl p} (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖(X - C a).coeff n‖ ≤ 1 := by
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs with h1 h2 <;> simp_all

theorem rootOfUnityReduction_coeff_C_le {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (n : ℕ) : ‖(C c).coeff n‖ ≤ 1 := by
  rw [coeff_C]; split_ifs <;> simp [hc]

theorem coeff_mprod_le (m : Multiset (PadicAlgCl p)) (hm : ∀ a ∈ m, ‖a‖ ≤ 1) (n : ℕ) :
    ‖((m.map fun a => X - C a).prod).coeff n‖ ≤ 1 := by
  induction m using Multiset.induction_on generalizing n with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero]; exact coeff_one_le n
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact norm_coeff_mul_le_one₄ (coeff_X_sub_C_le (hm a (Multiset.mem_cons_self a m)))
      (fun i => ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb)) i) n

theorem eval_padicIntToAlgClosure_galois_apply (σ : padicAbsGaloisGroup p) (q : ℤ_[p][X]) (x : PadicAlgCl p) :
    q.eval₂ (padicIntToAlgClosure p) (σ x) = σ (q.eval₂ (padicIntToAlgClosure p) x) := by
  have h : (σ : PadicAlgCl p →+* PadicAlgCl p).comp (padicIntToAlgClosure p) = padicIntToAlgClosure p := by
    ext c; exact σ.commutes _
  have e := Polynomial.hom_eval₂ (p := q) (f := padicIntToAlgClosure p)
    (g := (σ : PadicAlgCl p →+* PadicAlgCl p)) x
  rw [h] at e
  exact e.symm

theorem norm_padicIntToAlgClosure (c : ℤ_[p]) : ‖padicIntToAlgClosure p c‖ = ‖c‖ := by
  show ‖algebraMap ℚ_[p] (PadicAlgCl p) (c : ℚ_[p])‖ = ‖c‖
  rw [norm_algebraMap', PadicInt.norm_def]

theorem padicIntToAlgClosure_injective : Function.Injective (padicIntToAlgClosure p) :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective

theorem Irr_M (M : ℕ) (hM : 0 < M) (hpM : ¬ p ∣ M) (ζ : PadicAlgCl p)
    (hζ : IsPrimitiveRoot ζ M) :
    ∃ P : Polynomial ℤ_[p], P.Monic ∧ P.eval₂ (padicIntToAlgClosure p) ζ = 0 ∧
      ∀ q : Polynomial ℤ_[p], q.degree < P.degree → ‖q.eval₂ (padicIntToAlgClosure p) ζ‖ < 1 →
        ∀ i, ‖q.coeff i‖ < 1 := by
  classical
  have hint : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  set Q := minpoly ℚ_[p] ζ with hQdef
  have hQm : Q.Monic := minpoly.monic hint
  have hQ0 : Q ≠ 0 := minpoly.ne_zero hint
  have hconj : ∀ r ∈ Q.aroots (PadicAlgCl p), ∃ σ : padicAbsGaloisGroup p, σ ζ = r := by
    intro r hr
    have h := (isConjRoot_iff_mem_minpoly_aroots hint).2 hr
    exact h.symm.exists_algEquiv
  have hunit : ∀ r ∈ Q.aroots (PadicAlgCl p), r ^ M = 1 := by
    intro r hr
    obtain ⟨σ, rfl⟩ := hconj r hr
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hnorm : ∀ r ∈ Q.aroots (PadicAlgCl p), ‖r‖ = 1 := fun r hr =>
    norm_eq_one_of_mem_primeToPRootsOfUnity₂ ⟨M, hM, hpM, hunit r hr⟩
  have hsep : (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).Separable :=
    (minpoly.irreducible hint).separable.map
  have hnodup : (Q.aroots (PadicAlgCl p)).Nodup := nodup_roots hsep
  have hcard : (Q.aroots (PadicAlgCl p)).card = Q.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective Q (algebraMap ℚ_[p] _).injective
  have hprod : ((Q.aroots (PadicAlgCl p)).map fun a => X - C a).prod =
      Q.map (algebraMap ℚ_[p] (PadicAlgCl p)) := by
    refine prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hQm.map _) ?_
    rw [hcard, natDegree_map]
  have hQc : ∀ n, ‖Q.coeff n‖ ≤ 1 := by
    intro n
    have h := coeff_mprod_le _ (fun a ha => (hnorm a ha).le) n
    rw [hprod, coeff_map, norm_algebraMap'] at h
    exact h
  have hlifts : Q ∈ lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨Q.coeff n, hQc n⟩, rfl⟩
  obtain ⟨P, hPQ, hPdeg, hPm⟩ := lifts_and_degree_eq_and_monic hlifts hQm
  refine ⟨P, hPm, ?_, ?_⟩
  · show P.eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom) ζ = 0
    rw [← eval₂_map, hPQ]
    exact minpoly.aeval ℚ_[p] ζ
  intro q hqdeg hq1 n
  set c := ‖q.eval₂ (padicIntToAlgClosure p) ζ‖ with hc
  set s := (Q.aroots (PadicAlgCl p)).toFinset with hs
  set qb := q.map (padicIntToAlgClosure p) with hqb
  have hscard : s.card = Q.natDegree := by
    rw [hs, Multiset.toFinset_card_of_nodup hnodup, hcard]
  have hqbdeg : qb.degree < s.card := by
    rw [hqb, degree_map_eq_of_injective padicIntToAlgClosure_injective, hscard]
    rw [hPdeg, degree_eq_natDegree hQ0] at hqdeg
    exact_mod_cast hqdeg
  have hval : ∀ r ∈ s, ‖qb.eval r‖ = c := by
    intro r hr
    obtain ⟨σ, rfl⟩ := hconj r (Multiset.mem_toFinset.1 hr)
    rw [hqb, eval_map, eval_padicIntToAlgClosure_galois_apply, isom_bar]
  have hbasis : ∀ r ∈ s, ∀ i, ‖(Lagrange.basis s id r).coeff i‖ ≤ 1 := by
    intro r hr i
    refine norm_coeff_prod_le_one _ _ (fun j hj k => ?_) i
    obtain ⟨hjr, hjs⟩ := Finset.mem_erase.1 hj
    have hr' := Multiset.mem_toFinset.1 hr
    have hj' := Multiset.mem_toFinset.1 hjs
    have h1 : ‖(r - j)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_sub_rootsOfUnity_eq_one hpM (hunit r hr') (hunit j hj') (Ne.symm hjr), inv_one]
    exact norm_coeff_mul_le_one₄ (rootOfUnityReduction_coeff_C_le h1) (coeff_X_sub_C_le (hnorm j hj').le) k
  have hinterp := Lagrange.eq_interpolate (v := id) (s := s) (Set.injOn_id _) hqbdeg
  have hcoeff : ‖qb.coeff n‖ ≤ c := by
    rw [hinterp, Lagrange.interpolate_apply, finsetSum_coeff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun r hr => ?_)
    rw [coeff_C_mul, norm_mul, id, hval r hr]
    calc c * _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hbasis r hr n) (norm_nonneg _)
      _ = c := mul_one c
  rw [hqb, coeff_map, norm_padicIntToAlgClosure] at hcoeff
  exact hcoeff.trans_lt hq1

theorem residuePowersIndependent_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red.residuePowersIndependent p :=
  fun M hM hpM ζ hζ => Irr_M M hM hpM ζ hζ

theorem integralSpanReduction_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.integralSpanReduction p :=
  Red_of_Irr (residuePowersIndependent_holds p)

end AbsoluteGrothendieck.PadicGaloisTowers.Red
