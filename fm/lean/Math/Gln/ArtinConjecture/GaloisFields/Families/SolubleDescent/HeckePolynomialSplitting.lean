import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionBase
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql Zb)

theorem rev_lin {L : Type} [Field L] (a : L) : (X - C a).reverse = 1 - C a * X := by
  rw [reverse, natDegree_X_sub_C]
  ext (_ | _ | k) <;> simp [coeff_X, coeff_one, coeff_C]

theorem rev_prod {L : Type} [Field L] : ∀ {m : ℕ} (α : Fin m → L),
    (∏ i, (X - C (α i))).reverse = ∏ i, (1 - C (α i) * X)
  | 0, α => by simp [reverse]
  | m + 1, α => by rw [Fin.prod_univ_succ, Fin.prod_univ_succ, reverse_mul_of_domain, rev_lin, rev_prod]

theorem split_rev {L : Type} [Field L] [IsAlgClosed L] (P : L[X]) (N : ℕ) (hd : P.natDegree ≤ N)
    (h0 : P.coeff 0 = 1) : ∃ α : Fin N → L, P = ∏ i, (1 - C (α i) * X) := by
  set Q := reflect N P with hQ
  have hrev : ∀ k, N < k → revAt N k = k := fun k hk => by
    show revAtFun N k = k
    rw [revAtFun, if_neg (by omega)]
  have hN : Q.coeff N = 1 := by rw [hQ, coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]
  have hle : Q.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [hQ, coeff_reflect, hrev k hk]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg : Q.natDegree = N := le_antisymm hle (le_natDegree_of_ne_zero (by rw [hN]; exact one_ne_zero))
  have hmon : Q.Monic := by rw [Monic, leadingCoeff, hdeg, hN]
  have hsp := IsAlgClosed.splits Q
  have hcard : Q.roots.toList.length = N := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  refine ⟨fun i => Q.roots.toList.get (i.cast hcard.symm), ?_⟩
  rw [← rev_prod, ← Fintype.prod_equiv (finCongr hcard) (fun i => X - C (Q.roots.toList.get i))
    (fun i => X - C (Q.roots.toList.get (i.cast hcard.symm))) (fun i => by simp)]
  have hprod : (∏ i : Fin Q.roots.toList.length, (X - C (Q.roots.toList.get i))) = Q := by
    conv_rhs => rw [hsp.eq_prod_roots_of_monic hmon]
    rw [← Multiset.coe_toList Q.roots, Multiset.map_coe, Multiset.prod_coe, Multiset.coe_toList,
      ← List.prod_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get Q.roots.toList, List.map_ofFn]
    rfl
  rw [hprod, reverse, hdeg, hQ, reflect_reflect]

section hecke
variable {B : Base} {D : Datum B} {c : Coef B}

def cst (w : ℕ → RamanujanSelberg.Pl D.K) (i : ℕ) : bT D c := fun n =>
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i else if i = 0 then 1 else 0

theorem coeff_limitHeckePolynomial (w : ℕ → RamanujanSelberg.Pl D.K) (i : ℕ) :
    (LimitHeckePolynomial₂ D c w).coeff i = if i ∈ Finset.range (D.N + 1) then cst w i else 0 := by
  have e : LimitHeckePolynomial₂ D c w = ∑ i ∈ Finset.range (D.N + 1), monomial i (cst w i) := rfl
  simp only [e, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

theorem coeff_zero_heckePolynomial_level (n : ℕ) (w : PlaceOutsideLevel D n) : (LevelHeckePolynomial D c n w).coeff 0 = 1 := by
  simp only [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, if_true]
  simp [ringZPow, T]

theorem natDegree_limitHeckePolynomial_le (w : ℕ → RamanujanSelberg.Pl D.K) : (LimitHeckePolynomial₂ D c w).natDegree ≤ D.N :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_limitHeckePolynomial, if_neg (by simp only [Finset.mem_range]; omega)]

theorem coeff_zero_limitHeckePolynomial (w : ℕ → RamanujanSelberg.Pl D.K) : (LimitHeckePolynomial₂ D c w).coeff 0 = 1 := by
  rw [coeff_limitHeckePolynomial, if_pos (by simp)]
  funext n
  show (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff 0 else if (0 : ℕ) = 0 then 1 else 0)
    = (1 : AbstractLevelHeckeAlgebra D c n)
  split_ifs with h h'
  · rfl
  · exact absurd rfl h'
  · exact coeff_zero_heckePolynomial_level n _

theorem limitHeckePolynomial_exists_eq_prod {A L : Type} [CommRing A] [Field L] [IsAlgClosed L] (π : bT D c →+* A) (y : A →+* L)
    (w : ℕ → RamanujanSelberg.Pl D.K) : ∃ α : Fin D.N → L, ((LimitHeckePolynomial₂ D c w).map π).map y = ∏ i, (1 - C (α i) * X) := by
  rw [Polynomial.map_map]
  refine split_rev _ _ (natDegree_map_le.trans (natDegree_limitHeckePolynomial_le w)) ?_
  rw [coeff_map, coeff_zero_limitHeckePolynomial, map_one]

theorem limitHeckePolynomial_map_congr {A : Type} [CommRing A] (π : bT D c →+* A)
    (hπ : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → π t = 0) {w' w : ℕ → RamanujanSelberg.Pl D.K}
    (h : ∀ᶠ n in NatHyperfilter₂, w' n = w n) : (LimitHeckePolynomial₂ D c w').map π = (LimitHeckePolynomial₂ D c w).map π := by
  ext i
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub]
  refine hπ _ ?_
  rw [coeff_limitHeckePolynomial, coeff_limitHeckePolynomial]
  filter_upwards [h] with n hn
  refine (sub_eq_zero.2 ?_ : _ - _ = (0 : AbstractLevelHeckeAlgebra D c n))
  split_ifs with hi
  · show cst w' i n = cst w i n
    simp only [cst]
    rw [hn]
  · rfl

theorem powRoots_of_eq {A : Type} [CommRing A] (π : bT D c →+* A)
    (hπ : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → π t = 0) (w' w : ℕ → RamanujanSelberg.Pl D.K) (f : ℕ)
    (h : ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) : PowRoots D.N f ((LimitHeckePolynomial₂ D c w).map π) ((LimitHeckePolynomial₂ D c w').map π) := by
  obtain ⟨n, hn⟩ := h.exists
  obtain rfl := (ovDeg_same hn).2
  rw [limitHeckePolynomial_map_congr π hπ (h.mono fun n hn => (ovDeg_same hn).1)]
  intro L _ _ y
  obtain ⟨α, hα⟩ := limitHeckePolynomial_exists_eq_prod π y w
  exact ⟨α, hα, by simpa only [pow_one] using hα⟩

theorem off_const (hS : D.S0p) (w : RamanujanSelberg.Pl D.K) (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) : Off D fun _ => w := by
  have hfin : {n : ℕ | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := by
    by_cases hv : ∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v
    · obtain ⟨v, hv⟩ := hv
      refine (((Set.finite_singleton v).preimage D.hq.injOn).image Prod.snd).subset fun n hn => ?_
      obtain ⟨v', hv', hov⟩ := hn
      obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hv
      rcases hv' with hv' | hv'
      · obtain ⟨P, -, h1, h2⟩ := hov
        have := (hS _).1 hv'
        rw [← h2, Ideal.mem_comap, map_natCast] at this
        exact (hw (by rw [← h1, Ideal.mem_comap, map_natCast]; exact this)).elim
      · unfold Datum.AuxiliaryPlaceSet₂ at hv'
        split_ifs at hv'
        · exact hv'.elim
        · obtain ⟨i, hi⟩ := hv'
          exact ⟨(i, n), hi, rfl⟩
    · refine Set.finite_empty.subset fun n hn => ?_
      obtain ⟨v', -, hov⟩ := hn
      exact hv ⟨v', hov⟩
  exact (hfin.compl_mem_hyperfilter : _)

end hecke
end ArtinGaloisProofs.FamilyInductionBase
