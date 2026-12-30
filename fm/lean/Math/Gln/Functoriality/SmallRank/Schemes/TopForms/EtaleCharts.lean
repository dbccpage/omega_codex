import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
section
open Polynomial TensorProduct
noncomputable section
namespace PerfectRingCohomology.T
theorem avoid0 (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K]
    (s : ℕ) (g : MvPolynomial (Fin s) K) (hg : g ≠ 0) : ∃ h : Fin s → k[X],
    (∀ i, (h i).Monic ∧ 0 < (h i).natDegree) ∧
    ∀ a : Fin s → K, (∀ i, aeval (a i) (h i) = 0) → MvPolynomial.eval a g ≠ 0 := by
  classical
  have hpt {s} (g : MvPolynomial (Fin s) K) (hg : g ≠ 0) : ∃ a, MvPolynomial.eval a g ≠ 0 := by
    by_contra! h
    exact hg (MvPolynomial.funext fun a => by simp [h])
  induction s with
  | zero =>
    obtain ⟨a, ha⟩ := hpt g hg
    exact ⟨0, fun i => i.elim0, fun b _ => Subsingleton.elim a b ▸ ha⟩
  | succ s ih =>
    obtain ⟨a, ha⟩ := hpt g hg
    rw [← Fin.cons_self_tail a, MvPolynomial.eval_eq_eval_mv_eval'] at ha
    set c := (MvPolynomial.finSuccEquiv K s g).map (MvPolynomial.eval (Fin.tail a))
    have hc : c ≠ 0 := fun h => ha (by simp [h])
    let m : k[X] := X * ∏ b ∈ c.roots.toFinset, minpoly k b
    have hm : m.Monic := monic_X.mul (monic_prod_of_monic _ _ fun b _ =>
      minpoly.monic (Algebra.IsIntegral.isIntegral b))
    have hm0 : 0 < m.degree := degree_pos_of_root hm.ne_zero (a := 0) (by simp [m])
    have h0 : (m + 1).Monic := hm.add_of_left (by simpa using hm0)
    have ev (b : K) (a' : Fin s → K) : MvPolynomial.eval a'
        ((MvPolynomial.finSuccEquiv K s g).eval (MvPolynomial.C b)) = MvPolynomial.eval (Fin.cons b a') g := by
      rw [MvPolynomial.eval_eq_eval_mv_eval', eval_map, ← eval₂_at_apply, MvPolynomial.eval_C]
    obtain ⟨h, h1, h2⟩ := ih (∏ b ∈ ((m + 1).aroots K).toFinset,
      (MvPolynomial.finSuccEquiv K s g).eval (MvPolynomial.C b)) (Finset.prod_ne_zero_iff.2 fun b hb e => by
        have hb' : aeval b (m + 1) = 0 := (mem_aroots.1 (Multiset.mem_toFinset.1 hb)).2
        have : b ∈ c.roots.toFinset := by
          have := ev b (Fin.tail a)
          rw [e, map_zero, MvPolynomial.eval_eq_eval_mv_eval'] at this
          simpa [hc] using this.symm
        have : aeval b m = 0 := by
          simp only [m, map_mul, map_prod]
          rw [Finset.prod_eq_zero this (minpoly.aeval k b), mul_zero]
        simp [this] at hb')
    refine ⟨Fin.cons (m + 1) h, fun i => ?_, fun b hb e => ?_⟩
    · refine Fin.cases ⟨h0, ?_⟩ (fun i => h1 i) i
      change 0 < (m + C 1).natDegree
      rw [natDegree_add_C]; exact natDegree_pos_iff_degree_pos.2 hm0
    · refine h2 (Fin.tail b) (fun i => hb i.succ) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (i := b 0) (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨h0.ne_zero, hb 0⟩)) ?_
      rw [ev, Fin.cons_self_tail, e]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem avoid {R : Type} [CommRing R] [IsLocalRing R] {s : ℕ} (g : MvPolynomial (Fin s) R)
    (hg : g.map (IsLocalRing.residue R) ≠ 0) : ∃ (N : ℕ) (h : Fin s → R[X]), 0 < N ∧
    (∀ i, (h i).Monic ∧ (h i).natDegree = N) ∧
    ∀ (κ : Type) [Field κ] [Algebra R κ], (∀ x ∈ IsLocalRing.maximalIdeal R, algebraMap R κ x = 0) →
      ∀ a : Fin s → κ, (∀ i, aeval (a i) (h i) = 0) → MvPolynomial.aeval a g ≠ 0 := by
  classical
  let k := IsLocalRing.ResidueField R
  let K := AlgebraicClosure k
  obtain ⟨h, h1, h2⟩ := avoid0 k K s ((g.map (IsLocalRing.residue R)).map (algebraMap k K))
    (fun e => hg (MvPolynomial.map_injective _ (algebraMap k K).injective (by rw [e, map_zero])))
  choose H H1 H2 H3 using fun i => lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective IsLocalRing.residue_surjective (h i)) (h1 i).1
  refine ⟨∏ i, (h i).natDegree, fun i => H i ^ ∏ j ∈ Finset.univ.erase i, (h j).natDegree,
    Finset.prod_pos fun i _ => (h1 i).2, fun i => ⟨(H3 i).pow _, ?_⟩, fun κ _ _ hκ a ha e => ?_⟩
  · rw [(H3 i).natDegree_pow, H2, Finset.prod_erase_mul _ (fun j => (h j).natDegree) (Finset.mem_univ i)]
  let _ : Algebra k κ := (Ideal.Quotient.lift _ (algebraMap R κ) hκ).toAlgebra
  have : IsScalarTower R k κ := .of_algebraMap_eq fun _ => rfl
  have ha' (i) : aeval (a i) (h i) = 0 := by
    have := ha i
    rw [map_pow] at this
    rw [← H1]; exact (aeval_map_algebraMap k _ _).trans (eq_zero_of_pow_eq_zero this)
  let E := algebraicClosure k κ
  let b : Fin s → E := fun i => ⟨a i, mem_algebraicClosure_iff.2 ⟨h i, (h1 i).1.ne_zero, ha' i⟩⟩
  let φ : E →ₐ[k] K := IsAlgClosed.lift
  refine h2 (fun i => φ (b i)) (fun i => ?_) ?_
  · rw [aeval_algHom_apply, map_eq_zero]
    apply E.val.injective
    change E.val _ = E.val _
    rw [← aeval_algHom_apply, map_zero]; exact ha' i
  · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.comp_aeval_apply, map_eq_zero]
    apply E.val.injective
    change E.val _ = E.val _
    rw [MvPolynomial.comp_aeval_apply, map_zero]
    exact (MvPolynomial.aeval_map_algebraMap k _ _).trans e
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_le_of_algebraicIndependent_of_etale {R B k κ : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k] [Field κ] [Algebra R k]
    [Algebra k κ] [Algebra R κ] [IsScalarTower R k κ] {d s : ℕ} (g : MvPolynomial (Fin d) R →ₐ[R] B)
    (hg : g.toRingHom.Etale) (φ : B →ₐ[R] κ) (hφ : ∀ z, ∃ a b, z = φ a / φ b)
    (u : Fin s → κ) (hu : AlgebraicIndependent k u) : s ≤ d := by
  let T : Fin d → κ := fun i => φ (g (MvPolynomial.X i))
  let F := IntermediateField.adjoin k (Set.range T)
  let P := MvPolynomial (Fin d) R
  let _ : Algebra P B := g.toRingHom.toAlgebra
  let _ : Algebra P κ := (φ.comp g).toRingHom.toAlgebra
  let _ : Algebra P F := ((φ.comp g).toRingHom.codRestrict F fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change (φ.comp g) (algebraMap R P a) ∈ F
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R k κ]; exact F.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)).toAlgebra
  have : IsScalarTower P F κ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale P B := hg
  have : Module.Finite F (F ⊗[P] B) := Algebra.FormallyUnramified.finite_of_free F (F ⊗[P] B)
  let Φ : F ⊗[P] B →ₐ[F] κ := Algebra.TensorProduct.lift (Algebra.ofId F κ)
    { φ.toRingHom with commutes' := fun _ => rfl } fun _ _ => Commute.all _ _
  have hi (b : B) : IsIntegral F (φ b) := by
    have := (Algebra.IsIntegral.isIntegral (R := F) ((1 : F) ⊗ₜ[P] b)).map Φ
    simpa [Φ] using this
  have : Algebra.IsAlgebraic F κ := ⟨fun z => by
    obtain ⟨a, b, rfl⟩ := hφ z
    rw [div_eq_mul_inv]; exact ((hi a).mul (hi b).inv).isAlgebraic⟩
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  have h := hu.cardinalMk_le_trdeg.trans ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range T)).trans
    Cardinal.mk_range_le)
  simpa using h
theorem exists_relation_of_standardSmooth {R A : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] {d s : ℕ}
    (hA : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R A))
    (u : Fin s → A) (hu : (MvPolynomial.aeval (R := R) u).toRingHom.Finite) (hs : d < s) :
    ∃ g : MvPolynomial (Fin s) R, g.map (IsLocalRing.residue R) ≠ 0 ∧ MvPolynomial.aeval u g = 0 := by
  by_contra! hc
  let P := MvPolynomial (Fin s) R
  let k := IsLocalRing.ResidueField R
  let _ : Algebra P A := (MvPolynomial.aeval (R := R) u).toRingHom.toAlgebra
  have : Module.Finite P A := hu
  let p : Ideal P := RingHom.ker (MvPolynomial.map (IsLocalRing.residue R))
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, -, hq, hpq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal A) fun g hg => by
    by_contra h; exact hc g h hg
  obtain ⟨S, hS, hA⟩ := hA
  obtain ⟨c, hcS, hcq⟩ : ∃ c ∈ S, c ∉ q := by
    by_contra! h
    exact hq.ne_top (top_unique (hS.ge.trans (Ideal.span_le.2 h)))
  obtain ⟨g, hg, he⟩ := (hA c hcS).exists_etale_mvPolynomial
  let κ := q.ResidueField
  have hz (x : A) : algebraMap A κ x = 0 ↔ x ∈ q := Ideal.algebraMap_residueField_eq_zero
  let _ : Algebra k κ := (Ideal.Quotient.lift _ (algebraMap R κ) fun x hx => by
    rw [IsScalarTower.algebraMap_apply R A κ, hz]
    have : MvPolynomial.C x ∈ p := by
      simp [p, RingHom.mem_ker, (IsLocalRing.residue_eq_zero_iff x).2 hx]
    rw [← hpq, Ideal.mem_comap] at this
    exact (MvPolynomial.aeval_C u x) ▸ this).toAlgebra
  have : IsScalarTower R k κ := .of_algebraMap_eq fun _ => rfl
  let φ : Localization.Away c →ₐ[R] κ := IsLocalization.liftAlgHom (M := Submonoid.powers c)
    (f := IsScalarTower.toAlgHom R A κ) (by
      rintro ⟨_, n, rfl⟩
      exact map_pow (IsScalarTower.toAlgHom R A κ) c n ▸ (Ne.isUnit (mt (hz c).1 hcq)).pow n)
  have hφ (a : A) : φ (algebraMap A _ a) = algebraMap A κ a := by simp [φ]
  refine (card_le_of_algebraicIndependent_of_etale (k := k) (s := s) { g with commutes' := fun a => congr($hg a) } he φ (fun z => ?_)
    (fun i => algebraMap A κ (u i)) ?_).not_gt hs
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ q) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨algebraMap A _ a, algebraMap A _ b, by rw [hφ, hφ]; rfl⟩
  · rw [algebraicIndependent_iff]
    intro G hG
    obtain ⟨G, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective G
    change G ∈ p
    rw [← hpq, Ideal.mem_comap, ← hz, ← hG]
    exact (MvPolynomial.comp_aeval_apply u (IsScalarTower.toAlgHom R A κ) G).trans
      (MvPolynomial.aeval_map_algebraMap k _ _).symm
theorem indep {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A] {d s : ℕ}
    (hA : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R A))
    (u : Fin s → A) (hu : (MvPolynomial.aeval (R := R) u).toRingHom.Finite) (hs : s ≤ d) :
    s = d ∧ AlgebraicIndependent R u := by
  obtain ⟨S, hS, hA⟩ := hA
  obtain ⟨c, hcS, hc⟩ : ∃ c ∈ S, c ≠ 0 := by
    by_contra! h
    exact bot_ne_top (top_unique (hS.ge.trans (Ideal.span_le.2 (h : S ⊆ (⊥ : Ideal A)))))
  obtain ⟨g, hg, he⟩ := (hA c hcS).exists_etale_mvPolynomial
  let B := Localization.Away c
  have hB := powers_le_nonZeroDivisors_of_noZeroDivisors hc
  have : IsDomain B := IsLocalization.isDomain_localization hB
  have hinj : Function.Injective g := by
    let _ := g.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) R) B := he
    exact FaithfulSMul.algebraMap_injective (MvPolynomial (Fin d) R) B
  have h1 : (d : Cardinal) ≤ Algebra.trdeg R B := by
    simpa using trdeg_le_of_injective (A' := B) { g with commutes' := fun a => congr($hg a) } hinj
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 fun a b h =>
    MvPolynomial.C_injective (Fin d) R (hinj (congr($hg a).trans
      ((congrArg (algebraMap A B) h).trans congr($hg b).symm)))
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 (IsLocalization.injective B hB)
  have : Algebra.IsAlgebraic A B := IsLocalization.isAlgebraic B (Submonoid.powers c)
  rw [← trdeg_add_eq R A (A := B), trdeg_eq_zero (R := A), add_zero] at h1
  have : Algebra.IsIntegral (Algebra.adjoin R (Set.range u)) A := ⟨fun a => by
    obtain ⟨p, hp, h⟩ := hu.to_isIntegral a
    let ρ := (MvPolynomial.aeval (R := R) u).toRingHom.codRestrict (Algebra.adjoin R (Set.range u))
      fun x => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨x, rfl⟩
    exact ⟨p.map ρ, hp.map _, by rw [eval₂_map]; exact h⟩⟩
  have h2 := h1.trans ((Algebra.IsAlgebraic.trdeg_le_cardinalMk R (Set.range u)).trans Cardinal.mk_range_le)
  exact ⟨le_antisymm hs (by simpa using h2),
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite R u
      (le_trans (by simpa using hs) h1)).1⟩
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {r : ℕ}
theorem basicOpen_section_mul {U : X.Opens} (a b : Sec f U) : X.basicOpen (U := U) (a * b : Sec f U) =
    X.basicOpen (U := U) a ⊓ X.basicOpen (U := U) b := X.basicOpen_mul (U := U) a b
theorem basicOpen_section_pow {U : X.Opens} (a : Sec f U) {n : ℕ} (h : 0 < n) :
    X.basicOpen (U := U) (a ^ n : Sec f U) = X.basicOpen (U := U) a := X.basicOpen_pow (U := U) a h
theorem basicOpen_section_of_isUnit {U : X.Opens} {a : Sec f U} (h : IsUnit a) : X.basicOpen (U := U) a = U :=
  X.basicOpen_of_isUnit (U := U) h
theorem ext_sec (P : FiniteMapToProjectiveSpace f r) (j) (a : Sec f (P.U j)) : ∃ N, ∀ n ≥ N, ∃ s, IsSec P n s ∧
    ∀ k, X.basicOpen (U := P.U j) a ⊓ P.U k = X.basicOpen (U := P.U k) (s k) := by
  have h1 (k) : ∃ (n : ℕ) (y : Sec f (P.U k)), Sec.res f (inf_le_left : P.U k ⊓ P.U j ≤ _) y =
      Sec.res f inf_le_left (P.t k j) ^ n * Sec.res f inf_le_right a := by
    let := (Sec.res f (inf_le_left : P.U k ⊓ P.U j ≤ _)).toRingHom.toAlgebra
    have := loc_res (P.aff k) (P.t k j) inf_le_left (P.bas k j).symm
    obtain ⟨n, y, h⟩ := IsLocalization.Away.surj (P.t k j) (Sec.res f (inf_le_right : P.U k ⊓ P.U j ≤ _) a)
    exact ⟨n, y, h.symm.trans (mul_comm _ _)⟩
  choose n0 y0 h1 using h1
  let n := Finset.univ.sup n0
  let y : ∀ k, Sec f (P.U k) := fun k => P.t k j ^ (n - n0 k) * y0 k
  have h2 (k) (W : X.Opens) (hk : W ≤ P.U k) (hj : W ≤ P.U j) :
      Sec.res f hk (y k) = Sec.res f hk (P.t k j) ^ n * Sec.res f hj a := by
    have := congrArg (Sec.res f (le_inf hk hj)) (h1 k)
    simp only [map_mul, map_pow, res_res] at this
    simp only [y, map_mul, map_pow, this]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := n0) (Finset.mem_univ k))]
  have h3 (x : Fin (r + 1) × Fin (r + 1)) : ∃ m : ℕ,
      Sec.res f (inf_le_left : P.U x.1 ⊓ P.U x.2 ≤ _) (P.t x.1 j) ^ m * (Sec.res f inf_le_left (y x.1) -
        Sec.res f inf_le_left (P.t x.1 x.2) ^ n * Sec.res f inf_le_right (y x.2)) = 0 := by
    obtain ⟨k, l⟩ := x
    have ha : IsAffineOpen (P.U k ⊓ P.U l) := P.bas k l ▸ (P.aff k).basicOpen _
    refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X ha _ _ ?_
    have hj : X.basicOpen (U := P.U k ⊓ P.U l) (Sec.res f inf_le_left (P.t k j)) ≤ P.U j := by
      rw [basicOpen_section_restrict, P.bas]; exact inf_le_right.trans inf_le_right
    change Sec.res f (X.basicOpen_le _) _ = 0
    simp only [map_sub, map_mul, map_pow, res_res]
    rw [h2 k _ _ hj, h2 l _ _ hj, P.coc k l j _ _ ((X.basicOpen_le _).trans inf_le_right)]; ring
  choose m0 h3 using h3
  let m := Finset.univ.sup m0
  refine ⟨n + m + 1, fun N hN => ⟨fun k => P.t k j ^ (N - n) * y k, fun k l W hk hl => ?_, fun k => ?_⟩⟩
  · have := congrArg (Sec.res f (le_inf hk hl)) (h3 (k, l))
    simp only [map_mul, map_pow, map_sub, res_res, map_zero] at this
    have hm : m0 (k, l) ≤ m := Finset.le_sup (f := m0) (Finset.mem_univ _)
    obtain ⟨e, rfl⟩ : ∃ e, N = n + (m0 (k, l) + e) := ⟨N - n - m0 (k, l), by omega⟩
    simp only [map_mul, map_pow, Nat.add_sub_cancel_left]
    have c := P.coc k l j W hk hl
    have : Sec.res f hk (P.t k j) ^ (m0 (k, l) + e) * Sec.res f hk (y k) =
        Sec.res f hk (P.t k j) ^ (m0 (k, l) + e) * (Sec.res f hk (P.t k l) ^ n * Sec.res f hl (y l)) := by
      linear_combination Sec.res f hk (P.t k j) ^ e * this
    rw [this, c]; ring
  · rw [basicOpen_section_mul, basicOpen_section_pow _ (by omega), P.bas, ← basicOpen_section_restrict f inf_le_left, h2 k _ _ inf_le_right, basicOpen_section_mul,
      basicOpen_section_of_isUnit ((unit_res f _ _ (P.bas k j).ge).pow _), basicOpen_section_restrict]
    have := X.basicOpen_le (U := P.U j) a
    exact le_antisymm (le_inf (le_inf inf_le_right (inf_le_left.trans this))
      (le_inf (le_inf inf_le_right (inf_le_left.trans this)) inf_le_left))
      (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left))
def Ch (f : X ⟶ Sp R) (d : ℕ) (V : X.Opens) : Prop := ∃ T : Fin d → Sec f V, (∀ i, IsUnit (T i)) ∧
  (MvPolynomial.aeval (R := R) T).toRingHom.Etale
theorem et_res {d} {U V : X.Opens} (hU : IsAffineOpen U) (a : Sec f U) (h : V ≤ U)
    (e : V = X.basicOpen (U := U) a) (T : Fin d → Sec f U)
    (hT : (MvPolynomial.aeval (R := R) T).toRingHom.Etale) :
    (MvPolynomial.aeval (R := R) fun i => Sec.res f h (T i)).toRingHom.Etale := by
  rw [← MvPolynomial.comp_aeval]
  refine RingHom.Etale.stableUnderComposition _ (Sec.res f h).toRingHom hT ?_
  let := (Sec.res f h).toRingHom.toAlgebra
  have := loc_res hU a h e
  exact Algebra.Etale.of_isLocalizationAway a
theorem et_shift {A : Type} [CommRing A] [Algebra R A] {d} (T : Fin d → A) (c : Fin d → R)
    (hT : (MvPolynomial.aeval (R := R) T).toRingHom.Etale) :
    (MvPolynomial.aeval (R := R) fun i => T i + algebraMap R A (c i)).toRingHom.Etale := by
  let s (c : Fin d → R) : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  have : (MvPolynomial.aeval (R := R) fun i => T i + algebraMap R A (c i)) =
      (MvPolynomial.aeval T).comp (s c) := by ext; simp [s]
  rw [this]
  exact RingHom.Etale.stableUnderComposition _ (MvPolynomial.aeval (R := R) T).toRingHom
    (RingHom.Etale.of_bijective (AlgEquiv.ofAlgHom (s c) (s (-c)) (by ext1; simp [s])
      (by ext1; simp [s])).bijective) hT
theorem coord {d} [SmoothOfRelativeDimension d f] {U : X.Opens} (hU : IsAffineOpen U) {x} (hx : x ∈ U) :
    ∃ c : Sec f U, x ∈ X.basicOpen (U := U) c ∧ ∃ T : Fin d → Sec f (X.basicOpen (U := U) c),
      (MvPolynomial.aeval (R := R) T).toRingHom.Etale := by
  have h : SmoothOfRelativeDimension (0 + d) (hU.fromSpec ≫ f) := inferInstance
  rw [from_alg, zero_add, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d),
    RingHom.locally_iff_isLocalization RingHom.isStandardSmoothOfRelativeDimension_respectsIso] at h
  obtain ⟨s, hs, h⟩ := h
  have := (hU.iSup_basicOpen_eq_self_iff (s := (s : Set (Sec f U)))).2 hs
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 (this.ge hx)
  refine ⟨c.1, hc, ?_⟩
  let := (Sec.res f (X.basicOpen_le (U := U) c.1)).toRingHom.toAlgebra
  have := loc_res (f := f) hU c.1 (X.basicOpen_le (U := U) c.1) rfl
  obtain ⟨g, hg, he⟩ := (h c.1 c.2 (Sec f (X.basicOpen (U := U) c.1))).exists_etale_mvPolynomial
  refine ⟨fun i => g (MvPolynomial.X i), ?_⟩
  convert he
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp
  have := congr($hg a)
  simp only [RingHom.comp_apply] at this
  rw [this]
  exact (MvPolynomial.aeval_C _ a).trans ((Sec.res f (X.basicOpen_le (U := U) c.1)).commutes a).symm
theorem chart {d} [SmoothOfRelativeDimension d f] {U : X.Opens} (hU : IsAffineOpen U) {x} (hx : x ∈ U) :
    ∃ a : Sec f U, x ∈ X.basicOpen (U := U) a ∧ Ch f d (X.basicOpen (U := U) a) := by
  obtain ⟨c, hc, T, hT⟩ := coord (f := f) (d := d) hU hx
  have h (i) : ∃ e : R, x ∈ X.basicOpen (U := X.basicOpen (U := U) c)
      (T i + algebraMap R _ e : Sec f _) := by
    let g : Sec f (X.basicOpen (U := U) c) →+* X.presheaf.stalk x := (X.presheaf.germ _ x hc).hom
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := g (T i + 1)) (b := - g (T i)) (by simp) with h | h
    · exact ⟨1, (X.mem_basicOpen _ x hc).2 (by rw [map_one]; exact h)⟩
    · exact ⟨0, (X.mem_basicOpen _ x hc).2 (by rw [map_zero, add_zero]; exact (IsUnit.neg_iff _).1 h)⟩
  choose e he using h
  let u : Sec f _ := ∏ i, (T i + algebraMap R _ (e i))
  obtain ⟨a, ha⟩ := hU.basicOpen_basicOpen_is_basicOpen c u
  refine ⟨a, ?_, ?_⟩
  · rw [ha, basicOpen_section_prod]
    exact ⟨hc, Finset.inf_induction (p := fun U : X.Opens => x ∈ U) trivial
      (fun _ h _ h' => ⟨h, h'⟩) fun i _ => he i⟩
  · rw [ha]
    refine ⟨_, fun i => unit_res f _ _ ?_, et_res (hU.basicOpen c) u (X.basicOpen_le _) rfl _
      (et_shift T e hT)⟩
    rw [basicOpen_section_prod]; exact inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
theorem existsChartedCover_holds : ExistsChartedCover := by
  classical
  intro R _ X f d ⟨_, M, i, hi, hπ⟩
  obtain ⟨P, -⟩ := ringFormOfFiniteMap_holds f M i hi hπ
  let C := {x : Σ j, Sec f (P.U j) // Ch f d (X.basicOpen (U := P.U x.1) x.2)}
  let V : C → X.Opens := fun c => X.basicOpen (U := P.U c.1.1) c.1.2
  have c0 : C := ⟨⟨0, 0⟩, by
    have : X.basicOpen (U := P.U 0) (0 : Sec f _) = ⊥ := X.basicOpen_zero _
    rw [this]
    have : Subsingleton (Sec f ⊥) := inferInstanceAs (Subsingleton Γ(X, ⊥))
    exact ⟨0, fun _ => isUnit_of_subsingleton _, RingHom.Etale.ofLocalizationSpanTarget _ ∅
      (Subsingleton.elim _ _) fun x => x.2.elim⟩⟩
  have : IsProper f := by rw [← hπ]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun c => (V c : Set X)) (fun c => (V c).2)
    fun x _ => by
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (P.cov.ge (Set.mem_univ x))
      obtain ⟨a, ha, h⟩ := chart (f := f) (d := d) (P.aff j) hj
      exact Set.mem_iUnion.2 ⟨⟨⟨j, a⟩, h⟩, ha⟩
  let e : Fin (s.card + 1) → C := Fin.cons c0 fun i => s.equivFin.symm i
  choose N hN using fun a => ext_sec P (e a).1.1 (e a).1.2
  choose σ h1 h2 using fun a => hN a (Finset.univ.sup N) (Finset.le_sup (f := N) (Finset.mem_univ a))
  obtain ⟨P', h⟩ := newCov P _ σ h1 (fun a => V (e a)) (fun a => (P.aff _).basicOpen _) h2 (by
    refine top_unique fun x _ => ?_
    obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(s.equivFin ⟨c, hc⟩).succ, by simpa [e] using hx⟩)
  refine ⟨_, P', fun j => ?_⟩
  change Ch f d (P'.U j)
  rw [h]; exact (e j).2
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace PerfectRingCohomology.T
set_option backward.isDefEq.respectTransparency false
variable {Ω : Type} [Field Ω] {X Y : SmallScheme₃} (q : Y ⟶ X) (s : Y ⟶ Sp Ω)
structure IntermediateSchemeLevel where
  R₁ : Type
  [cr : CommRing R₁]
  φ : R₁ →+* Ω
  X₁ : SmallScheme₃
  a : X₁ ⟶ X
  f₁ : X₁ ⟶ Sp R₁
  g : Y ⟶ X₁
  ha : g ≫ a = q
  hs : g ≫ f₁ = s ≫ spectrumMap₂ φ
attribute [instance] IntermediateSchemeLevel.cr
variable {q s}
def IntermediateSchemeLevel.Has (L : IntermediateSchemeLevel q s) (S : Finset Ω) : Prop := ∀ z ∈ S, ∃ a b, L.φ b ≠ 0 ∧ z * L.φ b = L.φ a
theorem IntermediateSchemeLevel.le (L : IntermediateSchemeLevel q s) (U : X.Opens) : q ⁻¹ᵁ U ≤ L.g ⁻¹ᵁ L.a ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, L.ha]
def IntermediateSchemeLevel.m (L : IntermediateSchemeLevel q s) (U : X.Opens) : Sec L.f₁ (L.a ⁻¹ᵁ U) →+* Sec s (q ⁻¹ᵁ U) :=
  (L.g.appLE _ _ (L.le U)).hom
theorem appLE_congr' {A B : SmallScheme₃} {f g : A ⟶ B} (h : f = g) (U V e) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl
theorem IntermediateSchemeLevel.m_alg (L : IntermediateSchemeLevel q s) (U : X.Opens) (b : L.R₁) :
    L.m U (algebraMap _ _ b) = algebraMap _ _ (L.φ b) := by
  change ((Scheme.ΓSpecIso (.of L.R₁)).inv ≫ L.f₁.appLE ⊤ _ _ ≫ L.g.appLE _ _ _).hom b =
    (CommRingCat.ofHom L.φ ≫ (Scheme.ΓSpecIso (.of Ω)).inv ≫ s.appLE ⊤ _ _).hom b
  rw [Scheme.Hom.appLE_comp_appLE, appLE_congr' L.hs, Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.Hom.comp_appLE]
  rfl
theorem desc_sec {R : Type} [CommRing R] {f : X ⟶ Sp R} {φ : R →+* Ω} (h : IsPullback q s f (spectrumMap₂ φ))
    {U : X.Opens} (hU : IsAffineOpen U) (z : Sec s (q ⁻¹ᵁ U)) : ∃ S : Finset Ω, ∀ L : IntermediateSchemeLevel q s, L.Has S →
      ∃ b y, L.φ b ≠ 0 ∧ L.m U y = algebraMap _ _ (L.φ b) * z := by
  classical
  have hp := (isIso_pushoutSection_iff h (US := ⊤) (UT := ⊤) (UX := U) le_top le_top (UY := q ⁻¹ᵁ U)
    (by simp)).1 (isIso_pushoutSection_of_isAffineOpen h _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have hz := (CommRingCat.closure_range_union_range_eq_top_of_isPushout hp).ge (Subring.mem_top z)
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨∅, fun L _ => ⟨1, L.a.app U x, by simp, ?_⟩⟩
      rw [map_one, map_one, one_mul]
      change (L.a.app U ≫ L.g.appLE _ _ _).hom x = _
      rw [← Scheme.Hom.comp_appLE, appLE_congr' L.ha]
    · let c : Ω := (Scheme.ΓSpecIso (.of Ω)).hom x
      refine ⟨{c}, fun L hL => ?_⟩
      obtain ⟨a, b, hb, e⟩ := hL c (Finset.mem_singleton_self c)
      refine ⟨b, algebraMap _ _ a, hb, ?_⟩
      rw [L.m_alg, ← e, map_mul, mul_comm]
      congr 1
      change (s.appLE ⊤ _ _).hom ((Scheme.ΓSpecIso (.of Ω)).inv ((Scheme.ΓSpecIso (.of Ω)).hom x)) = _
      rw [Iso.hom_inv_id_apply]
  | zero => exact ⟨∅, fun L _ => ⟨1, 0, by simp, by simp⟩⟩
  | one => exact ⟨∅, fun L _ => ⟨1, 1, by simp, by simp⟩⟩
  | neg x _ ih =>
    obtain ⟨S, h⟩ := ih
    refine ⟨S, fun L hL => ?_⟩
    obtain ⟨b, y, hb, e⟩ := h L hL
    exact ⟨b, -y, hb, by rw [map_neg, e]; exact (mul_neg (α := Sec s _) _ x).symm⟩
  | add x x' _ _ ih ih' =>
    obtain ⟨S, h⟩ := ih
    obtain ⟨S', h'⟩ := ih'
    refine ⟨S ∪ S', fun L hL => ?_⟩
    obtain ⟨b, y, hb, e⟩ := h L fun z hz => hL z (Finset.mem_union_left _ hz)
    obtain ⟨b', y', hb', e'⟩ := h' L fun z hz => hL z (Finset.mem_union_right _ hz)
    refine ⟨b * b', algebraMap _ _ b' * y + algebraMap _ _ b * y', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul, e, e', L.m_alg]
    exact (by intros; ring : ∀ a b x y : Sec s (q ⁻¹ᵁ U), b * (a * x) + a * (b * y) = a * b * (x + y)) _ _ _ _
  | mul x x' _ _ ih ih' =>
    obtain ⟨S, h⟩ := ih
    obtain ⟨S', h'⟩ := ih'
    refine ⟨S ∪ S', fun L hL => ?_⟩
    obtain ⟨b, y, hb, e⟩ := h L fun z hz => hL z (Finset.mem_union_left _ hz)
    obtain ⟨b', y', hb', e'⟩ := h' L fun z hz => hL z (Finset.mem_union_right _ hz)
    refine ⟨b * b', y * y', by simp [hb, hb'], ?_⟩
    simp only [map_mul, e, e']
    exact mul_mul_mul_comm (G := Sec s (q ⁻¹ᵁ U)) _ _ _ _
theorem desc_open {R : Type} [CommRing R] {f : X ⟶ Sp R} {φ : R →+* Ω} (h : IsPullback q s f (spectrumMap₂ φ))
    (C : Y.Opens) (hC : IsCompact (C : Set Y)) : ∃ S : Finset Ω, ∀ L : IntermediateSchemeLevel q s, L.Has S →
      ∃ O : L.X₁.Opens, L.g ⁻¹ᵁ O = C := by
  classical
  have : IsAffineHom q := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  have h1 (y : C) : ∃ (D : Y.Opens) (S : Finset Ω), y.1 ∈ D ∧ D ≤ C ∧ ∀ L : IntermediateSchemeLevel q s, L.Has S →
      ∃ O : L.X₁.Opens, L.g ⁻¹ᵁ O = D := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (q y.1)) isOpen_univ
    obtain ⟨z, hz, hz'⟩ := (hU.preimage q).exists_basicOpen_le (V := C) y hy
    obtain ⟨S, hS⟩ := desc_sec h hU z
    refine ⟨_, S, hz', hz, fun L hL => ?_⟩
    obtain ⟨b, w, hb, e⟩ := hS L hL
    refine ⟨L.X₁.basicOpen (U := L.a ⁻¹ᵁ U) w, ?_⟩
    have e1 : Y.basicOpen (U := q ⁻¹ᵁ U) (L.m U w) = _ := Scheme.basicOpen_appLE L.g _ _ (L.le U) w
    rw [e, basicOpen_section_mul, basicOpen_section_of_isUnit (hb.isUnit.map _), inf_eq_right.2 (Y.basicOpen_le _), inf_eq_right.2] at e1
    · exact e1.symm
    · refine (L.g.preimage_mono (L.X₁.basicOpen_le _)).trans ?_
      rw [← Scheme.Hom.comp_preimage, L.ha]
  choose D S h1 h2 h3 using h1
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y => (D y : Set Y)) (fun y => (D y).2)
    fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, h1 _⟩
  refine ⟨t.biUnion S, fun L hL => ?_⟩
  choose O hO using fun y : t => h3 y L fun z hz => hL z (Finset.mem_biUnion.2 ⟨y, y.2, hz⟩)
  refine ⟨⨆ y, O y, ?_⟩
  rw [Scheme.Hom.preimage_iSup]; simp only [hO]
  refine le_antisymm (iSup_le fun y => h2 _) fun y hy => ?_
  obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨z, hz⟩, hy⟩
theorem normalDomainExtension_holds : NormalDomainExtension := by
  classical
  intro R Ω _ _ X f φ d hf
  let Y := bc f φ
  let s : Y ⟶ Sp Ω := pullback.snd _ _
  have hY : IsPullback (pullback.fst _ _) s f (spectrumMap₂ φ) := .of_hasPullback _ _
  have ⟨_, M, i, _, hi⟩ := smooth_projective_base_change f φ _ s d hY hf
  have : Smooth s := SmoothOfRelativeDimension.smooth d s
  have : IsProper s := by rw [← hi]; infer_instance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian s }
  let I := irreducibleComponents Y
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hc (y : Y) : ∃ i : I, y ∈ i.1 :=
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents y⟩, mem_irreducibleComponent⟩
  let C : I → Y.Opens := fun i => ⟨i, comp_open (stalk_dom s) _ (fun i : I => i.2) hc i⟩
  choose S hS using fun i => desc_open hY (C i) (TopologicalSpace.NoetherianSpace.isCompact _)
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.biUnion S, fun R₁ _ _ _ ψ φ₁ hinj hφ hR X₁ a f₁ h₁ => ?_⟩
  have hs : spectrumMap₂ φ₁ ≫ spectrumMap₂ ψ = spectrumMap₂ φ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  let g : Y ⟶ X₁ := h₁.lift (pullback.fst _ _) (s ≫ spectrumMap₂ φ₁) (by rw [Category.assoc, hs]; exact hY.w)
  have hg : IsPullback g s f₁ (spectrumMap₂ φ₁) := .of_right (by rw [h₁.lift_fst, hs]; exact hY) (h₁.lift_snd _ _ _) h₁
  have hf₁ := smooth_projective_base_change f ψ a f₁ d h₁ hf
  have := hf₁.1
  have : Smooth f₁ := SmoothOfRelativeDimension.smooth d f₁
  have hd := denseRange_baseChange_of_smooth f₁ φ₁ hinj hg
  choose O hO using fun i => hS i ⟨R₁, φ₁, X₁, a, f₁, g, h₁.lift_fst _ _ _, hg.w⟩
    fun z hz => hR z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)
  have hO (i) (y : Y) : g y ∈ O i ↔ y ∈ i.1 := by
    change y ∈ g ⁻¹ᵁ O i ↔ y ∈ C i
    rw [show g ⁻¹ᵁ O i = C i from hO i]
  let Z : I → Set X₁ := fun i => closure (g '' i.1)
  have hZi (i) : IsIrreducible (Z i) := (i.2.1.image _ g.continuous.continuousOn).closure
  have hOZ (i) : closure (O i : Set X₁) = Z i := by
    refine subset_antisymm (closure_minimal ((hd.open_subset_closure_inter (O i).2).trans
      (closure_mono ?_)) isClosed_closure) (closure_mono ?_)
    · rintro _ ⟨h, y, rfl⟩; exact ⟨y, (hO i y).1 h, rfl⟩
    · rintro _ ⟨y, h, rfl⟩; exact (hO i y).2 h
  have hOn (i) : (Z i ∩ O i).Nonempty := by
    obtain ⟨y, hy⟩ := i.2.1.1
    exact ⟨g y, subset_closure ⟨y, hy, rfl⟩, (hO i y).2 hy⟩
  have hZ (i) : Z i ∈ irreducibleComponents X₁ := ⟨hZi i, fun T hT h =>
    ((subset_closure_inter_of_isPreirreducible_of_isOpen hT.2 (O i).2
      ((hOn i).mono (Set.inter_subset_inter_left _ h))).trans
        (closure_mono Set.inter_subset_right)).trans (hOZ i).le⟩
  have hcov (x : X₁) : ∃ i, x ∈ Z i := by
    have : x ∈ closure (⋃ i : I, g '' i.1) := closure_mono (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨i, hi⟩ := hc y
      exact Set.mem_iUnion.2 ⟨i, y, hi, rfl⟩) (hd x)
    rwa [closure_iUnion_of_finite, Set.mem_iUnion] at this
  have hdis {i j x} (h : x ∈ Z i) (h' : x ∈ Z j) : i = j := by
    have e := comp_eq (stalk_dom f₁) (hZ i) (hZ j) h h'
    obtain ⟨z, -, hz⟩ := (hZi i).2 _ _ (O i).2 (O j).2 (hOn i) (e ▸ hOn j)
    obtain ⟨y, hy⟩ := hd.exists_mem_open ((O i).2.inter (O j).2) ⟨z, hz⟩
    exact Subtype.ext (comp_eq (stalk_dom s) i.2 j.2 ((hO i y).1 hy.1) ((hO j y).1 hy.2))
  let V : I → X₁.Opens := fun i => ⟨Z i, comp_open (stalk_dom f₁) Z hZ hcov i⟩
  refine ⟨I, Fintype.ofFinite I, V, top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hcov x),
    fun i j hij => bot_unique fun x hx => (hij (hdis hx.1 hx.2)).elim, fun i =>
    ⟨smoothProper_clopen hf₁ _ isClosed_closure, int_open (stalk_dom f₁) _ (hZi i), ?_⟩⟩
  have e : g ⁻¹ᵁ V i = C i := by
    ext y
    refine ⟨fun h => ?_, fun h => subset_closure ⟨y, h, rfl⟩⟩
    obtain ⟨j, hj⟩ := hc y
    exact hdis (subset_closure ⟨y, hj, rfl⟩) h ▸ hj
  have : IsIntegral (g ⁻¹ᵁ V i) := int_open (stalk_dom s) _ (e ▸ i.2.1)
  exact IsIntegral.of_isIso ((isPullback_morphismRestrict g (V i)).paste_vert hg).isoPullback.hom
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace PerfectRingCohomology.T
theorem toQ_alg {k : Fld} (w : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) :
    LocalizedIntegers.toQ w (algebraMap _ _ a) = ((a : k) : Qb) := by
  simp [LocalizedIntegers.toQ, LocalizedIntegers.toK]
theorem toQ_inj {k : Fld} (w : HeightOneSpectrum (𝓞 k)) : Function.Injective (LocalizedIntegers.toQ w) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl z
  have := congrArg (LocalizedIntegers.toQ w) h
  rw [map_mul, hz, zero_mul, toQ_alg] at this
  have ha : a = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_zero]; exact Subtype.ext this.symm
  rw [ha, map_zero] at h
  exact (IsLocalization.map_units (LocalizedIntegers w) s).mul_left_eq_zero.1 h
theorem normalDomainExtensionAtPlace_holds : NormalDomainExtensionAtPlace := by
  intro k _ w v X f d hf
  obtain ⟨S, hS⟩ := normalDomainExtension_holds f (LocalizedIntegers.toQ w) d hf
  let k₁ : Fld := k ⊔ IntermediateField.adjoin ℚ (S : Set Qb)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ k₁ := IntermediateField.finiteDimensional_sup _ _
  have : NumberField k₁ := {}
  have hk : k ≤ k₁ := le_sup_left
  have hm : (v.P.comap (algebraMap (𝓞 k₁) Zb)).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal v.P
  let w₁ : HeightOneSpectrum (𝓞 k₁) := ⟨_, hm.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField k₁)⟩
  let j : 𝓞 k →+* 𝓞 k₁ := RingOfIntegers.mapRingHom (IntermediateField.inclusion hk).toRingHom
  have hj : w.asIdeal = w₁.asIdeal.comap j := by
    rw [v.ov]; ext x; rfl
  let ψ : LocalizedIntegers w →+* LocalizedIntegers w₁ := Localization.localRingHom _ _ j hj
  have hψ : (LocalizedIntegers.toQ w₁).comp ψ = LocalizedIntegers.toQ w := IsLocalization.ringHom_ext w.asIdeal.primeCompl (by
    ext a
    simp only [RingHom.comp_apply, ψ, Localization.localRingHom_to_map, toQ_alg]; rfl)
  have : IsIntegrallyClosed (LocalizedIntegers w₁) :=
    isIntegrallyClosed_of_isLocalization _ w₁.asIdeal.primeCompl w₁.asIdeal.primeCompl_le_nonZeroDivisors
  refine ⟨k₁, hk, ‹_›, w₁, ⟨v.P, v.max, rfl⟩, ψ, rfl, hψ,
    hS (LocalizedIntegers w₁) ψ _ (toQ_inj w₁) hψ (fun s hs => ?_) _ _ (.of_hasPullback _ _)⟩
  have hs' : s ∈ k₁ := (le_sup_right : _ ≤ k₁) (IntermediateField.subset_adjoin _ _ hs)
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (𝓞 k₁) (⟨s, hs'⟩ : k₁)
  have hb' : algebraMap (𝓞 k₁) k₁ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [div_eq_iff hb'] at e
  refine ⟨algebraMap _ _ a, algebraMap _ _ b, ?_, ?_⟩
  · rw [toQ_alg]; exact fun h => hb' (Subtype.ext h)
  · rw [toQ_alg, toQ_alg]; exact (congrArg Subtype.val e).symm
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {r : ℕ}
theorem locally_isStandardSmoothOfRelativeDimension_sections {d} [SmoothOfRelativeDimension d f] {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R (Sec f U)) := by
  have h : SmoothOfRelativeDimension (0 + d) (hU.fromSpec ≫ f) := inferInstance
  rwa [from_alg, zero_add, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)] at h
theorem fin' (P : FiniteMapToProjectiveSpace f r) (j) :
    (MvPolynomial.aeval (R := R) fun i : Fin r => P.t j (j.succAbove i)).toRingHom.Finite := by
  have h := P.fin j
  have : MvPolynomial.aeval (R := R) (P.t j) =
      (MvPolynomial.aeval (R := R) fun i : Fin r => P.t j (j.succAbove i)).comp
        (MvPolynomial.aeval (Fin.insertNth (α := fun _ => MvPolynomial (Fin r) R) j 1 MvPolynomial.X)) := by
    ext1 k
    refine Fin.succAboveCases j ?_ (fun i => ?_) k <;> simp [P.one]
  rw [this] at h
  exact RingHom.Finite.of_comp_finite h
theorem form_sec (P : FiniteMapToProjectiveSpace f r) {n} {G : MvPolynomial (Fin (r + 1)) R} (hG : G.IsHomogeneous n) :
    IsSec P n fun k => MvPolynomial.aeval (P.t k) G := by
  intro k l W hk hl
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply, ← aeval_hom hG]
  congr 2; funext i; exact P.coc k l i W hk hl
theorem preimage_projBasicOpen_inf_eq_basicOpen (P : FiniteMapToProjectiveSpace f r) {n} (hn : 0 < n) {G : MvPolynomial (Fin (r + 1)) R} (hG : G ∈ StandardGrading R r n) (k) :
    P.π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) G ⊓ P.U k =
      X.basicOpen (U := P.U k) (MvPolynomial.aeval (P.t k) G : Sec f _) := by
  rw [inf_comm, ← basicOpen_homogeneousForm_eq f P.π P.hπ k _ (P.U_eq k).le hn G hG]
  congr 3; funext i; exact (P.t_eq k i).symm
theorem step [IsLocalRing R] {d} [SmoothOfRelativeDimension d f] (P : FiniteMapToProjectiveSpace f (r + 1)) (h : d < r + 1) :
    Nonempty (FiniteMapToProjectiveSpace f r) := by
  obtain ⟨g, hg, hg0⟩ := exists_relation_of_standardSmooth (locally_isStandardSmoothOfRelativeDimension_sections (f := f) (d := d) (P.aff 0)) _ (fin' P 0) h
  obtain ⟨N, H, hN, hH, hc⟩ := avoid g hg
  let F : Fin (r + 1) → MvPolynomial (Fin (r + 2)) R := fun i => ∑ m ∈ Finset.range (N + 1),
    MvPolynomial.C ((H i).coeff m) * (MvPolynomial.X i.succ ^ m * MvPolynomial.X 0 ^ (N - m))
  have hF (i) : (F i).IsHomogeneous N := MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => by
    have := (MvPolynomial.isHomogeneous_C _ ((H i).coeff m)).mul
      ((MvPolynomial.isHomogeneous_X_pow (R := R) i.succ m).mul (MvPolynomial.isHomogeneous_X_pow 0 (N - m)))
    rwa [zero_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))] at this
  have := P.finπ
  have : IsProper f := by rw [← P.hπ]; infer_instance
  obtain ⟨P', -⟩ := newCov P N (fun a k => MvPolynomial.aeval (P.t k) (F a)) (fun a => form_sec P (hF a))
    (fun a => P.π ⁻¹ᵁ Proj.basicOpen (StandardGrading R (r + 1)) (F a))
    (fun a => (Proj.isAffineOpen_basicOpen _ _ (hF a) hN).preimage _) (fun a => preimage_projBasicOpen_inf_eq_basicOpen P hN (hF a)) (by
    by_contra hne
    set V := ⨆ a, P.π ⁻¹ᵁ Proj.basicOpen (StandardGrading R (r + 1)) (F a) with hV
    obtain ⟨y, hy⟩ : ∃ y, y ∉ V := by
      by_contra! h; exact hne (top_unique fun y _ => h y)
    obtain ⟨x, hx, hfx⟩ : IsLocalRing.closedPoint R ∈ f '' (V : Set X)ᶜ :=
      (IsLocalRing.specializes_closedPoint (f y)).mem_closed
        (f.isClosedMap _ V.2.isClosed_compl) ⟨y, hy, rfl⟩
    have key (j) (hj : x ∈ P.U j) : ∃ (κ : Type) (_ : Field κ) (_ : Algebra R κ) (φ : Sec f (P.U j) →ₐ[R] κ),
        (∀ s, φ s = 0 ↔ x ∉ X.basicOpen (U := P.U j) s) ∧
        (∀ x ∈ IsLocalRing.maximalIdeal R, algebraMap R κ x = 0) ∧
        ∀ a, MvPolynomial.aeval (fun k => φ (P.t j k)) (F a) = 0 := by
      let φ : Sec f (P.U j) →+* X.residueField x := (X.evaluation _ x hj).hom
      let _ : Algebra R (X.residueField x) := (φ.comp (algebraMap R _)).toAlgebra
      have h0 (s) : φ s = 0 ↔ x ∉ X.basicOpen (U := P.U j) s := X.evaluation_eq_zero_iff_notMem_basicOpen x hj s
      let φ' : Sec f (P.U j) →ₐ[R] X.residueField x := { φ with commutes' := fun _ => rfl }
      refine ⟨_, inferInstance, inferInstance, φ', h0, fun a ha => (h0 _).2 fun hb => ?_, fun a => ?_⟩
      · change x ∈ X.basicOpen (f.appLE ⊤ _ _ ((Scheme.ΓSpecIso (.of R)).inv a)) at hb
        rw [Scheme.basicOpen_appLE, basicOpen_eq_of_affine] at hb
        have : f x ∈ PrimeSpectrum.basicOpen a := hb.2
        rw [hfx] at this
        exact this ha
      · rw [← MvPolynomial.comp_aeval_apply]
        refine (h0 _).2 fun hb => hx ?_
        rw [← preimage_projBasicOpen_inf_eq_basicOpen P hN (hF a)] at hb
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, hb.1⟩
    by_cases h0 : x ∈ P.U 0
    · obtain ⟨κ, _, _, φ, -, h2, h3⟩ := key 0 h0
      refine hc κ h2 (fun i => φ (P.t 0 i.succ)) (fun i => ?_) ?_
      · rw [Polynomial.aeval_eq_sum_range, (hH i).2, ← h3 i]
        simp [F, P.one, Algebra.smul_def]
      · rw [← MvPolynomial.comp_aeval_apply]
        exact (congrArg φ hg0).trans (map_zero φ)
    · obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (P.cov.ge (Set.mem_univ x))
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; exact h0 hj)
      obtain ⟨κ, _, _, φ, h1, -, h3⟩ := key _ hj
      have e : φ (P.t i.succ 0) = 0 := (h1 _).2 (by rw [P.bas]; exact fun h => h0 h.2)
      have := h3 i
      simp only [F, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, P.one, e, map_one, one_pow, one_mul] at this
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
        rw [zero_pow (by have := Finset.mem_range.1 hm; omega), mul_zero]] at this
      have h5 : (H i).coeff N = 1 := (hH i).2 ▸ (hH i).1.coeff_natDegree
      simp [h5] at this)
  exact ⟨P'⟩
theorem small [IsDomain R] [IsIntegral X] {d} [SmoothOfRelativeDimension d f] (P : FiniteMapToProjectiveSpace f r) (h : r ≤ d) :
    r = d ∧ P.Indep := by
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (P.cov.ge (Set.mem_univ (Classical.arbitrary X)))
  have key (j) [Nonempty (P.U j)] := have := sec_dom (f := f) (P.U j)
    indep (locally_isStandardSmoothOfRelativeDimension_sections (f := f) (d := d) (P.aff j)) _ (fin' P j) h
  have : Nonempty (P.U j) := ⟨⟨_, hj⟩⟩
  refine ⟨(key j).1, fun k => ?_⟩
  suffices Nonempty (P.U k) from (key k).2
  refine Fin.succAboveCases j ‹_› (fun i => ?_) k
  have := sec_dom (f := f) (P.U j)
  have h0 : P.t j (j.succAbove i) ≠ 0 := (key j).2.ne_zero i
  have : X.basicOpen (U := P.U j) (P.t j (j.succAbove i)) ≠ ⊥ := fun e => h0 ((basicOpen_eq_bot_iff _).1 e)
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 this
  rw [P.bas] at hx
  exact ⟨⟨x, hx.2⟩⟩
theorem projectiveNoetherNormalization_holds : ProjectiveNoetherNormalization := by
  intro R _ _ _ X f d ⟨_, M, i, hi, hπ⟩ _
  obtain ⟨P, -⟩ := ringFormOfFiniteMap_holds f M i hi hπ
  clear hπ hi i
  induction M with
  | zero => obtain ⟨rfl, h⟩ := small P d.zero_le; exact ⟨P, h⟩
  | succ M ih =>
    by_cases h : d < M + 1
    · exact ih (step P h).some
    obtain ⟨rfl, h'⟩ := small P (not_lt.1 h); exact ⟨P, h'⟩
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura HomogeneousLocalization
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {r : ℕ}
theorem surj_of_indep (P : FiniteMapToProjectiveSpace f r) (h : P.Indep) : Function.Surjective P.π := by
  intro y
  have := P.finπ
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R r)).ge (Set.mem_univ y))
  rw [← Proj.opensRange_awayι _ _ (ProjSpace.X_mem_one R r j) one_pos] at hj
  obtain ⟨z, rfl⟩ := hj
  let g := ψa f P.π P.hπ j _ (P.U_eq j).le
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ Algebra.adjoin R (Set.range fun i => ProjSpace.ratio R r j (j.succAbove i)) := by
      refine (Algebra.adjoin_le ?_ : Algebra.adjoin R _ ≤ _) ((ProjSpace.adjoin_range_ratio R r j).ge trivial)
      rintro _ ⟨k, rfl⟩
      refine Fin.succAboveCases j ?_ (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) k
      rw [ProjSpace.ratio_self]; exact one_mem _
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨G, rfl⟩ := this
    have e : G = 0 := algebraicIndependent_iff.1 (h j) G (by
      rw [← ha]
      refine Eq.trans ?_ (MvPolynomial.comp_aeval_apply _ g G).symm
      congr 2; funext i; exact P.t_eq _ _)
    simp [e]
  obtain ⟨w, hw⟩ := RingHom.IsIntegral.comap_surjective (ψ_fin f P.π _ (ProjSpace.X_mem_one R r j) one_pos
    _ (P.U_eq j).le (P.U_eq j)).to_isIntegral hinj z
  obtain ⟨x, hx⟩ := (P.aff j).isoSpec.hom.homeomorph.surjective w
  refine ⟨x.1, ?_⟩
  have := congr($(ι_π f P.π _ (ProjSpace.X_mem_one R r j) one_pos _ (P.U_eq j).le) x)
  simp only [Scheme.Hom.comp_apply] at this
  rw [← hw, ← hx]; exact this.symm
theorem chart_W (P : FiniteMapToProjectiveSpace f r) {d} (h : P.Charted d) {J : Finset (Fin (r + 1))} (hJ : J.Nonempty) :
    Ch f d (P.ChartIntersection J) := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨T, h1, h2⟩ := h j
  exact ⟨_, fun i => (h1 i).map _, et_res (P.aff j) _ (P.UJ_le_U_of_mem hj) (UJ_eq_basicOpen_of_mem P hj) T h2⟩
theorem et_laurent {A B : Type} [CommRing A] [CommRing B] {d : ℕ} [Algebra (MvPolynomial (Fin d) R) A]
    [Algebra (MvPolynomial (Fin d) R) B] [Algebra B A] [IsScalarTower (MvPolynomial (Fin d) R) B A]
    (m : MvPolynomial (Fin d) R) [IsLocalization.Away m B] [Algebra.Etale (MvPolynomial (Fin d) R) A] :
    Algebra.Etale B A :=
  have : Algebra.Etale (MvPolynomial (Fin d) R) B := Algebra.Etale.of_isLocalizationAway m
  Algebra.Etale.of_restrictScalars (MvPolynomial (Fin d) R) B A
end PerfectRingCohomology.T
end
end
