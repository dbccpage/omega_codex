import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg

section
variable {R : Type} [CommRing R]
lemma hpoly_coeff (N q : ℕ) (t : ℕ → R) {n : ℕ} (hn : n ≤ N) :
    (hpoly N q t).coeff (N - n) = (-1) ^ n * (q : R) ^ (n * (n - 1) / 2) * t n := by
  rw [hpoly, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [coeff_monomial, if_pos rfl]
  · intro j hj hjn
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hj
    omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
lemma hpoly_coeff_gt (N q : ℕ) (t : ℕ → R) {i : ℕ} (hi : N < i) : (hpoly N q t).coeff i = 0 := by
  rw [hpoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_monomial, if_neg (by omega)]
lemma hpoly_map {R' : Type} [CommRing R'] (f : R →+* R') (N q : ℕ) (t : ℕ → R) :
    (hpoly N q t).map f = hpoly N q (f ∘ t) := by
  simp [hpoly, Polynomial.map_sum, Polynomial.map_monomial]
end

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

lemma charpoly_coeff_eq_eval_trace_pow {N : ℕ} (M : Matrix (Fin N) (Fin N) K) {n : ℕ} (hn : n ≤ N) :
    M.charpoly.coeff (N - n) = (-1) ^ n * MvPolynomial.eval (fun k => (M ^ k).trace) (UnitarySimilitudeShimura.IdempotentLifting₂.E K n) := by
  have h : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  have hc := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card h
  have e : (fun k => (M ^ k).trace) = fun k => ∑ i : M.charpoly.roots.ToType, (i : K) ^ k := by
    funext k
    rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
      Polynomial.roots_multiset_prod_X_sub_C, ← Multiset.map_univ]
    rfl
  have ae : MvPolynomial.eval (fun i : M.charpoly.roots.ToType => (i : K))
      (MvPolynomial.esymm M.charpoly.roots.ToType K n) = M.charpoly.roots.esymm n := by
    have := MvPolynomial.aeval_esymm_eq_multiset_esymm (R := K) M.charpoly.roots.ToType n
      (fun i => (i : K))
    rw [Multiset.map_univ_coe] at this
    exact this
  rw [e, UnitarySimilitudeShimura.IdempotentLifting₂.E_psum, ae]
  conv_lhs => rw [h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.prod_X_sub_C_coeff _ (by rw [hc]; omega)]
  rw [hc, show N - (N - n) = n by omega]

lemma charpoly_eq_heckePolynomial_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (q : ℕ) (t : ℕ → K) :
    M.charpoly = hpoly N q t ↔ ∀ n ≤ N,
      MvPolynomial.eval (fun k => (M ^ k).trace) (UnitarySimilitudeShimura.IdempotentLifting₂.E K n) = (q : K) ^ (n * (n - 1) / 2) * t n := by
  constructor
  · intro h n hn
    have := congrArg (fun p => p.coeff (N - n)) h
    simp only [charpoly_coeff_eq_eval_trace_pow M hn, hpoly_coeff N q t hn, mul_assoc] at this
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this
  · intro h
    ext i
    by_cases hi : i ≤ N
    · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≤ N ∧ i = N - n := ⟨N - i, by omega, by omega⟩
      rw [charpoly_coeff_eq_eval_trace_pow M hn, hpoly_coeff N q t hn, h n hn, mul_assoc]
    · rw [hpoly_coeff_gt N q t (by omega), coeff_eq_zero_of_natDegree_lt]
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
end UnitarySimilitudeShimura.Cg
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {N l : ℕ} [Fact l.Prime]

lemma mvPolynomial_eval_eq_zero_of_limit {σ : Type} {J : Type} {x : J → σ → Ol l} {y : σ → Ol l}
    (h : ∀ Q : MvPolynomial σ (Ol l), (∀ j, MvPolynomial.eval (x j) Q = 0) → MvPolynomial.eval y Q = 0)
    (Q : MvPolynomial σ (Ql l)) (hQ : ∀ j, MvPolynomial.eval (fun i => (x j i : Ql l)) Q = 0) :
    MvPolynomial.eval (fun i => (y i : Ql l)) Q = 0 := by
  obtain ⟨c, Q', c0, -, e⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.clear Q
  have h1 : ∀ j, MvPolynomial.eval (x j) Q' = 0 := fun j => by
    have := e (x j); rw [hQ j, mul_zero] at this; exact_mod_cast this
  have := e y
  rw [h Q' h1] at this
  exact (mul_eq_zero.1 (by exact_mod_cast this.symm)).resolve_left c0

lemma hom_pow {H : Subgroup G} {M : Type} [Group M] {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) (k : ℕ) :
    r (g ^ k) = r g ^ k := by
  induction k with
  | zero =>
    have := h 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    simpa using this
  | succ k ih => rw [pow_succ, h _ (pow_mem hg k) _ hg, ih, pow_succ]

lemma tr_pow {H : Subgroup G} {r : Rep N (Ol l)} (h : IsHom H r) {g : G} (hg : g ∈ H) (k : ℕ) :
    ((gen r g).val ^ k).trace = ((r (g ^ k)).val.trace : Ol l) := by
  rw [← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, hom_pow (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen h) hg k, Units.val_pow_eq_pow_val]

lemma charpoly_eq_heckePolynomial_of_map {ι : Ql l ≃+* ℂ} {M : Matrix (Fin N) (Fin N) (Ql l)} {q : ℕ} {t : ℕ → Ql l}
    (h : M.charpoly.map ι.toRingHom = hpoly N q (ι ∘ t)) : M.charpoly = hpoly N q t := by
  have := congrArg (Polynomial.map ι.symm.toRingHom) h
  rwa [Polynomial.map_map, hpoly_map, show ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ from
    RingHom.ext ι.symm_apply_apply, Polynomial.map_id, show ι.symm.toRingHom ∘ (ι ∘ t) = t from
    funext fun i => ι.symm_apply_apply _] at this

lemma frob_tr {ι : Ql l ≃+* ℂ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol l)} {q : ℕ} {t : ℕ → Ol l}
    (hN : 0 < N) (h : HasFrobeniusCharpoly ι k P r (hpoly N q fun i => ι (t i))) {φ : G} (hφ : IsFrob k P φ) :
    (r φ⁻¹).val.trace = t 1 := by
  have hc := charpoly_eq_heckePolynomial_of_map (t := fun i => (t i : Ql l)) (h.2 φ hφ)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have e := Matrix.trace_eq_neg_charpoly_coeff (gen r φ⁻¹).val
  rw [Fintype.card_fin, hc, hpoly_coeff N q _ hN, UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen] at e
  have : ((r φ⁻¹).val.trace : Ql l) = (t 1 : Ql l) := by rw [e]; simp
  exact_mod_cast this
end UnitarySimilitudeShimura.Cg
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {N l : ℕ} [Fact l.Prime]

lemma eval_E {k : Fld} {r : Rep N (Ol l)} (h : IsHom (Gal k) r) {g : G} (hg : g ∈ Gal k) (n : ℕ) :
    MvPolynomial.eval (fun i => ((gen r g).val ^ i).trace) (UnitarySimilitudeShimura.IdempotentLifting₂.E (Ql l) n) =
      MvPolynomial.eval (fun i => (((r (g ^ i)).val.trace : Ol l) : Ql l)) (UnitarySimilitudeShimura.IdempotentLifting₂.E (Ql l) n) := by
  rw [show (fun i => ((gen r g).val ^ i).trace) = fun i => (((r (g ^ i)).val.trace : Ol l) : Ql l) from
    funext fun i => tr_pow h hg i]

theorem lim_app {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (hN : 0 < N)
    (Good : Pl k → Ideal Zb → Prop) (α : Pl k × ℕ → Ol l) (J : ℕ → Type) [∀ m, Fintype (J m)]
    (b : ∀ m, J m → Pl k × ℕ → Ol l) (r : ∀ m, J m → Rep N (Ol l))
    (hd : (Gal k : Set G) ⊆ closure {g | ∃ (w : Pl k) (v : Over k w) (φ : G), Good w v.P ∧ IsFrob k v.P φ ∧
      g = φ⁻¹})
    (hr : ∀ m j, IsRep (Gal k) (r m j))
    (hf : ∀ m j (w : Pl k) (v : Over k w), Good w v.P →
      HasFrobeniusCharpoly ι k v.P (r m j) (hpoly N (qw w) fun i => ι (b m j (w, i))))
    (hc : ∀ m Q, (∀ j, MvPolynomial.eval (b m j) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q)
    (E' : IntermediateField ℚ_[l] (Ql l)) (fE : FiniteDimensional ℚ_[l] E')
    (hE : ∀ (w : Pl k) (v : Over k w), Good w v.P → ((α (w, 1) : Ol l) : Ql l) ∈ E') :
    ∃ R : Rep N (Ol l), IsRep (Gal k) R ∧ IsSemisimpleOn₂ (Gal k) (gen R) ∧
      (∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l),
        (∀ m j, MvPolynomial.eval (fun i => ((Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) i : Ql l)) Q
          = 0) →
        MvPolynomial.eval (fun i => ((Sum.elim α fun g : Gal k => (R g).val.trace) i : Ql l)) Q = 0) ∧
      ∀ (w : Pl k) (v : Over k w), Good w v.P → HasFrobeniusCharpoly ι k v.P R (hpoly N (qw w) fun i => ι (α (w, i))) := by
  set D : Set G := {g | ∃ (w : Pl k) (v : Over k w) (φ : G), Good w v.P ∧ IsFrob k v.P φ ∧ g = φ⁻¹} with hDdef
  let P : G → MvPolynomial (Pl k × ℕ) (Ol l) := fun g =>
    if h : g ∈ D then MvPolynomial.X (h.choose, 1) else 0
  have sub : D ⊆ Gal k := by
    rintro g ⟨w, v, φ, -, hφ, rfl⟩; exact inv_mem hφ.1
  have htr : ∀ d ∈ D, ∀ m j, (r m j d).val.trace = MvPolynomial.eval (b m j) (P d) := by
    intro d hdD m j
    simp only [P, dif_pos hdD, MvPolynomial.eval_X]
    obtain ⟨v, φ, g1, g2, e⟩ := hdD.choose_spec
    subst e; exact frob_tr hN (hf m j _ v g1) g2
  have hE' : ∀ d ∈ D, ((MvPolynomial.eval α (P d) : Ol l) : Ql l) ∈ E' := by
    intro d hdD
    simp only [P, dif_pos hdD, MvPolynomial.eval_X]
    obtain ⟨v, φ, g1, -, -⟩ := hdD.choose_spec
    exact hE _ v g1
  obtain ⟨R, h1, h2, h3, h4⟩ := UnitarySimilitudeShimura.lim l N k (Pl k × ℕ) α J r b D P sub hd hr hc htr ⟨E', fE, hE'⟩
  have h3' : ∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ol l), (∀ mj : Σ m, J m,
      MvPolynomial.eval (Sum.elim (b mj.1 mj.2) fun g : Gal k => (r mj.1 mj.2 g).val.trace) Q = 0) →
      MvPolynomial.eval (Sum.elim α fun g : Gal k => (R g).val.trace) Q = 0 :=
    fun Q hQ => h3 Q fun m j => hQ ⟨m, j⟩
  have pq : ∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l),
      (∀ m j, MvPolynomial.eval (fun i => ((Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) i : Ql l)) Q
        = 0) →
      MvPolynomial.eval (fun i => ((Sum.elim α fun g : Gal k => (R g).val.trace) i : Ql l)) Q = 0 :=
    fun Q hQ => mvPolynomial_eval_eq_zero_of_limit h3' Q fun mj => hQ mj.1 mj.2
  refine ⟨R, h1, h2, pq, fun w v good => ⟨fun g hg => h4 g hg.2 fun m j => (hf m j w v good).1 g hg,
    fun φ hφ => ?_⟩⟩
  have gφ : φ⁻¹ ∈ Gal k := inv_mem hφ.1
  let φ' : Gal k := ⟨φ⁻¹, gφ⟩
  have key : (gen R φ⁻¹).val.charpoly = hpoly N (qw w) (fun i => (α (w, i) : Ql l)) := by
    rw [charpoly_eq_heckePolynomial_iff]
    intro n hn
    let Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l) :=
      MvPolynomial.rename (fun i => Sum.inr (φ' ^ i)) (UnitarySimilitudeShimura.IdempotentLifting₂.E (Ql l) n) -
        MvPolynomial.C ((qw w : Ql l) ^ (n * (n - 1) / 2)) * MvPolynomial.X (Sum.inl (w, n))
    have hQ := pq Q fun m j => by
      have c := (charpoly_eq_heckePolynomial_iff _ _ _).1 (charpoly_eq_heckePolynomial_of_map (t := fun i => (b m j (w, i) : Ql l)) ((hf m j w v good).2 φ hφ)) n hn
      rw [eval_E (hr m j).1 gφ] at c
      simp only [Q, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_def, Sum.elim_inl, Sum.elim_inr, φ', Subgroup.coe_pow]
      rw [sub_eq_zero, ← c]
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_eq_zero, Function.comp_def, Sum.elim_inl, Sum.elim_inr, φ', Subgroup.coe_pow] at hQ
    rw [eval_E h1.1 gφ]
    exact hQ
  rw [key, hpoly_map]
  rfl
end UnitarySimilitudeShimura.Cg
end
end
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {N l : ℕ} [Fact l.Prime]

lemma trace_conj_of_conjugateSelfDual {k : Fld} {r : Rep N (Ol l)} (hr : IsRep (Gal k) r) (hcsd : IsConjugateSelfDual k r) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c)
    {g : G} (hg : g ∈ Gal k) :
    eps l g ^ (N - 1) * (gen r (c * g * c⁻¹)).val.trace = (gen r g⁻¹).val.trace := by
  obtain ⟨X, hX⟩ := hcsd c hc
  have h := hX g hg
  set s := eps l g ^ (N - 1)
  set A := (gen r (c * g * c⁻¹)).val
  have hb : (gen r g).valᵀ * (gen r g⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, gen_inv hr hg, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have e : s • A = X.val * (gen r g⁻¹).valᵀ * (X⁻¹ : GL (Fin N) (Ql l)).val := by
    calc s • A = s • A * (X.val * ((gen r g).valᵀ * (gen r g⁻¹).valᵀ) * (X⁻¹ : GL (Fin N) (Ql l)).val) := by
          rw [hb, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = (s • (A * X.val * (gen r g).valᵀ)) * (gen r g⁻¹).valᵀ * (X⁻¹ : GL (Fin N) (Ql l)).val := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [h]
  have := congrArg Matrix.trace e
  rw [Matrix.trace_smul, Matrix.trace_units_conj, Matrix.trace_transpose, smul_eq_mul] at this
  exact this

theorem isConjugateSelfDual_of_trace {k : Fld} [NumberField k] [IsCMField k] {R : Rep N (Ol l)} (hR : IsRep (Gal k) R)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R))
    (htr : ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal k, eps l g ^ (N - 1) * (gen R (c * g * c⁻¹)).val.trace =
      (gen R g⁻¹).val.trace) : IsConjugateSelfDual k R := by
  intro c hc
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus fd (.inr inferInstance)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  have hs : ∀ g ∈ Gal k, c⁻¹ * g * c ∈ Gal k := fun g hg => by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF hc hg
  have hs' : ∀ g ∈ Gal k, c * g * c⁻¹ ∈ Gal k := fun g hg => by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF hc hg
  obtain ⟨θ, hθ, hθr⟩ := LocalLiftingRing.exists_theta (l := l) (N - 1)
  have rep1 : IsRep (Gal k) (rc c R) := by
    have := LocalLiftingRing.isRep_move hR 1 hs; rwa [LocalLiftingRing.conjRep_one₂] at this
  have rep2 : IsRep (Gal k) (rd θ R) := LocalLiftingRing.isRep_dual hR (hθr N _)
  have ss1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (rc c R)) := semisimple_conj₂ hs hs' hss
  have ss2 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (rd θ R)) := by
    refine AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (R := gen (LocalLiftingRing.dual R)) (fun g _ => ⟨_, right_ne_zero_of_mul_eq_one (hθ g), ?_⟩)
      (semisimple_inverse_transpose (fun g hg => by rw [gen_dual, gen_inv hR hg]) hss)
    rw [generic_twistedDual_val, gen_dual]
  have e3 : ∀ g, gen R (c * g * c⁻¹) = gen (rc c R) g := fun g => by
    rw [show c * g * c⁻¹ = c⁻¹ * g * c by rw [ci]]; rfl
  have tr : ∀ g ∈ Gal k, (gen (rc c R) g).val.trace = (gen (rd θ R) g).val.trace := fun g hg => by
    rw [generic_twistedDual_val, Matrix.trace_smul, Matrix.trace_transpose, ← gen_inv hR hg, ← htr c hc g hg, e3, smul_eq_mul,
      ← mul_assoc, mul_comm ((θ g : Ol l) : Ql l), hθ, one_mul]
  obtain ⟨X, hX⟩ := UnitarySimilitudeShimura.FromSplitPrimes.iso_tr rep1.1 rep2.1 ss1 ss2 tr
  refine ⟨X⁻¹, fun g hg => ?_⟩
  have e1 : gen (rc c R) g = X⁻¹ * gen (rd θ R) g * X := by rw [hX g hg]; group
  have e2 : (gen (rc c R) g).val * (X⁻¹ : GL (Fin N) (Ql l)).val * (gen R g).valᵀ =
      ((θ g : Ol l) : Ql l) • (X⁻¹ : GL (Fin N) (Ql l)).val := by
    rw [← Units.val_mul, e1, show X⁻¹ * gen (rd θ R) g * X * X⁻¹ = X⁻¹ * gen (rd θ R) g by group,
      Units.val_mul, generic_twistedDual_val, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
  rw [e3, e2, smul_smul, hθ, one_smul]
end UnitarySimilitudeShimura.Cg
end
end
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {N l : ℕ} [Fact l.Prime]

lemma trace_conjugateSelfDual_of_limit {k : Fld} [NumberField k] [IsCMField k] {Λ : Type} (α : Λ → Ol l) {J : ℕ → Type}
    (b : ∀ m, J m → Λ → Ol l) (r : ∀ m, J m → Rep N (Ol l)) (R : Rep N (Ol l))
    (hr : ∀ m j, IsRep (Gal k) (r m j) ∧ IsConjugateSelfDual k (r m j))
    (pq : ∀ Q : MvPolynomial (Λ ⊕ Gal k) (Ql l),
      (∀ m j, MvPolynomial.eval (fun i => ((Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) i : Ql l)) Q
        = 0) →
      MvPolynomial.eval (fun i => ((Sum.elim α fun g : Gal k => (R g).val.trace) i : Ql l)) Q = 0) :
    ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal k, eps l g ^ (N - 1) * (gen R (c * g * c⁻¹)).val.trace =
      (gen R g⁻¹).val.trace := by
  intro c hc g hg
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus fd (.inr inferInstance)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  have hs' : c * g * c⁻¹ ∈ Gal k := by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF hc hg
  let Q : MvPolynomial (Λ ⊕ Gal k) (Ql l) :=
    MvPolynomial.C (eps l g ^ (N - 1)) * MvPolynomial.X (Sum.inr ⟨c * g * c⁻¹, hs'⟩) -
      MvPolynomial.X (Sum.inr ⟨g⁻¹, inv_mem hg⟩)
  have := pq Q fun m j => by
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
    rw [← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, ← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, trace_conj_of_conjugateSelfDual (hr m j).1 (hr m j).2 hc hg, sub_self]
  simp only [Q, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr] at this
  rw [← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, ← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, sub_eq_zero] at this
  exact this

lemma fin_E (ι : Ql l ≃+* ℂ) (M : Subfield ℂ) (hM : FiniteDimensional ℚ M) :
    ∃ E' : IntermediateField ℚ_[l] (Ql l), FiniteDimensional ℚ_[l] E' ∧ ∀ x : Ql l, ι x ∈ M → x ∈ E' := by
  let b := Module.finBasis ℚ M
  let E' := IntermediateField.adjoin ℚ_[l] (Set.range fun i => ι.symm (b i : ℂ))
  have fE : FiniteDimensional ℚ_[l] E' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E', fE, fun x hx => ?_⟩
  let y : M := ⟨ι x, hx⟩
  have key : ∀ z ∈ Submodule.span ℚ (Set.range b), ι.symm (z : ℂ) ∈ E' := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | zero => simp
    | add z z' _ _ h h' => simpa using add_mem h h'
    | smul q z _ h =>
      have e : ((q • z : M) : ℂ) = (q : ℂ) * (z : ℂ) := by rw [Rat.smul_def]; rfl
      rw [e, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem E' q) h
  have := key y (b.mem_span y)
  simpa [y] using this
end UnitarySimilitudeShimura.Cg
end
end
