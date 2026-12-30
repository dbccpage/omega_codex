import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Interpolation
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
lemma esymm_smul (Q : ℂ) (s : Multiset ℂ) (j : ℕ) : (s.map (Q * ·)).esymm j = Q ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  have h1 := (Multiset.mem_powersetCard.1 ht).2
  have h2 := Multiset.prod_map_mul (m := t) (f := fun _ => Q) (g := id)
  simpa [h1] using h2

lemma cpow_half_pow_eq {q : ℂ} (hq : q ≠ 0) {N j : ℕ} (hj : j ≤ N) :
    (q ^ (((N : ℂ) - 1) / 2)) ^ j = q ^ (j * (j - 1) / 2) * q ^ (((j * (N - j) : ℕ) : ℂ) / 2) := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq]
  congr 1
  have e : j * (j - 1) / 2 = j.choose 2 := (Nat.choose_two_right j).symm
  rw [e, Nat.cast_choose_two, Nat.cast_mul, Nat.cast_sub hj]
  ring

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma q_ne (w : Pl k) : (qw w : ℂ) ≠ 0 := by
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have : Nonempty (𝓞 k ⧸ w.asIdeal) := ⟨0⟩
  simpa [qw] using (Nat.card_pos (α := 𝓞 k ⧸ w.asIdeal)).ne'

lemma cast_residueCard_eq (w : Pl k) : (SymplecticTransfer.qv w : ℂ) = (qw w : ℂ) := (UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ w).symm

lemma HP_eq {N : ℕ} (w : Pl k) {s : Multiset ℂ} (hs : s.card = N) {t : ℕ → ℂ}
    (ht : ∀ i ≤ N, t i = ev w N i s) : NormalizedHeckePolynomial N w s = hpoly N (qw w) t := by
  have e : NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
    simp [NormalizedHeckePolynomial, Multiset.map_map]
  rw [e, Multiset.prod_X_sub_X_eq_sum_esymm, hpoly, Multiset.card_map, hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [esymm_smul, cast_residueCard_eq, cpow_half_pow_eq (q_ne w) hj', ht j hj', ev, cast_residueCard_eq, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

lemma dens {E₀ : Fld} (hB : Base k E₀) {R₀ : Set (Pl k)} (hR : R₀.Finite) :
    (Gal k : Set G) ⊆ closure {g | ∃ (w : Pl k) (v : Over k w) (φ : G), (w ∉ R₀ ∧ SplitE E₀ w) ∧
      IsFrob k v.P φ ∧ g = φ⁻¹} := by
  obtain ⟨B', hB'⟩ := off_of_finite (k := k) hR
  refine (dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
  rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
  exact ⟨_, ⟨P, hP, rfl⟩, φ, ⟨hB' P hP o, split_of_dec hB.iq hB.le hP (dec.trans (Gal_anti hB.le))⟩, hφ, rfl⟩

def extendHeckeSystemByZero (S : Finset (Pl k)) (N : ℕ) (f : Ix N S → Ol p) : Pl k × ℕ → Ol p := fun x =>
  if h : x.1 ∉ S ∧ cP x.1 ≠ x.1 ∧ x.2 < N + 1 then f (⟨x.1, h.1, h.2.1⟩, ⟨x.2, h.2.2⟩) else 0
def heckeCoefficientSubstitution (S : Finset (Pl k)) (N : ℕ) : Pl k × ℕ → MvPolynomial (Ix N S) (Ol p) := fun x =>
  if h : x.1 ∉ S ∧ cP x.1 ≠ x.1 ∧ x.2 < N + 1 then MvPolynomial.X (⟨x.1, h.1, h.2.1⟩, ⟨x.2, h.2.2⟩) else 0

lemma eval_bind_heckeCoefficientSubstitution {S : Finset (Pl k)} {N : ℕ} (f : Ix N S → Ol p) (Q : MvPolynomial (Pl k × ℕ) (Ol p)) :
    MvPolynomial.eval f (MvPolynomial.bind₁ (heckeCoefficientSubstitution S N) Q) = MvPolynomial.eval (extendHeckeSystemByZero S N f) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b]
  | mul_X p i a =>
    simp only [map_mul, a, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
    congr 1
    simp only [heckeCoefficientSubstitution, extendHeckeSystemByZero]
    split_ifs <;> simp

theorem at0 {E₀ : Fld} {S : Set (Pl k)} {lam : Pl k → Multiset ℂ}
    (hc : ∀ w, w ∉ S → SplitE E₀ w → (lam w).card = 0) : ∃ r : Rep 0 (Ol p), AtS ι E₀ S lam r := by
  refine ⟨1, ⟨fun a _ b _ => by simp, ?_⟩, fun V _ => ⟨⊥, by simp, ?_⟩, fun w v hw hs => ⟨fun _ _ => rfl, fun φ hφ => ?_⟩⟩
  · have e : (fun g => ((gen (1 : Rep 0 (Ol p)) g).val : Matrix (Fin 0) (Fin 0) (Ql p))) = fun _ => 1 :=
      funext fun _ => Subsingleton.elim _ _
    rw [e]; exact continuousOn_const
  · rw [Subsingleton.elim V ⊤]; exact isCompl_top_bot
  · simp [NormalizedHeckePolynomial, Multiset.card_eq_zero.1 (hc w hw hs), Matrix.charpoly_isEmpty]

lemma heckePolynomial_eq_extendHeckeSystemByZero {S : Finset (Pl k)} {N : ℕ} {lam : Pl k → Multiset ℂ} {a : Ix N S → Ol p} (h : IsEv ι lam a) {w : Pl k}
    (hw : w ∉ S) (hs : cP w ≠ w) : NormalizedHeckePolynomial N w (lam w) = hpoly N (qw w) fun i => ι (extendHeckeSystemByZero S N a (w, i)) := by
  refine HP_eq w (h (⟨⟨w, hw, hs⟩, 0⟩)).1 fun i hi => ?_
  have : w ∉ S ∧ cP w ≠ w ∧ i < N + 1 := ⟨hw, hs, Nat.lt_succ_iff.2 hi⟩
  simp only [extendHeckeSystemByZero, dif_pos this]
  exact (h _).2

theorem c1 {E₀ : Fld} {N : ℕ} (hB : Base k E₀) (S : Finset (Pl k)) (lam : Pl k → Multiset ℂ) (a : Ix N S → Ol p)
    (hE : IsEv ι lam a)
    (hF : ∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, (a x : Ql p) ∈ E')
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix N S → Ol p),
      (∀ j, IsEv ι (lam' j) (b j) ∧ ∃ r : Rep N (Ol p), AtS ι E₀ S (lam' j) r) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    ∃ r : Rep N (Ol p), AtS ι E₀ S lam r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact at0 ι fun w hw hs => (hE (⟨⟨w, hw, splitE_ne hs⟩, 0⟩)).1
  choose J hJ lam' b hb hc using hm
  choose r hr using fun m j => (hb m j).2
  obtain ⟨E', fE, hE'⟩ := hF
  let Good : Pl k → Ideal Zb → Prop := fun w _ => w ∉ (S : Set (Pl k)) ∧ SplitE E₀ w
  obtain ⟨R, hR, hss, -, hFr⟩ := lim_app ι hN Good (extendHeckeSystemByZero S N a) J (fun m j => extendHeckeSystemByZero S N (b m j)) r
    (dens hB S.finite_toSet) (fun m j => (hr m j).1)
    (fun m j w v g => by
      rw [← heckePolynomial_eq_extendHeckeSystemByZero ι (hb m j).1 g.1 (splitE_ne g.2)]
      exact (hr m j).2.2 w v g.1 g.2)
    (fun m Q h => by
      rw [← eval_bind_heckeCoefficientSubstitution]
      exact hc m _ fun j => by rw [eval_bind_heckeCoefficientSubstitution]; exact h j)
    E' fE (fun w v g => by
      have : w ∉ S ∧ cP w ≠ w ∧ 1 < N + 1 := ⟨g.1, splitE_ne g.2, by omega⟩
      simp only [extendHeckeSystemByZero, dif_pos this]
      exact hE' _)
  exact ⟨R, hR, hss, fun w v hw hs => by
    rw [heckePolynomial_eq_extendHeckeSystemByZero ι hE hw (splitE_ne hs)]
    exact hFr w v ⟨hw, hs⟩⟩

lemma frob_iso {N : ℕ} {r r' : Rep N (Ol p)} {P : Ideal Zb} {H : ℂ[X]} (i : Iso (Gal k) (gen r) (gen r'))
    (F : HasFrobeniusCharpoly ι k P r' H) : HasFrobeniusCharpoly ι k P r H := by
  obtain ⟨X, hX⟩ := i
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have e := hX g hg.2
    have h1' : gen r' g = 1 := by rw [gen, F.1 g hg, map_one]
    rw [h1'] at e
    have e2 : gen r g = 1 := by
      calc gen r g = X⁻¹ * (X * gen r g * X⁻¹) * X := by group
        _ = 1 := by rw [← e]; group
    exact UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (by rw [← gen, e2, map_one])
  · rw [← F.2 φ hφ, hX φ⁻¹ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]

theorem c2 {E₀ : Fld} {N : ℕ} (hB : Base k E₀) {S S' : Set (Pl k)} {lam : Pl k → Multiset ℂ} {r r' : Rep N (Ol p)}
    (hS : S.Finite) (hS' : S'.Finite) (h : AtS ι E₀ S lam r) (h' : AtS ι E₀ S' lam r') :
    AtS ι E₀ (S ∩ S') lam r := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have iso : Iso (Gal k) (gen r) (gen r') := UnitarySimilitudeShimura.E.eIso k E₀ N p ι r r' hB a1 b1 a2 b2
    ⟨(hS.union hS').toFinset, fun w hw hsp v hl => ⟨NormalizedHeckePolynomial N w (lam w),
      a3 w v (fun x => hw (by simp [x])) hsp, b3 w v (fun x => hw (by simp [x])) hsp⟩⟩
  refine ⟨a1, a2, fun w v hw hsp => ?_⟩
  by_cases h1 : w ∈ S
  · exact frob_iso ι iso (b3 w v (fun h => hw ⟨h1, h⟩) hsp)
  · exact a3 w v h1 hsp
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma HP_map (N : ℕ) (w : Pl k) (s : Multiset ℂ) :
    NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
  simp [NormalizedHeckePolynomial, Multiset.map_map]

lemma ex_v (w : Pl k) : Nonempty (Over k w) := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k w
  exact ⟨⟨P, hP, e.symm⟩⟩

lemma frob_card {N M : ℕ} {r : Rep N (Ol p)} {w : Pl k} (v : Over k w) {s : Multiset ℂ}
    (F : HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial M w s)) : s.card = N := by
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k v.P
  have e := congrArg natDegree (F.2 φ hφ)
  rw [natDegree_map, Matrix.charpoly_natDegree_eq_dim, HP_map, natDegree_multiset_prod_X_sub_C_eq_card] at e
  simpa using e.symm

lemma dual_HP {N : ℕ} (w : Pl k) (s : Multiset ℂ) (hs : s.card = N) :
    dualHeckePolynomial N (qw w) (NormalizedHeckePolynomial N w s) = NormalizedHeckePolynomial N (conjPlace k w) (s.map (·⁻¹)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Multiset.card_eq_zero.1 hs, dualHeckePolynomial, NormalizedHeckePolynomial]
  have hq : (SymplecticTransfer.qv (conjPlace k w) : ℂ) = (qw w : ℂ) := by
    rw [cast_residueCard_eq]
    simp only [qw]
    exact congrArg _ (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.card_c w)
  rw [dualHeckePolynomial, HP_map, roots_multiset_prod_X_sub_C, NormalizedHeckePolynomial, hq, cast_residueCard_eq]
  simp only [Multiset.map_map, Function.comp_apply]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  have hQ : (qw w : ℂ) ^ (N - 1) = (qw w : ℂ) ^ (((N : ℂ) - 1) / 2) * (qw w : ℂ) ^ (((N : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_add _ _ (q_ne w), ← Complex.cpow_natCast]
    congr 1
    rw [Nat.cast_sub hN]
    push_cast
    ring
  have hQ0 : (qw w : ℂ) ^ (((N : ℂ) - 1) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (q_ne w)]; exact Complex.exp_ne_zero _
  rw [hQ]
  congr 2
  by_cases ha : a = 0
  · simp [ha]
  · field_simp

theorem split_c {E₀ : Fld} (hB : Base k E₀) {w : Pl k} (h : SplitE E₀ w) : SplitE E₀ (conjPlace k w) := by
  obtain ⟨x, hx, hxE, hxc⟩ := h
  let ψ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext k ψ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cx : AutomorphicRepresentationsGL.IsCx c := ⟨φ, hc⟩
  let y := IsCMField.ringOfIntegersComplexConj k x
  have yy : IsCMField.ringOfIntegersComplexConj k y = x := RingOfIntegers.ext (by simp [y])
  have cE : ∀ z ∈ E₀, c z ∈ E₀ := by
    obtain ⟨d, δ, d0, hδ, e⟩ := hB.iq
    have hd : c δ ∈ E₀ := by
      have m : δ ∈ E₀ := e ▸ IntermediateField.mem_adjoin_simple_self ℚ δ
      have h2 : (c δ - δ) * (c δ + δ) = 0 := by
        have : (c δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ]; simp
        linear_combination this
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rwa [sub_eq_zero.1 h3]
      · rw [eq_neg_of_add_eq_zero_left h3]; exact neg_mem m
    intro z hz
    rw [e] at hz hd
    rw [e]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]; exact hd
    | algebraMap x => simp [(IntermediateField.adjoin ℚ {δ}).algebraMap_mem x]
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
    | inv x _ a => rw [map_inv₀]; exact inv_mem a
  refine ⟨y, ?_, ?_, ?_⟩
  · change IsCMField.ringOfIntegersComplexConj k y ∈ w.asIdeal
    rwa [yy]
  · have : (((y : 𝓞 k) : k) : Qb) = c ((x : k) : Qb) := by
      rw [← AutomorphicRepresentationsGL.La.cc_eq cx (x : k)]; rfl
    rw [this]; exact cE _ hxE
  · rw [cPl_cPl]
    intro hy
    exact hxc hy

theorem c3 {E₀ : Fld} {N : ℕ} (hB : Base k E₀) {S : Set (Pl k)} {lam : Pl k → Multiset ℂ} {r : Rep N (Ol p)}
    (hS : S.Finite) (h : AtS ι E₀ S lam r)
    (hd : ∀ᶠ w in cofinite, cP w ≠ w → 0 ∉ lam w ∧ lam (cP w) = (lam w).map (·⁻¹)) : UnitarySimilitudeShimura.IsConjugateSelfDual k r := by
  have hT := Filter.eventually_cofinite.1 hd
  refine UnitarySimilitudeShimura.conjSelfDualOfFrobeniusPoly_of_EIso UnitarySimilitudeShimura.E.eIso k E₀ N p ι r hB h.1 h.2.1 ⟨(hS.union ((hS.image (conjPlace k)).union hT)).toFinset,
    fun w hw hsp => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  have hc : conjPlace k w ∉ S := fun x => h2 ⟨_, x, cPl_cPl w⟩
  have e3 := (not_not.1 h3) (splitE_ne hsp)
  refine ⟨NormalizedHeckePolynomial N w (lam w), fun v _ => h.2.2 w v h1 hsp, fun v _ => ?_⟩
  have F := h.2.2 (conjPlace k w) v hc (split_c hB hsp)
  obtain ⟨v0⟩ := ex_v w
  rw [dual_HP w _ (frob_card ι v0 (h.2.2 w v0 h1 hsp))]
  have e := e3.2
  rw [← e]
  exact F
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
section blk
variable {n : ℕ} {A : Type} [CommRing A]
def blk (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 U)
lemma blk_mul (M M' : Matrix (Fin n) (Fin n) A) (U U' : Matrix (Fin 1) (Fin 1) A) :
    blk M U * blk M' U' = blk (M * M') (U * U') := by
  simp [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
lemma blk_one : blk (1 : Matrix (Fin n) (Fin n) A) 1 = 1 := by
  simp [blk, Matrix.reindex_apply]
lemma blk_map {B : Type} [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) :
    (blk M U).map f = blk (M.map f) (U.map f) := by
  simp only [blk, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp
lemma charpoly_blockWithScalar (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) :
    (blk M U).charpoly = M.charpoly * U.charpoly := by
  rw [blk, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
@[simp] lemma blk_cc (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) (i j : Fin n) :
    blk M U i.castSucc j.castSucc = M i j := by simp [blk, Matrix.reindex_apply]
@[simp] lemma blk_cl (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) (i : Fin n) :
    blk M U i.castSucc (Fin.last n) = 0 := by simp [blk, Matrix.reindex_apply]
@[simp] lemma blk_lc (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) (i : Fin n) :
    blk M U (Fin.last n) i.castSucc = 0 := by simp [blk, Matrix.reindex_apply]
@[simp] lemma blockWithScalar_last_last (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) :
    blk M U (Fin.last n) (Fin.last n) = U 0 0 := by simp [blk, Matrix.reindex_apply]
lemma blk_vec_c (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) (v : Fin (n + 1) → A) (i : Fin n) :
    (blk M U *ᵥ v) i.castSucc = (M *ᵥ fun j => v j.castSucc) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
lemma blk_vec_l (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) (v : Fin (n + 1) → A) :
    (blk M U *ᵥ v) (Fin.last n) = U 0 0 * v (Fin.last n) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
def dS (a : GL (Fin n) A) (b : GL (Fin 1) A) : GL (Fin (n + 1)) A :=
  ⟨blk a.val b.val, blk (a⁻¹).val (b⁻¹).val, by
    rw [blk_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel]; exact blk_one, by
    rw [blk_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel]; exact blk_one⟩
def directSumWithCharacter (r : AutomorphyLiftingStatement.Rep n A) (c : AutomorphyLiftingStatement.Rep 1 A) : AutomorphyLiftingStatement.Rep (n + 1) A := fun g => dS (r g) (c g)
end blk
section vec
variable {n : ℕ} (K : Type) [Field K]
def e₀ (n : ℕ) : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun y := Fin.snoc (α := fun _ => K) y 0
  map_add' x y := funext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a x := funext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
abbrev pj (n : ℕ) : (Fin (n + 1) → K) →ₗ[K] (Fin n → K) := LinearMap.funLeft K K Fin.castSucc
variable {K}
@[simp] lemma e0_c (y : Fin n → K) (i : Fin n) : e₀ K n y i.castSucc = y i := by simp [e₀]
@[simp] lemma e0_l (y : Fin n → K) : e₀ K n y (Fin.last n) = 0 := by simp [e₀]
@[simp] lemma pj_comp_inclusion_eq_self (y : Fin n → K) : pj K n (e₀ K n y) = y := funext fun i => by simp [LinearMap.funLeft_apply]
lemma embed_proj_eq_self_of_last_eq_zero (x : Fin (n + 1) → K) (h : x (Fin.last n) = 0) : e₀ K n (pj K n x) = x := funext fun i => by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h, LinearMap.funLeft_apply]
lemma blk_e0 (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin 1) (Fin 1) K) (y : Fin n → K) :
    blk M U *ᵥ e₀ K n y = e₀ K n (M *ᵥ y) := funext fun i => by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [blk_vec_l]
  · rw [blk_vec_c, e0_c]; simp
lemma pj_blk_mulVec (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin 1) (Fin 1) K) (v : Fin (n + 1) → K) :
    pj K n (blk M U *ᵥ v) = M *ᵥ pj K n v := funext fun i => by
  simp only [LinearMap.funLeft_apply, Function.comp_def, blk_vec_c]
  rfl
end vec
variable {n l : ℕ} [Fact l.Prime]
theorem semisimple_of_eq_blockWithScalar {H : Subgroup G} {R : Rep n (Ql l)} {T : Rep (n + 1) (Ql l)}
    {U : G → Matrix (Fin 1) (Fin 1) (Ql l)} (hT : ∀ g ∈ H, (T g).val = blk (R g).val (U g))
    (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H T := by
  intro W hW
  obtain ⟨T₁, h1, hc⟩ := hs (W.comap (e₀ _ n)) (fun g hg y hy => by
    have := hW g hg _ hy
    rw [hT g hg, blk_e0] at this
    exact this)
  have st : ∀ g ∈ H, ∀ v, pj _ n v ∈ T₁ → pj _ n ((T g).val *ᵥ v) ∈ T₁ := fun g hg v hv => by
    rw [hT g hg, pj_blk_mulVec]; exact h1 g hg _ hv
  have dj : ∀ x ∈ W, x (Fin.last n) = 0 → pj _ n x ∈ T₁ → x = 0 := fun x hx h0 h2 => by
    have h3 : pj _ n x ∈ W.comap (e₀ _ n) := by
      show e₀ _ n _ ∈ W
      rwa [embed_proj_eq_self_of_last_eq_zero x h0]
    have h4 : pj _ n x = 0 := (Submodule.disjoint_def.1 hc.disjoint) _ h3 h2
    rw [← embed_proj_eq_self_of_last_eq_zero x h0, h4, map_zero]
  have dc : ∀ y : Fin n → Ql l, ∃ y₀ y₁, e₀ _ n y₀ ∈ W ∧ y₁ ∈ T₁ ∧ y₀ + y₁ = y := fun y => by
    obtain ⟨y₀, a, y₁, b, e⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
    exact ⟨y₀, y₁, a, b, e⟩
  by_cases hA : ∃ t ∈ W, t (Fin.last n) ≠ 0
  · obtain ⟨t, ht, t0⟩ := hA
    refine ⟨T₁.comap (pj _ n) ⊓ LinearMap.ker (LinearMap.proj (Fin.last n)), fun g hg v hv => ⟨st g hg v hv.1, ?_⟩, ?_⟩
    · have h0 : v (Fin.last n) = 0 := hv.2
      show ((T g).val *ᵥ v) (Fin.last n) = 0
      rw [hT g hg, blk_vec_l, h0, mul_zero]
    · refine ⟨Submodule.disjoint_def.2 fun x hx hx' => dj x hx hx'.2 hx'.1, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun z => ?_)⟩
      set a := z (Fin.last n) / t (Fin.last n)
      have hz : (z - a • t) (Fin.last n) = 0 := by
        simp [a, div_mul_cancel₀ _ t0]
      obtain ⟨y₀, y₁, m0, m1, e⟩ := dc (pj _ n (z - a • t))
      refine Submodule.mem_sup.2 ⟨a • t + e₀ _ n y₀, add_mem (W.smul_mem _ ht) m0, e₀ _ n y₁, ⟨by simpa using m1, by simp⟩, ?_⟩
      have := embed_proj_eq_self_of_last_eq_zero _ hz
      rw [← e, map_add] at this
      rw [add_assoc, this]; abel
  · simp only [not_exists, not_and, not_not] at hA
    refine ⟨T₁.comap (pj _ n), fun g hg v hv => st g hg v hv, ?_⟩
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => dj x hx (hA x hx) hx', codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun z => ?_)⟩
    obtain ⟨y₀, y₁, m0, m1, e⟩ := dc (pj _ n z)
    refine Submodule.mem_sup.2 ⟨e₀ _ n y₀, m0, z - e₀ _ n y₀, ?_, by abel⟩
    show pj _ n _ ∈ T₁
    rw [map_sub, pj_comp_inclusion_eq_self, ← e]
    simpa using m1
lemma generic_directSumWithCharacter_val (r : Rep n (Ol l)) (c : Rep 1 (Ol l)) (g : G) :
    (gen (directSumWithCharacter r c) g).val = blk (gen r g).val (gen c g).val := blk_map _ _ _
lemma cont_blk : Continuous fun x : Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin 1) (Fin 1) (Ql l) => blk x.1 x.2 := by
  simp only [blk, Matrix.reindex_apply]
  refine Continuous.matrix_submatrix ?_ _ _
  exact Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd
lemma isRep_directSumWithCharacter {H : Subgroup G} {r : Rep n (Ol l)} {c : Rep 1 (Ol l)} (hr : IsRep H r) (hc : IsRep H c) :
    IsRep H (directSumWithCharacter r c) :=
  ⟨fun a ha b hb => Units.ext (by
      show blk _ _ = blk _ _ * blk _ _
      rw [hr.1 a ha b hb, hc.1 a ha b hb, blk_mul]; rfl), by
    simp only [generic_directSumWithCharacter_val]
    exact cont_blk.comp_continuousOn (hr.2.prodMk hc.2)⟩
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ}
lemma frobenius_polynomial_directSumWithCharacter {r : Rep n (Ol l)} {c : Rep 1 (Ol l)} {P : Ideal Zb} {H H' : ℂ[X]} (F : HasFrobeniusCharpoly ι k P r H)
    (F' : HasFrobeniusCharpoly ι k P c H') : HasFrobeniusCharpoly ι k P (directSumWithCharacter r c) (H * H') :=
  ⟨fun g hg => Units.ext (by
      show blk _ _ = 1
      rw [F.1 g hg, F'.1 g hg]; exact blk_one), fun φ hφ => by
    rw [generic_directSumWithCharacter_val, charpoly_blockWithScalar, Polynomial.map_mul, F.2 φ hφ, F'.2 φ hφ]⟩
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {n l : ℕ} [Fact l.Prime]
lemma blk_last {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) :
    blk M U *ᵥ Pi.single (Fin.last n) 1 = U 0 0 • Pi.single (Fin.last n) 1 := funext fun i => by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [blk_vec_l]; simp
  · rw [blk_vec_c]
    have : (fun j : Fin n => (Pi.single (Fin.last n) (1 : A) : Fin (n + 1) → A) j.castSucc) = 0 := funext fun j => by
      simp [(Fin.castSucc_lt_last j).ne]
    rw [this]
    simp [(Fin.castSucc_lt_last j).ne]

theorem split_line {H : Subgroup G} {R : AutomorphyLiftingStatement.Rep (n + 1) (Ql l)} (hR : AutomorphicRepresentationsGL.IsRepQ H R) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R)
    {C : G → Matrix (Fin 1) (Fin 1) (Ql l)} {u : Fin (n + 1) → Ql l} (u0 : u ≠ 0)
    (hu : ∀ g ∈ H, (R g).val *ᵥ u = C g 0 0 • u) :
    ∃ (Y : GL (Fin (n + 1)) (Ql l)) (ρ : AutomorphyLiftingStatement.Rep n (Ql l)), AutomorphicRepresentationsGL.IsRepQ H ρ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H ρ ∧
      ∀ g ∈ H, (Y⁻¹ * R g * Y).val = blk (ρ g).val (C g) := by
  obtain ⟨V, hV, hc⟩ := hs (Submodule.span (Ql l) {u}) (fun g hg v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Matrix.mulVec_smul, hu g hg]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
  have hfr : Module.finrank (Ql l) V = n := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [finrank_span_singleton u0] at this
    simp at this
    omega
  let b : (Fin n → Ql l) ≃ₗ[Ql l] V := LinearEquiv.ofFinrankEq _ _ (by simp [hfr])
  let f : (Fin (n + 1) → Ql l) →ₗ[Ql l] (Fin (n + 1) → Ql l) :=
    V.subtype ∘ₗ b.toLinearMap ∘ₗ pj _ n + (LinearMap.proj (Fin.last n)).smulRight u
  have hf : ∀ v, f v = (b (pj _ n v) : Fin (n + 1) → Ql l) + v (Fin.last n) • u := fun v => rfl
  have key : ∀ v, f v ∈ V → v (Fin.last n) = 0 := fun v hv => by
    have h1 : v (Fin.last n) • u ∈ V := by
      have := V.sub_mem hv (b (pj _ n v)).2
      rwa [hf, add_sub_cancel_left] at this
    have h2 : v (Fin.last n) • u ∈ Submodule.span (Ql l) {u} :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have h3 := (Submodule.disjoint_def.1 hc.disjoint) _ h2 h1
    exact (smul_eq_zero.1 h3).resolve_right u0
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => by
    have h0 := key v (by rw [hv]; exact V.zero_mem)
    have h1 : (b (pj _ n v) : Fin (n + 1) → Ql l) = 0 := by simpa [hf, h0] using hv
    have h2 : pj _ n v = 0 := by
      have : b (pj _ n v) = 0 := Subtype.ext h1
      simpa using this
    rw [← embed_proj_eq_self_of_last_eq_zero v h0, h2, map_zero]
  let e : (Fin (n + 1) → Ql l) ≃ₗ[Ql l] (Fin (n + 1) → Ql l) := LinearEquiv.ofInjectiveEndo f inj
  have ef : ∀ v, e v = f v := fun v => rfl
  let Y : GL (Fin (n + 1)) (Ql l) := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have Yv : ∀ v, Y.val *ᵥ v = e v := fun v => LinearMap.toMatrix'_mulVec _ _
  have Yi : ∀ v, (Y⁻¹).val *ᵥ v = e.symm v := fun v => LinearMap.toMatrix'_mulVec e.symm.toLinearMap _
  let T : AutomorphyLiftingStatement.Rep (n + 1) (Ql l) := fun g => Y⁻¹ * R g * Y
  have Tv : ∀ g v, (T g).val *ᵥ v = e.symm ((R g).val *ᵥ e v) := fun g v => by
    simp only [T, Units.val_mul, ← Matrix.mulVec_mulVec, Yv, Yi]
  have eu : e (Pi.single (Fin.last n) 1) = u := by
    rw [ef, hf]
    have : pj _ n (Pi.single (Fin.last n) (1 : Ql l)) = 0 := funext fun j => by
      simp [LinearMap.funLeft_apply, (Fin.castSucc_lt_last j).ne]
    simp [this]
  have TL : ∀ g ∈ H, (T g).val *ᵥ Pi.single (Fin.last n) 1 = C g 0 0 • Pi.single (Fin.last n) 1 := fun g hg => by
    rw [Tv, eu, hu g hg, map_smul, ← eu, e.symm_apply_apply]
  have TV : ∀ g ∈ H, ∀ v, v (Fin.last n) = 0 → ((T g).val *ᵥ v) (Fin.last n) = 0 := fun g hg v hv => by
    apply key
    rw [← ef, Tv, e.apply_symm_apply]
    refine hV g hg _ ?_
    rw [ef, hf, hv, zero_smul, add_zero]
    exact (b _).2
  let ρ₀ : G → Matrix (Fin n) (Fin n) (Ql l) := fun g => (T g).val.submatrix Fin.castSucc Fin.castSucc
  have ent : ∀ g i j, (T g).val i j = ((T g).val *ᵥ Pi.single j 1) i := fun g i j => by simp
  have TB : ∀ g ∈ H, (T g).val = blk (ρ₀ g) (C g) := fun g hg => by
    ext i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [blockWithScalar_last_last, ent, TL g hg]; simp
      · rw [blk_cl, ent, TL g hg]; simp [(Fin.castSucc_lt_last i').ne]
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [blk_lc, ent]
        exact TV g hg _ (by simp [(Fin.castSucc_lt_last j').ne'])
      · rw [blk_cc]; rfl
  have hT : IsHom H T := fun a ha b hb => by
    simp only [T, hR.1 a ha b hb]; group
  have R1 : R 1 = 1 := by
    have := hR.1 1 H.one_mem 1 H.one_mem
    simpa using this
  have ρm : ∀ a ∈ H, ∀ b ∈ H, ρ₀ (a * b) = ρ₀ a * ρ₀ b := fun a ha b hb => by
    ext i j
    show (T (a * b)).val i.castSucc j.castSucc = _
    rw [hT a ha b hb, Units.val_mul, TB a ha, TB b hb, blk_mul, blk_cc]
  have ρ1 : ρ₀ 1 = 1 := by
    have : T 1 = 1 := by simp [T, R1]
    simp only [ρ₀, this, Units.val_one]
    exact Matrix.submatrix_one _ (Fin.castSucc_injective n)
  let ρ : AutomorphyLiftingStatement.Rep n (Ql l) := fun g => if h : g ∈ H then
    ⟨ρ₀ g, ρ₀ g⁻¹, by rw [← ρm g h _ (inv_mem h), mul_inv_cancel, ρ1],
      by rw [← ρm _ (inv_mem h) g h, inv_mul_cancel, ρ1]⟩ else 1
  have ρv : ∀ g ∈ H, (ρ g).val = ρ₀ g := fun g h => by simp [ρ, h]
  have Tc : ContinuousOn (fun g => (T g).val) H := by
    simp only [T, Units.val_mul]
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hR.2
  have hT' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H T := UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso ⟨Y⁻¹, fun g hg => by simp [T]⟩ hs
  refine ⟨Y, ρ, ⟨fun a ha b hb => Units.ext (by
      rw [Units.val_mul, ρv _ (mul_mem ha hb), ρv a ha, ρv b hb, ρm a ha b hb]), ?_⟩, ?_, fun g hg => by
    rw [ρv g hg]; exact TB g hg⟩
  · refine ContinuousOn.congr ((continuous_id.matrix_submatrix _ _).comp_continuousOn Tc) fun g hg => ρv g hg
  · intro V₀ hV₀
    obtain ⟨B, hB, hcB⟩ := hT' (V₀.map (e₀ _ n)) (by
      rintro g hg _ ⟨y, hy, rfl⟩
      rw [TB g hg, blk_e0]
      refine ⟨_, ?_, rfl⟩
      have := hV₀ g hg y hy
      rwa [ρv g hg] at this)
    refine ⟨B.comap (e₀ _ n), fun g hg y hy => ?_, Submodule.disjoint_def.2 fun x hx hx' => ?_,
      codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun y => ?_)⟩
    · show e₀ _ n _ ∈ B
      rw [ρv g hg, ← blk_e0 _ (C g), ← TB g hg]
      exact hB g hg _ hy
    · have := (Submodule.disjoint_def.1 hcB.disjoint) _ ⟨x, hx, rfl⟩ hx'
      rw [← pj_comp_inclusion_eq_self x, this, map_zero]
    · obtain ⟨_, ⟨y₀, h0, rfl⟩, b', hb', e'⟩ := Submodule.mem_sup.1 (hcB.sup_eq_top ▸ Submodule.mem_top (x := e₀ _ n y))
      refine Submodule.mem_sup.2 ⟨y₀, h0, y - y₀, ?_, by abel⟩
      show e₀ _ n _ ∈ B
      rw [map_sub, ← e', add_sub_cancel_left]
      exact hb'
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma HP_add (N : ℕ) (w : Pl k) (s s' : Multiset ℂ) : NormalizedHeckePolynomial N w (s + s') = NormalizedHeckePolynomial N w s * NormalizedHeckePolynomial N w s' := by simp [NormalizedHeckePolynomial]
lemma HP_one (w : Pl k) (a : ℂ) : NormalizedHeckePolynomial 1 w {a} = X - C a := by simp [NormalizedHeckePolynomial]
lemma HP_sing (N : ℕ) (w : Pl k) (b : ℂ) : NormalizedHeckePolynomial (N + 1) w {b} = NormalizedHeckePolynomial 1 w {(SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * b} := by
  simp [NormalizedHeckePolynomial]
lemma charpoly_fin_one₂ {A : Type} [CommRing A] (M : Matrix (Fin 1) (Fin 1) A) : M.charpoly = X - C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply]
lemma character_inv_frobenius_eq {r : Rep 1 (Ol p)} {P : Ideal Zb} {a : ℂ} (F : HasFrobeniusCharpoly ι k P r (X - C a)) {φ : G} (hφ : IsFrob k P φ) :
    ι ((gen r φ⁻¹).val 0 0) = a := by
  have := F.2 φ hφ
  rw [charpoly_fin_one₂, Polynomial.map_sub, map_X, map_C] at this
  exact C_injective (sub_right_injective this)
lemma charpoly_smul_map_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) (Ql p)} {A' : Multiset ℂ}
    (h : M.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A') (u : Ql p) :
    (u • M).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (A'.map (· * ι u)) := by
  obtain ⟨Ms, hM⟩ : ∃ Ms, M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms := ⟨M.charpoly.roots, by
    have := (IsAlgClosed.splits M.charpoly).eq_prod_roots
    rwa [(Matrix.charpoly_monic _).leadingCoeff, map_one, one_mul] at this⟩
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map]
  rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at h
  rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj h]
  simp [Multiset.map_map]

theorem line {E₀ : Fld} {N : ℕ} (hB : Base k E₀) {S : Set (Pl k)} (hS : S.Finite) {R R' : Rep (N + 1) (Ol p)}
    {c c' : Rep 1 (Ol p)} {A : Pl k → ℂ[X]} {y y' : Pl k → ℂ}
    (hR : IsRep (Gal k) R) (hR' : IsRep (Gal k) R') (sR : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R)) (sR' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R'))
    (hc : IsRep (Gal k) c) (hc' : IsRep (Gal k) c')
    (FR : ∀ (w : Pl k) (v : Over k w), w ∉ S → SplitE E₀ w → HasFrobeniusCharpoly ι k v.P R (A w * (X - C (y w))))
    (FR' : ∀ (w : Pl k) (v : Over k w), w ∉ S → SplitE E₀ w → HasFrobeniusCharpoly ι k v.P R' (A w * (X - C (y' w))))
    (Fc : ∀ (w : Pl k) (v : Over k w), w ∉ S → SplitE E₀ w → HasFrobeniusCharpoly ι k v.P c (X - C (y w)))
    (Fc' : ∀ (w : Pl k) (v : Over k w), w ∉ S → SplitE E₀ w → HasFrobeniusCharpoly ι k v.P c' (X - C (y' w)))
    (hne : ∃ w, w ∉ S ∧ SplitE E₀ w ∧ y w ≠ y' w) :
    ∃ u : Fin (N + 1) → Ql p, u ≠ 0 ∧ ∀ g ∈ Gal k, (gen R g).val *ᵥ u = (gen c g).val 0 0 • u := by
  have iso : Iso (Gal k) (gen (directSumWithCharacter R' c)) (gen (directSumWithCharacter R c')) := UnitarySimilitudeShimura.E.eIso k E₀ (N + 1 + 1) p ι _ _ hB
    (isRep_directSumWithCharacter hR' hc) (isRep_directSumWithCharacter hR hc')
    (semisimple_of_eq_blockWithScalar (R := gen R') (U := fun g => (gen c g).val) (fun g _ => generic_directSumWithCharacter_val R' c g) sR')
    (semisimple_of_eq_blockWithScalar (R := gen R) (U := fun g => (gen c' g).val) (fun g _ => generic_directSumWithCharacter_val R c' g) sR)
    ⟨hS.toFinset, fun w hw hs v hl => by
      have hw' : w ∉ S := by simpa using hw
      refine ⟨A w * (X - C (y' w)) * (X - C (y w)), frobenius_polynomial_directSumWithCharacter (FR' w v hw' hs) (Fc w v hw' hs), ?_⟩
      have := frobenius_polynomial_directSumWithCharacter (FR w v hw' hs) (Fc' w v hw' hs)
      rwa [mul_right_comm] at this⟩
  obtain ⟨Z, hZ⟩ := iso
  set e : Fin (N + 1 + 1) → Ql p := Pi.single (Fin.last (N + 1)) 1 with he
  set u' := Z.val *ᵥ e with hu'd
  have e0 : e ≠ 0 := fun h => by simpa [he] using congrFun h (Fin.last (N + 1))
  have u0 : u' ≠ 0 := fun h => e0 (by
    have : (Z⁻¹).val *ᵥ u' = e := by
      rw [hu'd, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero])
  have hu' : ∀ g ∈ Gal k, blk (gen R g).val (gen c' g).val *ᵥ u' = (gen c g).val 0 0 • u' := fun g hg => by
    have hh : Z * gen (directSumWithCharacter R' c) g * Z⁻¹ * Z = Z * gen (directSumWithCharacter R' c) g := by group
    rw [← generic_directSumWithCharacter_val, hZ g hg, hu'd, Matrix.mulVec_mulVec, ← Units.val_mul, hh, Units.val_mul, ← Matrix.mulVec_mulVec,
      generic_directSumWithCharacter_val, he, blk_last, Matrix.mulVec_smul]
  have y0 : u' (Fin.last (N + 1)) = 0 := by
    by_contra y0
    have e1 : ∀ g ∈ Gal k, (gen c' g).val 0 0 = (gen c g).val 0 0 := fun g hg => by
      have := congrFun (hu' g hg) (Fin.last (N + 1))
      rw [blk_vec_l] at this
      exact mul_right_cancel₀ y0 this
    obtain ⟨w, hw, hs, hy⟩ := hne
    obtain ⟨v⟩ := ex_v w
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k v.P
    have := e1 _ (inv_mem hφ.1)
    exact hy (by rw [← character_inv_frobenius_eq ι (Fc w v hw hs) hφ, ← character_inv_frobenius_eq ι (Fc' w v hw hs) hφ, this])
  refine ⟨pj _ _ u', fun h => u0 ?_, fun g hg => ?_⟩
  · rw [← embed_proj_eq_self_of_last_eq_zero u' y0, h, map_zero]
  · rw [← pj_blk_mulVec _ (gen c' g).val, hu' g hg, map_smul]
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckePolynomialLimits
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma cast_residueCard_ne_zero (w : Pl k) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by rw [cast_residueCard_eq]; exact q_ne w

theorem c4 {E₀ : Fld} {N : ℕ} (hB : Base k E₀) {S : Set (Pl k)} {lam : Pl k → Multiset ℂ} {x x' t : Pl k → ℂ}
    {R R' : Rep (N + 1) (Ol p)} {c c' d : Rep 1 (Ol p)} (hS : S.Finite)
    (hR : AtS ι E₀ S (fun w => (lam w).map (· * t w) + {x w}) R)
    (hR' : AtS ι E₀ S (fun w => (lam w).map (· * t w) + {x' w}) R')
    (hc : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * x w}) c)
    (hc' : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * x' w}) c')
    (hd : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * t w}) d)
    (hne : ¬ ∀ᶠ w in cofinite, UnitarySimilitudeShimura.SplitE E₀ w → x w = x' w) : ∃ r : Rep N (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨r1, s1, f1⟩ := hR
  obtain ⟨r2, s2, f2⟩ := hR'
  obtain ⟨r3, s3, f3⟩ := hc
  obtain ⟨r4, s4, f4⟩ := hc'
  obtain ⟨r5, s5, f5⟩ := hd
  let q2 : Pl k → ℂ := fun w => (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2)
  let A : Pl k → ℂ[X] := fun w => NormalizedHeckePolynomial (N + 1) w ((lam w).map (· * t w))
  have eR : ∀ w z, NormalizedHeckePolynomial (N + 1) w ((lam w).map (· * t w) + {z}) = A w * (X - C (q2 w * z)) := fun w z => by
    rw [HP_add, HP_sing, HP_one]
  have hne' : ∃ w, w ∉ S ∧ SplitE E₀ w ∧ q2 w * x w ≠ q2 w * x' w := by
    have hinf : {w | ¬ (SplitE E₀ w → x w = x' w)}.Infinite := fun h => hne (eventually_cofinite.2 h)
    obtain ⟨w, hw, hwS⟩ := (hinf.sdiff hS).nonempty
    obtain ⟨a, b⟩ := _root_.Classical.not_imp.1 hw
    refine ⟨w, hwS, a, fun e => b (mul_left_cancel₀ ?_ e)⟩
    simp only [q2]
    rw [Complex.cpow_def_of_ne_zero (cast_residueCard_ne_zero w)]; exact Complex.exp_ne_zero _
  obtain ⟨u, u0, hu⟩ := line ι hB hS (R := R) (R' := R') (c := c) (c' := c') (A := A) (y := fun w => q2 w * x w)
    (y' := fun w => q2 w * x' w) r1 r2 s1 s2 r3 r4
    (fun w v a b => by have := f1 w v a b; rwa [eR] at this)
    (fun w v a b => by have := f2 w v a b; rwa [eR] at this)
    (fun w v a b => by have := f3 w v a b; rwa [HP_one] at this)
    (fun w v a b => by have := f4 w v a b; rwa [HP_one] at this) hne'
  obtain ⟨Y, ρ, hρ, sρ, hb⟩ := split_line (H := Gal k) (R := gen R) (C := fun g => (gen c g).val)
    (UnitarySimilitudeShimura.FromSplitPrimes.rep_gen r1) s1 u0 hu
  obtain ⟨r₀, hr₀, Z, hZ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat hρ
  let θ : G → (Ol p)ˣ := fun g => (Matrix.GeneralLinearGroup.det (d g))⁻¹
  have θv : ∀ g, ((θ g : Ol p) : Ql p) * (gen d g).val 0 0 = 1 := fun g => by
    have e1 : (gen d g).val 0 0 = (((Matrix.GeneralLinearGroup.det (d g) : (Ol p)ˣ) : Ol p) : Ql p) := by
      simp [gen, Matrix.det_fin_one]
    have e2 : ((θ g : Ol p) * (Matrix.GeneralLinearGroup.det (d g) : (Ol p)ˣ) : Ol p) = 1 := Units.inv_mul _
    rw [e1]
    exact_mod_cast congrArg (Subtype.val) e2
  have hθ : TensorProductLifting.IsCh (Gal k) θ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [θ, r5.1 a ha b hb, map_mul, mul_inv]
    · have e : (fun g => ((θ g : Ol p) : Ql p)) = fun g => ((gen d g).val 0 0)⁻¹ :=
        funext fun g => eq_inv_of_mul_eq_one_left (θv g)
      rw [e]
      exact ((continuous_id.matrix_elem 0 0).comp_continuousOn r5.2).inv₀ fun g _ =>
        right_ne_zero_of_mul_eq_one (θv g)
  refine ⟨TensorProductLifting.tw r₀ θ, AutomorphicRepresentationsGL.rep_tw hr₀ hθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (R := gen r₀)
    (fun g _ => ⟨((θ g : Ol p) : Ql p), left_ne_zero_of_mul_eq_one (θv g), AutomorphicRepresentationsGL.gen_tw r₀ θ g⟩)
    (UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso ⟨Z, hZ⟩ sρ), fun w v hw hs => ?_⟩
  have F : HasFrobeniusCharpoly ι k v.P R (NormalizedHeckePolynomial (N + 1) w ((lam w).map (· * t w) + {x w})) := f1 w v hw hs
  have Fc : HasFrobeniusCharpoly ι k v.P c (X - C (q2 w * x w)) := by have := f3 w v hw hs; rwa [HP_one] at this
  have Fd : HasFrobeniusCharpoly ι k v.P d (X - C ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * t w)) := by have := f5 w v hw hs; rwa [HP_one] at this
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have a1 : gen R g = 1 := by rw [gen, F.1 g hg, map_one]
    have a2 : d g = 1 := Fd.1 g hg
    have a3 := hb g hg.2
    rw [a1] at a3
    have a4 : (ρ g).val = 1 := by
      ext i j
      have := congrFun (congrFun a3 i.castSucc) j.castSucc
      rw [blk_cc] at this
      rw [← this]
      simp [Matrix.one_apply]
    have a5 : ρ g = 1 := Units.ext a4
    have a6 : gen r₀ g = 1 := by rw [hZ g hg.2, a5]; group
    have a7 : θ g = 1 := by simp [θ, a2]
    refine UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (Units.ext ?_)
    change (gen (TensorProductLifting.tw r₀ θ) g).val = _
    rw [AutomorphicRepresentationsGL.gen_tw, a6, a7]
    simp
  · set g := φ⁻¹ with hgd
    have hg : g ∈ Gal k := inv_mem hφ.1
    have e1 := F.2 φ hφ
    have e2 : (gen R g).val.charpoly = (ρ g).val.charpoly * (gen c g).val.charpoly := by
      rw [← charpoly_blockWithScalar, ← hb g hg]
      have := Matrix.charpoly_units_conj Y⁻¹ (gen R g).val
      rw [← Matrix.coe_units_inv Y⁻¹, inv_inv] at this
      rw [Units.val_mul, Units.val_mul, this]
    rw [e2, Polynomial.map_mul, Fc.2 φ hφ, eR] at e1
    have e4 : (ρ g).val.charpoly.map ι.toRingHom = A w := mul_right_cancel₀ (X_sub_C_ne_zero _) e1
    have e5 : (gen r₀ g).val.charpoly = (ρ g).val.charpoly := by
      rw [hZ g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    have e6 : (gen r₀ g).val.charpoly.map ι.toRingHom =
        AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (((lam w).map (· * t w)).map ((SymplecticTransfer.qv w : ℂ) ^ ((((N + 1 : ℕ) : ℂ) - 1) / 2) * ·)) := by
      rw [e5, e4]; exact HP_map _ _ _
    have hz : ι ((θ g : Ol p) : Ql p) * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * t w) = 1 := by
      rw [← character_inv_frobenius_eq ι Fd hφ, ← map_mul, θv, map_one]
    have hQ : (SymplecticTransfer.qv w : ℂ) ^ ((((N + 1 : ℕ) : ℂ) - 1) / 2) =
        (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ (cast_residueCard_ne_zero w)]
      congr 1
      push_cast
      ring
    rw [AutomorphicRepresentationsGL.gen_tw, charpoly_smul_map_eq ι e6, HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [hQ]
    linear_combination ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * a) * hz
end UnitaryTraceFormula.HeckePolynomialLimits
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisLimitDegreeOne
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem form (ι : Ql p ≃+* ℂ) (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hB : IsLargeCMField k (n + 1)) (hp : ∀ w ∈ ovP k p, cP (E := k) w ≠ w)
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (S : Finset (Pl k)) (hS : ∀ w ∈ ovP k p, w ∈ S) {w₀ : Pl k} (h₀ : cP w₀ ≠ w₀)
    {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y)
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y S lam) :
    ∃ r : Rep (n + 1) (Ol p), IsRep (Gal k) r ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k r ∧
      (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ S → cP w ≠ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (lam w))) ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), cP w = w → Unram k v.P r := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc, hs, hl⟩ := (hU k n hB l D Y irr sph).2 ⟨w₀, ρ₀, h₀, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨r, h1, -, h3, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  refine ⟨r, h1, h3, fun w v hw hc' => ?_, fun w v hi => ?_⟩
  · obtain ⟨ρ, a, b, e⟩ := off w hw hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hc' a (hl w hc')) b
    rw [← e, ← e']
    exact h4 w v (fun h => hw (hS w h)) s'
  · exact (h4 w v (fun h => hp w h hi) (hs w hi)).1
end GaloisLimitDegreeOne

open GaloisLimitDegreeOne UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg HeckePolynomialLimits in
theorem galoisDefiniteAllReduction_holds : GaloisDefiniteAllReduction := by
  intro I hL hU hF hG k _ _ p _ ι n l D Y hB hp irr sph
  have unr : UnitaryLift.Unr k := hB.1.1
  let Bad : Set (Pl k) := {w | cP w ≠ w ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph}
  have fB : Bad.Finite := AttachedGaloisRepresentation.bad_fin I hL D irr sph
  have fS : (Bad ∪ ovP k p).Finite := fB.union AttachedGaloisRepresentation.finite_placesOver₄
  let S : Finset (Pl k) := fS.toFinset
  have mS : ∀ w, w ∈ S ↔ w ∈ Bad ∨ w ∈ ovP k p := fun w => by simp only [S, Set.Finite.mem_toFinset, Set.mem_union]
  have cS : ∀ w ∈ S, cP w ∈ S := fun w hw => by
    rcases (mS w).1 hw with h | h
    · refine (mS _).2 (.inl ⟨?_, fun ⟨ρ, a, b⟩ => h.2 ?_⟩)
      · rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]; exact h.1.symm
      · have hc : cP (cP w) ≠ cP w := by
          rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]; exact h.1.symm
        obtain ⟨ρ', a', -, b', -⟩ := AttachedGaloisRepresentation.loc_conj hL D (AutomorphyLiftingStatement.cPl_cPl w) hc a
        exact ⟨ρ', a', b'.2 b⟩
    · exact (mS _).2 (.inr (AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ h))
  let lam : Pl k → Multiset ℂ := fun w => if h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph then AutomorphicTensorProduct.sat h.choose else 0
  have hlam : ∀ w, cP w ≠ w → ∀ ρ, IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → lam w = AutomorphicTensorProduct.sat ρ := fun w hc ρ a b => by
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph := ⟨ρ, a, b⟩
    simp only [lam, dif_pos h]
    exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hc a h.choose_spec.1) b).2
  have off : D.Off Y S lam := fun w hw hc => by
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph := by
      by_contra q
      exact hw ((mS w).2 (.inl ⟨hc, q⟩))
    obtain ⟨ρ, a, b⟩ := h
    exact ⟨ρ, a, b, (hlam w hc ρ a b).symm⟩
  obtain ⟨w₀, hw₀⟩ := exists_place_above_prime₂ k p
  have hSp : ∀ w ∈ ovP k p, w ∈ S := fun w h => (mS w).2 (.inr h)
  obtain ⟨a, hEv, ⟨E', fE, hE'⟩, hm⟩ := hF k p ι n l l D D Y S lam w₀ unr (fun w hw => ⟨hp w hw, hSp w hw⟩) hw₀ cS irr sph off
  have hm' : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (b : J → Ix (n + 1) S → Ol p) (r : J → Rep (n + 1) (Ol p)),
      (∀ j, IsRep (Gal k) (r j) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k (r j) ∧
        (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ S ∧ cP w ≠ w →
          UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (r j) (hpoly (n + 1) (qw w) fun i => ι (extendHeckeSystemByZero S (n + 1) (b j) (w, i)))) ∧
        ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), cP w = w → Unram k v.P (r j)) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q := fun m => by
    obtain ⟨J, fJ, Y', lam', b, hj, hQ⟩ := hm m
    choose r hr using fun j => form ι I hU hG hB hp D S hSp (hp w₀ hw₀) (hj j).1 (hj j).2.1 (hj j).2.2.1 (hj j).2.2.2.1
    refine ⟨J, fJ, b, r, fun j => ⟨(hr j).1, (hr j).2.1, fun w v g => ?_, (hr j).2.2.2⟩, hQ⟩
    rw [← heckePolynomial_eq_extendHeckeSystemByZero ι (hj j).2.2.2.2 g.1 g.2]
    exact (hr j).2.2.1 w v g.1 g.2
  choose J hJ b r hr hc using hm'
  let Good : Pl k → Ideal Zb → Prop := fun w _ => w ∉ S ∧ cP w ≠ w
  have hd : (Gal k : Set G) ⊆ closure {g | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (φ : G), Good w v.P ∧ IsFrob k v.P φ ∧
      g = φ⁻¹} := by
    obtain ⟨B', hB'⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := k) S.finite_toSet
    refine (dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
    rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, φ, ⟨fun h => hB' P hP o (Finset.mem_coe.2 h), not_inert hP dec _ rfl⟩, hφ, rfl⟩
  obtain ⟨R, hR, hss, pq, hFr, h4⟩ := lim2 ι (Nat.succ_pos n) Good (extendHeckeSystemByZero S (n + 1) a) J (fun m j => extendHeckeSystemByZero S (n + 1) (b m j)) r
    hd (fun m j => (hr m j).1) (fun m j w v g => (hr m j).2.2.1 w v g)
    (fun m Q h => by
      rw [← eval_bind_heckeCoefficientSubstitution]
      exact hc m _ fun j => by rw [eval_bind_heckeCoefficientSubstitution]; exact h j)
    E' fE (fun w v g => by
      have : w ∉ S ∧ cP w ≠ w ∧ 1 < n + 1 + 1 := ⟨g.1, g.2, by omega⟩
      simp only [extendHeckeSystemByZero, dif_pos this]
      exact hE' _)
  refine ⟨R, hR, hss, isConjugateSelfDual_of_trace hR hss (trace_conjugateSelfDual_of_limit _ _ r R (fun m j => ⟨(hr m j).1, (hr m j).2.1⟩) pq),
    fun w v ρ hw hc' a s => ?_, fun w v hi g hg => h4 g hg.2 fun m j => (hr m j).2.2.2 w v hi g hg⟩
  have hwS : w ∉ S := fun h => by
    rcases (mS w).1 h with q | q
    · exact q.2 ⟨ρ, a, s⟩
    · exact hw q
  rw [← hlam w hc' ρ a s, heckePolynomial_eq_extendHeckeSystemByZero ι hEv hwS hc']
  exact hFr w v ⟨hwS, hc'⟩
end UnitaryTraceFormula
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Matrix
noncomputable section
namespace Crystallinity.InterpolationAveraging
variable {l : ℕ} [Fact l.Prime] {Pt n : Type} [Fintype n] [DecidableEq n]
  {A : Subalgebra (Ol l) (Pt → Matrix n n (Ql l))} {S : Subalgebra (Ol l) (Pt → Ql l)} {p₀ : Pt}
theorem aeval_pointwise_mem {y} (hy : y ∈ A) (Q : (Ol l)[X]) : (fun p => aeval (y p) Q) ∈ A := by
  have : aeval y Q ∈ A := Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (aeval_mem_adjoin_singleton _ y)
  convert this using 2 with p
  exact aeval_algHom_apply (Pi.evalAlgHom (Ol l) (fun _ => Matrix n n (Ql l)) p) y Q
theorem aeval_diagonal_coe (a : n → Ol l) (Q : (Ol l)[X]) :
    aeval (diagonal fun i => (a i : Ql l)) Q = diagonal fun i => ((Q.eval (a i) : Ol l) : Ql l) := by
  refine (aeval_algHom_apply (Matrix.diagonalAlgHom (Ol l)) (fun i => (a i : Ql l)) Q).trans (congrArg diagonal ?_)
  funext i
  exact (aeval_algHom_apply (Pi.evalAlgHom (Ol l) (fun _ : n => Ql l) i) _ Q).symm.trans
    (aeval_algebraMap_apply_eq_algebraMap_eval (a i) Q)
theorem norm_coe_eq_one_of_isUnit {x : Ol l} (h : IsUnit x) : ‖(x : Ql l)‖ = 1 := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have : ‖(x : Ql l)‖ * ‖(y : Ql l)‖ = 1 := by
    rw [← norm_mul, show (x : Ql l) * y = 1 from congrArg Subtype.val hy, norm_one]
  exact le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) (this ▸ mul_le_of_le_one_right (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2))
theorem cong_unit {a b c d : Ol l} (h : IsUnit (c - d)) (h1 : ‖(a : Ql l) - c‖ < 1) (h2 : ‖(b : Ql l) - d‖ < 1) :
    IsUnit (a - b) := by
  refine unit_of (near (norm_coe_eq_one_of_isUnit h) ?_)
  push_cast
  rw [show (a : Ql l) - b - (c - d) = (a - c) + -(b - d) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rwa [norm_neg]))
theorem diag (hS : ∀ f ∈ S, ∀ p, ‖f p - f p₀‖ < 1) (htr : ∀ F ∈ A, (fun p => (F p).trace) ∈ S)
    {y} (hy : y ∈ A) (hi : ∀ p i j, ‖y p i j‖ ≤ 1) {a : n → Ol l} (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (h0 : y p₀ = diagonal fun i => (a i : Ql l)) (p : Pt) : ∃ (α : n → Ol l) (Y : GL n (Ql l)), (p = p₀ → Y = 1) ∧
      (∀ i, ‖(α i : Ql l) - a i‖ < 1) ∧ Y.val * y p * Y⁻¹.val = diagonal fun i => (α i : Ql l) := by
  by_cases hp : p = p₀
  · exact ⟨a, 1, fun _ => rfl, by simp, by simp [hp, h0]⟩
  let y' : Matrix n n (Ol l) := fun i j => ⟨y p i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hi p i j)⟩
  have e : y'.charpoly.map (algebraMap _ (Ql l)) = (y p).charpoly := (charpoly_map y' _).symm
  have : ∀ i, ∃ α : Ol l, ‖(α : Ql l) - a i‖ < 1 ∧ (y p).charpoly.eval (α : Ql l) = 0 := fun i => by
    obtain ⟨L, hL⟩ := interp a (· = i) fun s t hs ht => ha s t (hs ▸ Ne.symm ht)
    have := hS _ (htr _ (aeval_pointwise_mem hy (y'.charpoly * L))) p
    rw [h0, aeval_diagonal_coe, map_mul, ← aeval_map_algebraMap (Ql l), e, aeval_self_charpoly, zero_mul, trace_zero, zero_sub,
      norm_neg, trace_diagonal, Finset.sum_eq_single i (fun j _ hj => by simp [hL, hj]) (by simp), eval_mul, hL,
      if_pos rfl, mul_one] at this
    have e2 : ((y'.charpoly.eval (a i) : Ol l) : Ql l) = (y p).charpoly.eval (a i : Ql l) := by
      rw [← e]; exact (eval_map_algebraMap _ _).trans (aeval_algebraMap_apply_eq_algebraMap_eval (a i) _) |>.symm
    rw [e2, (IsAlgClosed.splits (y p).charpoly).eq_prod_roots_of_monic (charpoly_monic _), eval_multiset_prod] at this
    obtain ⟨α, h1, h2⟩ : ∃ α ∈ (y p).charpoly.roots, ‖α - a i‖ < 1 := by
      by_contra c
      push Not at c
      refine this.not_ge (Multiset.prod_induction (fun x : Ql l => 1 ≤ ‖x‖) _
        (fun x z a b => (norm_mul x z).symm ▸ one_le_mul_of_one_le_of_one_le a b) (by simp) fun x hx => ?_)
      simp only [Multiset.map_map, Multiset.mem_map] at hx
      obtain ⟨α, h, rfl⟩ := hx
      simpa [norm_sub_rev] using c α h
    refine ⟨⟨α, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, h2, (mem_roots'.1 h1).2⟩
    rw [← sub_add_cancel α (a i)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2.le (mem_padicClosureIntegers_iff_norm_le_one₂.1 (a i).2))
  choose α h1 h2 using this
  have : ∀ i, ∃ v ≠ 0, y p *ᵥ v = (α i : Ql l) • v := fun i => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ _).symm.trans (h2 i))
    refine ⟨v, v0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext j; simp [mulVec_diagonal]
  choose v v0 hv using this
  have inj : Function.Injective fun i => (α i : Ql l) := fun i j e => by_contra fun c =>
    (cong_unit (ha i j c) (h1 i) (h1 j)).ne_zero (sub_eq_zero.2 (Subtype.ext e))
  have li := Module.End.eigenvectors_linearIndependent' (toLin' (y p)) _ inj v fun i =>
    ⟨Module.End.mem_eigenspace_iff.2 (hv i), v0 i⟩
  obtain ⟨V, hV⟩ : IsUnit (Matrix.of v)ᵀ := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨α, V⁻¹, fun h => (hp h).elim, h1, ?_⟩
  have : y p * V.val = V.val * diagonal fun i => (α i : Ql l) := by
    ext i j
    rw [mul_diagonal, hV, mul_comm]
    exact congrFun (hv j) i
  rw [inv_inv, Matrix.mul_assoc, this, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem idem [Fintype Pt] {a : n → Ol l} (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) {α : Pt → n → Ol l}
    (h1 : ∀ p i, ‖(α p i : Ql l) - a i‖ < 1) (hy : (fun p => diagonal fun i => (α p i : Ql l)) ∈ A) (i : n) :
    (fun _ => single i i 1) ∈ A := by
  obtain ⟨L, hL⟩ := interp (fun x : Pt × n => α x.1 x.2) (·.2 = i) fun s t hs ht =>
    cong_unit (ha _ _ (hs ▸ Ne.symm ht)) (h1 _ _) (h1 _ _)
  convert aeval_pointwise_mem hy L using 2 with p
  rw [aeval_diagonal_coe, ← diagonal_single]
  congr 1
  funext j
  rw [hL (p, j), Pi.single_apply]
  split_ifs <;> rfl
theorem S_inv [Fintype Pt] {f} (hf : f ∈ S) (h : ∀ p, ‖f p‖ = 1) : (fun p => (f p)⁻¹) ∈ S := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_inverse (fun p => (⟨f p, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h p).le⟩ : Ol l)) fun p => unit_of (h p)
  have : aeval f Q ∈ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hf) (aeval_mem_adjoin_singleton _ f)
  convert this using 2 with p
  refine (inv_eq_of_mul_eq_one_right (congrArg Subtype.val (hQ p))).trans ?_
  exact (aeval_algebraMap_apply_eq_algebraMap_eval _ Q).symm.trans
    (aeval_algHom_apply (Pi.evalAlgHom (Ol l) (fun _ => Ql l) p) f Q)
theorem ent (F G : Matrix n n (Ql l)) (i j k : n) : (F * single j j (1 : Ql l) * G) i k = F i j * G j k := by
  simp [mul_apply, single_apply, ite_and]
theorem generalizedMatrixAlgebra_entries_mem [Fintype Pt] (hS : ∀ f ∈ S, ∀ p, ‖f p - f p₀‖ < 1) (htr : ∀ F ∈ A, (fun p => (F p).trace) ∈ S)
    (he : ∀ i, (fun _ => single i i 1) ∈ A) {w o : n} (ho : o ≠ w)
    (hz : ∀ i ≠ w, ∀ j ≠ w, ∃ F ∈ A, F p₀ i j = 1) : ∃ δ : Pt → n → Ql l, (∀ p i, δ p i ≠ 0) ∧ (∀ i, δ p₀ i = 1) ∧
      (∀ F ∈ A, (fun p => F p w w) ∈ S) ∧ (∀ F ∈ A, ∀ i ≠ w, ∀ j ≠ w, (fun p => δ p i * F p i j * (δ p j)⁻¹) ∈ S) ∧
      ∀ F ∈ A, ∀ G ∈ A, ∀ i ≠ w, ∀ j ≠ w, (fun p => δ p i * F p i w * (G p w j * (δ p j)⁻¹)) ∈ S := by
  have d : ∀ F ∈ A, ∀ i, (fun p => F p i i) ∈ S := fun F hF i => by
    simpa [trace_single_mul] using htr _ (mul_mem (he i) hF)
  have m : ∀ F ∈ A, ∀ G ∈ A, ∀ j, ∃ K ∈ A, ∀ p i k, K p i k = F p i j * G p j k := fun F hF G hG j =>
    ⟨_, mul_mem (mul_mem hF (he j)) hG, fun p i k => ent _ _ _ _ _⟩
  choose! z z1 z2 using hz
  have u : ∀ j ≠ w, (fun p => z o j p o j * z j o p j o) ∈ S := fun j hj => by
    obtain ⟨K, a, b⟩ := m _ (z1 o ho j hj) _ (z1 j hj o ho) j
    simpa only [b] using d K a o
  have u1 : ∀ j ≠ w, ∀ p, ‖z o j p o j * z j o p j o‖ = 1 := fun j hj p =>
    near norm_one (by simpa [z2 o ho j hj, z2 j hj o ho] using hS _ (u j hj) p)
  have u0 : ∀ j ≠ w, ∀ p, z o j p o j ≠ 0 ∧ z j o p j o ≠ 0 := fun j hj p =>
    mul_ne_zero_iff.1 fun e => by simpa [e] using u1 j hj p
  have k : ∀ F ∈ A, ∀ i ≠ w, ∀ j ≠ w, (fun p => z o i p o i * F p i j * (z o j p o j)⁻¹) ∈ S := fun F hF i hi j hj => by
    obtain ⟨K, a, b⟩ := m _ (z1 o ho i hi) _ hF i
    obtain ⟨K', a', b'⟩ := m _ a _ (z1 j hj o ho) j
    convert mul_mem (d K' a' o) (S_inv (u j hj) (u1 j hj)) using 2 with p
    have := u0 j hj p
    rw [Pi.mul_apply, b', b]
    field_simp [this.1, this.2]
  refine ⟨fun p i => if i = w then 1 else z o i p o i, fun p i => ?_, fun i => ?_, fun F hF => d F hF w,
    fun F hF i hi j hj => by simpa only [if_neg hi, if_neg hj] using k F hF i hi j hj, fun F hF G hG i hi j hj => ?_⟩
  · dsimp only; split_ifs with c; exacts [one_ne_zero, (u0 i c p).1]
  · dsimp only; split_ifs with c; exacts [rfl, z2 o ho i c]
  · obtain ⟨K, a, b⟩ := m _ hF _ hG w
    simpa only [if_neg hi, if_neg hj, b, mul_assoc] using k K a i hi j hj
end Crystallinity.InterpolationAveraging
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix IsLocalRing UnitaryTraceFormula.HeckePolynomialLimits
noncomputable section
namespace Crystallinity.InterpolationAveraging
variable {l : ℕ} [Fact l.Prime] {Pt : Type} {n N : ℕ} {H : Subgroup G}
theorem hom_one {A : Type} [CommRing A] {τ : Rep n A} (h : IsHom H τ) : τ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this
def ImageSpanAlgebra (τ : Pt → Rep n (Ql l)) (h : ∀ p, IsHom H (τ p)) : Subalgebra (Ol l) (Pt → Matrix (Fin n) (Fin n) (Ql l)) :=
  (Submodule.span (Ol l) ((fun g p => (τ p g).val) '' H)).toSubalgebra
    (Submodule.subset_span ⟨1, one_mem _, funext fun p => by simp [hom_one (h p)]⟩) fun x y hx hy => by
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, mul_mem ha hb, funext fun p => by simp [h p a ha b hb]⟩
theorem As_gen (τ : Pt → Rep n (Ql l)) (h : ∀ p, IsHom H (τ p)) {g} (hg : g ∈ H) : (fun p => (τ p g).val) ∈ ImageSpanAlgebra τ h :=
  Submodule.subset_span ⟨g, hg, rfl⟩
theorem As_map {τ : Pt → Rep n (Ql l)} {h : ∀ p, IsHom H (τ p)} {V : Type} [AddCommGroup V] [Module (Ol l) V]
    (f : (Pt → Matrix (Fin n) (Fin n) (Ql l)) →ₗ[Ol l] V) (W : Submodule (Ol l) V)
    (hf : ∀ g ∈ H, f (fun p => (τ p g).val) ∈ W) : ∀ F ∈ ImageSpanAlgebra τ h, f F ∈ W := fun F hF =>
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨g, hg, rfl⟩; exact hf g hg) hF
theorem As_tr {τ : Pt → Rep n (Ql l)} {h : ∀ p, IsHom H (τ p)} {S : Subalgebra (Ol l) (Pt → Ql l)}
    (hf : ∀ g ∈ H, (fun p => (τ p g).val.trace) ∈ S) : ∀ F ∈ ImageSpanAlgebra τ h, (fun p => (F p).trace) ∈ S :=
  As_map ((traceLinearMap (Fin n) (Ol l) (Ql l)).compLeft Pt) S.toSubmodule hf
theorem As_int {τ : Pt → Rep n (Ql l)} {h : ∀ p, IsHom H (τ p)}
    (hf : ∀ g ∈ H, ∀ p i j, ‖(τ p g).val i j‖ ≤ 1) : ∀ F ∈ ImageSpanAlgebra τ h, ∀ p i j, ‖F p i j‖ ≤ 1 := fun F hF p i j => by
  obtain ⟨x, hx⟩ := As_map (entryLinearMap (Ol l) (Ql l) i j ∘ₗ LinearMap.proj p)
    (LinearMap.range (Algebra.linearMap (Ol l) (Ql l))) (fun g hg => ⟨⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hf g hg p i j)⟩, rfl⟩) F hF
  exact (show (x : Ql l) = F p i j from hx) ▸ mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2
theorem isHom_conjugate {τ : Rep n (Ql l)} (h : IsHom H τ) (Y) : IsHom H (LocalLiftingRing.cj Y τ) := fun a ha b hb => by
  simp only [LocalLiftingRing.cj, h a ha b hb]; group
theorem conj_mem_imageSpanAlgebra {τ : Pt → Rep n (Ql l)} {h : ∀ p, IsHom H (τ p)} (Y : Pt → GL (Fin n) (Ql l)) :
    ∀ F ∈ ImageSpanAlgebra τ h, (fun p => (Y p).val * F p * (Y p)⁻¹.val) ∈ ImageSpanAlgebra (fun p => LocalLiftingRing.cj (Y p) (τ p)) fun p => isHom_conjugate (h p) _ :=
  fun F hF => As_map (LinearMap.mulRight (Ol l) (fun p => (Y p)⁻¹.val) ∘ₗ LinearMap.mulLeft (Ol l) fun p => (Y p).val)
    (ImageSpanAlgebra (fun p => LocalLiftingRing.cj (Y p) (τ p)) fun p => isHom_conjugate (h p) _).toSubmodule
    (fun _ hg => As_gen (fun p => LocalLiftingRing.cj (Y p) (τ p)) (fun p => isHom_conjugate (h p) _) hg) F hF
theorem burnside_mem_span_image_of_irreducible_reduction (hN : 0 < N) {r : Rep N (Ol l)} (hr : IsHom H r) (hI : Irr H (red r)) (X : Matrix (Fin N) (Fin N) (Ol l)) :
    X ∈ Submodule.span (Ol l) ((fun g => (r g).val) '' H) := by
  have b := burnside hN (r := red r) (fun a ha b hb => by simp only [red, hr a ha b hb, map_mul]) hI
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal _) (N' := ⊤) Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) (fun Z _ => ?_) Submodule.mem_top
  have : ∀ x ∈ Submodule.span (kl l) ((fun g => (red r g).val) '' H),
      ∃ z ∈ Submodule.span (Ol l) ((fun g => (r g).val) '' H), ∀ i j, residue _ (z i j) = x i j := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨g, hg, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨g, hg, rfl⟩, fun _ _ => rfl⟩
    | zero => exact ⟨0, zero_mem _, fun _ _ => map_zero _⟩
    | add x y _ _ a b =>
      obtain ⟨z, z1, z2⟩ := a
      obtain ⟨w, w1, w2⟩ := b
      exact ⟨z + w, add_mem z1 w1, fun i j => by rw [Matrix.add_apply, Matrix.add_apply, map_add, z2, w2]⟩
    | smul c x _ a =>
      obtain ⟨z, z1, z2⟩ := a
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨c • z, Submodule.smul_mem _ _ z1, fun i j => by
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, z2]⟩
  obtain ⟨z, z1, z2⟩ := this (Z.map (residue _)) (b ▸ trivial)
  rw [← add_sub_cancel z Z, matrix_eq_sum_single (Z - z)]
  refine add_mem (Submodule.mem_sup_left z1) (Submodule.mem_sup_right (sum_mem fun i _ => sum_mem fun j _ => ?_))
  rw [← mul_one ((Z - z) i j), ← smul_eq_mul, ← smul_single]
  refine Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 ?_) trivial
  rw [Matrix.sub_apply, map_sub, z2, Matrix.map_apply, sub_self]
theorem blk_ext {A : Type} {X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) A}
    (a : ∀ i j : Fin N, X i.castSucc j.castSucc = Y i.castSucc j.castSucc)
    (b : ∀ i : Fin N, X i.castSucc (Fin.last N) = Y i.castSucc (Fin.last N))
    (c : ∀ i : Fin N, X (Fin.last N) i.castSucc = Y (Fin.last N) i.castSucc)
    (d : X (Fin.last N) (Fin.last N) = Y (Fin.last N) (Fin.last N)) : X = Y := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  exacts [d, c j, b i, a i j]
theorem full {τ : Pt → Rep (N + 1) (Ql l)} {h : ∀ p, IsHom H (τ p)} {p₀ : Pt} (hN : 0 < N) {r : Rep N (Ol l)}
    {c : Rep 1 (Ol l)} (hr : IsHom H r) (hI : Irr H (red r)) (e : ∀ g ∈ H, τ p₀ g = gen (directSumWithCharacter r c) g) (i j : Fin N) :
    ∃ F ∈ ImageSpanAlgebra τ h, ∃ s, F p₀ = blk (single i j 1) s := by
  have : ∀ x ∈ Submodule.span (Ol l) ((fun g => (r g).val) '' H),
      ∃ F ∈ ImageSpanAlgebra τ h, ∃ s, F p₀ = blk (x.map (algebraMap _ (Ql l))) s := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨g, hg, rfl⟩ := h; exact ⟨_, As_gen _ _ hg, _, by rw [e g hg, generic_directSumWithCharacter_val]; rfl⟩
    | zero => exact ⟨0, zero_mem _, 0, blk_ext (by simp) (by simp) (by simp) (by simp)⟩
    | add x y _ _ a b =>
      obtain ⟨z, z1, s, z2⟩ := a
      obtain ⟨w, w1, u, w2⟩ := b
      exact ⟨z + w, add_mem z1 w1, s + u, blk_ext (by simp [z2, w2]) (by simp [z2, w2]) (by simp [z2, w2]) (by simp [z2, w2])⟩
    | smul c x _ a =>
      obtain ⟨z, z1, s, z2⟩ := a
      exact ⟨c • z, Subalgebra.smul_mem _ z1 _, c • s, blk_ext (fun i j => by simp [z2]; rfl) (by simp [z2]) (by simp [z2]) (by simp [z2])⟩
  simpa only [map_single, map_one] using this _ (burnside_mem_span_image_of_irreducible_reduction hN hr hI (single i j 1))
theorem exists_diagonal_value {A : Subalgebra (Ol l) (Pt → Matrix (Fin (N + 1)) (Fin (N + 1)) (Ql l))} {p₀ : Pt} (hN : 2 ≤ N)
    (h : ∀ i j : Fin N, ∃ F ∈ A, ∃ s, F p₀ = blk (single i j 1) s) (a : Fin (N + 1) → Ol l) :
    ∃ y ∈ A, y p₀ = diagonal fun i => (a i : Ql l) := by
  choose F h1 s h2 using h
  let o : Fin N := ⟨0, by omega⟩
  let u : Fin N := ⟨1, by omega⟩
  have ou : o ≠ u := by simp [o, u]
  have : ∀ i : Fin N, ∃ E ∈ A, E p₀ = single i.castSucc i.castSucc 1 := fun i =>
    ⟨F i o * (F o u * F u o) * F o i - F i o * (F u o * F o u) * F o i,
      sub_mem (mul_mem (mul_mem (h1 _ _) (mul_mem (h1 _ _) (h1 _ _))) (h1 _ _))
        (mul_mem (mul_mem (h1 _ _) (mul_mem (h1 _ _) (h1 _ _))) (h1 _ _)), by
      simp only [Pi.sub_apply, Pi.mul_apply, h2, blk_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ ou,
        Matrix.zero_mul, mul_one]
      refine blk_ext (by simp [single_apply]) (fun j => by simp [(Fin.castSucc_lt_last i).ne])
        (fun j => by simp [(Fin.castSucc_lt_last i).ne]) ?_
      simp [mul_apply, (Fin.castSucc_lt_last i).ne, mul_comm]⟩
  choose E e1 e2 using this
  refine ⟨a (Fin.last N) • 1 + ∑ i, (a i.castSucc - a (Fin.last N)) • E i, add_mem (A.smul_mem (one_mem _) _)
    (sum_mem fun i _ => A.smul_mem (e1 i) _), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, e2, Pi.one_apply, ← diagonal_single, ← diagonal_one,
    ← diagonal_smul]
  refine (congrArg _ (map_sum (diagonalAddMonoidHom (Fin (N + 1)) (Ql l)) _ _).symm).trans ((diagonal_add _ _).trans (congrArg diagonal ?_))
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Pi.single_apply, (Fin.castSucc_lt_last _).ne', Algebra.smul_def]
  · simp [Pi.single_apply, Algebra.smul_def]
theorem mkRep {τ : Rep n (Ql l)} (h : IsHom H τ) (c : ContinuousOn (fun g => (τ g).val) H)
    (hi : ∀ g ∈ H, ∀ i j, ‖(τ g).val i j‖ ≤ 1) : ∃ σ : Rep n (Ol l), IsRep H σ ∧ ∀ g ∈ H, gen σ g = τ g := by
  have : ∀ g, ∃ x : GL (Fin n) (Ol l), g ∈ H → GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) x = τ g := fun g => by
    by_cases hg : g ∈ H
    · let m : ∀ g ∈ H, Matrix (Fin n) (Fin n) (Ol l) := fun g hg i j => ⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hi g hg i j)⟩
      have k : ∀ g (hg : g ∈ H) g' (hg' : g' ∈ H), g * g' = 1 → m g hg * m g' hg' = 1 := fun g hg g' hg' e =>
        map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (by
          dsimp only
          rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
          change (τ g * τ g').val = 1
          rw [← h g hg g' hg', e, hom_one h, Units.val_one])
      exact ⟨⟨m g hg, m g⁻¹ (inv_mem hg), k _ hg _ (inv_mem hg) (mul_inv_cancel g), k _ (inv_mem hg) _ hg (inv_mul_cancel g)⟩, fun _ => Units.ext rfl⟩
    · exact ⟨1, fun a => (hg a).elim⟩
  choose σ hσ using this
  exact ⟨σ, ⟨fun a ha b hb => gen_inj (by rw [map_mul, hσ a ha, hσ b hb, hσ _ (mul_mem ha hb), h a ha b hb]),
    c.congr fun g hg => congrArg Units.val (hσ g hg)⟩, hσ⟩
end Crystallinity.InterpolationAveraging
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix IsLocalRing UnitaryTraceFormula.HeckePolynomialLimits
noncomputable section
namespace Crystallinity.InterpolationAveraging
variable {l : ℕ} [Fact l.Prime] {Pt : Type} {n N : ℕ} {H : Subgroup G}
def dG (δ : Fin n → Ql l) (h : ∀ i, δ i ≠ 0) : GL (Fin n) (Ql l) :=
  ⟨diagonal δ, diagonal fun i => (δ i)⁻¹, by simp [h], by simp [h]⟩
theorem cj_dG_val_apply (δ : Fin n → Ql l) (h : ∀ i, δ i ≠ 0) (τ : Rep n (Ql l)) (g i j) :
    (LocalLiftingRing.cj (dG δ h) τ g).val i j = δ i * (τ g).val i j * (δ j)⁻¹ := by
  change (diagonal δ * (τ g).val * diagonal fun i => (δ i)⁻¹ : Matrix _ _ _) i j = _
  rw [mul_diagonal, diagonal_mul]
theorem continuousOn_conjugate {τ : Rep n (Ql l)} (c : ContinuousOn (fun g => (τ g).val) H) (Y) :
    ContinuousOn (fun g => (LocalLiftingRing.cj Y τ g).val) H := (continuousOn_const.mul c).mul continuousOn_const
theorem gen_hom {ρ : Rep n (Ol l)} (h : IsHom H ρ) : IsHom H (gen ρ) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]
theorem exA (n : ℕ) : ∃ a : Fin n → Ol l, ∀ i j, i ≠ j → IsUnit (a i - a j) := by
  have : ∀ x : kl l, ∃ a, residue (Ol l) a = x := residue_surjective
  choose a ha using this
  refine ⟨fun i => a (Infinite.natEmbedding _ i), fun i j h => (residue_ne_zero_iff_isUnit _).1 ?_⟩
  rw [map_sub, ha, ha, sub_ne_zero]
  exact fun x => h (Fin.ext ((Infinite.natEmbedding _).injective x))
theorem adapt [Fintype Pt] {ρ : Pt → Rep (N + 1) (Ol l)} {p₀ : Pt} {r : Rep N (Ol l)} {c : Rep 1 (Ol l)}
    {S : Subalgebra (Ol l) (Pt → Ql l)} (hN : 2 ≤ N) (hρ : ∀ p, IsHom H (ρ p)) (hr : IsHom H r) (hI : Irr H (red r))
    (e : ρ p₀ = directSumWithCharacter r c) (hS : ∀ f ∈ S, ∀ p, ‖f p - f p₀‖ < 1) (ht : ∀ g ∈ H, (fun p => (gen (ρ p) g).val.trace) ∈ S) :
    ∃ (Y : Pt → GL (Fin (N + 1)) (Ql l)) (τ : Pt → Rep (N + 1) (Ql l)), Y p₀ = 1 ∧ (∀ p, τ p = LocalLiftingRing.cj (Y p) (gen (ρ p))) ∧
      (∀ g ∈ H, (fun p => (τ p g).val (Fin.last N) (Fin.last N)) ∈ S) ∧
      (∀ g ∈ H, ∀ i ≠ Fin.last N, ∀ j ≠ Fin.last N, (fun p => (τ p g).val i j) ∈ S) ∧
      ∀ g ∈ H, ∀ g' ∈ H, ∀ i ≠ Fin.last N, ∀ j ≠ Fin.last N,
        (fun p => (τ p g).val i (Fin.last N) * (τ p g').val (Fin.last N) j) ∈ S := by
  have h0 := fun p => gen_hom (hρ p)
  have fl := full (h := h0) (p₀ := p₀) (c := c) (by omega) hr hI fun g _ => by rw [e]
  obtain ⟨a, ua⟩ := exA (l := l) (N + 1)
  obtain ⟨y, y1, y2⟩ := exists_diagonal_value hN fl a
  have yi := As_int (τ := fun p => gen (ρ p)) (fun g _ p i j => mem_padicClosureIntegers_iff_norm_le_one₂.1 ((ρ p g).val i j).2) y y1
  have dg := diag (A := ImageSpanAlgebra _ h0) hS (As_tr (τ := fun p => gen (ρ p)) ht) y1 yi ua y2
  choose α Y Y1 h1 h2 using dg
  have h3 := fun p => isHom_conjugate (h0 p) (Y p)
  have h4 := conj_mem_imageSpanAlgebra Y y y1
  simp only [h2] at h4
  obtain ⟨δ, d0, d1, d2, d3, d4⟩ := generalizedMatrixAlgebra_entries_mem (A := ImageSpanAlgebra _ h3) (w := Fin.last N) (o := (⟨0, by omega⟩ : Fin N).castSucc) hS
    (As_tr fun g hg => by simpa only [LocalLiftingRing.cj, Units.val_mul, trace_units_conj] using ht g hg) (idem ua h1 h4)
    (Fin.castSucc_lt_last _).ne fun i hi j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      obtain ⟨F, f1, s, f2⟩ := fl i j
      exact ⟨_, conj_mem_imageSpanAlgebra Y F f1, by simp [Y1 p₀ rfl, f2]⟩
  have en : ∀ p g i j, (LocalLiftingRing.cj (dG (δ p) (d0 p) * Y p) (gen (ρ p)) g).val i j =
      δ p i * (LocalLiftingRing.cj (Y p) (gen (ρ p)) g).val i j * (δ p j)⁻¹ := fun p g i j => by
    rw [← cj_dG_val_apply _ (d0 p)]; simp only [LocalLiftingRing.cj]; group
  refine ⟨fun p => dG (δ p) (d0 p) * Y p, _, ?_, fun _ => rfl, fun g hg => ?_, fun g hg i hi j hj => ?_,
    fun g hg g' hg' i hi j hj => ?_⟩
  · simp only [Y1 p₀ rfl, mul_one]
    exact Units.ext (by simp [dG, show δ p₀ = fun _ => 1 from funext d1])
  · convert d2 _ (As_gen _ h3 hg) using 2 with p
    rw [en, mul_right_comm, mul_inv_cancel₀ (d0 _ _), one_mul]
  · simpa only [en] using d3 _ (As_gen _ h3 hg) i hi j hj
  · convert d4 _ (As_gen _ h3 hg) _ (As_gen _ h3 hg') i hi j hj using 2 with p
    rw [en, en]
    field_simp [d0]
theorem lift_of {R : Rep n (Ol l)} {τ : Rep n (Ql l)} (h : IsHom H τ) (c : ContinuousOn (fun g => (τ g).val) H)
    (hi : ∀ g ∈ H, ∀ i j, ‖(τ g).val i j - (gen R g).val i j‖ < 1) :
    ∃ σ : Rep n (Ol l), IsRep H σ ∧ (∀ g ∈ H, red σ g = red R g) ∧ ∀ g ∈ H, gen σ g = τ g := by
  obtain ⟨σ, a, b⟩ := mkRep h c fun g hg i j => by
    rw [← sub_add_cancel ((τ g).val i j) ((gen R g).val i j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hi g hg i j).le (mem_padicClosureIntegers_iff_norm_le_one₂.1 ((R g).val i j).2))
  refine ⟨σ, a, fun g hg => Units.ext (Matrix.ext fun i j => ?_), b⟩
  have := hi g hg i j
  rw [← b g hg] at this
  exact sub_eq_zero.1 ((map_sub (residue (Ol l)) _ _).symm.trans (res_zero (x := (σ g).val i j - (R g).val i j) this))
theorem scal [Fintype Pt] (hH : IsCompact (H : Set G)) {τ : Pt → Rep n (Ql l)} {w o : Fin n} (ho : o ≠ w)
    (c : ∀ p, ContinuousOn (fun g => (τ p g).val) H)
    (h : ∀ g ∈ H, ∀ g' ∈ H, ∀ i ≠ w, ∀ j ≠ w, ∀ p, ‖(τ p g).val i w * (τ p g').val w j‖ < 1) :
    ∃ (t : Pt → Ql l) (κ : ℝ), (∀ p, t p ≠ 0) ∧ 0 ≤ κ ∧ κ < 1 ∧ ∀ g ∈ H, ∀ i ≠ w, ∀ p,
      ‖(τ p g).val i w * (t p)⁻¹‖ ≤ κ ∧ ‖t p * (τ p g).val w i‖ ≤ κ := by
  have k : ∀ p i j, IsCompact ((fun g => (τ p g).val i j) '' H) := fun p i j =>
    hH.image_of_continuousOn ((continuous_id.matrix_elem i j).comp_continuousOn (c p))
  choose t t0 κ k1 k2 k3 using fun p => scale (B := ⋃ i : {i // i ≠ w}, (fun g => (τ p g).val i w) '' H)
    (C := ⋃ i : {i // i ≠ w}, (fun g => (τ p g).val w i) '' H) (isCompact_iUnion fun _ => k _ _ _)
    (isCompact_iUnion fun _ => k _ _ _) ⟨_, Set.mem_iUnion.2 ⟨⟨o, ho⟩, 1, one_mem _, rfl⟩⟩
    ⟨_, Set.mem_iUnion.2 ⟨⟨o, ho⟩, 1, one_mem _, rfl⟩⟩ fun b hb c hc => by
      obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hb
      obtain ⟨j, g', hg', rfl⟩ := Set.mem_iUnion.1 hc
      exact h g hg g' hg' i i.2 j j.2 p
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Option Pt => q.elim 0 κ
  exact ⟨t, q.elim 0 κ, t0, hq none, by cases q; exacts [zero_lt_one, k1 _], fun g hg i hi p =>
    ⟨(k2 p _ (Set.mem_iUnion.2 ⟨⟨i, hi⟩, g, hg, rfl⟩)).trans (hq (some p)),
      (k3 p _ (Set.mem_iUnion.2 ⟨⟨i, hi⟩, g, hg, rfl⟩)).trans (hq (some p))⟩⟩
end Crystallinity.InterpolationAveraging
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix Crystallinity.InterpolationAveraging Filter
noncomputable section
namespace Crystallinity.LimitNormalForm
variable {l : ℕ} [Fact l.Prime] {Pt Q : Type} {N : ℕ} {H : Subgroup G}
theorem exists_bound_lt_one_of_finite₂ {ι : Type} [Finite ι] (f : ι → ℝ) (h : ∀ i, f i < 1) : ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ ∀ i, f i ≤ κ := by
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Option ι => q.elim 0 f
  exact ⟨_, hq none, by cases q; exacts [zero_lt_one, h _], fun i => hq (some i)⟩
theorem exists_pos_le_forall {ι : Type} [Finite ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) : ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ i, η ≤ f i := by
  obtain ⟨q, hq⟩ := Finite.exists_min fun q : Option ι => q.elim 1 f
  exact ⟨_, by cases q; exacts [zero_lt_one, h _], hq none, fun i => hq (some i)⟩
theorem pot {n : Type} [Fintype n] (b : n → n → Ql l) (h1 : ∀ i, ‖b i i‖ = 1) (h2 : ∀ i j k, ‖b i j‖ * ‖b j k‖ ≤ ‖b i k‖) :
    ∃ t : n → Ql l, (∀ i, t i ≠ 0) ∧ ∀ i j, ‖t i * b i j * (t j)⁻¹‖ ≤ 1 ∧
      (‖b i j‖ * ‖b j i‖ < 1 → ‖t i * b i j * (t j)⁻¹‖ < 1) := by
  obtain ⟨m, hm⟩ := (eventually_all.2 fun x : n × n => (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (ll (l := l))).mul_const ‖b x.1 x.2‖).eventually_lt_const (by simp : _ < (1 : ℝ)))).exists
  let w : n → n → Ql l := fun j k => if k = j then 1 else l ^ m
  have w0 : ∀ j k, 0 < ‖w j k‖ := fun j k => norm_pos_iff.2 (by
    simp only [w]; split_ifs; exacts [one_ne_zero, pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)])
  have : ∀ j i, ∃ k, ∀ k', ‖w j k'‖ * ‖b k' i‖ ≤ ‖w j k‖ * ‖b k i‖ := fun j i =>
    have : Nonempty n := ⟨i⟩
    Finite.exists_max _
  choose k hk using this
  have u0 : ∀ j i, 0 < ‖w j (k j i)‖ * ‖b (k j i) i‖ := fun j i => lt_of_lt_of_le (by simpa [h1] using w0 j i) (hk j i i)
  have st : ∀ m i j, ‖w m (k m i)‖ * ‖b (k m i) i‖ * ‖b i j‖ ≤ ‖w m (k m j)‖ * ‖b (k m j) j‖ := fun m i j =>
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (h2 _ _ _) (norm_nonneg _))).trans (hk _ _ _)
  have : ∀ i, ∃ t : Ql l, t ^ Fintype.card n = ∏ m, w m (k m i) * b (k m i) i := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (Fintype.card_pos_iff.2 ⟨i⟩)
  choose t ht using this
  have hn : ∀ i, ‖t i‖ ^ Fintype.card n = ∏ m, ‖w m (k m i)‖ * ‖b (k m i) i‖ := fun i => by
    simp only [← norm_pow, ht, norm_prod, norm_mul]
  have c0 : ∀ i : n, Fintype.card n ≠ 0 := fun i => (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have t0 : ∀ i, 0 < ‖t i‖ := fun i => norm_pos_iff.2 fun e =>
    (Finset.prod_pos fun m _ => u0 m i).ne' (by rw [← hn, e, norm_zero, zero_pow (c0 i)])
  have e : ∀ i j, (‖t i‖ * ‖b i j‖) ^ Fintype.card n = ∏ m, ‖w m (k m i)‖ * ‖b (k m i) i‖ * ‖b i j‖ := fun i j => by
    rw [mul_pow, hn, Finset.prod_mul_distrib (g := fun _ => ‖b i j‖), Finset.prod_const, Finset.card_univ]
  refine ⟨t, fun i => norm_pos_iff.1 (t0 i), fun i j => ?_⟩
  rw [norm_mul, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one (t0 j), div_lt_one (t0 j)]
  refine ⟨le_of_pow_le_pow_left₀ (c0 i) (t0 j).le ?_, fun h => ?_⟩
  · rw [e, hn]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => st m i j
  by_cases z : b i j = 0
  · simpa [z] using t0 j
  refine lt_of_pow_lt_pow_left₀ (Fintype.card n) (t0 j).le ?_
  rw [e, hn]
  refine Finset.prod_lt_prod₀ (fun m _ => mul_pos (u0 m i) (norm_pos_iff.2 z)) (fun m _ => st m i j)
    ⟨j, Finset.mem_univ _, lt_of_lt_of_le ?_ (le_trans (show (1 : ℝ) ≤ ‖w j j‖ * ‖b j j‖ by simp [w, h1]) (hk j j j))⟩
  by_cases c : k j i = j
  · simpa [w, c, mul_comm] using h
  · refine ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (h2 _ _ _) (norm_nonneg _))).trans_lt ?_
    simpa [w, c] using hm (k j i, j)
variable {τ : Pt → Rep N (Ql l)} {h : ∀ p, IsHom H (τ p)}
theorem As_le (f : (Pt → Matrix (Fin N) (Fin N) (Ql l)) →ₗ[Ol l] Ql l) {c : ℝ}
    (hf : ∀ g ∈ H, ‖f fun p => (τ p g).val‖ ≤ c) : ∀ F ∈ ImageSpanAlgebra τ h, ‖f F‖ ≤ c := fun F hF => by
  change F ∈ Submodule.span _ _ at hF
  induction hF using Submodule.span_induction with
  | mem _ a => obtain ⟨g, hg, rfl⟩ := a; exact hf g hg
  | zero => simpa using (norm_nonneg _).trans (hf 1 (one_mem _))
  | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | smul c x _ a =>
    rw [map_smul]
    exact (norm_mul (c : Ql l) (f x)).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 c.2)).trans a)
theorem As_ent {p i j} {c : ℝ} (hf : ∀ g ∈ H, ‖(τ p g).val i j‖ ≤ c) : ∀ F ∈ ImageSpanAlgebra τ h, ‖F p i j‖ ≤ c :=
  As_le (entryLinearMap (Ol l) (Ql l) i j ∘ₗ LinearMap.proj p) hf
theorem norm_diag_le_one_of_norm_trace_le_one (he : ∀ i, (fun _ => single i i 1) ∈ ImageSpanAlgebra τ h) {p} (hf : ∀ g ∈ H, ‖(τ p g).val.trace‖ ≤ 1) {g} (hg : g ∈ H) (i) :
    ‖(τ p g).val i i‖ ≤ 1 := by
  simpa [trace_single_mul] using As_le (traceLinearMap (Fin N) (Ol l) (Ql l) ∘ₗ LinearMap.proj p) hf _
    (mul_mem (he i) (As_gen τ h hg))
theorem As_tri (he : ∀ i, (fun _ => single i i 1) ∈ ImageSpanAlgebra τ h) {p i k} {c : ℝ} (hf : ∀ g ∈ H, ‖(τ p g).val i k‖ ≤ c)
    {g g'} (hg : g ∈ H) (hg' : g' ∈ H) (j) : ‖(τ p g).val i j‖ * ‖(τ p g').val j k‖ ≤ c := by
  have := As_ent hf _ (mul_mem (mul_mem (As_gen τ h hg) (he j)) (As_gen τ h hg'))
  rwa [Pi.mul_apply, Pi.mul_apply, ent, norm_mul] at this
theorem scale₃ (hH : IsCompact (H : Set G)) (he : ∀ i, (fun _ => single i i 1) ∈ ImageSpanAlgebra τ h) (p : Pt)
    (c : ContinuousOn (fun g => (τ p g).val) H) (hf : ∀ g ∈ H, ‖(τ p g).val.trace‖ ≤ 1) :
    ∃ (t : Fin N → Ql l) (κ : ℝ), (∀ i, t i ≠ 0) ∧ 0 ≤ κ ∧ κ < 1 ∧ ∀ g ∈ H, ∀ i j, ‖t i * (τ p g).val i j * (t j)⁻¹‖ ≤ 1 ∧
      ((∀ g ∈ H, ∀ g' ∈ H, ‖(τ p g).val i j * (τ p g').val j i‖ < 1) → ‖t i * (τ p g).val i j * (t j)⁻¹‖ ≤ κ) := by
  have : ∀ i j, ∃ b : Ql l, (∃ γ ∈ H, b = (τ p γ).val i j) ∧ ∀ g ∈ H, ‖(τ p g).val i j‖ ≤ ‖b‖ := fun i j => by
    have c' : ContinuousOn (fun g => (τ p g).val i j) H := (continuous_id.matrix_elem i j).comp_continuousOn c
    obtain ⟨γ, a, b⟩ := hH.exists_isMaxOn (f := fun g => ‖(τ p g).val i j‖) ⟨1, one_mem H⟩ c'.norm
    exact ⟨_, ⟨γ, a, rfl⟩, isMaxOn_iff.1 b⟩
  choose b g1 g3 using this
  have b1 : ∀ i, ‖b i i‖ = 1 := fun i => by
    refine le_antisymm ?_ (by simpa [hom_one (h p)] using g3 i i 1 (one_mem _))
    obtain ⟨γ, x, y⟩ := g1 i i
    rw [y]; exact norm_diag_le_one_of_norm_trace_le_one he hf x i
  have b2 : ∀ i j k, ‖b i j‖ * ‖b j k‖ ≤ ‖b i k‖ := fun i j k => by
    obtain ⟨γ, x, y⟩ := g1 i j
    obtain ⟨γ', x', y'⟩ := g1 j k
    rw [y, y']; exact As_tri he (g3 i k) x x' j
  obtain ⟨t, t0, ht⟩ := pot b b1 b2
  obtain ⟨κ, k0, k1, k2⟩ := exists_bound_lt_one_of_finite₂ (fun x : {x : Fin N × Fin N // ‖b x.1 x.2‖ * ‖b x.2 x.1‖ < 1} =>
    ‖t x.1.1 * b x.1.1 x.1.2 * (t x.1.2)⁻¹‖) fun x => (ht x.1.1 x.1.2).2 x.2
  have m : ∀ g ∈ H, ∀ i j, ‖t i * (τ p g).val i j * (t j)⁻¹‖ ≤ ‖t i * b i j * (t j)⁻¹‖ := fun g hg i j => by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g3 i j g hg) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨t, κ, t0, k0, k1, fun g hg i j => ⟨(m g hg i j).trans (ht i j).1, fun a => (m g hg i j).trans
    (k2 ⟨(i, j), ?_⟩)⟩⟩
  obtain ⟨γ, x, y⟩ := g1 i j
  obtain ⟨γ', x', y'⟩ := g1 j i
  change ‖b i j‖ * ‖b j i‖ < 1
  rw [y, y', ← norm_mul]; exact a _ x _ x'
theorem ss (he : ∀ i, (fun _ => single i i 1) ∈ ImageSpanAlgebra τ h) {p} (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (τ p)) {i j g} (hg : g ∈ H)
    (h0 : (τ p g).val i j ≠ 0) : ∃ g ∈ H, (τ p g).val j i ≠ 0 := by
  by_contra c
  let V : Submodule (Ql l) (Fin N → Ql l) := ⨅ k : {k // ∀ g ∈ H, (τ p g).val k i = 0}, LinearMap.ker (LinearMap.proj k.1)
  have mV : ∀ v, v ∈ V ↔ ∀ k, (∀ g ∈ H, (τ p g).val k i = 0) → v k = 0 := fun v => by simp [V]
  obtain ⟨V', h1, h2⟩ := hs V fun a ha v hv => (mV _).2 fun k hk => by
    change ∑ m, (τ p a).val k m * v m = 0
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases d : ∀ g ∈ H, (τ p g).val m i = 0
    · exact mul_eq_zero_of_right _ ((mV _).1 hv m d)
    push Not at d
    obtain ⟨g', d1, d2⟩ := d
    have := As_tri (p := p) (c := 0) he (fun g hg => (norm_eq_zero.2 (hk g hg)).le) ha d1 m
    rw [← norm_mul, norm_le_zero_iff, mul_eq_zero] at this
    exact mul_eq_zero_of_left (this.resolve_right d2) _
  have iv : ∀ v ∈ V', ∀ k, single k k (1 : Ql l) *ᵥ v ∈ V' := fun v hv k =>
    As_map (((mulVecBilin (Ql l) (Ql l)).flip v).restrictScalars (Ol l) ∘ₗ LinearMap.proj p) (V'.restrictScalars (Ol l))
      (fun g hg => h1 g hg v hv) _ (he k)
  push Not at c
  obtain ⟨w, w1, w', w2, e⟩ := Submodule.mem_sup.1 (h2.sup_eq_top ▸ Submodule.mem_top (x := Pi.single j 1))
  have e1 : w' j = 1 := by simpa [(mV w).1 w1 j c] using congrFun e j
  have a := iv _ (h1 g hg _ (iv _ w2 j)) i
  have := (Submodule.disjoint_def.1 h2.disjoint) _ ((mV _).2 fun k hk => ?_) a
  · have := congrFun this i
    rw [single_mulVec, single_mulVec, Function.update_self] at this
    simp [e1, h0, mulVec, dotProduct, Function.update_apply] at this
  · have : k ≠ i := by rintro rfl; simpa [hom_one (h p)] using hk 1 (one_mem _)
    rw [single_mulVec, Function.update_of_ne this]; rfl
theorem semiS_cj₂ {r : Rep N (Ql l)} (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r) (Y) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (LocalLiftingRing.cj Y r) := fun V hV => by
  obtain ⟨V', h1, h2⟩ := hs (V.comap (toLinearEquiv' Y.val Y.invertible).toLinearMap) fun g hg v hv => by
    simpa [LocalLiftingRing.cj, mulVec_mulVec, Matrix.mul_assoc] using hV g hg _ hv
  refine ⟨V'.map (toLinearEquiv' Y.val Y.invertible).toLinearMap, ?_, ?_⟩
  · rintro g hg _ ⟨v, hv, rfl⟩
    exact ⟨_, h1 g hg v hv, by simp [LocalLiftingRing.cj, mulVec_mulVec, Matrix.mul_assoc]⟩
  · have := (Submodule.orderIsoMapComap (toLinearEquiv' Y.val Y.invertible)).isCompl h2
    rwa [Submodule.orderIsoMapComap_apply, Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _)] at this
theorem exists_generalizedMatrixAlgebra [Fintype Pt] {A : Subalgebra (Ol l) (Pt → Matrix (Fin N) (Fin N) (Ql l))} {S : Subalgebra (Ol l) (Pt → Ql l)}
    {p₀ : Pt} (hS : ∀ f ∈ S, ∀ p, ‖f p - f p₀‖ < 1) (htr : ∀ F ∈ A, (fun p => (F p).trace) ∈ S)
    (he : ∀ i, (fun _ => single i i 1) ∈ A) (β : Fin N → Q) (o : Q → Fin N)
    (hz : ∀ i, ∃ F ∈ A, F p₀ (o (β i)) i = 1) (hz' : ∀ i, ∃ F ∈ A, F p₀ i (o (β i)) = 1) :
    ∃ (δ : Pt → Fin N → Ql l) (E : Q → Q → Set (Pt → Ql l)), (∀ p i, δ p i ≠ 0) ∧ (∀ i, δ p₀ i = 1) ∧ (∀ a, E a a ⊆ S) ∧
      (∀ a b c, ∀ f ∈ E a b, ∀ g ∈ E b c, f * g ∈ E a c) ∧
      ∀ F ∈ A, ∀ i j, (fun p => δ p i * F p i j * (δ p j)⁻¹) ∈ E (β i) (β j) := by
  have d : ∀ F ∈ A, ∀ i, (fun p => F p i i) ∈ S := fun F hF i => by
    simpa [trace_single_mul] using htr _ (mul_mem (he i) hF)
  have m : ∀ F ∈ A, ∀ G ∈ A, ∀ j, ∃ K ∈ A, ∀ p i k, K p i k = F p i j * G p j k := fun F hF G hG j =>
    ⟨_, mul_mem (mul_mem hF (he j)) hG, fun p i k => ent _ _ _ _ _⟩
  choose z z1 z2 using hz
  choose y y1 y2 using hz'
  have u : ∀ j, (fun p => z j p (o (β j)) j * y j p j (o (β j))) ∈ S := fun j => by
    obtain ⟨K, a, b⟩ := m _ (z1 j) _ (y1 j) j
    simpa only [b] using d K a (o (β j))
  have u1 : ∀ j p, ‖z j p (o (β j)) j * y j p j (o (β j))‖ = 1 := fun j p =>
    near norm_one (by simpa [z2, y2] using hS _ (u j) p)
  have u0 : ∀ j p, z j p (o (β j)) j ≠ 0 ∧ y j p j (o (β j)) ≠ 0 := fun j p =>
    mul_ne_zero_iff.1 fun e => by simpa [e] using u1 j p
  refine ⟨fun p i => z i p (o (β i)) i, fun a b => {f | ∃ s ∈ S, ∃ F ∈ A, f = s * fun p => F p (o a) (o b)},
    fun p i => (u0 i p).1, z2, ?_, ?_, fun F hF i j => ?_⟩
  · rintro a _ ⟨s, hs, F, hF, rfl⟩
    exact mul_mem hs (d F hF _)
  · rintro a b c _ ⟨s, hs, F, hF, rfl⟩ _ ⟨s', hs', F', hF', rfl⟩
    obtain ⟨K, x, e⟩ := m _ hF _ hF' (o b)
    exact ⟨s * s', mul_mem hs hs', K, x, funext fun p => by simp only [Pi.mul_apply, e]; ring⟩
  · obtain ⟨K, a, b⟩ := m _ (z1 i) _ hF i
    obtain ⟨K', a', b'⟩ := m _ a _ (y1 j) j
    refine ⟨_, S_inv (u j) (u1 j), K', a', funext fun p => ?_⟩
    have := u0 j p
    rw [Pi.mul_apply, b', b]
    field_simp [this.1, this.2]
end Crystallinity.LimitNormalForm
end
end
