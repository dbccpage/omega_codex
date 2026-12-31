import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalAdjugate
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Matrix EisensteinContinuation₃
variable {Λ ι U : Type} [CommRing Λ] [IsRegularLocalRing Λ] [Fintype ι] [DecidableEq ι] {der : U → Derivation ℤ Λ Λ} {B B' : Matrix ι ι Λ}
  (h : Versal (residue Λ) der B B')

namespace VersalCorank
open Module ConeAux
variable {R : Type} [CommRing R]

variable (der) in
theorem exists_cot : ∃ T : Submodule (ResidueField Λ) (U → ResidueField Λ), Module.Finite (ResidueField Λ) T ∧ finrank (ResidueField Λ) T ≤ (maximalIdeal Λ).height ∧
    ∀ f, residue Λ f = 0 → (fun a => residue Λ (der a f)) ∈ T := by
  classical
  obtain ⟨s, c, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal Λ).fg_of_isNoetherianRing
  have ht : (s.card : ℕ∞) = (maximalIdeal Λ).height := WithBot.coe_injective (by rw [maximalIdeal_height_eq_ringKrullDim, c]; exact (isRegularLocalRing_iff Λ).1 ‹_›)
  refine ⟨.span _ (s.image fun f a => residue Λ (der a f)), inferInstance, ht ▸ Nat.cast_le.2 ((finrank_span_finset_le_card _).trans Finset.card_image_le), fun f m => ?_⟩
  rw [residue_eq_zero_iff, ← e] at m
  induction m using Submodule.span_induction with
  | mem x m => exact Submodule.subset_span (Finset.mem_image.2 ⟨x, m, rfl⟩)
  | zero => simp only [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => simp only [map_add]; exact add_mem a b
  | smul r x m a => convert Submodule.smul_mem _ (residue Λ r) a using 1; ext; simp [(residue_eq_zero_iff x).2 (e.le m)]

theorem der_form (z : Λ →+* R) (M : Matrix ι ι Λ) (x y : ι → Λ) : z (y ⬝ᵥ M *ᵥ x) = z ∘ y ⬝ᵥ M.map z *ᵥ z ∘ x ∧ ∀ d : Derivation ℤ Λ Λ, z (d (y ⬝ᵥ M *ᵥ x)) =
    z ∘ d ∘ y ⬝ᵥ M.map z *ᵥ z ∘ x + (z ∘ d ∘ x ⬝ᵥ (M.map z)ᵀ *ᵥ z ∘ y + (vecMulVec (z ∘ x) (z ∘ y) * (M.map d).map z).trace) := by
  refine ⟨by simp [dotProduct, mulVec], fun d => ?_⟩
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_mulVec _ _ᵀ, vecMul_transpose]
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring

include h in
theorem sq_le : (finrank (ResidueField Λ) (matrixKernel₂ (B.map (residue Λ))) ^ 2 + finrank (ResidueField Λ) (VersalCorank.ext (B.map (residue Λ)) (B'.map (residue Λ))) ^ 2 : ℕ) ≤
    (maximalIdeal Λ).height := by
  suffices ∀ (k : Type) [Field k] (z : Λ →+* k) (T : Submodule k (U → k)) [Module.Finite k T], Function.Surjective z → Versal z der B B' →
      (∀ f, z f = 0 → (fun a => z (der a f)) ∈ T) → finrank k (matrixKernel₂ (B.map z)) ^ 2 + finrank k (VersalCorank.ext (B.map z) (B'.map z)) ^ 2 ≤ finrank k T from
    let ⟨T, _, le, m⟩ := exists_cot der; (Nat.cast_le.2 (this _ _ T residue_surjective h m)).trans le
  intro k _ z T _ su h mem
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι k × Matrix ι ι k →ₗ[k] U → k, ∀ C a, P C a = trace (C.1 * (B.map (der a)).map z + C.2 * (B'.map (der a)).map z) :=
    ⟨⟨⟨fun C a => trace (C.1 * (B.map (der a)).map z + C.2 * (B'.map (der a)).map z), fun _ _ => by ext; simp [add_mul]; ring⟩, fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => rfl⟩
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_injective (f := P.restrict (p := rel (B.map z) (B'.map z) ⊓ T.comap P) (q := T) fun _ => And.right) <|
    (injective_iff_map_eq_zero _).2 fun ⟨C, ⟨a, b, c, d⟩, _⟩ e => Subtype.ext (Prod.ext_iff.2 (h _ _ a b c d fun u => (hP C u).symm.trans (congrArg (·.1 u) e))))
  have t := finrank_tr (B.map z) (B'.map z)
  have L (x : ι → k) : ∃ y, z ∘ y = x := su.comp_left x
  rw [finrank_split, sq, sq]
  refine add_le_add ((congrArg _ t.1).ge.trans (finrank_outer fun x (hx : _ *ᵥ _ = 0) y (hy : _ *ᵥ _ = 0) => ?_)) ((congrArg _ t.2).ge.trans (finrank_outer fun x hx y hy => ?_))
  · refine ⟨by simp [rel, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hx, hy], ?_⟩
    obtain ⟨x, rfl⟩ := L x; obtain ⟨y, rfl⟩ := L y
    exact Set.mem_of_eq_of_mem (s := (T : Set (U → k))) (funext fun a => by simp [hP, der_form, hx, hy]) (mem (y ⬝ᵥ B *ᵥ x) (by simp [der_form, hx]))
  simp only [mem_ext, add_eq_zero_iff_eq_neg] at hx hy
  obtain ⟨x', hx⟩ := hx; obtain ⟨y', hy⟩ := hy
  refine ⟨(vecMulVec x' y + vecMulVec x y', vecMulVec x y), ⟨by simp [rel, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hx, hy], ?_⟩, rfl⟩
  obtain ⟨x, rfl⟩ := L x; obtain ⟨y, rfl⟩ := L y; obtain ⟨x', rfl⟩ := L x'; obtain ⟨y', rfl⟩ := L y'
  exact Set.mem_of_eq_of_mem (s := (T : Set (U → k))) (funext fun a => by simp [hP, der_form, hx, hy, add_mul]; ring)
    (mem (y ⬝ᵥ B *ᵥ x' + y' ⬝ᵥ B *ᵥ x + y ⬝ᵥ B' *ᵥ x) (by simp [der_form, hx]))

theorem finrank_ext_le {k : Type} [Field k] (b b' : Matrix ι ι k) : finrank k (VersalCorank.ext b b') ≤ finrank k (matrixKernel₂ b) := Submodule.finrank_mono inf_le_left
theorem map_adj (z : Λ →+* R) : B.adjugate.map z = (B.map z).adjugate := z.map_adjugate B
theorem map_pair (z : Λ →+* R) (B B' : Matrix ι ι Λ) : (B.map z).det = z B.det ∧ ((B.map z).adjugate * B'.map z).trace = z (B.adjugate * B').trace :=
  ⟨(z.map_det B).symm, by rw [AddMonoidHom.map_trace, Matrix.map_mul, map_adj]⟩

include h in
theorem localize (M : Submonoid Λ) (R : Type) [CommRing R] [IsLocalRing R] [Algebra Λ R] [IsLocalization M R] :
    ∃ D : U → Derivation ℤ R R, (∀ a x, D a (algebraMap Λ R x) = algebraMap Λ R (der a x)) ∧ Versal (residue R) D (B.map (algebraMap Λ R)) (B'.map (algebraMap Λ R)) := by
  have k := IsLocalizedModule.isBaseChange M R (KaehlerDifferential.map ℤ ℤ Λ R)
  have ex (a) : ∃ D : Derivation ℤ R R, ∀ x, D (algebraMap Λ R x) = algebraMap Λ R (der a x) :=
    ⟨(k.lift (Algebra.linearMap Λ R ∘ₗ (der a).liftKaehlerDifferential)).compDer (KaehlerDifferential.D ℤ R), fun x => by
      simpa using k.lift_eq (Algebra.linearMap Λ R ∘ₗ (der a).liftKaehlerDifferential) (KaehlerDifferential.D ℤ Λ x)⟩
  choose D e using ex
  obtain ⟨s, u, H⟩ := versal_uniform h
  refine ⟨D, e, fun C C' a b c d t => ?_⟩
  replace H := H _ ((residue R).comp (algebraMap Λ R)) C C' (tangent_le.2 ⟨a, b, c, d, by simpa only [Matrix.map_map, RingHom.coe_comp, Function.comp_def, e] using t⟩)
  simp only [(((residue_ne_zero_iff_isUnit s).1 u).map ((residue R).comp (algebraMap Λ R))).mul_left_eq_zero] at H
  exact ⟨Matrix.ext fun i j => (H i j).1, Matrix.ext fun i j => (H i j).2⟩

theorem regular_loc {I : Ideal R} (T : Ideal (R ⧸ I)) [T.IsPrime] (S : Type) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S (T.under R)]
    [IsRegularLocalRing (S ⧸ I.map (algebraMap R S))] : IsRegularLocalRing (Localization.AtPrime T) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) (T.under R).primeCompl) (S ⧸ I.map (algebraMap R S)) := inferInstance
  rw [show Algebra.algebraMapSubmonoid (R ⧸ I) (T.under R).primeCompl = T.primeCompl from
    Submonoid.map_comap_eq_of_surjective (f := algebraMap R (R ⧸ I)) Ideal.Quotient.mk_surjective T.primeCompl] at this
  exact .of_ringEquiv (IsLocalization.algEquiv T.primeCompl (S ⧸ I.map (algebraMap R S)) _).toRingEquiv
end VersalCorank

open VersalCorank ConeAux
include h

theorem versal_dim : ∃ r s : ℕ, s ≤ r ∧ (B.map (residue Λ)).rank + r = Fintype.card ι ∧
    ((fromBlocks B B' 0 B).map (residue Λ)).rank + (r + s) = 2 * Fintype.card ι ∧ (r ^ 2 + s ^ 2 : ℕ) ≤ (maximalIdeal Λ).height ∧
    (2 ≤ r + s ↔ ¬ IsUnit B.det ∧ ¬ IsUnit (B.adjugate * B').trace) := by
  rw [fromBlocks_map, Matrix.map_zero _ (residue Λ).map_zero]
  refine ⟨_, _, ?_, rank_add_finrank_nul _, rank_ext _ _, sq_le h, ?_⟩
  · exact finrank_ext_le _ _
  · simp only [two_le_iff, map_pair _ B B', residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]

variable (z : ¬ IsUnit B.det) (z' : ¬ IsUnit (B.adjugate * B').trace)
include z z'

theorem versal_simple (r : (B.map (residue Λ)).rank + 1 = Fintype.card ι) :
    ∃ a b, IsUnit (der a B.det * der b (B.adjugate * B').trace - der b B.det * der a (B.adjugate * B').trace) := by
  replace z := (residue_eq_zero_iff _).2 z; replace z' := (residue_eq_zero_iff _).2 z'
  simp only [← residue_ne_zero_iff_isUnit, map_sub, map_mul]
  generalize residue Λ = φ at *
  obtain ⟨A, l, r', d⟩ := exists_adj B B'
  have ne : B.adjugate.map φ ≠ 0 := by
    have := rank_add_finrank_nul (B.map φ)
    rw [map_adj, Ne, adj_zero_iff ((map_pair φ B B').1.trans z)]; omega
  have o {x} (e : φ x = 0) : (x • 1 : Matrix ι ι Λ).map φ = 0 := by ext; simp [e]
  have e₁ := B.adjugate_mul ▸ o z; have e₂ := B.mul_adjugate ▸ o z; have e₃ := (congrArg (·.map φ) l).trans (o z'); have e₄ := (congrArg (·.map φ) r').trans (o z')
  simp only [Matrix.map_add _ φ.map_add, Matrix.map_mul] at e₁ e₂ e₃ e₄
  have key (u v) (e : ∀ a, u * φ (der a B.det) + v * φ (der a (B.adjugate * B').trace) = 0) : u = 0 ∧ v = 0 := by
    have := h (u • B.adjugate.map φ + v • A.map φ) (v • B.adjugate.map φ) (by simp [e₁]) (by simp [e₂]) (by simp [add_mul, e₁, ← smul_add, e₃])
      (by simp [mul_add, e₂, ← smul_add, e₄]) fun a => by
        rw [← e a, d, der_det]; simp only [add_mul, trace_add, map_add, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring
    simpa [ne, (smul_eq_zero_iff_left ne).1 this.2] using this.1
  by_contra! no
  exact one_ne_zero (key 1 0 fun a => by simpa using (key (-φ (der a (B.adjugate * B').trace)) (φ (der a B.det)) fun b => by linear_combination no a b).2).1

theorem versal_prime : (Ideal.span {B.det, (B.adjugate * B').trace}).IsPrime ∧ (Ideal.span {B.det, (B.adjugate * B').trace}).height = 2 := by
  have H (P : Ideal Λ) [P.IsPrime] (le : Ideal.span {B.det, (B.adjugate * B').trace} ≤ P) (R : Type) [CommRing R] [IsRegularLocalRing R] [Algebra Λ R] [IsLocalization.AtPrime R P] :
      2 ≤ P.height ∧ (P.height ≤ 3 → IsRegularLocalRing (R ⧸ (Ideal.span {B.det, (B.adjugate * B').trace}).map (algebraMap Λ R))) := by
    obtain ⟨D, -, v⟩ := localize h P.primeCompl R
    obtain ⟨r, s, sr, rk, -, ht, two⟩ := versal_dim v
    have simple := versal_simple v
    simp only [map_pair _ B B'] at two simple
    simp only [Ideal.span_le, Set.pair_subset_iff, SetLike.mem_coe, ← IsLocalization.AtPrime.to_map_mem_maximal_iff R P] at le
    rw [show (maximalIdeal R).height = P.height from WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans (IsLocalization.AtPrime.ringKrullDim_eq_height P R))] at ht
    replace two := two.2 le
    refine ⟨le_trans (by norm_cast; nlinarith) ht, fun three => ?_⟩
    have : r ^ 2 + s ^ 2 ≤ 3 := mod_cast ht.trans three
    obtain rfl : r = 1 := by nlinarith
    obtain ⟨a, b, u⟩ := simple le.1 le.2 rk
    rw [Ideal.map_span, Set.image_pair, ← range_cons_cons_empty _ _ ![]]
    generalize algebraMap Λ R B.det = f, algebraMap Λ R (B.adjugate * B').trace = g at le u
    refine RegularLocalRings.Indep.quotient ⟨Fin.forall_fin_two.2 le, fun c m => ?_⟩
    have e (a) : D a (∑ i, c i * ![f, g] i) ∈ maximalIdeal R := Submodule.mul_induction_on (C := (D a · ∈ maximalIdeal R)) ((sq (maximalIdeal R)).le m)
      (fun x m y n => by rw [Derivation.leibniz]; exact add_mem (Ideal.mul_mem_right _ _ m) (Ideal.mul_mem_right _ _ n)) fun _ _ m n => by rw [map_add]; exact add_mem m n
    simp only [← residue_eq_zero_iff, ← residue_ne_zero_iff_isUnit, map_sub, map_mul, Fin.forall_fin_two] at le u e ⊢
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, map_add, Derivation.leibniz, smul_eq_mul, map_mul, le] at e
    exact ⟨mul_left_cancel₀ u (by linear_combination e a * residue R (D b g) - e b * residue R (D a g)),
      mul_left_cancel₀ u (by linear_combination e b * residue R (D a f) - e a * residue R (D b f))⟩
  generalize B.det = f, (B.adjugate * B').trace = g at *
  have := RegularLocalRings.isRegularRing Λ; have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ Λ
  have ne : Ideal.span {f, g} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal Λ).ne_top (Ideal.span_le.2 (Set.pair_subset z z'))
  have cm := IsCM.quotient ![f, g]
  rw [range_cons_cons_empty] at cm
  have gen : ((Ideal.span {f, g}).spanFinrank : ℕ∞) ≤ 2 :=
    Nat.cast_le_ofNat.2 ((Submodule.spanFinrank_span_le_ncard_of_finite (by simp)).trans ((Set.ncard_insert_le _ _).trans (by simp)))
  generalize Ideal.span {f, g} = I at *
  have two : 2 ≤ I.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact le_iInf₂ fun P m => have := m.1.1; (H P m.1.2 (Localization.AtPrime P)).1
  have := cm two; have := Ideal.Quotient.nontrivial_iff.2 ne
  have : IsLocalRing (Λ ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine ⟨(Ideal.Quotient.isDomain_iff_prime I).1 (IsCM.normal fun T _ ht => ?_).1, ((I.height_le_spanFinrank ne).trans gen).antisymm two⟩
  have le : I ≤ T.under Λ := I.mk_ker.ge.trans (Ideal.ker_le_comap _)
  have := (H _ le (Localization.AtPrime (T.under Λ))).2 ((Ideal.height_le_height_add_spanFinrank_of_le le).trans
    (add_le_add ((congrArg _ (T.map_comap_of_surjective _ Ideal.Quotient.mk_surjective)).trans_le ht) gen))
  exact regular_loc T (Localization.AtPrime (T.under Λ))

end ArtinAllFields.EF.RankInduction₂.Purity₃
