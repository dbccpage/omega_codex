import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Compression
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.CommutingMatrices
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.LevelLowering
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.HeckeSpan
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.PrimeDenominator
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.EulerMeasure
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.DerivativeMeasure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

theorem isMulTorsionFree_freeQuotient (T : F.Lev) : IsMulTorsionFree (ClassGroupModTorsion T) := by
  obtain ⟨r, -, c, -⟩ := ArtinAllFields.EF.BlockStep₂.exists_coords T
  exact Function.Injective.isMulTorsionFree c.toMulEquiv.toMonoidHom c.toMulEquiv.injective

attribute [local instance] isMulTorsionFree_freeQuotient

theorem le_add (T : F.Lev) (w : Place p) : T ≤ T.add w := fun _ hx => Or.inl hx

theorem lin_of_int {T : F.Lev} {A : Type} [CommRing A] (j : k →+* A) (Φ : Iwasawa O (ClassGroupModTorsion T) →+ A)
    (hΦ : ∀ a x, Φ (algebraMap O _ a * x) = j (algebraMap O k a) * Φ x) {ι : Type} (s : Finset ι) (wt : ι → k) (ν : ι → Iwasawa O (ClassGroupModTorsion T))
    (hs : ∀ l, ∑ i ∈ s, wt i * algebraMap O k (integral (ν i) l) = 0) : ∑ i ∈ s, j (wt i) * Φ (ν i) = 0 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) (s.image wt)
  have hw : ∀ i ∈ s, ∃ y : O, algebraMap O k y = (d : O) • wt i := fun i hi =>
    RingHom.mem_rangeS.1 (hd _ (Finset.mem_image_of_mem _ hi))
  choose! w' hw' using hw
  have hD : algebraMap O k (d : O) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have keyO : ∀ l, ∑ i ∈ s, w' i * integral (ν i) l = 0 := by
    intro l
    apply IsFractionRing.injective O k
    rw [map_sum, map_zero]
    calc ∑ i ∈ s, algebraMap O k (w' i * integral (ν i) l)
        = algebraMap O k (d : O) * ∑ i ∈ s, wt i * algebraMap O k (integral (ν i) l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [map_mul, hw' i hi, Algebra.smul_def]
          ring
      _ = 0 := by rw [hs l, mul_zero]
  have hN : ∑ i ∈ s, algebraMap O (Iwasawa O (ClassGroupModTorsion T)) (w' i) * ν i = 0 := by
    apply compressInt_eq_zero
    intro l
    simp only [map_sum, compressInt_algebraMap_mul]
    simp only [compressInt_apply]
    exact keyO l
  have h2 := congrArg Φ hN
  rw [map_sum, map_zero] at h2
  simp only [hΦ] at h2
  have hu : IsUnit (j (algebraMap O k (d : O))) := (IsUnit.mk0 _ hD).map j
  apply hu.mul_left_cancel
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h2
  rw [hw' i hi, Algebra.smul_def, map_mul]
  ring

theorem tri_lin (H : Hyp S ρ χ g Z c μ e) : ∃ (m : ℕ) (a : Matrix (Fin h) (Fin m) k) (b : Matrix (Fin m) (Fin h) k) (ζ : Fin m → k),
    a * b = evalWords id (lets Z c) e ∧ b * a = 1 ∧ ζ ^ (p - 1) = 1 ∧
    ∀ T, IsGood S T ρ χ → ∀ (A : Type) [CommRing A] (j : k →+* A) (Φ : Iwasawa O (ClassGroupModTorsion T) →+ A),
      (∀ a x, Φ (algebraMap O _ a * x) = j (algebraMap O k a) * Φ x) →
      ∀ i, ∀ i' ≤ i, ∑ r, ∑ s, j (b i r) * Φ (Z T r s) * j (a s i') = if i' = i then j (c⁻¹ * ζ i) * Φ (μ T) else 0 := by
  classical
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := H.idem.tri
  refine ⟨m, a, b, ζ, hab, hba, hζ, ?_⟩
  intro T hT A _ j Φ hΦ i i' hii'
  obtain ⟨w, hw⟩ : ∃ w : k, w = if i' = i then c⁻¹ * ζ i else 0 := ⟨_, rfl⟩
  have key : ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
      ∑ s, ∑ r, b i r * (c * algebraMap O k (integral (Z T r s) l)) * a s i' = c * w * algebraMap O k (integral (μ T) l) := by
    intro l
    have h1 := htri [⟨T, hT.toIsDeepModulus, l⟩] (fun ν hν => by rw [List.mem_singleton] at hν; subst hν; exact hT) i i' hii'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_singleton, pow_one,
      Matrix.mul_apply, lets, ZetaOperators.at_, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul] at h1
    rw [h1, hw]
    split_ifs
    · rw [← mul_assoc c, mul_inv_cancel₀ H.hc, one_mul]
    · simp
  have key' : ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
      ∑ o : Option (Fin h × Fin h), (o.elim (-w) fun rs => b i rs.1 * a rs.2 i') *
        algebraMap O k (integral (o.elim (μ T) fun rs => Z T rs.1 rs.2) l) = 0 := by
    intro l
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Option.elim]
    have e2 : ∑ s, ∑ r, b i r * a s i' * algebraMap O k (integral (Z T r s) l) = w * algebraMap O k (integral (μ T) l) := by
      apply mul_left_cancel₀ H.hc
      rw [← mul_assoc, ← key l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [Finset.sum_comm, e2]
    ring
  have h2 := lin_of_int j Φ hΦ Finset.univ _ _ key'
  rw [Fintype.sum_option, Fintype.sum_prod_type] at h2
  simp only [Option.elim] at h2
  have hrhs : (if i' = i then j (c⁻¹ * ζ i) * Φ (μ T) else 0) = j w * Φ (μ T) := by
    rw [hw]; split_ifs <;> simp
  rw [hrhs]
  have h3 : ∑ r, ∑ s, j (b i r) * Φ (Z T r s) * j (a s i') = ∑ r, ∑ s, j (b i r * a s i') * Φ (Z T r s) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]; ring
  rw [h3]
  rw [map_neg, neg_mul] at h2
  linear_combination h2


theorem matrix_commute_wordPolyEval {ι : Type} {v : ι → Matrix (Fin h) (Fin h) k} {X : Matrix (Fin h) (Fin h) k} (hX : ∀ ν, Commute X (v ν))
    (P : List ι →₀ k) : Commute X (evalWords id v P) := by
  unfold evalWords Finsupp.sum
  refine Commute.sum_right _ _ _ fun w _ => ?_
  refine Commute.smul_right (Commute.list_prod_right _ _ fun y hy => ?_) _
  obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hy
  exact hX ν

theorem meas_commute {T' : F.Lev} (X : Matrix (Fin h) (Fin h) k) (hX : ∀ l : LocallyConstant (ClassGroupModTorsion T') ℤ, Commute X (Z.at_ (algebraMap O k) l))
    {A : Type} [CommRing A] (j : k →+* A) (Φ : Iwasawa O (ClassGroupModTorsion T') →+ A) (hΦ : ∀ a x, Φ (algebraMap O _ a * x) = j (algebraMap O k a) * Φ x) :
    X.map j * (Z T').map Φ = (Z T').map Φ * X.map j := by
  classical
  ext i s
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [← sub_eq_zero]
  have key := lin_of_int j Φ hΦ (Finset.univ : Finset (Fin h ⊕ Fin h)) (Sum.elim (fun r => X i r) (fun r => -X r s))
    (Sum.elim (fun r => Z T' r s) (fun r => Z T' i r)) (fun l => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      have e := congrFun (congrFun (hX l).eq i) s
      simp only [Matrix.mul_apply, ZetaOperators.at_, Matrix.map_apply] at e
      rw [e, ← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [Fintype.sum_sum_type] at key
  simp only [Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at key
  rw [show ∑ r, Φ (Z T' i r) * j (X r s) = ∑ r, j (X r s) * Φ (Z T' i r) from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact key

theorem tri_entry {A : Type} [CommRing A] {m : ℕ} (j : k →+* A) (a : Matrix (Fin h) (Fin m) k) (b : Matrix (Fin m) (Fin h) k)
    (W : Matrix (Fin h) (Fin h) A) (i i' : Fin m) : (b.map j * W * a.map j) i i' = ∑ r, ∑ s, j (b i r) * W r s * j (a s i') := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem tri_inv {A : Type} [CommRing A] {m : ℕ} (a : Matrix (Fin h) (Fin m) A) (b : Matrix (Fin m) (Fin h) A) (hba : b * a = 1)
    (W : Matrix (Fin h) (Fin h) A) (d : Fin m → A) (hd : ∀ i, IsUnit (d i))
    (tri : ∀ i, ∀ i' ≤ i, (b * W * a) i i' = if i' = i then d i else 0) :
    ∃ N, N * (a * b * W * (a * b)) = a * b ∧ a * b * W * (a * b) * N = a * b := by
  classical
  have hU : (b * W * a).IsUpperTriangular := fun i i' hlt => by
    have := tri i i' (le_of_lt hlt)
    rwa [if_neg (ne_of_lt (show i' < i from hlt))] at this
  have hdet : IsUnit (b * W * a).det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    have : (∏ i, (b * W * a) i i) = ↑(∏ i, (hd i).unit) := by
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [IsUnit.unit_spec]
      have := tri i i le_rfl
      rwa [if_pos rfl] at this
    rw [this]
    exact Units.isUnit _
  have e1 : b * (a * b * W * (a * b)) = b * W * a * b := by
    have : b * (a * b * W * (a * b)) = (b * a) * (b * W * a) * b := by simp only [Matrix.mul_assoc]
    rw [this, hba, Matrix.one_mul]
  have e2 : (a * b * W * (a * b)) * a = a * (b * W * a) := by
    have : (a * b * W * (a * b)) * a = a * (b * W * a) * (b * a) := by simp only [Matrix.mul_assoc]
    rw [this, hba, Matrix.mul_one]
  refine ⟨a * (b * W * a)⁻¹ * b, ?_, ?_⟩
  · calc a * (b * W * a)⁻¹ * b * (a * b * W * (a * b)) = a * (b * W * a)⁻¹ * (b * (a * b * W * (a * b))) := by
          simp only [Matrix.mul_assoc]
      _ = a * (b * W * a)⁻¹ * (b * W * a * b) := by rw [e1]
      _ = a * ((b * W * a)⁻¹ * (b * W * a)) * b := by simp only [Matrix.mul_assoc]
      _ = a * b := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  · calc a * b * W * (a * b) * (a * (b * W * a)⁻¹ * b) = (a * b * W * (a * b)) * a * (b * W * a)⁻¹ * b := by
          simp only [Matrix.mul_assoc]
      _ = a * (b * W * a) * (b * W * a)⁻¹ * b := by rw [e2]
      _ = a * ((b * W * a) * (b * W * a)⁻¹) * b := by simp only [Matrix.mul_assoc]
      _ = a * b := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

def IsRep (Z : ZetaOperators h F O) (T' : F.Lev) (𝒜 : Subalgebra k (Matrix (Fin h) (Fin h) k)) (P : ℕ → Prop) (Y : Matrix (Fin h) (Fin h) k) : Prop :=
  ∃ (N : ℕ) (Hs : Fin N → Matrix (Fin h) (Fin h) k) (xs : Fin N → List (LocallyConstant (ClassGroupModTorsion T') ℤ)),
    (∀ i, Hs i ∈ 𝒜) ∧ (∀ i, P (xs i).length) ∧ Y = ∑ i, Hs i * ((xs i).map (Z.at_ (algebraMap O k))).prod

section IsRep
variable {T' : F.Lev} {𝒜 : Subalgebra k (Matrix (Fin h) (Fin h) k)} {P Q : ℕ → Prop}

theorem IsRep.zero : IsRep (O := O) Z T' 𝒜 P 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem IsRep.one : IsRep (O := O) Z T' 𝒜 (· = 0) 1 :=
  ⟨1, fun _ => 1, fun _ => [], fun _ => 𝒜.one_mem, fun _ => rfl, by simp⟩

theorem IsRep.mono (hPQ : ∀ n, P n → Q n) {Y : Matrix (Fin h) (Fin h) k} : IsRep (O := O) Z T' 𝒜 P Y → IsRep Z T' 𝒜 Q Y := by
  rintro ⟨N, Hs, xs, h1, h2, rfl⟩
  exact ⟨N, Hs, xs, h1, fun i => hPQ _ (h2 i), rfl⟩

theorem IsRep.add {Y Y' : Matrix (Fin h) (Fin h) k} : IsRep (O := O) Z T' 𝒜 P Y → IsRep Z T' 𝒜 P Y' → IsRep Z T' 𝒜 P (Y + Y') := by
  rintro ⟨N, Hs, xs, h1, h2, rfl⟩ ⟨N', Hs', xs', h1', h2', rfl⟩
  refine ⟨N + N', Fin.append Hs Hs', Fin.append xs xs', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact h2' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem IsRep.smul (r : k) {Y : Matrix (Fin h) (Fin h) k} : IsRep (O := O) Z T' 𝒜 P Y → IsRep Z T' 𝒜 P (r • Y) := by
  rintro ⟨N, Hs, xs, h1, h2, rfl⟩
  refine ⟨N, fun i => r • Hs i, xs, fun i => 𝒜.smul_mem (h1 i) r, h2, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_mul_assoc]

theorem IsRep.mul (hc : ∀ X ∈ 𝒜, ∀ l : LocallyConstant (ClassGroupModTorsion T') ℤ, Commute X (Z.at_ (algebraMap O k) l)) {n n' : ℕ}
    {Y Y' : Matrix (Fin h) (Fin h) k} : IsRep (O := O) Z T' 𝒜 (· = n) Y → IsRep Z T' 𝒜 (· = n') Y' → IsRep Z T' 𝒜 (· = n + n') (Y * Y') := by
  rintro ⟨N, Hs, xs, h1, h2, rfl⟩ ⟨N', Hs', xs', h1', h2', rfl⟩
  let q := fun t : Fin (N * N') => finProdFinEquiv.symm t
  refine ⟨N * N', fun t => Hs (q t).1 * Hs' (q t).2, fun t => xs (q t).1 ++ xs' (q t).2, fun t => 𝒜.mul_mem (h1 _) (h1' _),
    fun t => by simp only [List.length_append, h2, h2'], ?_⟩
  rw [Finset.sum_mul_sum]
  rw [show (∑ t : Fin (N * N'), Hs (q t).1 * Hs' (q t).2 * ((xs (q t).1 ++ xs' (q t).2).map (Z.at_ (algebraMap O k))).prod) =
      ∑ u : Fin N × Fin N', Hs u.1 * Hs' u.2 * ((xs u.1 ++ xs' u.2).map (Z.at_ (algebraMap O k))).prod from
    Equiv.sum_comp finProdFinEquiv.symm (fun u : Fin N × Fin N' => Hs u.1 * Hs' u.2 * ((xs u.1 ++ xs' u.2).map (Z.at_ (algebraMap O k))).prod)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  have hcm : Commute (Hs' i') ((xs i).map (Z.at_ (algebraMap O k))).prod := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    exact hc _ (h1' i') l
  rw [List.map_append, List.prod_append]
  calc Hs i * ((xs i).map (Z.at_ (algebraMap O k))).prod * (Hs' i' * ((xs' i').map (Z.at_ (algebraMap O k))).prod)
      = Hs i * (((xs i).map (Z.at_ (algebraMap O k))).prod * Hs' i') * ((xs' i').map (Z.at_ (algebraMap O k))).prod := by
        simp only [Matrix.mul_assoc]
    _ = Hs i * (Hs' i' * ((xs i).map (Z.at_ (algebraMap O k))).prod) * ((xs' i').map (Z.at_ (algebraMap O k))).prod := by
        rw [hcm.eq]
    _ = _ := by simp only [Matrix.mul_assoc]

end IsRep

theorem even_word_eval_eq_sum_hecke_mul_even_words (H : Hyp S ρ χ g Z c μ e) {T' : F.Lev} (hT' : IsDeepModulus S T') (sup : ∀ w ∈ e.support, ∀ ν ∈ w, ν.T ≤ T')
    {ℋ : Set (Matrix (Fin h) (Fin h) k)}
    (hℋ : (∀ a ∈ ℋ, (∀ b ∈ ℋ, Commute a b) ∧ ∀ ν : Name S, Commute a (Z.at_ (algebraMap O k) ν.l)) ∧
      ∀ T, IsDeepModulus S T → ∀ w ∉ T, IsDeepModulus S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (n + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Z.at_ (algebraMap O k) l = ∑ i, (a i).1 * Z.at_ (algebraMap O k) (l' i))
    (hc : ∀ X ∈ Algebra.adjoin k ℋ, ∀ l : LocallyConstant (ClassGroupModTorsion T') ℤ, Commute X (Z.at_ (algebraMap O k) l)) :
    IsRep Z T' (Algebra.adjoin k ℋ) (fun n => p - 1 ∣ n) (evalWords id (lets Z c) e) := by
  classical
  have hlet : ∀ ν : Name S, ν.T ≤ T' → IsRep Z T' (Algebra.adjoin k ℋ) (· = 1) (Z.at_ (algebraMap O k) ν.l) := by
    intro ν hν
    obtain ⟨m, Hs, L, hHs, he⟩ := span_letters hℋ hT' ν hν
    refine ⟨m, Hs, fun i => [L i], hHs, fun i => rfl, ?_⟩
    rw [he]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have hword : ∀ w : List (Name S), (∀ ν ∈ w, ν.T ≤ T') →
      IsRep Z T' (Algebra.adjoin k ℋ) (· = w.length) ((w.map (lets Z c)).prod) := by
    intro w
    induction w with
    | nil => intro _; simpa using (IsRep.one (O := O) (Z := Z) (T' := T') (𝒜 := Algebra.adjoin k ℋ))
    | cons ν w ih =>
      intro hw
      rw [List.map_cons, List.prod_cons]
      have h1 := (hlet ν (hw ν List.mem_cons_self)).mul hc (ih fun ν' h' => hw ν' (List.mem_cons_of_mem _ h'))
      have h2 := h1.smul c
      rw [← smul_mul_assoc] at h2
      exact h2.mono fun n hn => by rw [hn, List.length_cons, add_comm]
  unfold evalWords Finsupp.sum
  refine Finset.sum_induction _ _ (fun _ _ => IsRep.add) IsRep.zero fun w hw => ?_
  refine IsRep.smul _ ((hword w (sup w hw)).mono fun n hn => ?_)
  rw [hn]
  exact (H.idem.even w hw).1

theorem mem_add_self (T : F.Lev) (w : Place p) : w ∈ T.add w := by
  show w ∈ T.set ∪ w.prime F.G
  exact Or.inr ⟨1, one_mem _, one_smul _ _⟩

theorem euler_eval {T : F.Lev} {χ'' : F.G →* Oˣ} (ev : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O)
    (hev : ∀ g, ev (of O (toG T g)) = ((χ''⁻¹ g : Oˣ) : O)) (φ : F.G) :
    ev ((1 - ρ.twistBy (toG T) φ).det) = ((χ''⁻¹ φ : Oˣ) : O) ^ n * (ρ φ).charpoly.eval (χ'' φ : O) := by
  have hM : (ev : Iwasawa O (ClassGroupModTorsion T) →+* O).mapMatrix (1 - ρ.twistBy (toG T) φ) =
      ((χ''⁻¹ φ : Oˣ) : O) • (Matrix.scalar (Fin n) (χ'' φ : O) - ρ φ) := by
    ext i j
    have hinv : ((χ''⁻¹ φ : Oˣ) : O) * (χ'' φ : O) = 1 := by
      rw [MonoidHom.inv_apply, Units.inv_mul]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, MatRep.twistBy_apply, smul_eq_mul, map_sub, map_mul, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes, hev, RingHom.coe_coe, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs
    · rw [map_one, mul_sub, hinv]
    · rw [map_zero, mul_sub, mul_zero]
  rw [← AlgHom.coe_toRingHom, RingHom.map_det, hM, Matrix.det_smul, Fintype.card_fin, Matrix.eval_charpoly]

theorem eval_push {T : F.Lev} {w : Place p} {χ'' : F.G →* Oˣ} (pair : IsPair T ρ χ'')
    {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g) (ev : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O)
    (hev : ∀ g, ev (of O (toG T g)) = ((χ''⁻¹ g : Oˣ) : O)) (ev' : Iwasawa O (ClassGroupModTorsion (T.add w)) →ₐ[O] O)
    (hev' : ∀ g, ev' (of O (toG _ g)) = ((χ''⁻¹ g : Oˣ) : O)) (b : Iwasawa O (ClassGroupModTorsion (T.add w))) : ev' b = ev (push O π b) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := CA.IsCNL.isAdicComplete
  have hout : ∀ g : ClassGroupModTorsion (T.add w), toG _ (ClassGroupModTorsion.out g) = g := fun g => Function.surjInv_eq (toG_surjective _) g
  have key : ev'.toRingHom = ev.toRingHom.comp (push O π).toRingHom := by
    refine Iwasawa.ringHom_ext' (p := p) (IsLocalRing.maximalIdeal O) (by rw [pair.char]; exact zero_mem _) (fun g => ?_) (fun a => ?_) (fun g => ?_)
    · rw [← hout g]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hev']
      have e1 : ((χ''⁻¹ (ClassGroupModTorsion.out g) : Oˣ) : O) = (χ'' (ClassGroupModTorsion.out g)⁻¹ : O) := by rw [MonoidHom.inv_apply, map_inv]
      rw [e1]
      exact (IsLocalRing.mem_maximalIdeal _).2 fun hu => pair.small _ hu
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, AlgHom.coe_toRingHom, Function.comp_apply, AlgHom.commutes]
    · rw [← hout g]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, AlgHom.coe_toRingHom, Function.comp_apply, push_of, hπ, hev, hev']
  exact congrArg (fun F => F b) key

theorem prime_data (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ)
    {χ' : F.G →* Oˣ} (pairT : IsPair T ρ χ') (zeroT : der χ' (xi T ρ) 1 = 0)
    (sep : ∀ q : Iwasawa O (ClassGroupModTorsion T), Prime q → q ∣ xi T ρ → der χ' q 1 = 0 → der χ q 1 = 0)
    {w : Place p} (hw : w ∉ T) (goodw : IsGood S (T.add w) ρ χ) (smw : Smooth χ' (xi (T.add w) ρ)) {φ : F.G} (fr : w.IsFrob F.G φ)
    (ez : (ρ φ).charpoly.eval (χ' φ : O) = 0) {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g) :
    ∃ (𝔓 : Ideal (Iwasawa O (ClassGroupModTorsion (T.add w)))) (_ : 𝔓.IsPrime), (∀ b, der χ' b 1 ≠ 0 → b ∉ 𝔓) ∧ RingHom.ker (push O π).toRingHom ≤ 𝔓 ∧
      (∀ y, push O π y = μ T → y ∉ 𝔓) ∧ (∃ η : ClassGroupModTorsion (T.add w) →* Multiplicative (ZMod p), dlt η (μ (T.add w)) ∉ 𝔓) ∧
      ∃ L v, Prime L ∧ L ∈ 𝔓 ∧ μ (T.add w) = L * v ∧ der χ' v 1 ≠ 0 := by
  classical
  haveI : UniqueFactorizationMonoid (Iwasawa O (ClassGroupModTorsion T)) := ArtinAllFields.RegularLocalRings.ufd _
  haveI : UniqueFactorizationMonoid (Iwasawa O (ClassGroupModTorsion (T.add w))) := ArtinAllFields.RegularLocalRings.ufd _
  obtain ⟨ev, hev1, hev2, -⟩ := pairT.exists_eval (le_refl T)
  obtain ⟨ev', hev1', hev2', hD⟩ := pairT.exists_eval (le_add T w)
  obtain ⟨evχ, hevχ1, hevχ2, -⟩ := H.pair.exists_eval good.le
  have hF1 := eval_push pairT hπ ev hev1 ev' hev1'
  have hEu0 : ev (1 - ρ.twistBy (toG T) φ).det = 0 := by rw [euler_eval ev hev1 φ, ez, mul_zero]
  have hEuχ : evχ (1 - ρ.twistBy (toG T) φ).det ≠ 0 := by
    rw [euler_eval evχ hevχ1 φ]
    refine mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) ?_
    exact goodw.euler w (mem_add_self T w) (fun hS => hw (good.le hS)) φ fr
  have hEune : (1 - ρ.twistBy (toG T) φ).det ≠ 0 := fun h0 => hEuχ (by rw [h0, map_zero])
  have hprod : (UniqueFactorizationMonoid.factors (1 - ρ.twistBy (toG T) φ).det).prod ∈ RingHom.ker ev.toRingHom := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hEune
    rw [RingHom.mem_ker]
    have h1 : ev (UniqueFactorizationMonoid.factors (1 - ρ.twistBy (toG T) φ).det).prod * ev (u : Iwasawa O (ClassGroupModTorsion T)) = 0 := by
      rw [← map_mul, hu, hEu0]
    exact (mul_eq_zero.1 h1).resolve_right (u.isUnit.map ev).ne_zero
  obtain ⟨q, hqf, hqker⟩ := ((RingHom.ker_isPrime ev.toRingHom).multiset_prod_mem_iff_exists_mem _).1 hprod
  have hq : Prime q := UniqueFactorizationMonoid.prime_of_factor q hqf
  have hqEu : q ∣ (1 - ρ.twistBy (toG T) φ).det := UniqueFactorizationMonoid.dvd_of_mem_factors hqf
  have hqχ' : ev q = 0 := hqker
  have hqxi : ¬ q ∣ xi T ρ := fun hd => by
    have h1 := sep q hq hd (by rw [hev2]; exact hqχ')
    rw [hevχ2] at h1
    obtain ⟨c', hc'⟩ := hqEu
    exact hEuχ (by rw [hc', map_mul, h1, zero_mul])
  have hqμ : ¬ q ∣ μ T := fun hd => by
    obtain ⟨u, hu⟩ := H.hμ T good.toIsDeepModulus
    exact hqxi (hu ▸ dvd_mul_of_dvd_left hd _)
  have h𝔮 : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  let 𝔓 : Ideal (Iwasawa O (ClassGroupModTorsion (T.add w))) := (Ideal.span {q}).comap (push O π).toRingHom
  have h𝔓 : 𝔓.IsPrime := Ideal.comap_isPrime _ _
  have mem𝔓 : ∀ b, b ∈ 𝔓 ↔ q ∣ push O π b := fun b => Ideal.mem_span_singleton
  have P1 : ∀ b, der χ' b 1 ≠ 0 → b ∉ 𝔓 := fun b hb hm => by
    rw [mem𝔓] at hm
    obtain ⟨c', hc'⟩ := hm
    apply hb
    rw [hev2', hF1, hc', map_mul, hqχ', zero_mul]
  obtain ⟨η, hη⟩ := smw
  obtain ⟨D, hD1, hD2⟩ := hD η
  obtain ⟨u', hu'⟩ := H.hμ (T.add w) goodw.toIsDeepModulus
  obtain ⟨v0, hv0⟩ := xi_add pairT.rep hw fr hπ
  have hxi0 : ev' (xi (T.add w) ρ) = 0 := by
    rw [hF1]
    have h1 : ev (push O π (xi (T.add w) ρ)) * ev (v0 : Iwasawa O (ClassGroupModTorsion T)) = 0 := by
      rw [← map_mul, hv0, map_mul, hEu0, zero_mul]
    exact (mul_eq_zero.1 h1).resolve_right (v0.isUnit.map ev).ne_zero
  have hμ0 : ev' (μ (T.add w)) = 0 := by
    have h1 : ev' (μ (T.add w)) * ev' (u' : Iwasawa O (ClassGroupModTorsion (T.add w))) = 0 := by rw [← map_mul, hu', hxi0]
    exact (mul_eq_zero.1 h1).resolve_right (u'.isUnit.map ev').ne_zero
  have hDμ : D (μ (T.add w)) ≠ 0 := by
    intro h0
    apply hη
    rw [hD1, ← hu', hD2, h0, hμ0, zero_mul, zero_mul, add_zero]
  refine ⟨𝔓, h𝔓, P1, fun b hb => ?_, fun y hy hm => ?_, ⟨η, P1 _ ?_⟩, ?_⟩
  · rw [mem𝔓]
    have : (push O π).toRingHom b = 0 := hb
    rw [show push O π b = 0 from this]
    exact dvd_zero _
  · rw [mem𝔓, hy] at hm
    exact hqμ hm
  · rw [der_dlt_one_eq_der_toAdd (le_add T w) pairT η, hD1]
    exact hDμ
  · have hμ𝔓 : μ (T.add w) ∈ 𝔓 := by
      rw [mem𝔓]
      have h1 : q ∣ push O π (xi (T.add w) ρ) := by
        have h2 : q ∣ push O π (xi (T.add w) ρ) * (v0 : Iwasawa O (ClassGroupModTorsion T)) := hv0 ▸ dvd_mul_of_dvd_left hqEu _
        exact (Units.dvd_mul_right).1 h2
      rw [← hu', map_mul] at h1
      exact (IsUnit.dvd_mul_right ((u'.isUnit).map (push O π))).1 h1
    have hμne : μ (T.add w) ≠ 0 := fun h0 => hDμ (by rw [h0, map_zero])
    obtain ⟨u2, hu2⟩ := UniqueFactorizationMonoid.factors_prod hμne
    have hprod2 : (UniqueFactorizationMonoid.factors (μ (T.add w))).prod ∈ 𝔓 := by
      have : (UniqueFactorizationMonoid.factors (μ (T.add w))).prod = μ (T.add w) * ((u2⁻¹ : (Iwasawa O (ClassGroupModTorsion (T.add w)))ˣ) : _) :=
        (Units.eq_mul_inv_iff_mul_eq u2).2 hu2
      rw [this]
      exact Ideal.mul_mem_right _ _ hμ𝔓
    obtain ⟨L, hLf, hL𝔓⟩ := (h𝔓.multiset_prod_mem_iff_exists_mem _).1 hprod2
    have hL : Prime L := UniqueFactorizationMonoid.prime_of_factor L hLf
    obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hLf
    have hL0 : ev' L = 0 := by
      by_contra hne
      exact P1 L (by rw [hev2']; exact hne) hL𝔓
    refine ⟨L, v, hL, hL𝔓, hv, ?_⟩
    rw [hev2']
    intro h0
    apply hDμ
    rw [hv, hD2, h0, hL0, mul_zero, zero_mul, add_zero]

theorem regAt_of_local {B T' : F.Lev} (le : B ≤ T') {χ' : F.G →* Oˣ} (pair : IsPair B ρ χ') {Em : Matrix (Fin h) (Fin h) k}
    (hd : ∀ (𝔭 : Ideal (Iwasawa O (ClassGroupModTorsion T'))) [𝔭.IsPrime], (∀ b, b ∈ 𝔭 ↔ der χ' b 1 = 0) → ∀ j : k →+* Localization.AtPrime 𝔭,
      (∀ a, algebraMap _ (Localization.AtPrime 𝔭) (algebraMap O (Iwasawa O (ClassGroupModTorsion T')) a) = j (algebraMap O k a)) →
      Em.map j * (Z T').map (algebraMap _ _) * Em.map j ∣ Em.map j * (Z T').map (algebraMap _ _)) : RegAt T' Z Em χ' := by
  classical
  obtain ⟨ev, -, hev2, -⟩ := pair.exists_eval le
  let 𝔭 : Ideal (Iwasawa O (ClassGroupModTorsion T')) := RingHom.ker ev.toRingHom
  have h𝔭 : ∀ b, b ∈ 𝔭 ↔ der χ' b 1 = 0 := fun b => by rw [hev2]; exact RingHom.mem_ker
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hunit : ∀ y : nonZeroDivisors O,
      IsUnit (((algebraMap _ (Localization.AtPrime 𝔭)).comp (algebraMap O (Iwasawa O (ClassGroupModTorsion T')))) y) := by
    intro y
    have hy : algebraMap O (Iwasawa O (ClassGroupModTorsion T')) (y : O) ∈ 𝔭.primeCompl := by
      intro hm
      have h0 : ev (algebraMap O _ (y : O)) = 0 := hm
      rw [AlgHom.commutes] at h0
      exact nonZeroDivisors.coe_ne_zero y h0
    exact IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨_, hy⟩ : 𝔭.primeCompl)
  let j : k →+* Localization.AtPrime 𝔭 := IsLocalization.lift (M := nonZeroDivisors O) (S := k) hunit
  have hj : ∀ a, algebraMap _ (Localization.AtPrime 𝔭) (algebraMap O (Iwasawa O (ClassGroupModTorsion T')) a) = j (algebraMap O k a) :=
    fun a => (IsLocalization.lift_eq hunit a).symm
  have hd' := hd 𝔭 h𝔭 j hj
  intro A _ j' x hx hloc
  have hxu : ∀ y : 𝔭.primeCompl, IsUnit (x y) := fun y => hloc y (fun h0 => y.2 ((h𝔭 y).2 h0))
  let L : Localization.AtPrime 𝔭 →+* A := IsLocalization.lift hxu
  have hL : ∀ b, L (algebraMap _ _ b) = x b := IsLocalization.lift_eq hxu
  have hLj : L.comp j = j' := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors O)
    ext a
    simp only [RingHom.comp_apply]
    rw [← hj a, hL, hx a]
  have e1 : (⇑L ∘ ⇑j) = ⇑j' := by rw [← RingHom.coe_comp, hLj]
  have e2 : (⇑L ∘ ⇑(algebraMap (Iwasawa O (ClassGroupModTorsion T')) (Localization.AtPrime 𝔭))) = ⇑x := funext hL
  have := map_dvd L.mapMatrix hd'
  simpa only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, e1, e2] using this

theorem hyp_at_P (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ)
    {w : Place p} (hw : w ∉ T) (goodw : IsGood S (T.add w) ρ χ) {φ : F.G} (fr : w.IsFrob F.G φ)
    {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g)
    (𝔓 : Ideal (Iwasawa O (ClassGroupModTorsion (T.add w)))) [𝔓.IsPrime] (P2 : RingHom.ker (push O π).toRingHom ≤ 𝔓) (P3 : ∀ y, push O π y = μ T → y ∉ 𝔓)
    (j : k →+* Localization.AtPrime 𝔓)
    (hj : ∀ a, algebraMap _ (Localization.AtPrime 𝔓) (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add w))) a) = j (algebraMap O k a)) :
    ∃ C N₁ : Matrix (Fin h) (Fin h) (Localization.AtPrime 𝔓), (∀ r s, N₁ r s ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔓)) ∧
      (evalWords id (lets Z c) e).map j * (Z (T.add w)).map (algebraMap _ _) =
        (evalWords id (lets Z c) e).map j * (Z (T.add w)).map (algebraMap _ _) * (evalWords id (lets Z c) e).map j * C +
          (evalWords id (lets Z c) e).map j * N₁ := by
  classical
  let r : (Localization.AtPrime 𝔓) →+* IsLocalRing.ResidueField (Localization.AtPrime 𝔓) := IsLocalRing.residue (Localization.AtPrime 𝔓)
  obtain ⟨ℋ, hℋ1, hℋ2⟩ := H.fib.euler
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := tri_lin H
  have hπs : Function.Surjective π := fun y => by
    obtain ⟨g, rfl⟩ := toG_surjective T y
    exact ⟨toG _ g, hπ g⟩
  have hsurj : Function.Surjective (push O π).toRingHom := push_surjective hπs
  have hker : RingHom.ker (push O π).toRingHom ≤ RingHom.ker (r.comp (algebraMap _ (Localization.AtPrime 𝔓))) := fun y hy => by
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔓) 𝔓 y).2 (P2 hy)
  let ψ : Iwasawa O (ClassGroupModTorsion T) →+* IsLocalRing.ResidueField (Localization.AtPrime 𝔓) :=
    (push O π).toRingHom.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj) ⟨_, hker⟩
  have hψ : ∀ y, ψ (push O π y) = r (algebraMap _ (Localization.AtPrime 𝔓) y) := fun y =>
    (push O π).toRingHom.liftOfRightInverse_comp_apply (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj) ⟨_, hker⟩ y
  have hψc : ∀ a, ψ (algebraMap O _ a) = (r.comp j) (algebraMap O k a) := fun a => by
    rw [← (push O π).commutes a, hψ, RingHom.comp_apply, hj]
  obtain ⟨nE, aE, -, hE⟩ := euler_meas hℋ2 good.toIsDeepModulus hw goodw.toIsDeepModulus fr hπ
  have hM := hE (IsLocalRing.ResidueField (Localization.AtPrime 𝔓)) (r.comp j) ψ hψc
  set Pb : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField (Localization.AtPrime 𝔓)) := ∑ i, ψ (of O (toG T φ)) ^ i.1 • (aE i).1.map (r.comp j)
  set Zb : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField (Localization.AtPrime 𝔓)) := (Z T).map ψ
  set Q : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField (Localization.AtPrime 𝔓)) := (evalWords id (lets Z c) e).map (r.comp j)
  have hQ : Q = a.map (r.comp j) * b.map (r.comp j) := by rw [← Matrix.map_mul, hab]
  have hba' : b.map (r.comp j) * a.map (r.comp j) = 1 := by
    rw [← Matrix.map_mul, hba, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc a.map (r.comp j) * b.map (r.comp j) * (a.map (r.comp j) * b.map (r.comp j))
        = a.map (r.comp j) * (b.map (r.comp j) * a.map (r.comp j)) * b.map (r.comp j) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hba', Matrix.mul_one]
  have hPQ : Q * Pb = Pb * Q := by
    have hcom : ∀ i, Commute ((aE i).1.map (r.comp j)) Q := fun i => by
      have h0 : Commute (aE i).1 (evalWords id (lets Z c) e) :=
        matrix_commute_wordPolyEval (fun ν => ((hℋ1 _ (aE i).2).2 ν).smul_right c) e
      simpa only [RingHom.mapMatrix_apply] using h0.map (r.comp j).mapMatrix
    exact (Commute.sum_left _ _ _ fun i _ => (hcom i).smul_left _).eq.symm
  have hμT : ψ (μ T) ≠ 0 := by
    obtain ⟨y, hy⟩ := hsurj (μ T)
    change push O π y = μ T at hy
    rw [← hy, hψ]
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔓) 𝔓 y).1 h0 |> P3 y hy
  obtain ⟨Nb, -, hNb⟩ := tri_inv (a.map (r.comp j)) (b.map (r.comp j)) hba' Zb
    (fun i => (r.comp j) (c⁻¹ * ζ i) * ψ (μ T))
    (fun i => by
      have hz : ζ i ≠ 0 := by
        intro h0
        have := congrFun hζ i
        rw [Pi.pow_apply, Pi.one_apply, h0, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)] at this
        exact zero_ne_one this
      exact ((IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero H.hc) hz)).map (r.comp j)).mul (IsUnit.mk0 _ hμT))
    (fun i i' hii' => by
      rw [tri_entry]
      exact htri T good _ (r.comp j) ψ.toAddMonoidHom (fun a x => by
        simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, hψc]) i i' hii')
  rw [← hQ] at hNb
  have hMb : ((Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔓))).map r = Pb * Zb := by
    rw [Matrix.map_map, ← hM]
    congr 1
    funext y
    exact (hψ y).symm
  set Cb := Nb * (Q * Zb)
  have key : Q * (Pb * Zb) = Q * (Pb * Zb) * Q * Cb := by
    symm
    calc Q * (Pb * Zb) * Q * (Nb * (Q * Zb)) = Q * Pb * Zb * Q * Nb * Q * Zb := by simp only [Matrix.mul_assoc]
      _ = Pb * (Q * Zb * Q * Nb) * Q * Zb := by rw [hPQ]; simp only [Matrix.mul_assoc]
      _ = Pb * (Q * Q) * Zb := by rw [hNb]; simp only [Matrix.mul_assoc]
      _ = Q * (Pb * Zb) := by rw [hQQ, ← Matrix.mul_assoc, ← hPQ]
  let C : Matrix (Fin h) (Fin h) (Localization.AtPrime 𝔓) := Cb.map (Function.surjInv IsLocalRing.residue_surjective)
  have hC : C.map r = Cb := by
    ext u v
    exact Function.surjInv_eq IsLocalRing.residue_surjective _
  have hεε : (evalWords id (lets Z c) e).map j * (evalWords id (lets Z c) e).map j = (evalWords id (lets Z c) e).map j := by
    rw [← Matrix.map_mul, ← hab]
    rw [show a * b * (a * b) = a * (b * a) * b by simp only [Matrix.mul_assoc], hba, Matrix.mul_one]
  set ε := (evalWords id (lets Z c) e).map j with hεdef
  set M := (Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔓)) with hMdef
  have hε : ε.map r = Q := by rw [hεdef, Matrix.map_map]; rfl
  refine ⟨C, ε * (M - M * ε * C), fun u v => ?_, ?_⟩
  · have h0 : (ε * (M - M * ε * C)).map r = 0 := by
      change r.mapMatrix (ε * (M - M * ε * C)) = 0
      rw [map_mul, map_sub, map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply]
      rw [hε, hC, hMb, Matrix.mul_sub, ← Matrix.mul_assoc Q (Pb * Zb * Q), ← Matrix.mul_assoc Q (Pb * Zb), ← key, sub_self]
    rw [← IsLocalRing.residue_eq_zero_iff]
    exact congrFun (congrFun h0 u) v
  · rw [← Matrix.mul_assoc ε ε, hεε, Matrix.mul_sub, ← Matrix.mul_assoc ε (M * ε), ← Matrix.mul_assoc ε M]
    abel

theorem dvd_at_P (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ) (sup : ∀ w ∈ e.support, ∀ ν ∈ w, ν.T ≤ T)
    {w : Place p} (hw : w ∉ T) (goodw : IsGood S (T.add w) ρ χ) {φ : F.G} (fr : w.IsFrob F.G φ)
    {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g)
    (𝔓 : Ideal (Iwasawa O (ClassGroupModTorsion (T.add w)))) [𝔓.IsPrime] (P2 : RingHom.ker (push O π).toRingHom ≤ 𝔓) (P3 : ∀ y, push O π y = μ T → y ∉ 𝔓)
    (η : ClassGroupModTorsion (T.add w) →* Multiplicative (ZMod p)) (P4 : dlt η (μ (T.add w)) ∉ 𝔓)
    (j : k →+* Localization.AtPrime 𝔓)
    (hj : ∀ a, algebraMap _ (Localization.AtPrime 𝔓) (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add w))) a) = j (algebraMap O k a)) :
    (evalWords id (lets Z c) e).map j * (Z (T.add w)).map (algebraMap _ _) * (evalWords id (lets Z c) e).map j ∣
      (evalWords id (lets Z c) e).map j * (Z (T.add w)).map (algebraMap _ _) := by
  classical
  obtain ⟨ℋ, hℋ1, hℋ2⟩ := H.fib.euler
  have hcomL : ∀ X ∈ Algebra.adjoin k ℋ, ∀ l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ, Commute X (Z.at_ (algebraMap O k) l) :=
    fun X hX l => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hX fun y hy =>
      ((hℋ1 y hy).2 ⟨T.add w, goodw.toIsDeepModulus, l⟩).symm).symm
  obtain ⟨N, Hs, xs, hHs, hxs, hE⟩ := even_word_eval_eq_sum_hecke_mul_even_words H goodw.toIsDeepModulus (fun w' hw' ν hν => (sup w' hw' ν hν).trans (le_add T w))
    ⟨hℋ1, hℋ2⟩ hcomL
  obtain ⟨af, bf, hmir⟩ := H.fib.mirror (T.add w) goodw.toIsDeepModulus η (Localization.AtPrime 𝔓) j (algebraMap _ _) hj
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := tri_lin H
  have hXmap : ∀ i, ((xs i).map (Z.at_ (⇑j ∘ ⇑(algebraMap O k)))).prod = (((xs i).map (Z.at_ (algebraMap O k))).prod).map j := by
    intro i
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
    congr 1
  have hba' : b.map j * a.map j = 1 := by rw [← Matrix.map_mul, hba, Matrix.map_one _ j.map_zero j.map_one]
  let Φd : Iwasawa O (ClassGroupModTorsion (T.add w)) →+ (Localization.AtPrime 𝔓) := (algebraMap _ (Localization.AtPrime 𝔓)).toAddMonoidHom.comp (AddMonoidHom.mk' (dlt η) (iwasawa_dlt_add η))
  have hΦd : ∀ a x, Φd (algebraMap O _ a * x) = j (algebraMap O k a) * Φd x := fun a x => by
    simp only [Φd, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      iwasawa_dlt_algebraMap_mul, map_mul, hj]
  have hΦa : ∀ a x, (algebraMap _ (Localization.AtPrime 𝔓)).toAddMonoidHom (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add w))) a * x) =
      j (algebraMap O k a) * (algebraMap _ (Localization.AtPrime 𝔓)).toAddMonoidHom x := fun a x => by
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, hj]
  obtain ⟨C, N₁, hN₁, hyp⟩ := hyp_at_P H good hw goodw fr hπ 𝔓 P2 P3 j hj
  refine lemma3 ((evalWords id (lets Z c) e).map j) ((Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔓))) ((Z (T.add w)).map Φd)
    (fun i => (Hs i).map j) (fun i => ((xs i).map (Z.at_ (⇑j ∘ ⇑(algebraMap O k)))).prod) (fun i => af (xs i)) (fun i => bf (xs i))
    ?_ ?_ ?_ ?_ ?_ (fun i i' => hmir (xs i) (xs i') (hxs i)) ?_ ⟨C, N₁, hN₁, hyp⟩
  · rw [hE, ← RingHom.mapMatrix_apply, map_sum]
    simp only [map_mul, RingHom.mapMatrix_apply, hXmap]
  · rw [← hab, ← Matrix.map_mul]
    rw [show a * b * (a * b) = a * (b * a) * b by simp only [Matrix.mul_assoc], hba, Matrix.mul_one]
  · exact fun i => meas_commute (Hs i) (hcomL _ (hHs i)) j _ hΦa
  · exact fun i => meas_commute (Hs i) (hcomL _ (hHs i)) j Φd hΦd
  · intro i i'
    rw [hXmap]
    have h0 : Commute (Hs i) ((xs i').map (Z.at_ (algebraMap O k))).prod := Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      exact hcomL _ (hHs i) l
    simpa only [RingHom.mapMatrix_apply] using h0.map j.mapMatrix
  · obtain ⟨Nn, hN1, hN2⟩ := tri_inv (a.map j) (b.map j) hba' ((Z (T.add w)).map Φd)
      (fun i => j (c⁻¹ * ζ i) * Φd (μ (T.add w)))
      (fun i => by
        have hz : ζ i ≠ 0 := by
          intro h0
          have := congrFun hζ i
          rw [Pi.pow_apply, Pi.one_apply, h0, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)] at this
          exact zero_ne_one this
        refine ((IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero H.hc) hz)).map j).mul ?_
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔓) 𝔓 _).2 P4)
      (fun i i' hii' => by
        rw [tri_entry]
        exact htri (T.add w) goodw (Localization.AtPrime 𝔓) j Φd hΦd i i' hii')
    rw [← Matrix.map_mul, hab] at hN1 hN2
    exact ⟨Nn, hN1, hN2⟩

theorem at_zero (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ) (sup : ∀ w ∈ e.support, ∀ ν ∈ w, ν.T ≤ T)
    {χ' : F.G →* Oˣ} (pairT : IsPair T ρ χ') (zeroT : der χ' (xi T ρ) 1 = 0)
    (sep : ∀ q : Iwasawa O (ClassGroupModTorsion T), Prime q → q ∣ xi T ρ → der χ' q 1 = 0 → der χ q 1 = 0)
    {w : Place p} (hw : w ∉ T) (goodw : IsGood S (T.add w) ρ χ) (smw : Smooth χ' (xi (T.add w) ρ)) {φ : F.G} (fr : w.IsFrob F.G φ)
    (ez : (ρ φ).charpoly.eval (χ' φ : O) = 0) : RegAt T Z (evalWords id (lets Z c) e) χ' := by
  classical
  obtain ⟨π, hπ⟩ := exists_lower (le_add T w)
  obtain ⟨𝔓, h𝔓, P1, P2, P3, ⟨η, P4⟩, L, v, hL, L𝔓, hμ', hv⟩ := prime_data H good pairT zeroT sep hw goodw smw fr ez hπ
  refine step_down H le_rfl pairT good hw goodw (regAt_of_local (le_add T w) pairT ?_)
  intro 𝔭 _ h𝔭 j hj
  have le𝔓 : 𝔓 ≤ 𝔭 := fun b hb => (h𝔭 b).2 (by_contra fun hne => P1 b hne hb)
  have hjP : ∀ a, algebraMap _ (Localization.AtPrime 𝔓) (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add w))) a) =
      ((locMap le𝔓).comp j) (algebraMap O k a) := by
    intro a
    rw [RingHom.comp_apply, ← hj a, locMap, IsLocalization.map_eq]
    rfl
  have hdP := dvd_at_P H good sup hw goodw fr hπ 𝔓 P2 P3 η P4 ((locMap le𝔓).comp j) hjP
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := tri_lin H
  have hba' : b.map j * a.map j = 1 := by rw [← Matrix.map_mul, hba, Matrix.map_one _ j.map_zero j.map_one]
  have hu : ∀ i, IsUnit (j (c⁻¹ * ζ i) * algebraMap _ (Localization.AtPrime 𝔭) v) := by
    intro i
    have hz : ζ i ≠ 0 := by
      intro h0
      have := congrFun hζ i
      rw [Pi.pow_apply, Pi.one_apply, h0, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)] at this
      exact zero_ne_one this
    refine ((IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero H.hc) hz)).map j).mul ?_
    exact IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨v, fun hv' => hv ((h𝔭 v).1 hv')⟩ : 𝔭.primeCompl)
  have tri : ∀ i, ∀ i' ≤ i, (b.map j * (Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔭)) * a.map j) i i' =
      if i' = i then (j (c⁻¹ * ζ i) * algebraMap _ _ v) * algebraMap _ _ L else 0 := by
    intro i i' hii'
    have h1 := htri (T.add w) goodw (Localization.AtPrime 𝔭) j
      (algebraMap (Iwasawa O (ClassGroupModTorsion (T.add w))) (Localization.AtPrime 𝔭)).toAddMonoidHom
      (fun a x => by simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, hj]) i i' hii'
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at h1
    rw [hμ', map_mul] at h1
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm, h1]
    split_ifs <;> simp only [map_mul] <;> ring
  have hM : ((Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔭))).map (locMap le𝔓) =
      (Z (T.add w)).map (algebraMap _ (Localization.AtPrime 𝔓)) := by
    rw [Matrix.map_map]
    congr 1
    funext x
    exact IsLocalization.map_eq _ x
  have hE : (a.map j * b.map j).map (locMap le𝔓) = (evalWords id (lets Z c) e).map ((locMap le𝔓).comp j) := by
    rw [← Matrix.map_mul, hab, Matrix.map_map]
    rfl
  have key := dvd_of_dvd_atPrime le𝔓 (a.map j) (b.map j) hba' ((Z (T.add w)).map (algebraMap _ _)) hL L𝔓 _ hu tri
    (by rw [hE, hM]; exact hdP)
  rwa [← Matrix.map_mul, hab] at key

end ArtinAllFieldsProofs.NoPoleAtZeros
