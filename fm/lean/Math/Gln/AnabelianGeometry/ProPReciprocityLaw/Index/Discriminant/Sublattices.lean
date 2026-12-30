import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Gram

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
open Matrix Submodule Set
open LinearMap (BilinForm)

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
  {B T : BilinForm ℝ E} {Λ : Submodule ℤ E}

def IsIntegralOn (T : BilinForm ℝ E) (Λ : Submodule ℤ E) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ n : ℤ, T x y = n

def IsIntegralLattice (Λ : Submodule ℤ E) : Prop := ∃ B, IsEuclidean B ∧ IsIntegralOn B Λ

theorem IsIntegralOn.exists_matrix (hT : IsIntegralOn T Λ) {a : ι → E} (ha : ∀ i, a i ∈ Λ)
    (h : ∀ c : ι → ℤ, (∀ y ∈ span ℝ (range a), T y (∑ j, c j • a j) = 0) → c = 0) :
    ∃ G : Matrix ι ι ℤ, G.det ≠ 0 ∧ gramDet T a = G.det ∧ ∀ i j, T (a i) (a j) = G i j := by
  choose G hG using fun i j => hT _ (ha i) _ (ha j)
  refine ⟨of G, fun h₀ => ?_, ?_, hG⟩
  · obtain ⟨c, hc, hGc⟩ := exists_mulVec_eq_zero_iff.2 h₀
    refine hc (h c ((span_le (p := LinearMap.ker (T.flip _))).2 (range_subset_iff.2 fun i => ?_)))
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun hGc i)
    change T (a i) _ = 0
    simpa [mulVec, dotProduct, hG, mul_comm] using this
  · rw [Int.cast_det]
    exact congrArg det (Matrix.ext hG)

theorem IsIntegralOn.one_le_abs_gramDet (hI : IsIntegralOn B Λ) (hB : IsEuclidean B) {a : ι → E}
    (ha : ∀ i, a i ∈ Λ) (h : LinearIndependent ℤ a) : 1 ≤ |gramDet B a| := by
  obtain ⟨G, hG, e, -⟩ := hI.exists_matrix ha fun c hc =>
    funext <| Fintype.linearIndependent_iff.1 h c <| hB.eq_zero <| hc _ <|
      sum_mem fun i _ => zsmul_mem (subset_span (mem_range_self i)) _
  rw [e]
  exact mod_cast Int.one_le_abs hG

structure Sublattice (Λ : Submodule ℤ E) where
  Label : Type
  [fintype : Fintype Label]
  [decidableEq : DecidableEq Label]
  basis : Label → E
  mem : ∀ i, basis i ∈ Λ
  independent : LinearIndependent ℝ basis

attribute [instance] Sublattice.fintype Sublattice.decidableEq

namespace Sublattice

instance instNonempty : Nonempty (Sublattice Λ) :=
  ⟨⟨Empty, Empty.elim, nofun, linearIndependent_empty_type⟩⟩

variable (v w : Sublattice Λ)

def rank : ℕ := Fintype.card v.Label

def subspace : Submodule ℝ E := span ℝ (range v.basis)

theorem mem_subspace (i : v.Label) : v.basis i ∈ v.subspace := subset_span (mem_range_self i)

theorem finrank_subspace : Module.finrank ℝ v.subspace = v.rank := finrank_span_eq_card v.independent

theorem exists_proportional (h : v.subspace = w.subspace) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ B, gramDet B v.basis = c * gramDet B w.basis := by
  have e : w.Label ≃ v.Label :=
    Fintype.equivOfCardEq (w.finrank_subspace.symm.trans (h ▸ v.finrank_subspace))
  choose P hP using fun i => (mem_span_range_iff_exists_fun ℝ).1 (h.le (v.mem_subspace (e i)))
  refine ⟨(of P).det ^ 2, sq_nonneg _, fun B => ?_⟩
  rw [← gramDet_sum_smul, ← gramDet_comp_equiv B v.basis e]
  exact congrArg _ (funext hP).symm

theorem exists_adapted (U : Submodule ℝ E) : ∃ a k : Sublattice Λ, a.rank + k.rank = v.rank ∧
    k.subspace ≤ U ∧ (∀ c : a.Label → ℤ, ∑ i, c i • a.basis i ∈ U → c = 0) ∧
    LinearIndependent ℝ (Sum.elim a.basis k.basis) ∧ a.subspace ⊔ k.subspace = v.subspace ∧
    ∀ B, gramDet B (Sum.elim a.basis k.basis) = gramDet B v.basis := by
  let M := span ℤ (range v.basis)
  let b : Module.Basis v.Label ℤ M := .span (v.independent.restrict_scalars' ℤ)
  obtain ⟨n, s⟩ := ((U.restrictScalars ℤ).comap M.subtype).smithNormalForm b
  let w := M.subtype ∘ s.bM
  have hmem (i) : w i ∈ Λ := span_le.2 (range_subset_iff.2 v.mem) (s.bM i).2
  have hspan : span ℝ (range w) = v.subspace := by
    rw [← span_span_of_tower ℤ, range_comp, ← map_span, s.bM.span_eq, map_subtype_top]
    exact span_span_of_tower ℤ ℝ _
  have hw : LinearIndependent ℝ w :=
    linearIndependent_iff_card_eq_finrank_span.2 (by rw [Set.finrank, hspan, finrank_subspace, rank])
  let part (p : v.Label → Prop) [DecidablePred p] : Sublattice Λ :=
    ⟨Subtype p, fun i => w i, fun i => hmem i, hw.comp _ Subtype.val_injective⟩
  let p (i) := ∃ j, s.f j = i
  let e : (part (¬p ·)).Label ⊕ (part p).Label ≃ v.Label := (Equiv.sumComm _ _).trans (.sumCompl p)
  have he : Sum.elim (part (¬p ·)).basis (part p).basis = w ∘ e := by ext (i | i) <;> rfl
  refine ⟨part (¬p ·), part p, Fintype.card_sum.symm.trans (Fintype.card_congr e), ?_, ?_,
    he ▸ hw.comp _ e.injective, ?_, fun B => ?_⟩
  · refine span_le.2 (range_subset_iff.2 ?_)
    rintro ⟨_, i, rfl⟩
    have h₀ : s.a i ≠ 0 := fun h => s.bN.ne_zero i (Subtype.ext (by simp [s.snf, h]))
    have := (s.bN i).2
    rw [s.snf] at this
    refine (U.smul_mem_iff (Int.cast_ne_zero.2 h₀ : (s.a i : ℝ) ≠ 0)).1 ?_
    rwa [Int.cast_smul_eq_zsmul]
  · change ∀ c : {i // ¬p i} → ℤ, ∑ i, c i • w i ∈ U → c = 0
    refine fun c hc => funext fun i => ?_
    have := s.repr_eq_zero_of_notMem_range ⟨∑ j, c j • s.bM j, by simpa [w] using hc⟩ i.2
    simpa [Finsupp.single_apply, Subtype.val_inj] using this
  · rw [← hspan, subspace, subspace, ← span_union, ← Sum.elim_range, he, e.surjective.range_comp]
  · have : w = fun i => ∑ j, ((b.toMatrix s.bM).map Int.cast : Matrix _ _ ℝ)ᵀ i j • v.basis j := by
      funext i
      have := congrArg M.subtype (b.sum_toMatrix_smul_self s.bM i)
      rw [map_sum] at this
      refine this.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      simp [Int.cast_smul_eq_zsmul, b, M]
    rw [he, gramDet_comp_equiv, this, gramDet_sum_smul, det_transpose, ← Int.cast_det,
      ← Int.cast_pow, ← b.det_apply, Int.isUnit_sq (b.isUnit_det s.bM), Int.cast_one, one_mul]

variable [FiniteDimensional ℝ E]

theorem rank_le : v.rank ≤ Module.finrank ℝ E := v.independent.fintype_card_le_finrank

theorem exists_le_gramDet (hΛ : IsIntegralLattice Λ) (hB : IsEuclidean B) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Sublattice Λ, c ≤ gramDet B v.basis := by
  obtain ⟨T, hT, hI⟩ := hΛ
  obtain ⟨c, h₀, h₁, h⟩ := hB.exists_bound T
  refine ⟨c ^ Module.finrank ℝ E, pow_pos h₀ _, fun v => le_trans ?_
    (hB.abs_gramDet_le (fun x y => by simp [hT.symm x y]) h v.independent)⟩
  rw [gramDet_smul, abs_mul, abs_of_pos (pow_pos h₀ _)]
  exact (pow_le_pow_of_le_one h₀.le h₁ v.rank_le).trans (le_mul_of_one_le_right (pow_pos h₀ _).le
    (hI.one_le_abs_gramDet hT v.mem (v.independent.restrict_scalars' ℤ)))

theorem exists_submodular (hΛ : IsIntegralLattice Λ) (hB : IsEuclidean B) (hr : v.rank = w.rank)
    (hne : v.subspace ≠ w.subspace) : ∃ l k : Sublattice Λ,
      v.rank ^ 2 + w.rank ^ 2 + 2 ≤ l.rank ^ 2 + k.rank ^ 2 ∧
      gramDet B l.basis * gramDet B k.basis ≤ gramDet B v.basis * gramDet B w.basis := by
  obtain ⟨T, hT, hI⟩ := hΛ
  obtain ⟨a, k, hak, hk, ha, hind, hspan, hdet⟩ := v.exists_adapted w.subspace
  have hmem : ∀ i, Sum.elim a.basis w.basis i ∈ Λ := Sum.rec a.mem w.mem
  have hℤ : LinearIndependent ℤ (Sum.elim a.basis w.basis) := by
    refine (a.independent.restrict_scalars' ℤ).sum_type (w.independent.restrict_scalars' ℤ)
      (disjoint_def.2 fun x hx hw => ?_)
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
    simp [ha c (span_subset_span ℤ ℝ _ hw)]
  have hpos : 0 < a.rank := Nat.pos_of_ne_zero fun h => hne <| by
    rw [← finrank_subspace, Submodule.finrank_eq_zero] at h
    rw [h, bot_sup_eq] at hspan
    exact eq_of_le_of_finrank_eq (hspan ▸ hk) (by rwa [finrank_subspace, finrank_subspace])
  let l : Sublattice Λ := ⟨_, _, hmem, linearIndependent_of_gramDet_ne_zero
    (abs_pos.1 (one_pos.trans_le (hI.one_le_abs_gramDet hT hmem hℤ)))⟩
  refine ⟨l, k, ?_, hdet B ▸ hB.gramDet_mul_le hind w.independent hk⟩
  rw [show l.rank = a.rank + w.rank from Fintype.card_sum, ← hr, ← hak]
  nlinarith

theorem exists_insert (hB : IsEuclidean B) {e : E} (he : e ∈ Λ) (h : e ∉ v.subspace) :
    ∃ w : Sublattice Λ, w.rank = 1 + v.rank ∧ gramDet B w.basis ≤ B e e * gramDet B v.basis := by
  obtain ⟨h₁, h₂⟩ := hB.gramDet_insert v.independent h
  exact ⟨⟨_, Sum.elim (fun _ : Unit => e) v.basis, Sum.rec (fun _ => he) v.mem,
    linearIndependent_of_gramDet_ne_zero h₁.ne'⟩, Fintype.card_sum, h₂⟩

theorem exists_discriminant (hB : IsEuclidean B) (hT : ∀ x y, T x y = T y x)
    (hTB : ∀ x, |T x x| ≤ B x x) (hI : IsIntegralOn T Λ) {K : ℝ}
    (hK : ∀ k : Sublattice Λ, gramDet B v.basis ≤ K * gramDet B k.basis) :
    ∃ (b : ℕ) (a : Sublattice Λ) (c : Matrix a.Label a.Label ℤ), 0 < b ∧ b ≤ K ∧
      ∀ x ∈ v.subspace, ∀ y ∈ v.subspace,
        b * T x y = ∑ i, ∑ j, c i j * (T x (a.basis i) * T (a.basis j) y) := by
  obtain ⟨a, k, -, hk, ha, hind, hspan, hdet⟩ := v.exists_adapted (T.orthogonal v.subspace)
  rw [← hspan] at hk ha ⊢
  replace hk : ∀ x ∈ k.subspace, ∀ y ∈ a.subspace ⊔ k.subspace, T y x = 0 := fun x hx => hk hx
  obtain ⟨G, hG, e, hTG⟩ := hI.exists_matrix a.mem fun c hc => ha c fun _ h => by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 h
    change T (y + z) _ = 0
    rw [BilinForm.add_left, hc y hy, zero_add, hT]
    exact hk z hz _ (mem_sup_left (sum_mem fun i _ => zsmul_mem (a.mem_subspace i) _))
  obtain ⟨c, hc⟩ : ∃ c, c * G = (G.det.natAbs : ℤ) • (1 : Matrix _ _ ℤ) :=
    ⟨G.det.sign • G.adjugate, by rw [Matrix.smul_mul, adjugate_mul, smul_smul, Int.sign_mul_self]⟩
  refine ⟨G.det.natAbs, a, c, Int.natAbs_pos.2 hG, ?_, fun x hx _ h => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, ← e]
    exact le_of_mul_le_mul_right ((hB.abs_gramDet_mul_le hT hTB hind hk).trans (hdet B ▸ hK k))
      (hB.gramDet_pos k.independent)
  generalize G.det.natAbs = b at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 h
  obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have hc' (i l) : ∑ j, (c i j : ℝ) * G j l = if i = l then (b : ℝ) else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ hc i l)
    rw [Matrix.smul_apply] at this
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [map_add, hk z hz x hx, hk z hz _ (mem_sup_left (a.mem_subspace _)), add_zero, map_sum,
    map_smul, hTG, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = ∑ l, (∑ j, (c i j : ℝ) * G j l) * (t l * T x (a.basis i)) := by simp [hc']
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Sublattice

theorem exists_finsupp {Γ κ : Type} [Fintype κ] (T : BilinForm ℝ E) {ρ : Γ → E} {a : κ → E}
    (ha : ∀ i, a i ∈ span ℤ (range ρ)) (c : Matrix κ κ ℤ) : ∃ d : Γ × Γ →₀ ℤ, ∀ x y,
      ∑ i, ∑ j, c i j * (T x (a i) * T (a j) y) =
        d.sum fun α k => k * T x (ρ α.1) * T (ρ α.2) y := by
  let F : E →ₗ[ℤ] E →ₗ[ℤ] E → E → ℝ := LinearMap.mk₂ ℤ (fun p q x y => T x p * T q y)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])
  have : ∑ i, ∑ j, c i j • F (a i) (a j) ∈ map₂ F (span ℤ (range ρ)) (span ℤ (range ρ)) :=
    sum_mem fun i _ => sum_mem fun j _ => zsmul_mem (apply_mem_map₂ F (ha i) (ha j)) _
  rw [map₂_span_span, image2_range, Finsupp.mem_span_range_iff_exists_finsupp] at this
  obtain ⟨d, hd⟩ := this
  exact ⟨d, fun x y => by simpa [F, Finsupp.sum, mul_assoc] using (congrFun₂ hd x y).symm⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
