import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

namespace ApartmentLocalization
theorem diag_val (t : ι → Fˣ) : (diag t).val = Matrix.diagonal fun i => (t i : F) := rfl
theorem perm_val (w : Equiv.Perm ι) (i j : ι) : (perm w : GL ι F).val i j = if i = w j then 1 else 0 := rfl
theorem mem_units {u : Fˣ} : u ∈ units F ↔ ‖(u : F)‖ = 1 := Iff.rfl

theorem diag_perm (t : ι → Fˣ) (w : Equiv.Perm ι) : diag t * perm w = perm w * diag (t ∘ w) := by
  ext i j
  simp only [Units.val_mul, diag_val, Matrix.diagonal_mul, Matrix.mul_diagonal, perm_val]
  split_ifs with h <;> simp [h]

theorem perm_diag (t : ι → Fˣ) (w : Equiv.Perm ι) : perm w * diag t = diag (t ∘ w.symm) * perm w := by
  rw [diag_perm]; simp [Function.comp_assoc]

theorem mono_diag (t : ι → Fˣ) : diag t ∈ monomials ι F := ⟨t, 1, by simp⟩
theorem mono_perm (w : Equiv.Perm ι) : perm w ∈ monomials ι F := ⟨1, w, by simp⟩
theorem mono_one : 1 ∈ monomials ι F := ⟨1, 1, by simp⟩
theorem mono_mul {m m' : GL ι F} (h : m ∈ monomials ι F) (h' : m' ∈ monomials ι F) : m * m' ∈ monomials ι F := by
  obtain ⟨t, w, rfl⟩ := h
  obtain ⟨t', w', rfl⟩ := h'
  refine ⟨t * t' ∘ w.symm, w * w', ?_⟩
  rw [mul_assoc, ← mul_assoc (perm w), perm_diag]; simp only [map_mul, mul_assoc]

theorem diag_mem_iwahori {t : ι → Fˣ} (h : ∀ i, t i ∈ U) (hU : IsTame U) : diag t ∈ iwahoriSubgroupWithDiagonal ι U := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => by simp [diag_val, hij.ne'], fun i => ⟨t i, h i, by simp [diag_val]⟩⟩
  rw [diag_val, Matrix.diagonal_apply]
  split_ifs <;> simp [hU.norm_eq _ (h i)]

theorem diag_smul (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : iwahoriSubgroupWithDiagonal ι U ≤ J) {t : ι → Fˣ} (h : ∀ i, t i ∈ U) {m : GL ι F}
    (hm : m ∈ monomials ι F) : diag t • (m : GL ι F ⧸ J) = m := by
  obtain ⟨s, w, rfl⟩ := hm
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc, ← map_mul, mul_comm t, map_mul, mul_assoc, diag_perm t, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ (hJ (diag_mem_iwahori (fun i => h _) hU))

theorem norm_sub_one {z : F} {n : ℕ} (hn : ‖(n : F)‖ = 1) (hz : z ^ n = 1) (h : ‖z‖ = 1) (h1 : z ≠ 1) : ‖z - 1‖ = 1 := by
  have le : ‖z - 1‖ ≤ 1 := by simpa [h, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max z (-1)
  have h0 : ∑ i ∈ Finset.range n, z ^ i = 0 := by rw [geom_sum_eq h1, hz]; simp
  have : ‖∑ i ∈ Finset.range n, (z ^ i - 1)‖ ≤ ‖z - 1‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by simp [h])
  exact le.antisymm (by simpa [h0, hn] using this)

theorem le_of_level (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) : iwahoriSubgroupWithDiagonal ι U ≤ J := by
  rcases hJ with rfl | rfl
  exacts [le_rfl, iwahori_le_maxCompact hU]
end ApartmentLocalization

theorem finsum_eq_apartment (hU : IsDeep Λ U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) (f : GL ι F ⧸ J → Λ)
    (fin : (Function.support f).Finite) (inv : ∀ t : ι → Fˣ, (∀ i, t i ∈ U) → ∀ x, f (diag t • x) = f x) :
    ∑ᶠ x, f x = ∑ᶠ x ∈ (QuotientGroup.mk '' monomials ι F : Set (GL ι F ⧸ J)), f x := by
  obtain ⟨n, hn, hΛ, ζ, hζ, prim⟩ := hU.root
  have tame := hU.toIsTame
  rcases subsingleton_or_nontrivial Λ with _ | _
  · exact Subsingleton.elim _ _
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have n1 : n ≠ 1 := by rintro rfl; simp at hΛ
  have card : Nat.card (Subgroup.zpowers ζ) = n := by rw [Nat.card_zpowers, ← prim.eq_orderOf]
  have : Finite (Subgroup.zpowers ζ) := Nat.finite_of_card_ne_zero (card ▸ n0)
  have memU (z : Subgroup.zpowers ζ) : z.1 ∈ U := Subgroup.zpowers_le.2 hζ z.2
  have far (z : Subgroup.zpowers ζ) (h : z ≠ 1) : ‖(z.1 : F) - 1‖ = 1 := by
    have e : z ^ n = 1 := card ▸ pow_card_eq_one'
    refine ApartmentLocalization.norm_sub_one hn ?_ (tame.norm_eq _ (memU z)) (by simpa using h)
    simpa using congrArg (fun z : Subgroup.zpowers ζ => (z.1 : F)) e
  have h1 : ‖(ζ : F) - 1‖ = 1 := far ⟨ζ, Subgroup.mem_zpowers ζ⟩ (by simpa using prim.ne_one (by omega))
  have sing {u : Fˣ} (hu : u ∈ U) (i j : ι) : (Pi.mulSingle i u : ι → Fˣ) j ∈ U := by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hu, one_mem _]
  have comm (s t : ι → Fˣ) (x : GL ι F ⧸ J) : diag s • diag t • x = diag t • x ↔ diag s • x = x := by
    rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, smul_left_cancel_iff]
  have key (I : Finset ι) : ∑ᶠ x, f x = ∑ x ∈ fin.toFinset with ∀ i ∈ I, diag (Pi.mulSingle i ζ) • x = x, f x := by
    induction I using Finset.induction_on with
    | empty => simpa using finsum_eq_sum f fin
    | insert i I _ ih =>
      rw [ih, ← Finset.sum_filter_not_add_sum_filter _ fun x => diag (Pi.mulSingle i ζ) • x = x,
        ApartmentLocalization.sum_eq_zero_of_free (diag.comp ((MonoidHom.mulSingle (fun _ : ι => Fˣ) i).comp (Subgroup.zpowers ζ).subtype))
          (by rw [card, hΛ]), zero_add]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_filter, Finset.forall_mem_insert]; tauto
      · intro z x
        change _ → diag (Pi.mulSingle i z.1) • x ∈ _
        simp only [Finset.mem_filter, comm, Set.Finite.mem_toFinset, Function.mem_support, inv _ (sing (memU z) i)]
        exact id
      · intro z x hx e
        by_contra hz
        exact (Finset.mem_filter.1 hx).2 (fixed_of_fixed tame hJ hζ (far z hz) e)
      · exact fun z => inv _ (sing (memU z) i)
  rw [key Finset.univ, finsum_mem_eq_sum_filter f _ fin]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, forall_true_left]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := mem_apartment tame hJ hζ h1 h
    exact ⟨m, hm, e.symm⟩
  · rintro ⟨m, hm, rfl⟩ i
    exact ApartmentLocalization.diag_smul tame (ApartmentLocalization.le_of_level tame hJ) (sing hζ i) hm

namespace ApartmentLocalization
variable {J J' : Subgroup (GL ι F)}

variable (Λ U J) in
def null : Submodule Λ (GL ι F ⧸ J →₀ Λ) where
  carrier := {f | (∀ t : ι → Fˣ, (∀ i, t i ∈ U) → ∀ x, f (diag t • x) = f x) ∧ ∀ m ∈ monomials ι F, f m = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun t h x => by simp [a.1 t h, b.1 t h], fun m h => by simp [a.2 m h, b.2 m h]⟩
  smul_mem' c f a := ⟨fun t h x => by simp [a.1 t h], fun m h => by simp [a.2 m h]⟩

theorem Eqv.congr (hU : IsDeep Λ U) (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) (hJ' : iwahoriSubgroupWithDiagonal ι U ≤ J')
    {T : (GL ι F ⧸ J →₀ Λ) →ₗ[Λ] GL ι F ⧸ J' →₀ Λ} (hT : Eqv T) {f f' : GL ι F ⧸ J →₀ Λ} (h : f ≡ f' [SMOD null Λ U J]) :
    T f ≡ T f' [SMOD null Λ U J'] := by
  rw [SModEq.sub_mem] at h ⊢
  rw [← map_sub]
  generalize f - f' = v at h
  refine ⟨fun t ht => hT.inv (h.1 t ht), fun m hm => ?_⟩
  have sub : (Function.support fun x => v x * T (Finsupp.single x 1) m) ⊆ v.support := fun x hx =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hx)
  have : T v m = ∑ᶠ x, v x * T (Finsupp.single x 1) m := by
    rw [finsum_eq_sum_of_support_subset _ sub]
    conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, map_smul]; rfl
  rw [this, finsum_eq_apartment hU hJ _ (v.support.finite_toSet.subset sub)]
  · refine finsum_mem_of_eqOn_zero ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [h.2 x hx]
  · intro t ht x
    rw [h.1 t ht, ← hT.single (diag t) x, diag_smul hU.toIsTame hJ' ht hm]

theorem Eqv.ext (hU : IsTame U) (hJ : iwahoriSubgroupWithDiagonal ι U ≤ J) (hJ' : iwahoriSubgroupWithDiagonal ι U ≤ J') {T T' : (GL ι F ⧸ J →₀ Λ) →ₗ[Λ] GL ι F ⧸ J' →₀ Λ}
    (hT : Eqv T) (hT' : Eqv T')
    (h : T (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ J) 1) ≡ T' (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ J) 1) [SMOD null Λ U J']) :
    T = T' := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  induction x using QuotientGroup.induction_on with | H x =>
  induction z using QuotientGroup.induction_on with | H z =>
  obtain ⟨a, ha, m, hm, b, hb, e⟩ := bruhat hU (x⁻¹ * z)
  have e1 : (x : GL ι F ⧸ J) = (x * a) • ((1 : GL ι F) : GL ι F ⧸ J) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.mk_mul_of_mem _ (hJ ha)]
  have e2 : (z : GL ι F ⧸ J') = (x * a) • (m : GL ι F ⧸ J') := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_eq_iff_eq_mul.1 e, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (hJ' hb),
      mul_assoc]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [e1, e2, hT.single, hT'.single]
  exact sub_eq_zero.1 ((SModEq.sub_mem.1 h).2 m hm)

theorem hecke_single_smodEq_sum_monomial (hU : IsTame U) (hJ : iwahoriSubgroupWithDiagonal ι U ≤ J) (hK : J ≤ maxCompact ι F) (hJ' : iwahoriSubgroupWithDiagonal ι U ≤ J') {g x : GL ι F}
    (hx : x ∈ monomials ι F) {α : Type} (s : Finset α) (r : α → GL ι F) (hr : ∀ k, r k ∈ monomials ι F)
    (mem : ∀ k ∈ s, ∃ a ∈ J, ∃ b ∈ J', r k = a * g * b) (inj : ∀ k l, (r k)⁻¹ * r l ∈ J' → k = l)
    (surj : ∀ m ∈ monomials ι F, ∀ a ∈ J, ∀ b ∈ J', m = a * g * b → ∃ k ∈ s, (r k)⁻¹ * m ∈ J') :
    hk Λ J J' g (Finsupp.single (x : GL ι F ⧸ J) 1) ≡ ∑ k ∈ s, Finsupp.single ((x * r k : GL ι F) : GL ι F ⧸ J') 1
      [SMOD null Λ U J'] := by
  refine SModEq.sub_mem.2 ⟨fun t ht y => ?_, fun m hm => ?_⟩
  · simp only [Finsupp.sub_apply, Finset.sum_apply']
    rw [← (hecke_equivariant J J' g).single (diag t) x y, diag_smul hU hJ ht hx]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← diag_smul hU hJ' ht (mono_mul hx (hr k))]
    exact Finsupp.single_apply_left (MulAction.injective (diag t)) _ _ _
  have hm' : x⁻¹ * m ∈ monomials ι F := by
    obtain ⟨t, w, rfl⟩ := hx
    rw [mul_inv_rev, ← map_inv, ← map_inv]
    exact mono_mul (mono_mul (mono_perm _) (mono_diag _)) hm
  rw [Finsupp.sub_apply, Finset.sum_apply', hecke_single_one_apply (finite_orbit hU hK hJ' _), sub_eq_zero]
  simp only [Finsupp.single_apply, QuotientGroup.eq, mul_inv_rev, mul_assoc _ x⁻¹]
  generalize x⁻¹ * m = m at hm'
  split_ifs with h
  · obtain ⟨a, ha, b, hb, e⟩ := h
    obtain ⟨k, hs, h⟩ := surj m hm' a ha b hb e
    rw [Finset.sum_eq_single_of_mem k hs, if_pos h]
    exact fun l _ hl => if_neg fun h' => hl (inj _ _ (by simpa [mul_assoc] using mul_mem h' (inv_mem h)))
  · refine (Finset.sum_eq_zero fun k hs => if_neg fun h' => h ?_).symm
    obtain ⟨a, ha, b, hb, e⟩ := mem k hs
    exact ⟨a, ha, _, mul_mem hb h', by rw [← mul_assoc, ← e, mul_inv_cancel_left]⟩

theorem hecke_iwahori_single_smodEq (hU : IsTame U) {m x : GL ι F} (hm : m ∈ monomials ι F) (hx : x ∈ monomials ι F) :
    hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) m (Finsupp.single (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1) ≡ Finsupp.single ((x * m : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1
      [SMOD null Λ U (iwahoriSubgroupWithDiagonal ι U)] := by
  have := hecke_single_smodEq_sum_monomial (Λ := Λ) (g := m) hU le_rfl (iwahori_le_maxCompact hU) le_rfl hx {()} (fun _ => m) (fun _ => hm)
    (fun _ _ => ⟨1, one_mem _, 1, one_mem _, by simp⟩) (fun _ _ _ => rfl) fun m' hm' a ha b hb e => by
      obtain ⟨t, ht, e'⟩ := monomial_unique hU ha (.inl (inv_mem hb)) hm hm' (by rw [e]; group)
      exact ⟨(), by simp, by simpa [e'] using diag_mem_iwahori ht hU⟩
  rwa [Finset.sum_singleton] at this

theorem perm_mem (w : Equiv.Perm ι) : perm w ∈ maxCompact ι F := by
  refine Subgroup.subset_closure fun i j => ?_
  rw [← map_inv, perm_val, perm_val]
  split_ifs <;> simp

theorem diag_mem {t : ι → Fˣ} : diag t ∈ maxCompact ι F ↔ ∀ i, ‖(t i : F)‖ = 1 := by
  rw [mem_maxCompact, ← map_inv]
  simp only [diag_val, Matrix.diagonal_apply]
  refine ⟨fun h i => ?_, fun h i j => by split_ifs <;> simp [h]⟩
  have h : ‖(t i : F)‖ ≤ 1 ∧ ‖(t i : F)‖⁻¹ ≤ 1 := by simpa using h i i
  exact h.1.antisymm ((inv_le_one₀ (by simp)).1 h.2)

theorem eq_one_of_perm_mem (hU : IsTame U) {w : Equiv.Perm ι} (h : perm w ∈ iwahoriSubgroupWithDiagonal ι U) : w = 1 := by
  ext i
  obtain ⟨u, _, e⟩ := ((mem_iwahori_iff₇ hU).1 h).2.2 i
  by_contra hi
  rw [perm_val, if_neg fun h => hi h.symm] at e
  exact u.ne_zero e.symm

theorem exists_perm (hU : IsTame (units F)) {m : GL ι F} (hm : m ∈ monomials ι F) (h : m ∈ maxCompact ι F) :
    ∃ w, (perm w)⁻¹ * m ∈ iwahoriSubgroupWithDiagonal ι (units F) := by
  obtain ⟨t, w, rfl⟩ := hm
  refine ⟨w, ?_⟩
  rw [diag_perm, inv_mul_cancel_left]
  exact diag_mem_iwahori (fun i => diag_mem.1 ((mul_mem_cancel_right (perm_mem w)).1 h) _) hU

theorem up_congr (hU : IsTame (units F)) {x : GL ι F} (hx : x ∈ monomials ι F) :
    up Λ (units F) (Finsupp.single (x : GL ι F ⧸ maxCompact ι F) 1) ≡
      ∑ w : Equiv.Perm ι, Finsupp.single ((x * perm w : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)) 1 [SMOD null Λ (units F) _] := by
  refine hecke_single_smodEq_sum_monomial hU (iwahori_le_maxCompact hU) le_rfl le_rfl hx _ _ mono_perm (fun w _ => ⟨_, perm_mem w, 1, one_mem _, by simp⟩)
    (fun v w h => inv_mul_eq_one.1 (eq_one_of_perm_mem hU (by simpa using h))) fun m hm a ha b hb e => ?_
  simpa using exists_perm hU hm (e ▸ mul_mem (mul_mem ha (one_mem _)) (iwahori_le_maxCompact hU hb))

theorem norm_det {g : GL ι F} (h : g ∈ maxCompact ι F) : ‖g.val.det‖ = 1 := by
  have le {g : GL ι F} (h : g ∈ maxCompact ι F) : ‖g.val.det‖ ≤ 1 := by
    rw [Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun w _ => ?_
    rw [norm_units_zsmul, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (mem_maxCompact.1 h _ _).1
  have : ‖g.val.det‖ * ‖g⁻¹.val.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv]; simp
  exact (le h).antisymm (this ▸ mul_le_of_le_one_right (norm_nonneg _) (le (inv_mem h)))

theorem norm_le_of_eq {a b : GL ι F} (ha : a ∈ maxCompact ι F) (hb : b ∈ maxCompact ι F) {s t : ι → Fˣ}
    (e : diag t = a * diag s * b) {c : ℝ} (hs : ∀ i, ‖(s i : F)‖ ≤ c) (i : ι) : ‖(t i : F)‖ ≤ c := by
  have := congrArg (fun g : GL ι F => g.val i i) e
  simp only [Units.val_mul, diag_val, Matrix.diagonal_apply_eq] at this
  rw [this, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hs i)) fun j _ => ?_
  rw [Matrix.mul_diagonal, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (mem_maxCompact.1 hb _ _).1).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (mem_maxCompact.1 ha _ _).1).trans (hs j))

theorem perm_onSet (ϖ : Fˣ) (I : Finset ι) (w : Equiv.Perm ι) :
    perm w * diag (onSet ϖ I) = diag (onSet ϖ (I.map w.toEmbedding)) * perm w := by
  rw [perm_diag]
  congr 2
  funext i
  simp [onSet]

theorem hecke_maxCompact_single_smodEq_sum (hU : IsTame U) {ϖ : Fˣ} (hϖ : IsUniformizer ϖ) (I : Finset ι) {x : GL ι F} (hx : x ∈ monomials ι F) :
    hk Λ (maxCompact ι F) (maxCompact ι F) (diag (onSet ϖ I)) (Finsupp.single (x : GL ι F ⧸ maxCompact ι F) 1) ≡
      ∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card,
        Finsupp.single ((x * diag (onSet ϖ I') : GL ι F) : GL ι F ⧸ maxCompact ι F) 1 [SMOD null Λ U _] := by
  have pos (u : Fˣ) : 0 < ‖(u : F)‖ := by simp
  have quo (s t : ι → Fˣ) : (diag s)⁻¹ * diag t ∈ maxCompact ι F ↔ ∀ i, ‖(s i : F)‖ = ‖(t i : F)‖ := by
    rw [← map_inv, ← map_mul, diag_mem]
    simp [inv_mul_eq_one₀]
  have nrm (I : Finset ι) (i : ι) : ‖(onSet ϖ I i : F)‖ = if i ∈ I then ‖(ϖ : F)‖ else 1 := by
    unfold onSet; split_ifs <;> simp
  refine hecke_single_smodEq_sum_monomial hU (iwahori_le_maxCompact hU) le_rfl (iwahori_le_maxCompact hU) hx _ _ (fun _ => mono_diag _) (fun I' h => ?_) (fun I₁ I₂ h => ?_) ?_
  · obtain ⟨w, rfl⟩ := Equiv.Perm.exists_map_finset_eq I I' (Finset.mem_powersetCard.1 h).2.symm
    exact ⟨_, perm_mem w, _, inv_mem (perm_mem w), by rw [perm_onSet, mul_inv_cancel_right]⟩
  · ext i
    have := (quo _ _).1 h i
    rw [nrm, nrm] at this
    have := hϖ.1
    grind
  rintro _ ⟨t, w, rfl⟩ a ha b hb e
  have hb' := mul_mem hb (inv_mem (perm_mem w))
  have e : diag t = a * diag (onSet ϖ I) * (b * (perm w)⁻¹) := by rw [← mul_assoc, ← e, mul_inv_cancel_right]
  generalize b * (perm w)⁻¹ = b at hb' e
  have le := norm_le_of_eq ha hb' e (c := 1) fun i => by rw [nrm]; split_ifs; exacts [hϖ.1.le, le_rfl]
  have ge := norm_le_of_eq (inv_mem hb') (inv_mem ha) (t := t⁻¹) (s := (onSet ϖ I)⁻¹) (c := ‖(ϖ : F)‖⁻¹)
    (by rw [map_inv, map_inv, e]; group) fun i => by
      rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_le_inv₀ (pos _) (pos _), nrm]
      split_ifs; exacts [le_rfl, hϖ.1.le]
  have ht (i : ι) : ‖(onSet ϖ {i | ‖(t i : F)‖ < 1} i : F)‖ = ‖(t i : F)‖ := by
    have ge := ge i
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_le_inv₀ (pos _) (pos _)] at ge
    simp only [nrm, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    exacts [ge.antisymm (hϖ.2 _ h), (not_lt.1 h).antisymm (le i)]
  generalize ({i | ‖(t i : F)‖ < 1} : Finset ι) = I' at ht
  refine ⟨I', Finset.mem_powersetCard_univ.2 ?_, by rw [← mul_assoc]; exact mul_mem ((quo _ _).2 ht) (perm_mem w)⟩
  have := congrArg (fun g : GL ι F => ‖g.val.det‖) e
  simp only [Units.val_mul, Matrix.det_mul, norm_mul, norm_det ha, norm_det hb', diag_val, Matrix.det_diagonal, norm_prod, ← ht, nrm,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, one_mul, mul_one] at this
  exact pow_right_injective₀ (pos ϖ) hϖ.1.ne this
end ApartmentLocalization
end ArtinAllFields.Loc
