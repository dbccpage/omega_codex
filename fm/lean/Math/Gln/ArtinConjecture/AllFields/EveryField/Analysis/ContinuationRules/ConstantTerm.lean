import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec Matrix ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble.L.Loc
open _root_.ArtinAllFields.EF.Op (tri rad levi radInt)
open scoped Classical
variable {p N M : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [NeZero M] {Λ Λ' L : Type} [CommRing Λ] [Algebra (Z2 p) Λ]
  [CommRing Λ'] [Algebra (Z2 p) Λ'] [Field L] {w : Fin N → ℤ} {w' : Fin M → ℤ} {x : GL (Fin N) K}

theorem comp_reference {j : Λ →+* Λ'} (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) : j ∘ ref (K := K) Λ w = ref Λ' w := by
  ext; simp only [Function.comp_apply, ref, apply_ite j, hj, _root_.map_zero]
theorem reference_eq_algebraMap : ref Λ w x = algebraMap _ Λ (ref (Z2 p) w x) := (congrFun (comp_reference (j := algebraMap (Z2 p) Λ) fun _ => rfl) x).symm
theorem ref_eq_zero_of_not_mem_iw (h : x ∉ An.iwahoriSubgroup₈ K N) : ref Λ w x = 0 := if_neg h
theorem support_reference_subset : (ref Λ w).support ⊆ Vec.cpt K N := fun _ n => (An.mem_iwahori_iff₆.1 (not_not.1 (mt ref_eq_zero_of_not_mem_iw n))).1
theorem inc_reference_eq_norm_highestWeightFunction (h : x ∈ An.iwahoriSubgroup₈ K N) : inc (ref (Z2 p) w x) = NormToPadicComplex (hwf (fun i => w i + i) x⁻¹.1) := by
  rw [ref, if_pos h, Algebra.algebraMap_self_apply, hwf, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [inc_cycPow (by rw [det_submatrix_eq_leadingMinor]; exact norm_leadingMinor_of_mem_iwahori (inv_mem h) _)]; simp only [Nat.cast_succ, add_assoc]

theorem det_tri (l) (m : Matrix (Fin N) (Fin M) L) : (tri l m).det = l.1.det * l.2.det := (det_reindex_self ..).trans (det_fromBlocks_zero₂₁ ..)
theorem tri_apply (l) (m : Matrix (Fin N) (Fin M) L) (i j) : tri l m i j = fromBlocks l.1 m 0 l.2 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

theorem hwf_append_tri {y : Matrix (Fin N) (Fin N) L} {z : Matrix (Fin M) (Fin M) L} (a : ∀ n, mn n y ≠ 0) (b : ∀ n, mn n z ≠ 0) :
    hwf (fun i => Fin.append w w' i + i) (tri (y, z) 0) = hwf (fun i => w i + i) y * (hwf (fun i => w' i + i) z * z.det ^ N) := by
  have e (n) : mn n (tri (y, z) 0) = mn (min n N) y * mn (n - N) z := by
    refine .trans (congrArg det ?_) (det_tri (_, _) 0)
    rw [← EF.Op.tri_one]
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [-EF.Op.tri_one, -fromBlocks_one, tri_apply, Nat.lt_sub_iff_add_lt']
  have d : z.det = ∏ i : Fin M, mn (i + 1) z / mn i z := by
    rw [Fin.prod_univ_eq_prod_range fun i => mn (i + 1) z / mn i z, Finset.prod_range_induction _ (mn · z) (by simp only [mn, Nat.not_lt_zero, if_false]; exact det_one) _ fun i _ => (mul_div_cancel₀ _ (b i)).symm]
    exact congrArg det (by ext; simp)
  rw [highestWeightFunction_eq_prod fun n => by rw [e]; exact mul_ne_zero (a _) (b _), highestWeightFunction_eq_prod a, highestWeightFunction_eq_prod b, d, Fin.prod_univ_add, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine congrArg₂ _ ?_ ?_ <;> refine Finset.prod_congr rfl fun i _ => ?_
  · have l : i.1 + 1 ≤ N := i.2
    simp only [e, Fin.append_left, Fin.val_castAdd, min_eq_left l, min_eq_left i.2.le, Nat.sub_eq_zero_of_le l, Nat.sub_eq_zero_of_le i.2.le, mul_div_mul_right _ _ (b 0)]
  · simp only [e, Fin.append_right, Fin.val_natAdd, add_assoc, min_eq_right (N.le_add_right _), Nat.add_sub_cancel_left, mul_div_mul_left _ _ (a N)]
    rw [← _root_.zpow_natCast, ← zpow_add₀ (div_ne_zero (b _) (b _))]; congr 1; omega

theorem blockTriangular_mem_iwahori_iff {g : GL (Fin (N + M)) K} (l : GL (Fin N) K × GL (Fin M) K) (y) (e : g.1 = tri (l.1.1, l.2.1) y) :
    g ∈ An.iwahoriSubgroup₈ K _ ↔ (l.1 ∈ An.iwahoriSubgroup₈ K N ∧ l.2 ∈ An.iwahoriSubgroup₈ K M) ∧ y ∈ radInt K N M := by
  have le {n} {x : Matrix (Fin n) (Fin n) K} (h : ∀ i j, ‖x i j‖ ≤ 1) : ‖x.det‖ ≤ 1 := by
    rw [det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    rw [norm_units_zsmul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _
  have no (i : Fin N) (j : ℕ) : ¬ N + j < i := by omega
  simp only [An.mem_iwahori_iff₆, Vec.cpt, radInt, Set.mem_setOf_eq, GeneralLinearGroup.val_det_apply, e, det_tri, norm_mul, Fin.forall_fin_add, tri_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, norm_zero, zero_le_one, zero_lt_one, implies_true, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, no, false_imp_iff, CompatibilityTheory.add_lt_add_iff_left,
    true_and, and_true, forall_and]
  refine ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e, f⟩ => ?_, fun ⟨⟨⟨⟨a, u⟩, e⟩, ⟨c, v⟩, f⟩, b⟩ => ⟨⟨⟨a, b, c⟩, by rw [u, v, one_mul]⟩, e, f⟩⟩
  have u := (le a).antisymm (d.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (le c)))
  exact ⟨⟨⟨⟨a, u⟩, e⟩, ⟨c, by rwa [u, one_mul] at d⟩, f⟩, b⟩

theorem radical_mem_iwahori_iff {m} : rad m ∈ An.iwahoriSubgroup₈ K _ ↔ m ∈ radInt K N M := (blockTriangular_mem_iwahori_iff 1 m rfl).trans (and_iff_right ⟨one_mem _, one_mem _⟩)

theorem radicalInvariant_reference (w : Fin (N + M) → ℤ) : EF.Op.RadInv (ref (K := K) Λ w) := fun m h g => by
  have u (i j) (l : j ≤ i) : (rad m)⁻¹.1 i j = (1 : Matrix _ _ K) i j := by
    change tri 1 (-m) i j = _
    rw [← EF.Op.tri_one, tri_apply, tri_apply]
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;>
      first | (simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at l; omega) | rfl
  have z {i j} (l : j < i) := (u i j l.le).trans (one_apply_ne l.ne')
  have (n) (l : n ≤ N + M) : ((rad m * g)⁻¹.1.submatrix (Fin.castLE l) (Fin.castLE l)).det = (g⁻¹.1.submatrix (Fin.castLE l) (Fin.castLE l)).det := by
    have : ((rad m)⁻¹.1.submatrix (Fin.castLE l) (Fin.castLE l)).det = 1 := by
      rw [det_of_upperTriangular]
      exacts [Finset.prod_eq_one fun i _ => (u _ _ le_rfl).trans (one_apply_eq _), fun i j h => z (Fin.strictMono_castLE l h)]
    rw [← mul_one (g⁻¹.1.submatrix _ _).det, ← this, ← det_mul, _root_.mul_inv_rev, Units.val_mul]
    refine congrArg det (Matrix.ext fun i j => ?_)
    simp only [submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _
      (fun k c => mul_eq_zero_of_right _ (z (Fin.lt_def.2 (j.2.trans_le (not_lt.1 fun h => c ⟨⟨k, h⟩, rfl⟩))))) fun _ => rfl).symm
  simp only [ref, this, mul_mem_cancel_left (radical_mem_iwahori_iff.2 h)]

theorem constantTerm_reference_append (l : GL (Fin N) K × GL (Fin M) K) : EF.Op.cterm (ref Λ (Fin.append w w')) l = ref Λ w l.1 * ref Λ w' l.2 := by
  rw [EF.Op.cterm, EF.Op.cosetSum]
  by_cases h : l.1 ∈ An.iwahoriSubgroup₈ K N ∧ l.2 ∈ An.iwahoriSubgroup₈ K M
  swap
  · rw [finsum_eq_zero_of_forall_eq_zero, smul_zero]
    · rcases not_and_or.1 h with h | h <;> simp [ref_eq_zero_of_not_mem_iw h]
    exact fun m => ref_eq_zero_of_not_mem_iw fun c => h ((blockTriangular_mem_iwahori_iff l _ ((EF.Op.tri_mul 1 _ m.out 0).trans (congrArg (tri · _) (one_mul _)))).1 c).1
  have hl : levi l ∈ An.iwahoriSubgroup₈ K _ := (blockTriangular_mem_iwahori_iff l 0 rfl).2 ⟨h, by simp [radInt]⟩
  have out (q : Matrix (Fin N) (Fin M) K ⧸ AddSubgroup.closure (radInt K N M)) : q.out ∈ radInt K N M ↔ q = 0 := by
    let H : AddSubgroup (Matrix (Fin N) (Fin M) K) := ⟨⟨⟨radInt K N M, fun a b i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a i j) (b i j))⟩,
      by simp [radInt]⟩, fun a i j => (norm_neg _).trans_le (a i j)⟩
    conv_rhs => rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq_zero_iff]
    exact (SetLike.ext_iff.1 H.closure_eq _).symm
  rw [finsum_eq_single _ 0 fun q n => ref_eq_zero_of_not_mem_iw (by rwa [mul_mem_cancel_right hl, radical_mem_iwahori_iff, out]), radicalInvariant_reference _ _ ((out 0).2 rfl)]
  simp only [reference_eq_algebraMap (Λ := Λ), Algebra.smul_def, ← _root_.map_mul]
  refine congrArg _ (inc_inj ?_)
  have c := inc_cycPow (z := l.2.1.det) (An.mem_iwahori_iff₆.1 h.2).1.2 1
  rw [cycPow, zpow_one] at c
  have ne {n} [NeZero n] {x} (h : x ∈ An.iwahoriSubgroup₈ K n) (k) : mn k x⁻¹.1 ≠ 0 := norm_ne_zero_iff.1 ((norm_leadingMinor_of_mem_iwahori (inv_mem h) k).trans_ne one_ne_zero)
  have one : NormToPadicComplex l.2.1.det ^ N * NormToPadicComplex l.2⁻¹.1.det ^ N = 1 := by rw [← mul_pow, ← _root_.map_mul, ← det_mul, l.2.mul_inv]; simp
  simp only [_root_.map_mul, _root_.map_pow, c, inc_reference_eq_norm_highestWeightFunction hl, inc_reference_eq_norm_highestWeightFunction h.1, inc_reference_eq_norm_highestWeightFunction h.2, show (levi l)⁻¹.1 = tri (l.1⁻¹.1, l.2⁻¹.1) 0 from rfl, hwf_append_tri (ne h.1) (ne h.2)]
  rw [mul_left_comm, mul_left_comm (_ ^ N), one, mul_one]

open ArtinSoluble.L.Loc.LocalModelProperties in
theorem exists_under_doms_ref (F : Model 𝔈 K) (s) (anti : StrictAnti w) {b : ℤ} (hb : ∀ i, 1 ≤ w i + b) :
    ∃ h c, Under (doms N K s h) c fun x => (algHom (fun _ => b) x.det : ℂ_[p])⁻¹ • inc (ref (Z2 p) w x) := by
  obtain ⟨𝒱, rfl⟩ := Weight.exists_wt (NeZero.pos N) w anti
  have dm {n} (S : Subring (GL (Fin N) K → K)) (y : GL (Fin N) K → Matrix (Fin n) (Fin n) K) (h : ∀ i j, (y · i j) ∈ S) : (fun x => (y x).det) ∈ S := by
    convert sum_mem (t := .univ) fun (σ : Equiv.Perm (Fin n)) _ => mul_mem (intCast_mem S σ.sign) (prod_mem (t := .univ) fun i _ => h (σ i) i) using 1
    funext x; simp [det_apply']
  obtain ⟨H, D, eq, hom, mem⟩ : ∃ (H : Matrix (Fin N) (Fin N) K → K) (D : ℕ), (∀ y : GL (Fin N) K, hwf (fun i => 𝒱.wt i + i) y.1 = y.det.1 ^ (𝒱.low + N - 1) * H y) ∧
      (∀ (c : K) y, H (c • y) = c ^ D * H y) ∧ ∀ (S : Subring (GL (Fin N) K → K)) (y : GL (Fin N) K → Matrix _ _ K), (∀ i j, (y · i j) ∈ S) → (fun x => H (y x)) ∈ S := by
    obtain ⟨e, h⟩ : ∃ e : Fin N → ℕ, ∀ (y : GL (Fin N) K) (c : ℤ), hwf (fun i => 𝒱.hw i + c) y.1 =
      y.det.1 ^ c * ∏ i : Fin N, (y.1.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ e i := ⟨_, hwf_eq_det_pow_mul_prod_minors 𝒱⟩
    refine ⟨fun y => ∏ i : Fin N, (y.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ e i, ∑ i, (i.1 + 1) * e i,
      fun y => .trans (congrArg (hwf · _) (funext fun i => by have := 𝒱.highestWeightEq i; omega)) (h y _), fun c y => ?_, fun S y h => ?_⟩
    · simp [submatrix_smul, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    · convert prod_mem (t := .univ) fun (i : Fin N) _ => pow_mem (dm S (fun x => (y x).submatrix (Fin.castLE i.2) (Fin.castLE i.2)) fun _ _ => h _ _) (e i) using 1
      funext x; simp
  let S (σ : Emb p K) (v : GL (Fin N) K → F.Idx N → ℂ_[p]) := (Pi.ringHom fun x => MvPolynomial.eval (v x)).range.comap ((embIn ℂ_[p] σ).compLeft _)
  have mov (a : Fin F.a) : ∃ g : MvPolynomial (F.Idx N) ℂ_[p], ∀ x : GL (Fin N) K,
      g.eval (fun i => embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2)) = embIn ℂ_[p] (F.emb (!s, a)) (H x.1.adjugate) := by
    refine Exists.imp (fun _ e => congrFun e) (mem (S (F.emb (!s, a)) fun x i => embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2)) (·.1.adjugate) fun i j => ?_)
    simp only [adjugate_apply]
    refine dm _ _ fun k l => ?_
    simp only [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _, ⟨.X (a, k, l), funext fun x => MvPolynomial.eval_X _⟩]
  have rig (a : Fin F.a) : ∃ g : MvPolynomial (F.Idx N) ℂ_[p], ∀ x : GL (Fin N) K,
      g.eval (fun i => embIn ℂ_[p] (F.emb (s, i.1)) (x⁻¹ i.2.2 i.2.1)) = embIn ℂ_[p] (F.emb (s, a)) (H x⁻¹.1) :=
    Exists.imp (fun _ e => congrFun e) (mem (S (F.emb (s, a)) fun x i => embIn ℂ_[p] (F.emb (s, i.1)) (x⁻¹ i.2.2 i.2.1)) (·⁻¹.1)
      fun i j => ⟨.X (a, j, i), funext fun x => MvPolynomial.eval_X _⟩)
  choose g hg using mov; choose Q hQ using rig
  have cc : IsCc fun x => if x ∈ An.iwahoriSubgroup₈ K N then (1 : ℂ_[p]) else 0 := ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases m : x ∈ An.iwahoriSubgroup₈ K N
    · filter_upwards [An.isOpen_iwahori₇.mem_nhds m] with y (k : y ∈ An.iwahoriSubgroup₈ K N); simp [m, k]
    · filter_upwards [An.isCompact_iwahori₅.isClosed.compl_mem_nhds m] with y (k : y ∉ An.iwahoriSubgroup₈ K N); simp [m, k], .intro An.isCompact_iwahori₅ fun _ n => if_neg n⟩
  obtain ⟨i, low⟩ := 𝒱.isLeast.1
  have pos : 0 ≤ b + (𝒱.low + N - 1) - N := by have := hb i; omega
  generalize 𝒱.low + N - 1 = t at eq pos
  obtain ⟨h, c, u⟩ := MeasureScalarRules.under_twist (s := s) (b := 0) (f := cfn F s (ext0 fun x : GL (Fin N) K => if x ∈ An.iwahoriSubgroup₈ K N then 1 else 0) (∏ a, g a) (∏ a, Q a))
    (fun x n => (An.mem_iwahori_iff₆.1 (by_contra fun c => n (by simp [cfn, extendByZeroFromUnits_val, c]))).1) (by simpa [algHom_apply] using exists_under_doms_cfn F s (isCc_extendByZeroFromUnits cc) (∏ a, g a) (∏ a, Q a))
    (isAlg_algHom fun σ => if σ ∈ cmType K s then b + t - N else b + t + D).1 fun σ m => by simpa only [(isAlg_algHom _).2, if_pos m] using pos
  refine ⟨h, c, (congrArg _ (funext fun x => ?_)).mp u⟩
  by_cases m : x ∈ An.iwahoriSubgroup₈ K N
  swap; · simp [cfn, extendByZeroFromUnits_val, ref_eq_zero_of_not_mem_iw m, m]
  have adj : x.1.adjugate = x.det.1 • x⁻¹.1 := by rw [← x.mul_inv_cancel_right x.1.adjugate, adjugate_mul, smul_one_mul]; rfl
  have sp (f : Emb p K → ℂ_[p]) : ∏ σ, f σ = ∏ a : Fin F.a, f (F.emb (s, a)) * f (F.emb (!s, a)) := by
    rw [← F.emb.prod_comp, Fintype.prod_prod_type_right]; cases s <;> simp [mul_comm]
  have y (a) : F.emb (s, a) ∈ cmType K s ∧ F.emb (!s, a) ∉ cmType K s := by simp [cmType, F.side_emb]
  simp only [cfn, extendByZeroFromUnits_val, if_pos m, map_prod, hg, hQ, adj, hom, inc_reference_eq_norm_highestWeightFunction m, eq, algHom_apply, Nm_eq_prod_embIn, ← Fintype.prod_ite_mem (cmType K s), sp, y, if_true, if_false,
    smul_eq_mul, one_mul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have ne (σ) : embIn ℂ_[p] σ x.det.1 ≠ 0 := (map_ne_zero _).2 x.det.ne_zero
  simp only [_root_.map_mul, _root_.map_pow, map_zpow₀, map_inv, map_units_inv, zpow_sub₀ (ne _), zpow_add₀ (ne _), _root_.zpow_natCast, _root_.inv_zpow]
  have := ne (F.emb (s, a)); have := ne (F.emb (!s, a))
  field_simp

end ArtinAllFields.EF.An.ContinuationRules
