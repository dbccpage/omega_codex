import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CycleProductMinors.CompoundMatrices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CycleProductMinors
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def cy {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (φ : R →+* R) : ℕ → Matrix ι ι R
  | 0 => 1
  | k + 1 => A * (cy A φ k).map φ

theorem red_tensorAinfFrobenius (ψ : SpecialFibreComponents E) (r : IntegersTensorAinf E) :
    PadicHodge.red ψ (ThetaMeasures.Left.tensorAinfFrobenius E r) = frobenius (Fl p) p (PadicHodge.red (frobeniusInvComponent ψ) r) := by
  rw [frobenius_def]; exact PadicHodge.O.red_φ ψ r

theorem red_tensorAinfValueAtZero (ψ : SpecialFibreComponents E) (r : IntegersTensorAinf E) : PadicHodge.red ψ (ThetaMeasures.Left.tensorAinfValueAtZero E r) = pi0 p (PadicHodge.red ψ r) := PadicHodge.O.red_π ψ r

theorem red_cycleProduct {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (IntegersTensorAinf E)) (m : ℕ) (ψ : SpecialFibreComponents E) :
    (cy A (ThetaMeasures.Left.tensorAinfFrobenius E) m).map (PadicHodge.red ψ) = ((List.range m).map fun k =>
      (A.map (PadicHodge.red (frobeniusInvComponent^[k] ψ))).map ((frobenius (Fl p) p)^[k])).prod := by
  induction m generalizing ψ with
  | zero => simp [cy]
  | succ m ih =>
    rw [cy, Matrix.map_mul, List.range_succ_eq_map, List.map_cons, List.prod_cons, Matrix.map_map]
    congr 1
    rw [show ((PadicHodge.red ψ) ∘ (ThetaMeasures.Left.tensorAinfFrobenius E)) = (frobenius (Fl p) p) ∘ (PadicHodge.red (frobeniusInvComponent ψ)) from
      funext (red_tensorAinfFrobenius ψ), ← Matrix.map_map, ih (frobeniusInvComponent ψ)]
    have := map_list_prod (RingHom.mapMatrix (m := ι) (frobenius (Fl p) p))
      ((List.range m).map fun k => (A.map (PadicHodge.red (frobeniusInvComponent^[k] (frobeniusInvComponent ψ)))).map ((frobenius (Fl p) p)^[k]))
    rw [RingHom.mapMatrix_apply] at this
    rw [this, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [Function.comp_def, Function.iterate_succ_apply, Matrix.map_map, ← Function.iterate_succ_apply' (frobenius (Fl p) p)]

theorem cycleProduct_smul {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (a : R) (φ : R →+* R) (m : ℕ) :
    cy (a • A) φ m = (∏ k ∈ Finset.range m, φ^[k] a) • cy A φ m := by
  induction m with
  | zero => simp [cy]
  | succ m ih =>
    rw [cy, ih, cy, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.prod_range_succ']
    simp [map_prod, Function.iterate_succ_apply', mul_comm]

theorem compound_cyc_eq_cy_compound {R : Type} [CommRing R] {n i : ℕ} (A : Matrix (Fin n) (Fin n) R) (φ : R →+* R) (m : ℕ) :
    mi i (ThetaMeasures.Left.cyc A φ m) = cy (mi i A) φ m := by
  induction m with
  | zero => exact compound_one₂
  | succ m ih => rw [ThetaMeasures.Left.cyc, compoundMatrix_mul, compound_map₂, ih, cy]

theorem sLeast_anti {n i : ℕ} (hi : i ≤ n) (v : Fin n → ℕ) (hv : Antitone v) :
    sLeast i v = ∑ l ∈ Finset.univ.filter (fun l : Fin n => n - i ≤ l.val), v l := by
  have hs : ((List.ofFn v).mergeSort fun a b => decide (a ≤ b)) = (List.ofFn v).reverse := by
    apply List.Perm.eq_of_pairwise (le := fun a b : ℕ => a ≤ b) (fun a b _ _ h h' => le_antisymm h h')
    · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total a b) (List.ofFn v)
    · rw [List.pairwise_reverse, List.pairwise_ofFn]
      exact fun a b h => hv h.le
    · exact (List.mergeSort_perm _ _).trans (List.reverse_perm _).symm
  rw [sLeast, hs, List.take_reverse, List.sum_reverse, List.length_ofFn]
  have h2 := List.sum_take_add_sum_drop (List.ofFn v) (n - i)
  rw [List.sum_take_ofFn, List.sum_ofFn] at h2
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => l.val < n - i) v
  simp only [not_lt] at h3
  omega

theorem sLeast_lam {𝒦 : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] {n i N : ℕ} (hi : i ≤ n) (st : Fin N → SgK 𝒦 E × ℕ)
    (τ : SgK 𝒦 E) : sLeast i (lamOfK n st τ) = ∑ j ∈ Finset.univ.filter (fun j => (st j).1 = τ), ml n i (st j).2 := by
  rw [sLeast_anti hi]
  · simp only [lamOfK, ml, Finset.card_filter, Finset.sum_filter]
    calc _ = ∑ l : Fin n, ∑ j : Fin N, (if n - i ≤ l.val then (if (st j).1 = τ ∧ l.val < (st j).2 then 1 else 0) else 0) :=
          Finset.sum_congr rfl fun l _ => by split <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (st j).1 = τ
          · rw [if_pos h]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [h, true_and]
            split_ifs <;> tauto
          · simp [h]
  · intro a b hab
    exact Finset.card_le_card (fun j hj => by
      have hab' : a.val ≤ b.val := hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, by omega⟩)

theorem frob_pi0 (k : ℕ) (x : Fl p) :
    pi0 p ((frobenius (Fl p) p)^[k] x) = (frobenius (Fl p) p)^[k] (pi0 p x) := by
  rw [iterate_frobenius, iterate_frobenius, map_pow]

theorem frobenius_iterate_prevComponent_iterate (k : ℕ) (ψ : SpecialFibreComponents E) (a : OE E) : (frobenius (Fl p) p)^[k] ((frobeniusInvComponent^[k] ψ) a) = ψ a := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    exact (frobeniusEquiv (Fl p) p).apply_symm_apply (ψ a)

theorem res_pow (B : Base p) (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (a : OE E) :
    ‖((a ^ p ^ f - a : OE E) : Qp p)‖ < 1 := by
  obtain ⟨b, hb, hb1, hab⟩ := hE.res a
  have hbf : ‖b ^ p ^ f - b‖ < 1 := hf.2 b (fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg b hb) hb1
  have ha1 : ‖(a : Qp p)‖ ≤ 1 := a.2.2
  have hm : ∀ m : ℕ, ‖(a : Qp p) ^ m - b ^ m‖ < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (a : Qp p) ^ (m + 1) - b ^ (m + 1) = a * ((a : Qp p) ^ m - b ^ m) + ((a : Qp p) - b) * b ^ m := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt ih
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb1)).trans_lt hab
  have e : ((a ^ p ^ f - a : OE E) : Qp p) = ((a : Qp p) ^ p ^ f - b ^ p ^ f) + ((b ^ p ^ f - b) + (b - a)) := by
    push_cast
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hm _) ?_)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hbf (by rwa [norm_sub_rev]))

theorem period_dvd (B : Base p) (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) :
    Function.minimalPeriod frobeniusInvComponent ψ ∣ f := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  refine AlgHom.ext fun a => ?_
  apply Function.Injective.iterate (frobeniusEquiv (Fl p) p).injective f
  show (frobenius (Fl p) p)^[f] ((frobeniusInvComponent^[f] ψ) a) = (frobenius (Fl p) p)^[f] (ψ a)
  rw [frobenius_iterate_prevComponent_iterate, iterate_frobenius, ← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
  exact PadicHodge.O.J_small ψ (res_pow B ϖ hE hf a)

theorem prod_periodic {M : Type} [Monoid M] (g : ℕ → M) (P : ℕ) (hg : ∀ k, g (k + P) = g k) (d : ℕ) :
    ((List.range (P * d)).map g).prod = ((List.range P).map g).prod ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.prod_append, ih, pow_succ, List.map_map]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    show g (P * d + k) = g k
    clear ih
    induction d with
    | zero => simp
    | succ d ih' => rw [← ih', ← hg (P * d + k)]; congr 1; rw [Nat.mul_succ]; omega

theorem cycle_pow {𝒦 : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] (X : DistinguishedElementData 𝒦 E) {ι : Type} [Fintype ι] [DecidableEq ι]
    (Bm : SpecialFibreComponents E → Matrix ι ι (Fl p)) (hS : ∀ ψ a b, Bm ψ a b ∈ X.S) (ψ : SpecialFibreComponents E) {f : ℕ}
    (hd : Function.minimalPeriod frobeniusInvComponent ψ ∣ f) :
    ((List.range f).map fun k => ((Bm (frobeniusInvComponent^[k] ψ)).map (pi0 p)).map ((frobenius (Fl p) p)^[k])).prod =
      ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) := by
  have hR : ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) =
      ((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
        ((Bm (frobeniusInvComponent^[k] ψ)).map (pi0 p)).map ((frobenius (Fl p) p)^[k])).prod ^ (f / Function.minimalPeriod frobeniusInvComponent ψ) := by
    rw [← RingHom.mapMatrix_apply, map_pow, cycProd, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_map]
    exact congrArg (Bm _).map (funext (frob_pi0 k))
  rw [hR, ← prod_periodic _ _ ?_ _, Nat.mul_div_cancel' hd]
  intro k
  simp only [Function.iterate_add_apply, Function.iterate_minimalPeriod, Matrix.map_map]
  ext a b
  simp only [Matrix.map_apply, Function.comp_apply]
  exact (Function.iterate_add_apply _ k _ _).trans (congrArg _ (X.cst ψ _ (X.piS _ (hS _ a b)) (PadicHodge.O.residueProj_eq_self (PadicHodge.O.Fb_pi0_apply _))))

theorem e_inj (e : IntegersTensorAinf E) (ψ : SpecialFibreComponents E) (he1 : PadicHodge.red ψ e = 1) (a b : OE E)
    (h : e * algebraMap (OE E) (IntegersTensorAinf E) a = e * algebraMap (OE E) (IntegersTensorAinf E) b) : a = b := by
  by_contra hne
  have hd : a - b ≠ 0 := sub_ne_zero.2 hne
  have hd' : (0 : ℝ) < ‖((a - b : OE E) : Qp p)‖ := norm_pos_iff.2 fun z => hd (Subtype.ext z)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd' (norm_p_lt (p := p))
  obtain ⟨u, hu⟩ : (a - b) ∣ ((p : OE E) ^ m) := by
    rw [PadicHodge.O.O_dvd hd]
    simpa [npQ] using hm.le
  have h0 : e * algebraMap (OE E) (IntegersTensorAinf E) (a - b) = 0 := by rw [map_sub, mul_sub, h, sub_self]
  have hp : (algebraMap ℤ_[p] (IntegersTensorAinf E) ((p : ℤ_[p]) ^ m)) * e = 0 := by
    rw [map_pow, map_natCast, ← map_natCast (algebraMap (OE E) (IntegersTensorAinf E)), ← map_pow, hu, map_mul, mul_comm, ← mul_assoc, h0, zero_mul]
  have : Module.IsTorsionFree ℤ_[p] (OE E) := inferInstance
  have : Module.Flat ℤ_[p] (OE E) := inferInstance
  have hi : Function.Injective (LinearMap.lTensor (OE E) (((p : ℤ_[p]) ^ m) • (LinearMap.id : Ainf p →ₗ[ℤ_[p]] Ainf p))) := by
    apply Module.Flat.lTensor_preserves_injective_linearMap
    intro x y hxy
    change ((p : ℤ_[p]) ^ m) • x = ((p : ℤ_[p]) ^ m) • y at hxy
    simp only [Algebra.smul_def, map_pow, map_natCast] at hxy
    exact mul_left_cancel₀ (pow_ne_zero _ (WittVector.p_nonzero p (Fl p))) hxy
  have he0 : e = 0 := hi (by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, map_zero, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, hp])
  rw [he0, map_zero] at he1
  exact zero_ne_one he1

end ArtinAllFieldsProofs.CycleProductMinors
