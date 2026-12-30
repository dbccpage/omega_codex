import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Base
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.GenericEvaluation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PowerBasisCoordinates

set_option autoImplicit false

open MvPolynomial MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

variable {𝔉 : MumfordTateTateForms.LG.Families}

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p N : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {io : ℂ →+* ℂ_[p]} {z : Fin n → ℂ} {x x' : Fin n → ℂ_[p]}

theorem norm_root_le_of_generic {P : Polynomial (MvPolynomial (Fin n) ℤ)} (hP : P.Monic) {M : ℕ}
    (h : ∀ u : Fin n → ℂ, AlgebraicIndependent ℚ u →
      ∀ w, (P.map (eval₂Hom (Int.castRingHom ℂ) u)).IsRoot w → ‖w‖ ≤ (2 + ‖u‖) ^ M)
    (u : Fin n → ℂ) (w : ℂ) (hw : P.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) w = 0) :
    ‖w‖ ≤ (2 + ‖u‖) ^ M := by
  have hc : Continuous fun u : Fin n → ℂ => P.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) w := by
    simp only [Polynomial.eval₂_eq_sum_range, coe_eval₂Hom, eval₂_eq']
    fun_prop
  have key (u : Fin n → ℂ) : max (‖w‖ - (2 + ‖u‖) ^ M) 0 ^ P.natDegree ≤
      ‖P.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) w‖ := by
    refine gen_dense.induction (fun u hu => ?_) (isClosed_le (by fun_prop) hc.norm) u
    have hs := IsAlgClosed.splits (P.map (eval₂Hom (Int.castRingHom ℂ) u))
    rw [← Polynomial.eval_map, hs.eval_eq_prod_roots_of_monic (hP.map _),
      ← hP.natDegree_map (eval₂Hom (Int.castRingHom ℂ) u), hs.natDegree_eq_card_roots,
      ← Multiset.prod_replicate, ← Multiset.map_const']
    refine le_of_le_of_eq ?_ (Multiset.prod_hom' _ (normHom (α := ℂ)) _)
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => le_max_right _ _) fun r hr =>
      max_le ((sub_le_sub_left (h u hu r (Polynomial.isRoot_of_mem_roots hr)) _).trans
        (norm_sub_norm_le _ _)) (norm_nonneg (w - r))
  by_contra! hlt
  exact (key u).not_gt (by rw [hw, norm_zero]; exact pow_pos (lt_max_of_lt_left (sub_pos.2 hlt)) _)

noncomputable def discriminant (h : Std Φ K l) (X : Tow Φ K N) : X.S :=
  ⟨bd Φ, X.le (pol_le (bd_mem h))⟩

theorem isUnit_discriminant (h : Std Φ K l) (X : Tow Φ K N) : IsUnit (discriminant h X) :=
  (IsUnit.of_mul_eq_one _ (bd_unit h)).map (Subring.inclusion X.le)

theorem hasWeight_of_sz (h : Std Φ K l) {X : Tow Φ K N} {s : ℕ} {f : X.S} (hf : X.HasIntegralSize s f) :
    HasWeight (coordinates (pol_le.trans X.le)) ((cc Φ ^ 2 + 1) * s) (discriminant h X ^ s * f) := by
  have hS : Pol Φ K ≤ X.S := pol_le.trans X.le
  obtain ⟨hint, hle⟩ := (size_iff_isIntegral_and_norm_le X (e := discriminant h X) rfl).1 hf
  let := (eval₂Hom (Int.castRingHom X.S) (coordinates hS)).toAlgebra
  have hI {f : X.S} : IsIntegral (Pol Φ K) f.1 → IsIntegral (MvPolynomial (Fin n) ℤ) f :=
    isIntegralElem_coordinates hS
  have : IsDomain X.S := isDomain_of_le_analyticSubring h.fam (X.an' h.fam)
  have : FaithfulSMul (MvPolynomial (Fin n) ℤ) X.S := by
    have e : (pol Φ K).comp (map (Int.castRingHom _)) =
        X.S.subtype.comp (eval₂Hom (Int.castRingHom X.S) (coordinates hS)) :=
      ringHom_ext (by simp) (by simp [pol, coordinates])
    have hinj : Function.Injective ((pol Φ K).comp (map (Int.castRingHom _))) :=
      (pol_inj h.fam).comp (map_injective _ Int.cast_injective)
    rw [e, RingHom.coe_comp] at hinj
    exact (faithfulSMul_iff_algebraMap_injective _ _).2 hinj.of_comp
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℤ) X.S := ⟨fun f => by
    obtain ⟨s, hs⟩ := int_clear h (X.int _ f.2)
    exact .of_mul ((isUnit_discriminant h X).pow s).mem_nonZeroDivisors
      ((hI (f := discriminant h X)
        (isIntegral_algebraMap (x := (⟨_, bd_mem h⟩ : Pol Φ K)))).pow s).isAlgebraic
      (hI (f := discriminant h X ^ s * f) hs).isAlgebraic⟩
  refine ⟨_, minpoly.monic (hI hint), minpoly.aeval _ _,
    norm_root_le_of_generic (minpoly.monic (hI hint)) fun u hu w hw => ?_⟩
  obtain ⟨φ, rfl, hφ⟩ := hom_root (eval₂Hom (Int.castRingHom ℂ) u)
    (hu.restrictScalars (R := ℤ) Int.cast_injective) (hI hint) hw
  have hy i : φ (X.y i) = u i :=
    (congrArg φ (eval₂Hom_X' _ (coordinates hS) i)).symm.trans ((hφ _).trans (eval₂Hom_X' _ _ _))
  simpa only [hy] using hle φ

noncomputable def centreValue (X : Tow Φ K N) (io : ℂ →+* ℂ_[p]) (hz : z ∈ Φ.T) : X.S →+* ℂ_[p] :=
  (io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩)).comp X.S.subtype

theorem norm_centreValue_le (h : Std Φ K l) {X : Tow Φ K N} (hz : z ∈ Φ.T) (hg : Φ.Good io z)
    (f : X.S) : ‖centreValue X io hz f‖ ≤ 1 :=
  pt_norm h io ⟨z, hz⟩ hg (X.int _ f.2)

theorem value_eq_nearbyValue_centreValue {X : Tow Φ K N} (hz : z ∈ Φ.T) (f : X.S) :
    Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) = X.taylorSumAt (centreValue X io hz) x f := by
  refine tsum_congr fun β => congrArg (· * _) ?_
  change _ = io (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]

theorem norm_val_sub_le (h : Std Φ K l) {X : Tow Φ K N} (hz : z ∈ Φ.T) (hg : Φ.Good io z)
    (hx : Φ.Near io z x) (hx' : Φ.Near io z x') {ε : ℝ} (h0 : 0 ≤ ε) (hε : ∀ i, ‖x' i - x i‖ ≤ ε)
    (f : X.S) : ‖Φ.val io z x' (MumfordTateTateForms.LG.ext Φ f) - Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)‖ ≤ ε := by
  rw [value_eq_nearbyValue_centreValue hz, value_eq_nearbyValue_centreValue hz]
  exact norm_evS_sub_le (X.tay_int _ h (norm_centreValue_le h hz hg) f) hx hx' h0 hε

theorem val_point_mem [Fact l.Prime] (h : Std Φ K l) (hζ : MumfordTateTateForms.ee (1 / (16 * l)) ∈ K) {X : Tow Φ K N}
    (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) {k : Subfield ℂ_[p]}
    (hk : IsClosed (k : Set ℂ_[p])) (hval : ∀ f : X.S, Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) ∈ k)
    (A : Approximation x) (j : ℕ) (f : X.S) : Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ f) ∈ k := by
  obtain ⟨φ, hφ, hy, hmov⟩ := (residueDisc_holds K₀ n g l Φ K h.fam h.le h.fin hζ N X p _
    (norm_centreValue_le h hz hg)).2 x hx
  have hφk f : φ f ∈ k := by
    rw [(hφ f).1, ← value_eq_nearbyValue_centreValue]
    exact hval f
  have hpoint i : A.point j i ∈ k := closure_minimal
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i => hy i ▸ hφk _)) hk
    (A.point_mem_closure j i)
  rw [value_eq_nearbyValue_centreValue hz, ← hmov _ (A.norm_sub_lt_one j)]
  exact tsum_mem hk fun β => mul_mem (div_mem (hφk _) (natCast_mem _ _))
    (prod_mem fun i _ => pow_mem (sub_mem (hpoint i) (hφk _)) _)

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
