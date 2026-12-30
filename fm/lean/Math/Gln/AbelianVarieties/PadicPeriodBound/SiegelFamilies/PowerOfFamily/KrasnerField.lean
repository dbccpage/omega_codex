import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.TowerPoint
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace O
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem alg_of (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {x} (h : x ∈ K) : IsAlgebraic E x :=
  ((IsAlgebraic.of_finite ℚ (⟨x, h⟩ : K)).algHom K.val).tower_top E
theorem alg_mem {E : IntermediateField ℚ ℂ} {x} (h : x ∈ E) : IsAlgebraic E x := isAlgebraic_algebraMap (⟨x, h⟩ : E)
def AuxiliaryExtensionField (E : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ := (algebraicClosure E ℂ).restrictScalars ℚ
theorem mem_algebraicClosure_iff_isAlgebraic {E : IntermediateField ℚ ℂ} {x} : x ∈ AuxiliaryExtensionField E ↔ IsAlgebraic E x := mem_algebraicClosure_iff

theorem a_alg (h : LG.Std Φ K l) (ψ : RegK Φ K →+* ℂ) (hc : ∀ c hc, ψ ⟨cst Φ c, hc⟩ = c) (E : IntermediateField ℚ ℂ)
    (hy : ∀ i, IsAlgebraic E (ψ ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩)) : IsAlgebraic E (ψ ⟨_, a_mem⟩) := by
  have := h.fin
  let A := (algebraicClosure E ℂ).toSubfield.toSubring.comap ψ
  have m : ∀ f, f ∈ A ↔ IsAlgebraic E (ψ f) := fun f => mem_algebraicClosure_iff
  have hr : RootCl A := fun θ Q hQ e u => by
    obtain ⟨R, hR⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap (algebraicClosure E ℂ) ℂ) (Q.map ψ)).2 fun i =>
      ⟨⟨_, hQ i⟩, (Polynomial.coeff_map _ _).symm⟩
    replace hR : R.map _ = _ := hR
    refine (m _).2 (IsAlgebraic.restrictScalars E (S := algebraicClosure E ℂ) ⟨R, fun z => (u.map ψ).ne_zero ?_, ?_⟩)
    · rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, ← hR, z]; simp
    · rw [← Polynomial.eval_map_algebraMap, hR, Polynomial.eval_map_apply, e, map_zero]
  have hP : Pol Φ K ≤ A.map (RegK Φ K).subtype :=
    pol_ind (fun c k => (mem_map_sub ⟨_, pol_le (cst_pol k)⟩).2 ((m _).2 ((hc c _).symm ▸ alg_of E (mem_localizedIntegers_one_iff.1 k).1)))
      fun i => (mem_map_sub ⟨_, _⟩).2 ((m _).2 (hy i))
  have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ A.map (RegK Φ K).subtype :=
    (mem_map_sub ⟨_, bi_mem⟩).2 ((m _).2 ((hc _ _).symm ▸ alg_mem (inv_mem (_root_.natCast_mem _ _))))
  obtain ⟨k, C, B, w, -, e0, e1⟩ := a_root h
  refine (m _).1 ((mem_map_sub _).1 ?_)
  change (fun τ => Φ.a τ : BaseFunction Φ) ∈ _
  rw [a_eq h.fam k]
  exact mul_mem (pow_mem hb k) ((mem_map_sub ⟨_, pow_mul_mem_regularRing k⟩).2 (hr.root pol_le hP (.of_mul_eq_one _ (bd_unit h)) e0 e1))

theorem a_ev (h : LG.Std Φ K l) {z} (hz : z ∈ Φ.T) (E : IntermediateField ℚ ℂ) (hy : ∀ i, IsAlgebraic E (Φ.y z i)) : IsAlgebraic E (Φ.a z) :=
  a_alg h ((Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩).comp (Subring.subtype _)) (fun _ _ => rfl) E hy
theorem a_val (h : LG.Std Φ K l) (io : ℂ ≃+* ℂ_[p]) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io.toRingHom z) (hx : Φ.Near io.toRingHom z x)
    (E : IntermediateField ℚ ℂ) (hy : ∀ i, IsAlgebraic E (io.symm (x i))) : IsAlgebraic E (io.symm (Φ.val io.toRingHom z x Φ.a)) := by
  obtain ⟨ψ, k⟩ := val_reg h io.toRingHom hz hg hx
  have := a_alg h (io.symm.toRingHom.comp ψ) (fun c _ => by
    rw [RingHom.comp_apply, (k _).1, val_cst h.fam _ hz]; exact io.symm_apply_apply c) E fun i => by
    rw [RingHom.comp_apply, (k _).1, value_extendZero_coordinate h.fam _ hz]; exact hy i
  rwa [RingHom.comp_apply, (k _).1, val_res h.fam _ hz] at this
theorem y_fld (z i) : Φ.y z i ∈ Φ.fld z := le_sup_right (a := K₀) (subset_adjoin _ _ (.inr ⟨i, rfl⟩))
theorem alg_pt (h : LG.Std Φ K₀ l) {z} (hz : z ∈ Φ.T) (hy : ∀ i, IsAlgebraic (⊥ : IntermediateField ℚ ℂ) (Φ.y z i)) : Alg Φ z := by
  have := h.fin
  have : Finite (insert (Φ.a z) (Set.range (Φ.y z)) : Set ℂ) := (Set.finite_range _).insert _
  have := finiteDimensional_adjoin (K := ℚ) (S := insert (Φ.a z) (Set.range (Φ.y z))) (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [((a_ev h hz ⊥ hy).restrictScalars ℚ).isIntegral, ((hy i).restrictScalars ℚ).isIntegral])
  exact ⟨hz, finiteDimensional_sup _ _⟩

theorem trd {E N : IntermediateField ℚ ℂ} (le : E ≤ N) (h : N ≤ AuxiliaryExtensionField E) : Algebra.trdeg ℚ N = Algebra.trdeg ℚ E := by
  let _ := (inclusion le).toRingHom.toAlgebra
  have : IsScalarTower ℚ E N := .of_algebraMap_eq fun x => ((inclusion le).commutes x).symm
  have : IsScalarTower E N ℂ := .of_algebraMap_eq fun x => rfl
  have : Algebra.IsAlgebraic E N := ⟨fun x => (isAlgebraic_algebraMap_iff (algebraMap N ℂ).injective).1 (mem_algebraicClosure_iff_isAlgebraic.1 (h x.2))⟩
  rw [← trdeg_add_eq ℚ E (A := N), trdeg_eq_zero (R := E), add_zero]
theorem trdeg_field_eq_adjoin_coords (h : LG.Std Φ K₀ l) {z} (hz : z ∈ Φ.T) : Algebra.trdeg ℚ (Φ.fld z) = Algebra.trdeg ℚ (adjoin ℚ (Set.range (Φ.y z))) := by
  have := h.fin
  have y : ∀ i, IsAlgebraic (adjoin ℚ (Set.range (Φ.y z))) (Φ.y z i) := fun i => alg_mem (subset_adjoin _ _ ⟨i, rfl⟩)
  refine trd (adjoin_le_iff.2 ?_) (sup_le (fun x hx => mem_algebraicClosure_iff_isAlgebraic.2 (alg_of _ hx)) (adjoin_le_iff.2 ?_))
  · rintro _ ⟨i, rfl⟩; exact y_fld z i
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [mem_algebraicClosure_iff_isAlgebraic.2 (a_ev h hz _ y), mem_algebraicClosure_iff_isAlgebraic.2 (y i)]
theorem trdeg_adjoin_insert_algebraic (io : ℂ ≃+* ℂ_[p]) [FiniteDimensional ℚ K] (S : Set ℂ) {t : ℂ_[p]} (ht : IsAlgebraic (adjoin ℚ S) (io.symm t)) :
    Algebra.trdeg ℚ (adjoin ℚ (insert t (io '' K ∪ io '' S))) = Algebra.trdeg ℚ (adjoin ℚ S) := by
  have e := adjoin_map ℚ (insert (io.symm t) ((K : Set ℂ) ∪ S)) io.toRingHom.toRatAlgHom
  rw [Set.image_insert_eq, Set.image_union] at e
  have e' : io.toRingHom.toRatAlgHom (io.symm t) = t := io.apply_symm_apply t
  rw [e'] at e
  refine ((equivOfEq e).trdeg_eq.symm.trans (equivMap _ _).trdeg_eq.symm).trans
    (trd (adjoin.mono _ _ _ fun x hx => .inr (.inr hx)) (adjoin_le_iff.2 ?_))
  rintro x (rfl | hx | hx)
  exacts [mem_algebraicClosure_iff_isAlgebraic.2 ht, mem_algebraicClosure_iff_isAlgebraic.2 (alg_of _ hx), mem_algebraicClosure_iff_isAlgebraic.2 (alg_mem (subset_adjoin _ _ hx))]

theorem ex_L (E K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {t : ℂ} (ht : IsAlgebraic E t) :
    ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ t ∈ L ∧ ∀ x ∈ K, x ∈ L := by
  let b := Module.finBasis ℚ K
  have : Finite (insert t (Set.range fun i => (b i : ℂ)) : Set ℂ) := (Set.finite_range _).insert _
  refine ⟨adjoin E (insert t (Set.range fun i => (b i : ℂ))), finiteDimensional_adjoin ?_, subset_adjoin _ _ (.inl rfl), fun x hx => ?_⟩
  · rintro x (rfl | ⟨i, rfl⟩)
    exacts [ht.isIntegral, (alg_of E (b i).2).isIntegral]
  have := congrArg K.val (b.sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  refine (show _ = x from this) ▸ sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, eq_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ (.inr ⟨i, rfl⟩))

theorem krasner_mem_adjoin_of_norm_sub_lt {x : ℂ_[p]} (hx : IsIntegral ℚ_[p] x) : ∃ ε > (0 : ℝ), ∀ y, IsIntegral ℚ_[p] y → ‖x - y‖ < ε → x ∈ Algebra.adjoin ℚ_[p] {y} := by
  let L := algebraicClosure ℚ_[p] ℂ_[p]
  let a : L := ⟨x, mem_algebraicClosure_iff'.2 hx⟩
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure ℚ_[p] ℂ_[p]).isAlgClosed
  have ia : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have fin : ({b | IsConjRoot ℚ_[p] a b} \ {a}).Finite := ((minpoly ℚ_[p] a).rootSet_finite L).subset fun b hb =>
    (isConjRoot_iff_mem_minpoly_rootSet ia).1 hb.1
  obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 fin.isClosed.isOpen_compl a fun h => h.2 rfl
  refine ⟨ε, e0, fun y hy h => ?_⟩
  let c : L := ⟨y, mem_algebraicClosure_iff'.2 hy⟩
  have ic : IsIntegral ℚ_[p] c := Algebra.IsIntegral.isIntegral c
  have k : a ∈ (ℚ_[p]⟮c⟯).toSubalgebra := IsKrasner.krasner (minpoly.irreducible ia).separable (IsAlgClosed.splits _) ic fun b hb ne =>
    h.trans_le (not_lt.1 fun lt => he (mem_ball_iff_norm'.2 lt) ⟨hb, ne.symm⟩)
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ic.isAlgebraic] at k
  have := Subalgebra.mem_map.2 ⟨a, k, (rfl : L.val a = _)⟩
  rwa [AlgHom.map_adjoin_singleton] at this

theorem ex_K (io : ℂ ≃+* ℂ_[p]) (hd : Dense (io '' Qb)) (x : Fin n → ℂ_[p]) (hx : ∀ i, IsIntegral ℚ_[p] (x i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ i, x i ∈ closure (io '' K) := by
  choose ε e0 he using fun i => krasner_mem_adjoin_of_norm_sub_lt (hx i)
  choose y hy hn using fun i => hd.exists_dist_lt (x i) (e0 i)
  choose α hα e using hy
  have ia : ∀ i, IsIntegral ℚ (α i) := fun i => mem_algebraicClosure_iff'.1 (hα i)
  refine ⟨adjoin ℚ (Set.range α), finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact ia i), fun i => ?_⟩
  let R := ((adjoin ℚ (Set.range α)).toSubfield.toSubring.map io.toRingHom).topologicalClosure
  let A : Subalgebra ℚ_[p] ℂ_[p] := ⟨R.toSubsemiring, fun r => (Padic.denseRange_ratCast p).induction_on r
    (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] ℂ_[p])) fun q =>
      subset_closure ⟨q, SubfieldClass.ratCast_mem (adjoin ℚ (Set.range α)) q, by rw [map_ratCast, map_ratCast]⟩⟩
  have : Algebra.adjoin ℚ_[p] {y i} ≤ A := Algebra.adjoin_le (Set.singleton_subset_iff.2
    (subset_closure ⟨α i, subset_adjoin ℚ _ ⟨i, rfl⟩, e i⟩))
  exact this (he i _ (e i ▸ ((ia i).map io.toRingHom.toRatAlgHom).tower_top) (dist_eq_norm (x i) _ ▸ hn i))

end O
end MumfordTateTateForms.LG.LevelRing
