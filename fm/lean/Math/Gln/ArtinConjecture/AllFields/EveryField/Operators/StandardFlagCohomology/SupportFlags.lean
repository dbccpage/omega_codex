import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdicGroups.Norm
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Jumps
noncomputable section
open scoped Classical
open Matrix Module NumberField
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
open Kron.RestrictionOfScalars (up ex)
open ArtinSoluble.Z.K.Ad (ev_idem continuous_ev)
variable {p j N a : ℕ} {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {T : Set (Pl K)} {y : Mat K N N} {v : Pl K}

theorem up_wild : up K (idem (wild p ℚ)) = idem (wild p K) := by
  rw [Kron.RestrictionOfScalars.up_idem]; congr 1; ext w
  have : (p : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) ↔ w ∈ wild p K := by simp [wild]
  exact ⟨fun ⟨v, m, e⟩ => this.1 (e ▸ m), fun h => ⟨⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩, this.2 h, rfl⟩⟩

theorem near_inf {t : Af ℚ} (sat : up K t = idem T) (U W : Submodule ℚ (SquareMatrix₁₃ N K)) (u : Near T U y) (w : Near T W y) : Near T (U ∩ W) y := by
  obtain ⟨g, g0, g1⟩ : ∃ g : SquareMatrix₁₃ N K →+ SquareMatrix₁₃ N K, (∀ x ∈ U, g x = 0) ∧ ∀ x ∈ W, x - g x ∈ (U ∩ W : Set _) := by
    obtain ⟨σ, h⟩ := (U.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨σ, rfl⟩ := σ.exists_extend
    exact ⟨(W.subtype ∘ₗ σ ∘ₗ U.mkQ).toAddMonoidHom, fun x m => by simp [(Submodule.Quotient.mk_eq_zero U).2 m], fun x m =>
      ⟨(Submodule.Quotient.eq U).1 (congrArg Subtype.val (LinearMap.congr_fun h ⟨_, ⟨x, m⟩, rfl⟩)).symm, W.sub_mem m (σ _).2⟩⟩
  obtain ⟨F, c, e⟩ : ∃ F : Mat K N N → Mat K N N, Continuous F ∧ ∀ l, F (idem T • l.map (algebraMap K _)) = idem T • (g l).map (algebraMap K _) := by
    have (f : K →+ K) (a : K) : ex f (idem T * algebraMap K _ a) = idem T * algebraMap K _ (f a) := by
      rw [← sat]
      refine Kron.RestrictionOfScalars.eq_of_alg (f := fun t : Af ℚ => ex f (up K t * algebraMap K _ a)) (g := fun t : Af ℚ => up K t * algebraMap K _ (f a)) (fun q => ?_)
        ((Kron.RestrictionOfScalars.continuous_ex f).comp' (Kron.RestrictionOfScalars.continuous_up.mul_const _)) (Kron.RestrictionOfScalars.continuous_up.mul_const _) t
      simp only [Kron.RestrictionOfScalars.up_alg, ← map_mul, Kron.RestrictionOfScalars.ex_alg]; rw [← Algebra.smul_def, ← Algebra.smul_def, map_rat_smul]
    refine ⟨fun y r c => ∑ i, ∑ j, ex ((entryAddMonoidHom K r c).comp (g.comp (singleAddMonoidHom i j))) (y i j), continuous_matrix fun r c =>
      ?_, fun l => Matrix.ext fun r c => ?_⟩
    · exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (Kron.RestrictionOfScalars.continuous_ex _).comp' (continuous_id.matrix_elem i j)
    conv_rhs => rw [matrix_eq_sum_single l]
    simp [this, Matrix.sum_apply, Finset.mul_sum]
  have z : F (idem T • y) = 0 := closure_minimal (Set.image_subset_iff.2 fun l m => by simp [e, g0 l m]) (isClosed_eq c continuous_const (g := fun _ => 0)) u
  rw [Near, ← sub_zero (idem T • y), ← z]
  exact map_mem_closure (f := fun y => y - F y) (continuous_id.sub c) w (by rintro _ ⟨l, m, rfl⟩; exact ⟨_, g1 l m, by simp [e, Matrix.map_sub, smul_sub]⟩)

theorem has_inf (U W : Submodule k (SquareMatrix₁₃ N K)) : Has p j (U ⊓ W) y ↔ Has p j U y ∧ Has p j W y :=
  ⟨fun h => ⟨MayerVietoris₅.near_mono (fun _ h => h.1) h, MayerVietoris₅.near_mono (fun _ h => h.2) h⟩, fun h =>
    near_inf (t := 1 - idem (wild (p * j) ℚ)) (by rw [map_sub, map_one, up_wild, Lc.idem_compl]) (U.restrictScalars ℚ) (W.restrictScalars ℚ) h.1 h.2⟩

theorem kills_sup (U W : Submodule k (SquareMatrix₁₃ N K)) : Kills j (U ⊔ W) y ↔ Kills j U y ∧ Kills j W y := by
  let o (U : Submodule k (SquareMatrix₁₃ N K)) : Submodule ℚ (SquareMatrix₁₃ N K) :=
    { carrier := {ξ | ∀ l ∈ U, Algebra.trace ℚ K (ξ * l).trace = 0}
      add_mem' := by simp +contextual [add_mul]
      zero_mem' := by simp
      smul_mem' := by simp +contextual }
  refine ⟨fun h => ⟨MayerVietoris₅.kills_anti le_sup_left h, MayerVietoris₅.kills_anti le_sup_right h⟩, fun h => MayerVietoris₅.near_mono (fun ξ h l m => ?_) (near_inf up_wild (o U) (o W) h.1 h.2)⟩
  obtain ⟨a, u, b, w, rfl⟩ := Submodule.mem_sup.1 m
  rw [mul_add, trace_add, map_add, h.1 a u, h.2 b w, add_zero]

theorem near_eq {U : Set (SquareMatrix₁₃ N K)} (h : Near T U y) (m : v ∈ T) (f : SquareMatrix₁₃ N (v.adicCompletion K) → v.adicCompletion K) (c : Continuous f)
    (z : ∀ l ∈ U, f (l.map (algebraMap K _)) = 0) : f (y.map (ev v)) = 0 := by
  have e (y : Mat K N N) : (idem T • y).map (ev v) = y.map (ev v) := by rw [Lc.map_idem_smul, if_pos m]
  rw [← e]
  exact closure_minimal (t := {y : Mat K N N | f (y.map (ev v)) = 0}) (Set.image_subset_iff.2 fun l m => (congrArg f (e _)).trans (z l m))
    (isClosed_eq (c.comp (continuous_id.matrix_map (continuous_ev v))) continuous_const) h

theorem near_det {U : Set (SquareMatrix₁₃ N K)} (h : Near T U y) : (∃ v ∈ T, ev v y.det ≠ 0) → ∃ l ∈ U, l.det ≠ 0 := by
  rintro ⟨v, m, n⟩; contrapose! n
  exact (RingHom.map_det _ _).trans (near_eq h m _ continuous_id.matrix_det fun l u => (RingHom.map_det _ l).symm.trans (by rw [n l u, map_zero]))

variable {F F' : CoordSubspace K N × CoordSubspace K N}

theorem baseChange_le_comap_of_near (h : Near T (parab F) y) (m : v ∈ T) : bc (v.adicCompletion K) F.1 ≤ (bc (v.adicCompletion K) F.2).comap (y.map (ev v)).mulVecLin := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x hx => ?_)
  rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ k
  exact near_eq h m (fun l => φ (l *ᵥ _)) (φ.continuous_on_pi.comp (continuous_id.matrix_mulVec continuous_const)) fun l u =>
    (Submodule.mem_dualAnnihilator φ).1 k _ (Submodule.subset_span ⟨_, u x hx, funext (RingHom.map_mulVec _ l x)⟩)

theorem near_rank (h : Near T (parab F) y) : (∃ v ∈ T, ev v y.det ≠ 0) → finrank K F.1 ≤ finrank K F.2 := fun ⟨v, m, n⟩ => by
  simpa only [finrank_baseChange₂] using (Submodule.finrank_mono (baseChange_le_comap_of_near h m)).trans
    (finrank_pre _ (.mkOfDetNeZero (y.map (ev v)) (by rwa [RingHom.map_det] at n))).le

theorem exists_nilrad {x z} (h : x ∉ F.1) (m : z ∈ F.2) : ∃ w, w ⬝ᵥ x = 1 ∧ vecMulVec z w ∈ nilrad F := by
  obtain ⟨φ, a, b⟩ := LinearMap.exists_extend_of_notMem (0 : F.1 →ₗ[K] K) h 1
  obtain ⟨w, rfl⟩ := (dotProductEquiv K (Fin N)).surjective φ
  exact ⟨w, b, fun u k => by simp [vecMulVec_mulVec, show w ⬝ᵥ u = 0 from LinearMap.congr_fun a ⟨u, k⟩], fun u _ => by simp [vecMulVec_mulVec, F.2.smul_mem _ m]⟩

def Btw (F : CoordSubspace K N × CoordSubspace K N) (U : Submodule k (SquareMatrix₁₃ N K)) : Prop := nilrad F ⊆ U ∧ (U : Set (SquareMatrix₁₃ N K)) ⊆ parab F

variable (k) in
def parabolicSubmodule (F : CoordSubspace K N × CoordSubspace K N) : Submodule k (SquareMatrix₁₃ N K) where
  carrier := parab F
  zero_mem' := by simp [parab]
  add_mem' a b x m := by rw [add_mulVec]; exact add_mem (a x m) (b x m)
  smul_mem' c _ a x m := by rw [smul_mulVec]; exact F.2.smul_of_tower_mem c (a x m)

section
variable [Fact j.Prime] (d : y ∈ dom p j K N)
include d

theorem xi_det : ∃ v ∈ wild j K, ev v (idem (wild j K) • (y - 1) + 1)⁻¹.det ≠ 0 := by
  have e (v) : ev v (idem (wild j K) • (y - 1) + 1).det = if v ∈ wild j K then ev v y.det else 1 := by
    rw [RingHom.map_det, RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply, Lc.map_idem_smul]; split_ifs <;> simp [Matrix.map_sub]
  refine (EpsilonCharacter.wild_nonempty j K).imp fun v m => ⟨m, ((isUnit_nonsing_inv_det _ (Adic.isUnit_finiteAdele_iff.2 ⟨fun v => ?_, ?_⟩)).map (ev v)).ne_zero⟩
  · rw [ArtinSoluble.Z.K.Ad.val_eq, e, Valuation.ne_zero_iff]; split_ifs with h
    exacts [d.1 v (MayerVietoris₅.wild_mul.superset (.inr h)), one_ne_zero]
  · exact (Lc.finite_wild j K).eventually_cofinite_notMem.mono fun v h => by rw [ArtinSoluble.Z.K.Ad.val_eq, e, if_neg h, map_one]

variable {s : List (MatrixSiteVertex k K N)} (ha : Has p j (⨆ v ∈ s, v.2) y) (ki : Kills j (⨅ v ∈ s, v.2) y) (b : ∀ v ∈ s, Btw F v.2)
include ha ki b

theorem btw_rank : Near (wild (p * j) K)ᶜ (parab F) y ∧ finrank K F.1 = finrank K F.2 := by
  have n := MayerVietoris₅.near_mono (U' := parab F) (iSup₂_le (a := parabolicSubmodule k F) fun v m => (b v m).2) ha
  refine ⟨n, (near_rank n d.2).antisymm (near_rank (F := F.swap) (MayerVietoris₅.near_mono (fun ξ h x m => not_not.1 fun n => ?_) ki) (xi_det d))⟩
  obtain ⟨w, e, n⟩ := exists_nilrad n m
  have := h (vecMulVec x w) (by simp only [Submodule.mem_iInf]; exact fun v m => (b v m).1 n)
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, e, ← (algebraMap ℚ K).map_one, Algebra.trace_algebraMap] at this
  exact (finrank_pos (R := ℚ) (M := K)).ne' (by simpa using this)

theorem btw_total (ne : s ≠ []) (b' : ∀ v ∈ s, Btw F' v.2) : F ≤ F' ∨ F' ≤ F := by
  obtain ⟨v, m, n⟩ := d.2
  let g : GL (Fin N) _ := .mkOfDetNeZero (y.map (ev v)) (by rwa [RingHom.map_det] at n)
  have e {F} (b : ∀ v ∈ s, Btw F v.2) : bc (v.adicCompletion K) F.1 = (bc (v.adicCompletion K) F.2).comap g.val.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (baseChange_le_comap_of_near (btw_rank d ha ki b).1 m) (by rw [finrank_pre, finrank_baseChange₂, finrank_baseChange₂, (btw_rank d ha ki b).2])
  have l {L : Type} [Field L] [Algebra K L] (U W : CoordSubspace K N) : U ≤ W ↔ bc L U ≤ bc L W := by
    refine ⟨fun h => Submodule.span_mono (Set.image_mono h), fun h x m => ?_⟩
    obtain ⟨φ, e⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
    convert mem_baseChange_iff₂.1 (h (Submodule.subset_span ⟨x, m, rfl⟩)) φ
    exact funext fun i => (LinearMap.congr_fun e _).symm
  have i {F F'} (b : ∀ v ∈ s, Btw F v.2) (b' : ∀ v ∈ s, Btw F' v.2) : F.1 ≤ F'.1 ↔ F.2 ≤ F'.2 := by
    rw [l (L := v.adicCompletion K), l (L := v.adicCompletion K) F.2, e b, e b']
    exact Submodule.comap_le_comap_iff_of_surjective (mulVec_surjective_iff_isUnit.2 g.isUnit)
  by_cases h : F'.1 ≤ F.1
  · exact .inr ⟨h, (i b' b).1 h⟩
  obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 h
  suffices F.2 ≤ F'.2 from .inl ⟨(i b b').2 this, this⟩
  intro z k
  obtain ⟨w, e, n⟩ := exists_nilrad n k
  simpa [vecMulVec_mulVec, e] using (b' _ (List.head_mem ne)).2 ((b _ (List.head_mem ne)).1 n) x m

end

theorem monotone_standardStep : Monotone (stp N K) := fun _ _ l _ h => mem_stp_iff_apply_eq_zero.2 fun j k => mem_stp_iff_apply_eq_zero.1 h j (l.trans k)

theorem standardStep_eq_span : stp N K a = .span K (Pi.basisFun K (Fin N) '' {i | i.1 < a}) := by
  ext x; rw [Basis.mem_span_image, mem_stp_iff_apply_eq_zero]; simp [Set.subset_def, not_imp_comm]

theorem finrank_standardStep (h : a ≤ N) : finrank K (stp N K a) = a := by
  rw [standardStep_eq_span, Set.image_eq_range]
  exact (finrank_span_eq_card ((Pi.basisFun K (Fin N)).linearIndependent.comp _ Subtype.val_injective)).trans (Fintype.card_fin_lt_of_le h)

theorem exists_adapted {C : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) C) : ∃ γ : GeneralLinearOver K N, ∀ F ∈ C, (stp N K (finrank K F)).map γ.val.mulVecLin = F := by
  have (W : CoordSubspace K N) (h : finrank K W < N) : ∃ x ∉ W, ∀ F ∈ C, W < F → x ∈ F := by
    by_cases e : ∃ F ∈ C, W < F
    · obtain ⟨F, m⟩ := exists_minimal_of_wellFoundedLT _ e
      obtain ⟨x, a, b⟩ := SetLike.exists_of_lt m.1.2
      exact ⟨x, b, fun F' c l => (ch.total m.1.1 c).elim id (m.2 ⟨c, l⟩) a⟩
    · obtain ⟨x, -, b⟩ := SetLike.exists_of_lt (Submodule.lt_top_of_finrank_lt_finrank (s := W) (by simpa))
      exact ⟨x, b, fun F c l => (e ⟨F, c, l⟩).elim⟩
  choose! x n m using this
  let W (i : ℕ) : CoordSubspace K N := Nat.rec (motive := fun _ => CoordSubspace K N) ⊥ (fun _ W => W ⊔ Submodule.span K {x W}) i
  let g : SquareMatrix₁₃ N K := .of fun r c => x (W c) r
  have k (i : ℕ) (h : i ≤ N) : finrank K ↥(W i) = i ∧ W i ≤ (stp N K i).map g.mulVecLin ∧ ∀ F ∈ C, i ≤ finrank K F → W i ≤ F := by
    induction i with
    | zero => exact ⟨finrank_bot _ _, bot_le, fun _ _ _ => bot_le⟩
    | succ i ih =>
      obtain ⟨a, b, c⟩ := ih (by omega)
      refine ⟨(Submodule.finrank_sup_span_singleton (n (W i) (by omega))).trans (by rw [a]), sup_le (b.trans (Submodule.map_mono (monotone_standardStep i.le_succ))) ?_,
        fun F f l => sup_le (c F f (by omega)) ?_⟩ <;> rw [Submodule.span_singleton_le_iff_mem]
      · exact ⟨Pi.single ⟨i, h⟩ 1, mem_stp_iff_apply_eq_zero.2 fun j l => Pi.single_eq_of_ne (by rintro rfl; simp at l) _, mulVec_single_one g ⟨i, h⟩⟩
      · exact m (W i) (by omega) F f (Submodule.lt_of_le_of_finrank_lt_finrank (c F f (by omega)) (by omega))
  have u : IsUnit g := mulVec_surjective_iff_isUnit.1 fun z =>
    LinearMap.map_le_range ((k N le_rfl).2.1 ((Submodule.eq_top_of_finrank_eq (S := W N) (by simpa using (k N le_rfl).1)).ge (trivial : z ∈ ⊤)))
  refine ⟨u.unit, fun F f => ?_⟩
  have l : finrank K F ≤ N := by simpa using F.finrank_le
  obtain ⟨a, b, c⟩ := k _ l
  rw [Submodule.eq_of_le_of_finrank_eq (c F f le_rfl) a] at b
  exact (Submodule.eq_of_le_of_finrank_le b ((Submodule.finrank_map_le _ _).trans (finrank_standardStep l).le)).symm

end ArtinAllFields.EF.Op.StandardFlagCohomology
