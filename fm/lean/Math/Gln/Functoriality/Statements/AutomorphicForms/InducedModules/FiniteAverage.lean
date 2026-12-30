import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.OpenSubgroups
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieStable
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibilityAveraging
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightTranslate_rightTranslate₇ {H X : Type} [Group H] (a b : H) (f : H → X) : rt a (rt b f) = rt (a * b) f :=
  funext fun g => by simp [SymplecticTransfer.rt, mul_assoc]
theorem mem_fixedAwayFrom {V : Submodule ℂ (Fa K n)} {S : Finset (Pl K)} {φ : Fa K n} :
    φ ∈ fixedAwayFrom V S ↔ φ ∈ V ∧ ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k φ = φ := by
  unfold fixedAwayFrom
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl
theorem mem_compactSubgroupAwayFrom {S : Finset (Pl K)} {k : GK K n} : k ∈ CompactSubgroupAwayFrom K n S ↔ k ∈ StandardMaximalCompactAdelic K n ∧ k.1 = 1 ∧ ∀ v ∈ S, finitePlaceProjection v k = 1 := by
  simp only [CompactSubgroupAwayFrom, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.coe_fst, and_assoc]
theorem conj_mem_KS {S : Finset (Pl K)} {c k : GK K n} (hc : c ∈ StandardMaximalCompactAdelic K n) (hk : k ∈ CompactSubgroupAwayFrom K n S) : c⁻¹ * k * c ∈ CompactSubgroupAwayFrom K n S := by
  obtain ⟨h1, h2, h3⟩ := mem_compactSubgroupAwayFrom.1 hk
  refine mem_compactSubgroupAwayFrom.2 ⟨(StandardMaximalCompactAdelic K n).mul_mem ((StandardMaximalCompactAdelic K n).mul_mem ((StandardMaximalCompactAdelic K n).inv_mem hc) h1) hc, ?_, fun v hv => ?_⟩
  · simp [Prod.fst_mul, h2]
  · simp [map_mul, h3 v hv]
theorem rightTranslate_fixed_awayFrom {S : Finset (Pl K)} {φ : Fa K n} {c : GK K n} (hc : c ∈ StandardMaximalCompactAdelic K n) (hφ : ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k φ = φ) :
    ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k (rt c φ) = rt c φ := fun k hk => by
  rw [rightTranslate_rightTranslate₇, show k * c = c * (c⁻¹ * k * c) by group, ← rightTranslate_rightTranslate₇, hφ _ (conj_mem_KS hc hk)]
theorem fix_comm {S : Finset (Pl K)} {φ : Fa K n} {b : GK K n} (hb : ∀ k ∈ CompactSubgroupAwayFrom K n S, k * b = b * k)
    (hφ : ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k φ = φ) : ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k (rt b φ) = rt b φ := fun k hk => by
  rw [rightTranslate_rightTranslate₇, hb k hk, ← rightTranslate_rightTranslate₇, hφ k hk]
theorem rightTranslate_coset_sum {G X : Type} [Group G] [AddCommMonoid X] {K : Subgroup G} (H : Subgroup K) [Fintype (K ⧸ H)]
    {f : G → X} (hm : ∀ j ∈ H, rt j.1 f = f) (k : G) (hk : k ∈ K) :
    rt k (∑ q : K ⧸ H, rt (Quotient.out q : K).1 f) = ∑ q : K ⧸ H, rt (Quotient.out q : K).1 f := by
  let k' : K := ⟨k, hk⟩
  funext g
  simp only [rt, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (Equiv.sum_comp (MulAction.toPerm k' : Equiv.Perm (K ⧸ H)) fun q : K ⧸ H => f (g * (Quotient.out q : K).1))
  have e : (QuotientGroup.mk (k' * Quotient.out q) : K ⧸ H) = k' • q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have e2 : (QuotientGroup.mk (Quotient.out (k' • q)) : K ⧸ H) = QuotientGroup.mk (k' * Quotient.out q) := by
    rw [e]; exact QuotientGroup.out_eq' _
  have hj := QuotientGroup.eq.1 e2
  have h3 := congrFun (hm _ hj) (g * (Quotient.out (k' • q) : K).1)
  simp only [rt] at h3
  have e3 : g * k * (Quotient.out q : K).1 = g * (Quotient.out (k' • q) : K).1 * (((Quotient.out (k' • q))⁻¹ * (k' * Quotient.out q) : K)).1 := by
    simp [k', mul_assoc]
  rw [e3, h3]; rfl
theorem isCompact_maximalCompact₈ (hG : Grp) : IsCompact (StandardMaximalCompactAdelic K n : Set (GK K n)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hG K 0 Fin.elim0
  exact h n
theorem rt_sum_rt_eq_of_mem_KS (hG : Grp) (S : Finset (Pl K)) {s : ℕ} (φ : Fin s → Fa K n) (hφ : ∀ j, Fin' (φ j)) :
    ∃ (N : ℕ) (c : Fin (N + 1) → GK K n), (∀ a, c a ∈ CompactSubgroupAwayFrom K n S) ∧
      ∀ j, ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k (∑ a, rt (c a) (φ j)) = ∑ a, rt (c a) (φ j) := by
  choose U hU hfix using fun j => (hφ j).lev
  let W : Subgroup (RankinSelbergTheory.GF K n) := ⨅ j, U j
  have hW : IsOpen (W : Set (RankinSelbergTheory.GF K n)) := by
    simp only [W, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hU
  let O : Subgroup (GK K n) := W.comap (MonoidHom.snd _ _)
  have : CompactSpace (StandardMaximalCompactAdelic K n) := isCompact_iff_compactSpace.1 (isCompact_maximalCompact₈ hG)
  have hO : IsOpen ((O.subgroupOf (StandardMaximalCompactAdelic K n)) : Set (StandardMaximalCompactAdelic K n)) :=
    (hW.preimage continuous_snd).preimage continuous_subtype_val
  have : Finite (StandardMaximalCompactAdelic K n ⧸ O.subgroupOf (StandardMaximalCompactAdelic K n)) := Subgroup.quotient_finite_of_isOpen _ hO
  have i1 : O.relIndex (StandardMaximalCompactAdelic K n) ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hle : CompactSubgroupAwayFrom K n S ≤ StandardMaximalCompactAdelic K n := fun k hk => (mem_compactSubgroupAwayFrom.1 hk).1
  have i2 : O.relIndex (CompactSubgroupAwayFrom K n S) ≠ 0 := fun e => i1 (Subgroup.relIndex_eq_zero_of_le_right hle e)
  have : (O.subgroupOf (CompactSubgroupAwayFrom K n S)).FiniteIndex := ⟨i2⟩
  let _ := Fintype.ofFinite (CompactSubgroupAwayFrom K n S ⧸ O.subgroupOf (CompactSubgroupAwayFrom K n S))
  have hc : Fintype.card (CompactSubgroupAwayFrom K n S ⧸ O.subgroupOf (CompactSubgroupAwayFrom K n S)) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hc
  let e := (Fintype.equivFin (CompactSubgroupAwayFrom K n S ⧸ O.subgroupOf (CompactSubgroupAwayFrom K n S))).trans (finCongr hN)
  refine ⟨N, fun a => (Quotient.out (e.symm a) : CompactSubgroupAwayFrom K n S).1, fun a => (Quotient.out (e.symm a) : CompactSubgroupAwayFrom K n S).2, fun j k hk => ?_⟩
  have hm : ∀ j' ∈ O.subgroupOf (CompactSubgroupAwayFrom K n S), rt j'.1 (φ j) = φ j := fun j' hj' => by
    have h0 : j'.1 ∈ O := Subgroup.mem_subgroupOf.1 hj'
    have h1 : j'.1.2 ∈ U j := (Subgroup.mem_iInf.1 (show j'.1.2 ∈ W from h0)) j
    funext g
    have e1 : j'.1 = ((1, j'.1.2) : GK K n) := Prod.ext (mem_compactSubgroupAwayFrom.1 j'.2).2.1 rfl
    show φ j (g * j'.1) = _
    rw [e1]
    exact hfix j _ h1 g
  have := rightTranslate_coset_sum (O.subgroupOf (CompactSubgroupAwayFrom K n S)) hm k hk
  rw [Equiv.sum_comp e.symm fun q => rt (Quotient.out q : CompactSubgroupAwayFrom K n S).1 (φ j)]
  exact this
end InducedModule.InducedIrreducibilityAveraging
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibilityAveraging
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
theorem rightTranslate_leviSlice (hG : Grp) (y : AdelicLevi K m) (φ : Fa K (∑ i, m i)) :
    rt y (slc φ) = (dlt y)⁻¹ • slc (rt (adelicBlockDiagonal₂ y) φ) := by
  obtain ⟨-, -, g3, -⟩ := hG K r m
  funext l
  show (dlt (l * y))⁻¹ * φ (adelicBlockDiagonal₂ (l * y)) = (dlt y)⁻¹ * ((dlt l)⁻¹ * φ (adelicBlockDiagonal₂ l * adelicBlockDiagonal₂ y))
  rw [(g3 l y).1, (g3 l y).2.1, mul_inv]; ring
theorem finitePlaceProjection_leviEmbedding (v : Pl K) (y : AdelicLevi K m) : finitePlaceProjection v (adelicBlockDiagonal₂ y) = leviBlockDiagonalHom fun i => finitePlaceProjection v (y i) :=
  Grp.map_leviMatrix₂ (ev v) _
theorem leviEmbedding_mem_compactSubgroupAwayFrom (hG : Grp) {S : Finset (Pl K)} {y : AdelicLevi K m} (hy : ∀ i, y i ∈ CompactSubgroupAwayFrom K _ S) : adelicBlockDiagonal₂ y ∈ CompactSubgroupAwayFrom K _ S := by
  obtain ⟨-, -, -, -, -, -, -, -, g9, -⟩ := hG K r m
  refine mem_compactSubgroupAwayFrom.2 ⟨g9 y fun i => (mem_compactSubgroupAwayFrom.1 (hy i)).1, ?_, fun v hv => ?_⟩
  · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · have : (fun i => (y i).1.1 w) = 1 := funext fun i => by rw [(mem_compactSubgroupAwayFrom.1 (hy i)).2.1]; rfl
      show leviBlockDiagonalHom (fun i => (y i).1.1 w) = 1
      rw [this, map_one]
    · have : (fun i => (y i).1.2 w) = 1 := funext fun i => by rw [(mem_compactSubgroupAwayFrom.1 (hy i)).2.1]; rfl
      show leviBlockDiagonalHom (fun i => (y i).1.2 w) = 1
      rw [this, map_one]
  · have : (fun i => finitePlaceProjection v (y i)) = 1 := funext fun i => (mem_compactSubgroupAwayFrom.1 (hy i)).2.2 v hv
    rw [finitePlaceProjection_leviEmbedding, this, map_one]
theorem modulus_eq_one_of_mem_maximalCompact (hG : Grp) {y : AdelicLevi K m} (hy : adelicBlockDiagonal₂ y ∈ StandardMaximalCompactAdelic K _) : dlt y = 1 := by
  obtain ⟨-, g2, -, -, -, -, -, g8, -⟩ := hG K r m
  exact ((g8 _ _ (g2 y)).2.2 hy).2
theorem rt_slc_eq_of_mem_KS (hG : Grp) {S : Finset (Pl K)} {g : Fa K (∑ i, m i)} (hg : ∀ k ∈ CompactSubgroupAwayFrom K _ S, rt k g = g) (y : AdelicLevi K m)
    (hy : ∀ i, y i ∈ CompactSubgroupAwayFrom K _ S) : rt y (slc g) = slc g := by
  have h := leviEmbedding_mem_compactSubgroupAwayFrom hG hy
  rw [rightTranslate_leviSlice hG, hg _ h, modulus_eq_one_of_mem_maximalCompact hG (mem_compactSubgroupAwayFrom.1 h).1, inv_one, one_smul]
theorem fin_eq (h : ∀ i, 0 < m i) (i : Fin r) : (AutomorphicRepComparison.fin (π i) : Set (Fa K (m i))) = (π i).fin := (AutomorphicRepComparison.u1 K (m i) (h i) (π i)).1
theorem fin_fin' (h : ∀ i, 0 < m i) (i : Fin r) {φ : Fa K (m i)} (hφ : φ ∈ AutomorphicRepComparison.fin (π i)) : Fin' φ :=
  ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K (m i) (h i) (π i)).1.2 φ hφ).1.toFin'
theorem avg_prods (hG : Grp) (h : ∀ i, 0 < m i) {S : Finset (Pl K)} {u : AdelicLeviFunction K m} (hu : u ∈ finiteVectorTensor π)
    (hf : ∀ y : AdelicLevi K m, (∀ i, y i ∈ CompactSubgroupAwayFrom K _ S) → rt y u = u) :
    u ∈ prods fun i => (fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S : Set (Fa K (m i))) := by
  obtain ⟨s, a, Φ, e⟩ := Submodule.mem_span_set'.1 hu
  choose φ hφ hΦ using fun j => (Φ j).2
  have hφ' : ∀ j i, φ j i ∈ AutomorphicRepComparison.fin (π i) := fun j i => by
    rw [← SetLike.mem_coe, fin_eq h]; exact hφ j i
  choose N c hc hfix using fun i => rt_sum_rt_eq_of_mem_KS hG S (fun j => φ j i) fun j => fin_fin' h i (hφ' j i)
  have hA : ∀ j i, (∑ b, rt (c i b) (φ j i)) ∈ fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S := fun j i =>
    mem_fixedAwayFrom.2 ⟨sum_mem fun b _ => by
      have e1 : c i b = ((1, (c i b).2) : GK K (m i)) := Prod.ext (mem_compactSubgroupAwayFrom.1 (hc i b)).2.1 rfl
      rw [e1]
      exact (((AutomorphicRepComparison.u1 K (m i) (h i) (π i)).2.1) _ (hφ' j i)).2.2 _, hfix i j⟩
  have key : ∑ p : ∀ i, Fin (N i + 1), rt (fun i => c i (p i) : AdelicLevi K m) u =
      ∑ j, a j • fun l : AdelicLevi K m => ∏ i, (∑ b, rt (c i b) (φ j i)) (l i) := by
    funext l
    rw [← e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, hΦ, Pi.mul_apply, Fintype.prod_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : ∑ p : ∀ i, Fin (N i + 1), rt (fun i => c i (p i) : AdelicLevi K m) u =
      ((Fintype.card (∀ i, Fin (N i + 1)) : ℕ) : ℂ) • u := by
    rw [Finset.sum_congr rfl fun p _ => hf _ fun i => hc i _, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hn : ((Fintype.card (∀ i, Fin (N i + 1)) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h3 : ((Fintype.card (∀ i, Fin (N i + 1)) : ℕ) : ℂ) • u ∈ prods fun i => (fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S : Set (Fa K (m i))) := by
    rw [← h2, key]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i => hA j i, rfl⟩)
  exact (Submodule.smul_mem_iff _ hn).1 h3
theorem slice_mem {H : Fin r → Type} {S : ∀ i, Set (H i → ℂ)} {u : (∀ i, H i) → ℂ} (hu : u ∈ prods S) (l : ∀ i, H i)
    (i : Fin r) : (fun x => u (Function.update l i x)) ∈ Submodule.span ℂ (S i) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨φ, hφ, rfl⟩ := hu
    have : (fun x => ∏ j, φ j (Function.update l i x j)) = (∏ j ∈ Finset.univ.erase i, φ j (l j)) • φ i := funext fun x => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul, mul_comm, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hφ i))
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
theorem update_mul_eq_mul_mulSingle {H : Fin r → Type} [∀ i, Group (H i)] (l : ∀ i, H i) (i : Fin r) (c : H i) :
    Function.update l i (l i * c) = l * Pi.mulSingle i c := funext fun j => by
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem inVar_eq_rightTranslate {H : Fin r → Type} [∀ i, Group (H i)] (i : Fin r) (a : (H i → ℂ) →ₗ[ℂ] (H i → ℂ)) (c : H i)
    (ha : ∀ φ, a φ = rt c φ) (u : (∀ i, H i) → ℂ) : inVar i a u = rt (Pi.mulSingle i c) u := by
  funext l
  show a (fun x => u (Function.update l i x)) (l i) = u (l * Pi.mulSingle i c)
  rw [ha]
  show u (Function.update l i (l i * c)) = _
  rw [update_mul_eq_mul_mulSingle]
end InducedModule.InducedIrreducibilityAveraging
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibilityAveraging
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK GLFin Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
def Sg (V : Submodule ℂ (Fa K (∑ i, m i))) (S : Finset (Pl K)) : Submodule ℂ (AdelicLeviFunction K m) := (fixedAwayFrom V S).map slc
theorem rightTranslate_mem_sliceSpace (hG : Grp) {V : Submodule ℂ (Fa K (∑ i, m i))} {S : Finset (Pl K)} {y : AdelicLevi K m}
    (hy : ∀ φ ∈ fixedAwayFrom V S, rt (adelicBlockDiagonal₂ y) φ ∈ fixedAwayFrom V S) {u : AdelicLeviFunction K m} (hu : u ∈ Sg V S) : rt y u ∈ Sg V S := by
  obtain ⟨φ, hφ, rfl⟩ := hu
  rw [rightTranslate_leviSlice hG]
  exact Submodule.smul_mem _ _ ⟨_, hy φ hφ, rfl⟩
theorem leviEmbedding_fst {y : AdelicLevi K m} (h1 : ∀ l, (y l).1 = 1) : (adelicBlockDiagonal₂ y).1 = 1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have : (fun i => (y i).1.1 w) = 1 := funext fun i => by rw [h1 i]; rfl
    show leviBlockDiagonalHom (fun i => (y i).1.1 w) = 1
    rw [this, map_one]
  · have : (fun i => (y i).1.2 w) = 1 := funext fun i => by rw [h1 i]; rfl
    show leviBlockDiagonalHom (fun i => (y i).1.2 w) = 1
    rw [this, map_one]
theorem leviEmbedding_mulSingle_finite (v : Pl K) (i : Fin r) (g : GLv (Fin (m i)) v) :
    adelicBlockDiagonal₂ (Pi.mulSingle i (finitePlaceEmbeddingGL v g) : AdelicLevi K m) = finitePlaceEmbeddingGL v (finitePlaceProjection v (adelicBlockDiagonal₂ (Pi.mulSingle i (finitePlaceEmbeddingGL v g) : AdelicLevi K m))) := by
  have h1 : ∀ l, ((Pi.mulSingle i (finitePlaceEmbeddingGL v g) : AdelicLevi K m) l).1 = 1 := fun l => by
    by_cases e : l = i
    · subst e; rw [Pi.mulSingle_eq_same]; rfl
    · rw [Pi.mulSingle_eq_of_ne e]; rfl
  refine Prod.ext ?_ (gl_ext fun w => ?_)
  · rw [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; exact leviEmbedding_fst h1
  · by_cases e : w = v
    · subst e; rw [cp_jF_snd]; rfl
    · rw [localComponent_finiteEmbedding_of_ne₂ e]
      show finitePlaceProjection w (adelicBlockDiagonal₂ _) = 1
      have : (fun l => finitePlaceProjection w ((Pi.mulSingle i (finitePlaceEmbeddingGL v g) : AdelicLevi K m) l)) = 1 := funext fun l => by
        by_cases e' : l = i
        · subst e'; rw [Pi.mulSingle_eq_same]; exact localComponent_finiteEmbedding_of_ne₂ e g
        · rw [Pi.mulSingle_eq_of_ne e', map_one]; rfl
      rw [finitePlaceProjection_leviEmbedding, this, map_one]
theorem rightTranslate_finite_mem_fixed (hP : PlaceStructureHolds) {n : ℕ} {V : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) {S : Finset (Pl K)} {v : Pl K} (hv : v ∈ S)
    (g : GLv (Fin n) v) {φ : Fa K n} (hφ : φ ∈ fixedAwayFrom V S) : rt (finitePlaceEmbeddingGL v g) φ ∈ fixedAwayFrom V S :=
  mem_fixedAwayFrom.2 ⟨(hV φ (mem_fixedAwayFrom.1 hφ).1).2.2 (finitePlaceEmbeddingGL v g).2,
    fix_comm (fun k hk => (((hP K).2 v).commuteOfEqOne₂ n g k ((mem_compactSubgroupAwayFrom.1 hk).2.2 v hv)).symm) (mem_fixedAwayFrom.1 hφ).2⟩
theorem rightTranslate_archimedeanCompact_mem_fixed (hG : Grp) {V : Submodule ℂ (Fa K (∑ i, m i))} (hV : IsAdelicLieCompactSubmodule V) {S : Finset (Pl K)} (i : Fin r)
    {k : RankinSelbergTheory.ArchimedeanGL₃ K (m i)} (hk : k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K (m i)) {φ : Fa K (∑ i, m i)} (hφ : φ ∈ fixedAwayFrom V S) :
    rt (adelicBlockDiagonal₂ (Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m)) φ ∈ fixedAwayFrom V S := by
  obtain ⟨-, -, -, -, -, -, -, -, g9, -⟩ := hG K r m
  have h1 : adelicBlockDiagonal₂ (Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m) ∈ StandardMaximalCompactAdelic K _ := g9 _ fun l => by
    by_cases e : l = i
    · subst e; rw [Pi.mulSingle_eq_same]; exact LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
  have h2 : (adelicBlockDiagonal₂ (Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m)).2 = 1 := by
    have : (fun l => ((Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m) l).2) = 1 := funext fun l => by
      by_cases e : l = i
      · subst e; rw [Pi.mulSingle_eq_same]; rfl
      · rw [Pi.mulSingle_eq_of_ne e]; rfl
    show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m) l).2) = 1
    rw [this, map_one]
  have h3 := (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 h1).1
  generalize adelicBlockDiagonal₂ (Pi.mulSingle i ((k, 1) : GK K (m i)) : AdelicLevi K m) = b at h1 h2 h3
  have e : b = (b.1, 1) := Prod.ext rfl h2
  refine mem_fixedAwayFrom.2 ⟨?_, fix_comm (fun k' hk' => ?_) (mem_fixedAwayFrom.1 hφ).2⟩
  · rw [e]; exact (hV φ (mem_fixedAwayFrom.1 hφ).1).2.1 _ h3
  · have h4 := (mem_compactSubgroupAwayFrom.1 hk').2.1
    exact Prod.ext (by simp [Prod.fst_mul, h4]) (by simp [Prod.snd_mul, h2])
section lie
variable {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜} {C : ∀ n, Subgroup (GLFin n 𝕜)}
theorem fix_lie (P : PlaceInclusionData J R C) {S : Finset (Pl K)} (hR : ∀ n, ∀ k ∈ CompactSubgroupAwayFrom K n S, R n k = 1)
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U) {n : ℕ}
    {V : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) {φ : Fa K n} (hφ : φ ∈ fixedAwayFrom V S) (X : Matrix (Fin n) (Fin n) 𝕜) :
    lieDerivativeAlong (J n) X φ ∈ fixedAwayFrom V S :=
  mem_fixedAwayFrom.2 ⟨sj _ _ hV φ (mem_fixedAwayFrom.1 hφ).1 X, fun k hk => by
    rw [Stab.rt_lieD_eq_lieD_conj_rt P k X φ, hR _ k hk, (mem_fixedAwayFrom.1 hφ).2 k hk]; simp⟩
def DD (J : ∀ n, GLFin n 𝕜 →* GK K n) (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (u : AdelicLeviFunction K m) : AdelicLeviFunction K m :=
  fun y => lieDerivativeAlong (J _) Y (fun x => u (Function.update y i x)) (y i)
theorem inVar_lie (i : Fin r) (a : Fa K (m i) →ₗ[ℂ] Fa K (m i)) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜)
    (ha : ∀ φ ∈ AutomorphicRepComparison.fin (π i), a φ = lieDerivativeAlong (J _) Y φ) {u : AdelicLeviFunction K m} (hu : u ∈ finiteVectorTensor π) : inVar i a u = DD J i Y u := by
  funext l
  show a (fun x => u (Function.update l i x)) (l i) = _
  rw [ha _ (slice_mem hu l i)]
  rfl
theorem leviDerivative_single (h : ∀ i, 0 < m i) (G : Grp) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R C) (fl : ∀ n, Stab.IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) (i : Fin r) (a b : Fin (m i)) (z : 𝕜) :
    DD J i (single a b z) (slc f) = slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) -
      lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 • slc f := by
  have hs := Stab.slc_mem_finiteVectorTensor h I hf
  obtain ⟨u', hu', hd'⟩ := Stab.deriv_mem_tensor_span h fl sj i (single a b z) _ hs
  have hδ := Stab.hd (fl (m i)) (AutomorphicRepComparison.DeterminantTwist₂.sm_cx_holds (K := K) (n := m i) (rho m i)) (single a b z) 1
  have key : ∀ y, lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f (adelicBlockDiagonal₂ y) =
      dlt y * (lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 * slc f y + u' y) := fun y => by
    have d := ((hδ.mul (hd' y)).const_mul (dlt y)).congr_of_eventuallyEq (.of_forall fun t => Stab.f_L h G I P hf i a b z y t)
    refine d.deriv.trans ?_
    simp only [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, Pi.mulSingle_one, mul_one, one_mul, Stab.cx_apply_one]
  have e : slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) =
      lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 • slc f + u' := funext fun y => by
    obtain ⟨-, -, g3, -⟩ := G K r m
    rw [Stab.slc_apply₂, key, inv_mul_cancel_left₀ (g3 y y).2.2]
    rfl
  have e2 : DD J i (single a b z) (slc f) = u' := funext fun y => by
    show deriv (fun t => slc f (Function.update y i (y i * J _ (matrixExpGL (single a b z) t)))) 0 = u' y
    simp only [update_mul_eq_mul_mulSingle]
    exact (hd' y).deriv
  rw [e, e2, add_sub_cancel_left]
theorem leviDerivative_mem_sliceSpace (h : ∀ i, 0 < m i) (G : Grp) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R C) (fl : ∀ n, Stab.IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    {V : Submodule ℂ (Fa K (∑ i, m i))} (hV : IsAdelicLieCompactSubmodule V) (hVM : V ≤ globalInducedModule π) {S : Finset (Pl K)}
    (hR : ∀ n, ∀ k ∈ CompactSubgroupAwayFrom K n S, R n k = 1) {φ : Fa K (∑ i, m i)} (hφ : φ ∈ fixedAwayFrom V S) (i : Fin r)
    (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) : DD J i Y (slc φ) ∈ Sg V S := by
  have hM := hVM (mem_fixedAwayFrom.1 hφ).1
  have hs := Stab.slc_mem_finiteVectorTensor h I hM
  have sm : ∀ l, RankinSelbergTheory.Sm (fun x => slc φ (Function.update l i x)) := fun l => (fin_fin' h i (slice_mem hs l i)).sm
  let Q : Matrix (Fin (m i)) (Fin (m i)) 𝕜 → Prop := fun Y => DD J i Y (slc φ) ∈ Sg V S
  have ad : ∀ X Y, Q X → Q Y → Q (X + Y) := fun X Y a b => by
    have e : DD J i (X + Y) (slc φ) = DD J i X (slc φ) + DD J i Y (slc φ) :=
      funext fun l => congrFun (Stab.lie_add (fl _) (sm l) X Y) (l i)
    show DD J i (X + Y) (slc φ) ∈ Sg V S
    rw [e]; exact add_mem a b
  have z : Q 0 := by
    have e : DD J i 0 (slc φ) = 0 := funext fun l => congrFun (Stab.lie_zero (fl _) (sm l)) (l i)
    show DD J i 0 (slc φ) ∈ Sg V S
    rw [e]; exact zero_mem _
  rw [matrix_eq_sum_single Y]
  refine Finset.sum_induction _ Q ad z fun a _ => Finset.sum_induction _ Q ad z fun b _ => ?_
  show DD J i (single a b (Y a b)) (slc φ) ∈ Sg V S
  rw [leviDerivative_single h G I P fl sj hM]
  exact sub_mem ⟨_, fix_lie P hR sj hV hφ _, rfl⟩ (Submodule.smul_mem _ _ ⟨φ, hφ, rfl⟩)
end lie
end InducedModule.InducedIrreducibilityAveraging
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibilityAveraging
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK GLFin Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
theorem inVar_mem_sliceSpace (h : ∀ i, 0 < m i) (hG : Grp) (hI : InducedModuleBasicProperties) (hP : PlaceStructureHolds) {V : Submodule ℂ (Fa K (∑ i, m i))} (hV : IsAdelicLieCompactSubmodule V)
    (hVM : V ≤ globalInducedModule π) {S : Finset (Pl K)} (i : Fin r) (a : Fa K (m i) →ₗ[ℂ] Fa K (m i)) (ha : a ∈ operatorsAtInfinityAndS (AutomorphicRepComparison.fin (π i)) S)
    {u : AdelicLeviFunction K m} (hu : u ∈ Sg V S) : inVar i a u ∈ Sg V S := by
  rcases ha with ⟨v, hv, g, ha⟩ | ⟨k, hk, ha⟩ | ⟨w, X, ha⟩ | ⟨w, X, ha⟩
  · rw [show inVar i a u = rt (Pi.mulSingle i _ : AdelicLevi K m) u from inVar_eq_rightTranslate (H := fun i => GK K (m i)) i a _ ha u]
    exact rightTranslate_mem_sliceSpace hG (fun φ hφ => by rw [leviEmbedding_mulSingle_finite]; exact rightTranslate_finite_mem_fixed hP hV hv _ hφ) hu
  · rw [show inVar i a u = rt (Pi.mulSingle i _ : AdelicLevi K m) u from inVar_eq_rightTranslate (H := fun i => GK K (m i)) i a _ ha u]
    exact rightTranslate_mem_sliceSpace hG (fun φ hφ => rightTranslate_archimedeanCompact_mem_fixed hG hV i hk hφ) hu
  · obtain ⟨φ, hφ, rfl⟩ := hu
    rw [inVar_lie (J := fun n => jR (ι := Fin n) w) i a X ha (Stab.slc_mem_finiteVectorTensor h hI (hVM (mem_fixedAwayFrom.1 hφ).1))]
    refine leviDerivative_mem_sliceSpace (R := fun n => pRe w) h hG hI ((hP K).1.1 w) (fun _ => Stab.isLinearOneParameterFlow_real w)
      (fun n U hU ψ hψ X => (hU ψ hψ).1.1 w X) hV hVM (fun n k hk => ?_) hφ i X
    show k.1.1 w = 1
    rw [(mem_compactSubgroupAwayFrom.1 hk).2.1]; rfl
  · obtain ⟨φ, hφ, rfl⟩ := hu
    rw [inVar_lie (J := fun n => jC (ι := Fin n) w) i a X ha (Stab.slc_mem_finiteVectorTensor h hI (hVM (mem_fixedAwayFrom.1 hφ).1))]
    refine leviDerivative_mem_sliceSpace (R := fun n => complexPlaceProjection w) h hG hI ((hP K).1.2 w) (fun _ => Stab.isLinearOneParameterFlow_complex w)
      (fun n U hU ψ hψ X => ((hU ψ hψ).1.2 w).1 X) hV hVM (fun n k hk => ?_) hφ i X
    show k.1.2 w = 1
    rw [(mem_compactSubgroupAwayFrom.1 hk).2.1]; rfl
theorem mem_sliceVanishing {C : Subgroup (GK K (∑ i, m i))} {ψ : Fa K (∑ i, m i)} :
    ψ ∈ inducedVanishingOn π C ↔ ψ ∈ globalInducedModule π ∧ ∀ k ∈ C, slc (rt k ψ) = 0 := by
  unfold inducedVanishingOn
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  rfl
theorem rightTranslate_mem_of_mem_maximalCompact {n : ℕ} {V : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) {φ : Fa K n} (hφ : φ ∈ V) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) :
    rt k φ ∈ V := by
  obtain ⟨h1, h2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk
  have e : k = ((k.1, 1) : GK K n) * ((1, k.2) : GK K n) := Prod.ext (by simp) (by simp)
  rw [e, ← rightTranslate_rightTranslate₇]
  exact (hV _ ((hV φ hφ).2.2 _)).2.1 _ h1
theorem step1 (h : ∀ i, 0 < m i) (hG : Grp) (hI : InducedModuleBasicProperties) (hP : PlaceStructureHolds) (hT : TensorProductSimple) (hS : SphericalOutsideVectors) {S : Finset (Pl K)}
    (hsph : ∀ i, ∀ v ∉ S, ((π i).loc v).Sph) {V : Submodule ℂ (Fa K (∑ i, m i))} (hV : IsAdelicLieCompactSubmodule V) (hVM : V ≤ globalInducedModule π)
    {f₁ : Fa K (∑ i, m i)} (h1 : f₁ ∈ V) (h0 : f₁ ≠ 0) (hf₁ : ∀ k ∈ CompactSubgroupAwayFrom K _ S, rt k f₁ = f₁)
    {g : Fa K (∑ i, m i)} (hg : g ∈ globalInducedModule π) (hgf : ∀ k ∈ CompactSubgroupAwayFrom K _ S, rt k g = g) : g ∈ V ⊔ inducedVanishingOn π (CompactSubgroupAwayFrom K _ S) := by
  obtain ⟨i1, i2, i3, i4, -⟩ := hI K r m h π
  have hle : Sg V S ≤ prods fun i => (fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S : Set (Fa K (m i))) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact avg_prods hG h (Stab.slc_mem_finiteVectorTensor h hI (hVM (mem_fixedAwayFrom.1 hφ).1)) (rt_slc_eq_of_mem_KS hG (mem_fixedAwayFrom.1 hφ).2)
  have hne : Sg V S ≠ ⊥ := by
    intro e
    refine h0 (i4 f₁ (hVM h1) fun k hk => ?_)
    have : slc (rt k f₁) ∈ Sg V S := ⟨_, mem_fixedAwayFrom.2 ⟨rightTranslate_mem_of_mem_maximalCompact hV h1 hk, rightTranslate_fixed_awayFrom hk hf₁⟩, rfl⟩
    rw [e] at this
    exact (Submodule.mem_bot ℂ).1 this
  have hfix : ∀ i, fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S ≠ ⊥ := fun i e => hne (le_bot_iff.1 (hle.trans (Submodule.span_le.2 (by
    rintro _ ⟨φ, hφ, rfl⟩
    have h2 : φ i = 0 := by
      have : φ i ∈ fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S := hφ i
      rw [e] at this
      exact (Submodule.mem_bot ℂ).1 this
    exact (Submodule.mem_bot ℂ).2 (funext fun y => Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h2]; rfl))))))
  obtain ⟨-, -, h3, -⟩ := hT r (fun i => GK K (m i)) (fun i => fixedAwayFrom (AutomorphicRepComparison.fin (π i)) S) (fun i => operatorsAtInfinityAndS (AutomorphicRepComparison.fin (π i)) S)
    fun i => hS K (m i) (h i) (π i) S (hsph i) (hfix i)
  rcases h3 (Sg V S) hle (by
    rintro _ ⟨i, a, ha, rfl⟩ x hx
    exact inVar_mem_sliceSpace h hG hI hP hV hVM i a ha hx) with e | e
  · exact absurd e hne
  · have hs : slc g ∈ Sg V S := by
      rw [e]; exact avg_prods hG h (Stab.slc_mem_finiteVectorTensor h hI hg) (rt_slc_eq_of_mem_KS hG hgf)
    obtain ⟨φ, hφ, e'⟩ := hs
    have hφ' := mem_fixedAwayFrom.1 hφ
    have e2 : g = φ + (g - φ) := by abel
    rw [e2]
    refine Submodule.add_mem_sup hφ'.1 (mem_sliceVanishing.2 ⟨sub_mem hg (hVM hφ'.1), fun k hk => ?_⟩)
    have e3 : rt k (g - φ) = g - φ := funext fun x => by
      have a1 := congrFun (hgf k hk) x
      have a2 := congrFun (hφ'.2 k hk) x
      simp only [rt] at a1 a2
      show g (x * k) - φ (x * k) = g x - φ x
      rw [a1, a2]
    rw [e3, map_sub, e', sub_self]
end InducedModule.InducedIrreducibilityAveraging
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
namespace InducedIrreducibilityAveraging
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK GLFin Pl)
open TypeSpaceFiniteDim (Place PlaceCompactSubgroup PlaceProjectionKernel)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
def CompactSubgroupTrivialAt {n : ℕ} (T : Finset (Place K)) : Subgroup (GK K n) := StandardMaximalCompactAdelic K n ⊓ ⨅ u ∈ T, PlaceProjectionKernel u
theorem mem_compactSubgroupAt {n : ℕ} {T : Finset (Place K)} {k : GK K n} : k ∈ CompactSubgroupTrivialAt T ↔ k ∈ StandardMaximalCompactAdelic K n ∧ ∀ u ∈ T, k ∈ PlaceProjectionKernel (n := n) u := by
  simp only [CompactSubgroupTrivialAt, Subgroup.mem_inf, Subgroup.mem_iInf]
theorem sliceVanishing_anti {C C' : Subgroup (GK K (∑ i, m i))} (h : C ≤ C') : inducedVanishingOn π C' ≤ inducedVanishingOn π C := fun ψ hψ =>
  mem_sliceVanishing.2 ⟨(mem_sliceVanishing.1 hψ).1, fun k hk => (mem_sliceVanishing.1 hψ).2 k (h hk)⟩
def FixedVectorsInModuloVanishing (π : ∀ i, Cusp K (Fin (m i))) (V : Submodule ℂ (Fa K (∑ i, m i))) (S : Finset (Pl K)) (T : Finset (Place K)) : Prop :=
  ∀ g ∈ globalInducedModule π, (∀ k ∈ CompactSubgroupAwayFrom K _ S, rt k g = g) → g ∈ V ⊔ inducedVanishingOn π (CompactSubgroupTrivialAt T)
def StU (π : ∀ i, Cusp K (Fin (m i))) (V : Submodule ℂ (Fa K (∑ i, m i))) : Prop :=
  ∀ (u : Place K) (C : Subgroup (GK K (∑ i, m i))), C ≤ StandardMaximalCompactAdelic K _ → PlaceCompactSubgroup u ≤ C → ∀ f ∈ globalInducedModule π,
    (∀ k ∈ PlaceCompactSubgroup (n := ∑ i, m i) u, rt k f ∈ V ⊔ inducedVanishingOn π (C ⊓ PlaceProjectionKernel u)) → f ∈ V ⊔ inducedVanishingOn π C
theorem PT_step (hP : PlaceStructureHolds) (hM : IsAdelicLieCompactSubmodule (globalInducedModule π)) {V : Submodule ℂ (Fa K (∑ i, m i))} (hU : StU π V) {S : Finset (Pl K)}
    {T : Finset (Place K)} {u : Place K} (hu : u ∉ T) (hT : FixedVectorsInModuloVanishing π V S (insert u T)) : FixedVectorsInModuloVanishing π V S T := by
  intro g hg hf
  have hKl := (TypeSpaceFiniteDim.placeCompactSubgroup_decomp_properties (n := ∑ i, m i) hP u).2.2
  refine hU u (CompactSubgroupTrivialAt T) inf_le_left (fun k hk => mem_compactSubgroupAt.2 ⟨hKl hk, fun u' hu' => ?_⟩) g hg fun k hk => ?_
  · exact TypeSpaceFiniteDim.cross (u := u') (u' := u) (fun e : u' = u => hu (e ▸ hu')) hk
  · have := hT (rt k g) (rightTranslate_mem_of_mem_maximalCompact hM hg (hKl hk)) (rightTranslate_fixed_awayFrom (hKl hk) hf)
    refine sup_le_sup_left (sliceVanishing_anti fun x hx => ?_) V this
    refine mem_compactSubgroupAt.2 ⟨(mem_compactSubgroupAt.1 hx.1).1, fun u' hu' => ?_⟩
    rcases Finset.mem_insert.1 hu' with rfl | e
    · exact hx.2
    · exact (mem_compactSubgroupAt.1 hx.1).2 u' e
theorem PT_desc (hP : PlaceStructureHolds) (hM : IsAdelicLieCompactSubmodule (globalInducedModule π)) {V : Submodule ℂ (Fa K (∑ i, m i))} (hU : StU π V) {S : Finset (Pl K)}
    (D : Finset (Place K)) : ∀ T, FixedVectorsInModuloVanishing π V S (T ∪ D) → FixedVectorsInModuloVanishing π V S T := by
  induction D using Finset.induction_on with
  | empty => intro T h; simpa using h
  | insert u D hu ih =>
    intro T h
    have h1 : FixedVectorsInModuloVanishing π V S (insert u T) := ih _ (by rwa [Finset.insert_union, ← Finset.union_insert])
    by_cases e : u ∈ T
    · rwa [Finset.insert_eq_of_mem e] at h1
    · exact PT_step hP hM hU e h1
def T0 (S : Finset (Pl K)) : Finset (Place K) := Finset.univ.image Sum.inl ∪ S.image Sum.inr
theorem ct_of_finset_places {n : ℕ} (S : Finset (Pl K)) : CompactSubgroupTrivialAt (n := n) (T0 S) ≤ CompactSubgroupAwayFrom K n S := fun k hk => by
  obtain ⟨h1, h2⟩ := mem_compactSubgroupAt.1 hk
  have a : ∀ u : RP K ⊕ CP K, k ∈ PlaceProjectionKernel (n := n) (Sum.inl u) := fun u => h2 _ (by simp [T0])
  refine mem_compactSubgroupAwayFrom.2 ⟨h1, Prod.ext (funext fun w => ?_) (funext fun w => ?_), fun v hv => ?_⟩
  · exact MonoidHom.mem_ker.1 (a (.inl w))
  · exact MonoidHom.mem_ker.1 (a (.inr w))
  · exact MonoidHom.mem_ker.1 (h2 (Sum.inr v) (by simp [T0, hv]))
theorem exS {n : ℕ} {f : Fa K n} (hf : Fin' f) : ∃ S₀ : Finset (Pl K), ∀ k ∈ CompactSubgroupAwayFrom K n S₀, rt k f = f := by
  obtain ⟨U, hU, hfix⟩ := hf.lev
  obtain ⟨S₀, h₀⟩ := TypeSpaceFiniteDim.exists_finset_trivial_at_mem_open_subgroup hU
  refine ⟨S₀, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_compactSubgroupAwayFrom.1 hk
  have h4 := (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 h1).2
  have e1 : k = ((1, k.2) : GK K n) := Prod.ext h2 rfl
  funext g
  show f (g * k) = f g
  rw [e1]
  exact hfix _ (h₀ _ h4 fun v hv => h3 v hv) g
theorem compactSubgroupAwayFrom_anti {n : ℕ} {S S' : Finset (Pl K)} (h : S ⊆ S') : CompactSubgroupAwayFrom K n S' ≤ CompactSubgroupAwayFrom K n S := fun k hk =>
  mem_compactSubgroupAwayFrom.2 ⟨(mem_compactSubgroupAwayFrom.1 hk).1, (mem_compactSubgroupAwayFrom.1 hk).2.1, fun v hv => (mem_compactSubgroupAwayFrom.1 hk).2.2 v (h hv)⟩
theorem stable_bot₃ {n : ℕ} : IsAdelicLieCompactSubmodule (⊥ : Submodule ℂ (Fa K n)) := fun φ hφ => by
  have e : φ = 0 := (Submodule.mem_bot ℂ).1 hφ
  subst e
  have hl : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) X, lieDerivativeAlong j X (0 : Fa K n) ∈ (⊥ : Submodule ℂ (Fa K n)) :=
    fun j X => (Submodule.mem_bot ℂ).2 (funext fun g => by simp [lieDerivativeAlong])
  exact ⟨⟨fun w X => hl _ X, fun w => ⟨fun X => hl _ X, fun X => hl _ X⟩⟩, fun k _ => (Submodule.mem_bot ℂ).2 rfl,
    fun _ => (Submodule.mem_bot ℂ).2 rfl⟩
end InducedIrreducibilityAveraging
open InducedIrreducibilityAveraging in
theorem inducedIrreducibleImplication_holds : InducedIrreducibleImplication := by
  intro hA2 hT hLU hSA hStA hStF hSph Sch K _ _ r m h π x hx hUm
  have hne := InducedIrreducibleQuotient.inducedModule_ne_bot ind0 hA2 h π
  have hM := indSt K r m h π
  refine ⟨stable_bot₃, hM, bot_lt_iff_ne_bot.2 hne, fun V hV _ hVM => ?_⟩
  by_cases e : V = ⊥
  · exact Or.inl e
  refine Or.inr (le_antisymm hVM fun f hf => ?_)
  obtain ⟨f₁, h1, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  have hfin : ∀ {φ}, φ ∈ globalInducedModule π → AutomorphicRepComparison.Fin' φ := fun hφ => (((ind0 K r m h π).1 _).1 hφ).1
  obtain ⟨Sf, hSf⟩ := exS (hfin hf)
  obtain ⟨S1, hS1⟩ := exS (hfin (hVM h1))
  classical
  let S2 := (Filter.eventually_cofinite.1 (InducedIrreducibleQuotient.sph_ev π)).toFinset
  have hs2 : ∀ i, ∀ v ∉ S2 ∪ Sf ∪ S1, ((π i).loc v).Sph := fun i v hv => by
    have : v ∉ S2 := fun c => hv (by simp [c])
    have c2 : ¬ ¬ ∀ i, ((π i).loc v).Sph := by simpa [S2] using this
    exact (not_not.1 c2) i
  have fA := fun {S' : Finset (RamanujanSelberg.Pl K)} (q : S' ⊆ S2 ∪ Sf ∪ S1) {φ : AutomorphicRepComparison.Fa K (∑ i, m i)}
    (hq : ∀ k ∈ CompactSubgroupAwayFrom K _ S', SymplecticTransfer.rt k φ = φ) => fun k (hk : k ∈ CompactSubgroupAwayFrom K _ (S2 ∪ Sf ∪ S1)) => hq k (compactSubgroupAwayFrom_anti q hk)
  have ff := fA (S' := Sf) (fun v hv => by simp [hv]) hSf
  have f1 := fA (S' := S1) (fun v hv => by simp [hv]) hS1
  have hU : StU π V := by
    rintro ((w | w) | v) C hC hk g hg hy
    · obtain ⟨M, hD⟩ := (hLU K r m h π x hx hUm).1 w
      exact (hStA K r m h π).1 w M hD ((hSA K r m h π x hx hne).1 w M hD) C hC (fun k hk' => hk ⟨k, hk', rfl⟩) V hVM hV g hg
        fun k hk' => hy _ ⟨k, hk', rfl⟩
    · obtain ⟨M, hD⟩ := (hLU K r m h π x hx hUm).2 w
      exact (hStA K r m h π).2 w M hD ((hSA K r m h π x hx hne).2 w M hD) C hC (fun k hk' => hk ⟨k, hk', rfl⟩) V hVM hV g hg
        fun k hk' => hy _ ⟨k, hk', rfl⟩
    · exact hStF K r m h π v (((locQ Sch K r m h π v).2 (fun _ => x) (fun i => hx i) fun _ _ _ => le_rfl).2 fun _ _ => rfl) C hC
        (fun k hk' => hk ⟨k, hk', rfl⟩) V hVM hV g hg fun k hk' => hy _ ⟨k, hk', rfl⟩
  have hT0 : FixedVectorsInModuloVanishing π V (S2 ∪ Sf ∪ S1) (∅ ∪ T0 (S2 ∪ Sf ∪ S1)) := fun g hg hgf => by
    rw [Finset.empty_union]
    exact sup_le_sup_left (sliceVanishing_anti (ct_of_finset_places _)) V (step1 h grp ind0 placeStructure_holds hT hSph hs2 hV hVM h1 h0 f1 hg hgf)
  have hfin2 := PT_desc placeStructure_holds hM hU _ ∅ hT0 f hf ff
  have hz : inducedVanishingOn π (CompactSubgroupTrivialAt (n := ∑ i, m i) ∅) = ⊥ := (Submodule.eq_bot_iff _).2 fun ψ hψ => by
    obtain ⟨a1, a2⟩ := mem_sliceVanishing.1 hψ
    obtain ⟨-, -, -, i4, -⟩ := ind0 K r m h π
    exact i4 ψ a1 fun k hk => a2 k (mem_compactSubgroupAt.2 ⟨hk, fun u hu => absurd hu (Finset.notMem_empty u)⟩)
  rwa [hz, sup_bot_eq] at hfin2
end InducedModule
end
end
