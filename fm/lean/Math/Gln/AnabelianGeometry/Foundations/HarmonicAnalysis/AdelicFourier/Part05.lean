import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.CharacterSumIndex
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.ElementaryDivisors
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {I : Type} [Fintype I]

def AdelicVectorLattice (E : I → B.HDiv ka K) : AddSubgroup (PlaceIndexedVector ka K I) := AddSubgroup.pi Set.univ fun i => FunctionFieldLFunctionRoots₂.repartitionAddSubgroup (E i)
omit [Fintype I] in
theorem mem_adelicVectorLattice_iff {E : I → B.HDiv ka K} {u : PlaceIndexedVector ka K I} : u ∈ AdelicVectorLattice E ↔ ∀ i, u i ∈ PadicSections.K.RrA (E i) :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem relIndex_adelicVectorLattice_eq_card_zpow [Finite ka] [CharZero Om] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {E : I → B.HDiv ka K} {F : B.HDiv ka K} (h : ∀ i, E i ≤ F) :
    (((AdelicVectorLattice E).relIndex (AdelicVectorLattice fun _ => F) : ℕ) : Om) = (Nat.card ka : Om) ^ (Fintype.card I * F.deg - (∑ i, E i).deg) := by
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h0 : ∀ i, 0 ≤ (F - E i).deg := fun i =>
    Finset.sum_nonneg fun V _ => mul_nonneg (sub_nonneg.2 (h i) V) (Int.natCast_nonneg _)
  have h1 : ∀ i, (FunctionFieldLFunctionRoots₂.repartitionAddSubgroup (E i)).relIndex (FunctionFieldLFunctionRoots₂.repartitionAddSubgroup F) = Nat.card ka ^ (F - E i).deg.toNat := fun i => by
    simpa using FunctionFieldLFunctionRoots₂.relIndex_repartitionAddSubgroup_sub hB _ (F - E i) (sub_nonneg.2 (h i)) rfl F
  rw [AdelicVectorLattice, AdelicVectorLattice, relIndex_addSubgroup_pi_eq_prod, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_pow_eq_pow_sum, Nat.cast_pow, ← zpow_natCast]
  congr 1
  have h2 : ∀ i, (F - E i).deg = F.deg - (E i).deg := fun i => (B.degHom ka K).map_sub _ _
  have h3 : (∑ i, E i).deg = ∑ i, (E i).deg := map_sum (B.degHom ka K) _ _
  rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => (Int.toNat_of_nonneg (h0 i)).trans (h2 i), Finset.sum_sub_distrib, h3]
  simp

def AdelicDotProductMap (x : PlaceIndexedVector ka K I) : PlaceIndexedVector ka K I →ₗ[ka] (P ka K → K) where
  toFun u := fun V => ∑ i, u i V * x i V
  map_add' u v := by funext V; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by funext V; simp [Finset.smul_sum]
theorem adelicDotProductMap_mulVec_eq_transpose (g : P ka K → Matrix I I K) (u x : PlaceIndexedVector ka K I) :
    AdelicDotProductMap x (mv g u) = fun V => ∑ i, u i V * mv (fun V => (g V).transpose) x i V := by
  funext V
  change ∑ i, mv g u i V * x i V = _
  simp only [mv, Finset.sum_mul, Finset.mul_sum, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem adelicFourier_auxiliary_holds : AdelicVectorChangeOfVariables := by
  intro ka K Om _ _ _ _ gen K0 om ψ _ ⟨_, hK, _, _, hW, hψ⟩ I _ Φ Φ' g g' D ⟨D₁, D₂, S, h21, F1, F2, hs, hS, hF⟩ hg ha hd
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨a, T, aD, Ts, T1, T2⟩ := exists_adelic_elementary_divisors hB hψ hg ha hd
  obtain ⟨E₁, e1⟩ := (Set.finite_range fun i => D₁ + a i).bddAbove
  obtain ⟨E₂, e2⟩ := ((Set.finite_range fun i => D₂ + a i).insert E₁).bddBelow
  have e21 : E₂ ≤ E₁ := e2 (Set.mem_insert _ _)
  replace e1 : ∀ i, D₁ + a i ≤ E₁ := fun i => e1 ⟨i, rfl⟩
  replace e2 : ∀ i, E₂ ≤ D₂ + a i := fun i => e2 (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let M : B.HDiv ka K → AddSubgroup (PlaceIndexedVector ka K I) := fun E => (AdelicVectorLattice fun i => E + a i).comap T.toAddMonoidHom
  have mM : ∀ E u, u ∈ M E ↔ InV E (mv g u) := fun E u => mem_adelicVectorLattice_iff.trans (T2 E u).symm
  let N : B.HDiv ka K → AddSubgroup (PlaceIndexedVector ka K I) := fun E => AdelicVectorLattice fun _ => E
  have mN : ∀ E u, u ∈ N E ↔ InV E u := fun E u => mem_adelicVectorLattice_iff
  have h2 : N E₂ ≤ M D₂ := fun u hu => mem_adelicVectorLattice_iff.2 fun i => boundedAdeles_mono (e2 i) ((T1 _ _).2 ((mN _ _).1 hu) i)
  have h : M D₂ ≤ M D₁ := fun u hu => (mM _ _).2 fun i => boundedAdeles_mono h21 ((mM _ _).1 hu i)
  have h1 : M D₁ ≤ N E₁ := fun u hu => (mN _ _).2 ((T1 _ _).1 fun i => boundedAdeles_mono (e1 i) (mem_adelicVectorLattice_iff.1 hu i))
  have i1 : (((N E₂).relIndex (N E₁) : ℕ) : Om) = _ := relIndex_adelicVectorLattice_eq_card_zpow hB fun _ => e21
  have i2 : (((M D₂).relIndex (N E₁) : ℕ) : Om) = (Nat.card ka : Om) ^ (Fintype.card I * E₁.deg - (∑ i, (D₂ + a i)).deg) := by
    have : N E₁ = (N E₁).comap T.toAddMonoidHom := by
      ext u
      exact (mN _ _).trans ((T1 _ _).symm.trans (mN _ _).symm)
    rw [AddSubgroup.relIndex_comap, this, AddSubgroup.map_comap_eq_self_of_surjective Ts]
    exact relIndex_adelicVectorLattice_eq_card_zpow hB fun i => (add_le_add_left h21 _).trans (e1 i)
  have dg : ∀ E : B.HDiv ka K, (∑ _i : I, E).deg = Fintype.card I * E.deg := fun E => by
    have : (∑ _i : I, E).deg = ∑ _i : I, E.deg := map_sum (B.degHom ka K) _ _
    simpa using this
  have d2 : (∑ i, (D₂ + a i)).deg = Fintype.card I * D₂.deg + D.deg := by
    rw [Finset.sum_add_distrib, aD, ← dg]
    exact (B.degHom ka K).map_add _ _
  obtain ⟨R, hr, hR⟩ := exists_representatives_of_relIndex_ne_zero (N₁ := N E₁) (N₂ := N E₂) fun e => zpow_ne_zero _ q0 (i1.symm.trans (by rw [e, Nat.cast_zero]))
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h2 (h.trans h1), Nat.cast_mul, i2, d2, dg, ← eq_div_iff (zpow_ne_zero _ q0),
    ← zpow_sub₀ q0] at i1
  have G1 : ∀ y, Φ (mv g y) ≠ 0 → y ∈ M D₁ := fun y e => (mM _ _).2 (F1 _ e)
  have G2 : ∀ y, ∀ u ∈ M D₂, Φ (mv g (y + u)) = Φ (mv g y) := fun y u hu =>
    (congrArg Φ ((AdelicMulVecMap g).map_add y u)).trans (F2 _ _ ((mM _ _).1 hu))
  refine ⟨E₁, E₂, R, e21, fun y e => (mN _ _).1 (h1 (G1 y e)), fun y u hu => G2 y u (h2 ((mN _ _).2 hu)),
    fun y hy => (mN _ _).1 (hr y hy), fun y hy => by simpa only [mN] using hR y ((mN _ _).2 hy), fun x hx => ?_⟩
  have hx' : AdV (mv (fun V => (g' V).transpose) x) := fun i => by
    have := Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => adele_mul_mem hW ((ha j).2 i) (hx j)
    convert this using 1
    funext V
    simp [mv]
  have c : (∀ u ∈ M D₂, (om ∘ₗ AdelicDotProductMap x) u = 0) ↔
      ∀ u, InV D₂ u → om (fun V => ∑ i, u i V * mv (fun V => (g' V).transpose) x i V) = 0 := by
    refine ⟨fun q u hu => ?_, fun q u hu => ?_⟩
    · rw [← adelicDotProductMap_mulVec_eq_transpose]
      exact q _ ((mM _ _).2 (by rwa [adelic_mulVec_mulVec_of_mul_eq_one hg]))
    · have := q _ ((mM _ _).1 hu)
      rwa [← adelicDotProductMap_mulVec_eq_transpose, adelic_mulVec_mulVec_of_mul_eq_one fun V => mul_eq_one_comm.1 (hg V)] at this
  beta_reduce
  rw [hF _ hx']
  by_cases q : ∀ u, InV E₂ u → om (fun V => ∑ i, u i V * x i V) = 0
  · have := sum_mul_addChar_eq_ite_relIndex_mul (S := S) (s := mv g') h2 h h1
      (fun c u hu => mem_adelicVectorLattice_iff.2 fun i => by
        have := Submodule.smul_mem _ c (mem_adelicVectorLattice_iff.1 hu i)
        simpa using this) hr hR (fun r e => (mM _ _).2 (by rw [adelic_mulVec_mulVec_of_mul_eq_one hg]; exact hs r e))
      (fun y hy => by
        have e : ∀ r, mv g (y - mv g' r) = mv g y - r := fun r =>
          ((AdelicMulVecMap g).map_sub y _).trans (congrArg _ (adelic_mulVec_mulVec_of_mul_eq_one hg r))
        simpa only [mM, e] using hS _ ((mM _ _).1 hy))
      G1 G2 (om ∘ₗ AdelicDotProductMap x) hψ fun u hu => q u ((mN _ _).1 hu)
    rw [if_pos q]
    refine Eq.trans ?_ (congrArg _ this.symm)
    by_cases q' : ∀ u ∈ M D₂, (om ∘ₗ AdelicDotProductMap x) u = 0
    · rw [if_pos q', if_pos (c.1 q'), i1, ← mul_assoc, ← mul_assoc, ← zpow_add₀ q0, ← zpow_add₀ q0]
      congr 1
      · congr 1
        ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [adelic_mulVec_mulVec_of_mul_eq_one hg, LinearMap.comp_apply, adelicDotProductMap_mulVec_eq_transpose, pr]
    · rw [if_neg q', if_neg (mt c.2 q'), mul_zero, mul_zero]
  · rw [if_neg q, if_neg fun q' => q fun u hu => c.2 q' u (h2 ((mN _ _).2 hu)), mul_zero]
end PadicSections.G.FunctionFieldLanglands.B2
