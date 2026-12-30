import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Chart
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedNeighbours
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} {C : Cx D c H} {y : bT D c →+* L}

theorem galK_inv {g : AbsGaloisRat} (h : GalK D g) : GalK D g⁻¹ := by
  refine ⟨inv_mem h.1, fun x hx => ?_⟩
  have := D.nK
  have hle : D.K.map (g : AbsGaloisRat).toAlgHom ≤ D.K := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.2 z hz
  have e : D.K.map (g : AbsGaloisRat).toAlgHom = D.K := IntermediateField.eq_of_le_of_finrank_eq hle
    ((D.K.intermediateFieldMap g).toLinearEquiv.finrank_eq.symm)
  rw [← e] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  show g.symm (g z) ∈ D.K
  rw [AlgEquiv.symm_apply_apply]
  exact hz

theorem matrixAtPoint_one (y : bT D c →+* L) {rk : ℕ → ℕ} (hR : HasAttainedRank y rk) :
    matrixFamilyAtPoint y (fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  ext a b
  rw [matY_apply, Matrix.one_apply, ← map_one y, ← map_zero y, ← apply_ite y]
  refine ev_congr y hR fun n hn => ?_
  change _ = rankAtPoint y rk at hn
  have ha : a.val < rk n := lt_of_lt_of_eq a.2 hn.symm
  have hb : b.val < rk n := lt_of_lt_of_eq b.2 hn.symm
  rw [pad_at, dif_pos ⟨ha, hb⟩, Matrix.one_apply]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Fin.ext_iff]
    exact fun h => absurd (Fin.ext h) hab

abbrev DegreeSquareMatrix (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) :=
  Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L

def Nice (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) (T : DegreeSquareMatrix C y i) : Prop :=
  (∀ x ∈ C.CyclesAtPoint y i, T *ᵥ x ∈ C.CyclesAtPoint y i) ∧ ∀ x ∈ C.Bc y i, T *ᵥ x ∈ C.Bc y i

def CommuteOnCohomology (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) (T U : DegreeSquareMatrix C y i) : Prop :=
  ∀ x ∈ C.CyclesAtPoint y i, Eqv y C i (T *ᵥ (U *ᵥ x)) (U *ᵥ (T *ᵥ x))

variable {i : ℕ} {T U E : DegreeSquareMatrix C y i}

theorem Nice.eqv (hT : Nice C y i T) {u v : Fin (rankAtPoint y fun n => C.rk n i) → L} (h : Eqv y C i u v) :
    Eqv y C i (T *ᵥ u) (T *ᵥ v) := by
  unfold Eqv
  rw [← mulVec_sub]
  exact hT.2 _ h

theorem CommuteOnCohomology.symm (h : CommuteOnCohomology C y i T U) : CommuteOnCohomology C y i U T := fun x hx => (h x hx).symm

theorem nice_algebraMap (a : L) : Nice C y i (algebraMap L (DegreeSquareMatrix C y i) a) := by
  constructor <;> intro x hx <;> rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  · exact (C.CyclesAtPoint y i).smul_mem a hx
  · exact (C.Bc y i).smul_mem a hx

theorem commuteOnCohomology_algebraMap (a : L) : CommuteOnCohomology C y i E (algebraMap L (DegreeSquareMatrix C y i) a) := by
  intro x _
  simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
  exact Eqv.refl _

theorem Nice.add (hT : Nice C y i T) (hU : Nice C y i U) : Nice C y i (T + U) := by
  constructor <;> intro x hx <;> rw [add_mulVec]
  · exact (C.CyclesAtPoint y i).add_mem (hT.1 x hx) (hU.1 x hx)
  · exact (C.Bc y i).add_mem (hT.2 x hx) (hU.2 x hx)

theorem Nice.mul (hT : Nice C y i T) (hU : Nice C y i U) : Nice C y i (T * U) := by
  constructor <;> intro x hx <;> rw [← mulVec_mulVec]
  · exact hT.1 _ (hU.1 x hx)
  · exact hT.2 _ (hU.2 x hx)

theorem CommuteOnCohomology.add (hT : CommuteOnCohomology C y i E T) (hU : CommuteOnCohomology C y i E U) : CommuteOnCohomology C y i E (T + U) := by
  intro x hx
  simp only [add_mulVec, mulVec_add]
  exact (hT x hx).add (hU x hx)

theorem CommuteOnCohomology.mul (hnT : Nice C y i T) (hnU : Nice C y i U) (hT : CommuteOnCohomology C y i E T) (hU : CommuteOnCohomology C y i E U) :
    CommuteOnCohomology C y i E (T * U) := by
  intro x hx
  simp only [← mulVec_mulVec]
  exact (hT _ (hnU.1 x hx)).trans (hnT.eqv (hU x hx))

theorem Nice.pow (hT : Nice C y i T) : ∀ k : ℕ, Nice C y i (T ^ k)
  | 0 => by rw [pow_zero, ← map_one (algebraMap L (DegreeSquareMatrix C y i))]; exact nice_algebraMap 1
  | k + 1 => by rw [pow_succ]; exact (Nice.pow hT k).mul hT

theorem CommuteOnCohomology.pow (hn : Nice C y i T) (hT : CommuteOnCohomology C y i E T) : ∀ k : ℕ, CommuteOnCohomology C y i E (T ^ k)
  | 0 => by rw [pow_zero, ← map_one (algebraMap L (DegreeSquareMatrix C y i))]; exact commuteOnCohomology_algebraMap 1
  | k + 1 => by rw [pow_succ]; exact CommuteOnCohomology.mul (hn.pow k) hn (CommuteOnCohomology.pow hn hT k) hT

theorem Nice.sub_smul_one_preserves (hT : Nice C y i T) (a : L) : Nice C y i (T - a • (1 : DegreeSquareMatrix C y i)) := by
  rw [sub_eq_add_neg, ← neg_smul, ← Algebra.algebraMap_eq_smul_one]
  exact hT.add (nice_algebraMap _)

theorem CommuteOnCohomology.commute_sub_smul_one (hT : CommuteOnCohomology C y i E T) (a : L) : CommuteOnCohomology C y i E (T - a • (1 : DegreeSquareMatrix C y i)) := by
  rw [sub_eq_add_neg, ← neg_smul, ← Algebra.algebraMap_eq_smul_one]
  exact hT.add (commuteOnCohomology_algebraMap _)

abbrev tY (C : Cx D c H) (y : bT D c →+* L) (t : bT D c) (i : ℕ) : DegreeSquareMatrix C y i := matrixFamilyAtPoint y fun n => C.opT n (t.at n) i

theorem preservesCycles_of_chainMap (hR : RanksAttained y C) {S : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (hS : IsChainMapFamily S) (i : ℕ) :
    Nice C y i (matrixFamilyAtPoint y fun n => S n i) :=
  ⟨fun _ hx => chainMap_mulVec_mem_cocycles hR hS hx, fun _ hx => chainMap_mulVec_mem_coboundaries hR hS hx⟩

theorem preservesCycles_heckeOperator (hR : RanksAttained y C) (t : bT D c) (i : ℕ) : Nice C y i (tY C y t i) :=
  preservesCycles_of_chainMap hR (S := fun n i => C.opT n (t.at n) i) (fun n => C.opT_isChain n (t.at n)) i

theorem com_tY_tY (hR : RanksAttained y C) (s t : bT D c) (i : ℕ) : CommuteOnCohomology C y i (tY C y s i) (tY C y t i) :=
  fun _ hx => opT_comm_on_cohomology hR s t hx

theorem mem_cycles_of_mem_genEigen {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) : x ∈ C.CyclesAtPoint y i := hx.1

theorem ge_map (hR : RanksAttained y C) (hT : Nice C y i T) (hc : ∀ t, CommuteOnCohomology C y i T (tY C y t i))
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) : T *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  refine ⟨hT.1 x hx.1, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  refine ⟨k, ?_⟩
  show (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) ^ k *ᵥ (T *ᵥ x) ∈ C.Bc y i
  have e := CommuteOnCohomology.pow ((preservesCycles_heckeOperator hR t i).sub_smul_one_preserves (y t)) ((hc t).commute_sub_smul_one (y t)) k x hx.1
  have h := (C.Bc y i).sub_mem (hT.2 _ hk) e
  rwa [sub_sub_cancel] at h

theorem mem_genEigen_of_mem_boundaries₂ (hR : RanksAttained y C) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) : x ∈ C.GeneralizedEigenvectorsAtPoint y i :=
  ⟨mem_Zc_of_mem_Bc hR hx, fun _ => ⟨0, by rw [pow_zero, one_mulVec]; exact hx⟩⟩

theorem ge_eqv (hR : RanksAttained y C) {x x' : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) (h : Eqv y C i x x') :
    x' ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  have hz : x' ∈ C.CyclesAtPoint y i := by
    have := (C.CyclesAtPoint y i).sub_mem hx.1 (mem_Zc_of_mem_Bc hR h)
    rwa [sub_sub_cancel] at this
  refine ⟨hz, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  refine ⟨k, ?_⟩
  have e := (((preservesCycles_heckeOperator hR t i).sub_smul_one_preserves (y t)).pow k).eqv h
  have := (C.Bc y i).sub_mem hk e
  rwa [sub_sub_cancel] at this

def heckeListOperatorAtPoint (C : Cx D c H) (y : bT D c →+* L) (l : List (bT D c × L)) (i : ℕ) : DegreeSquareMatrix C y i :=
  (l.map fun p => p.2 • tY C y p.1 i).sum

theorem eigen_exists (hR : RanksAttained y C) (hE : ∀ t, CommuteOnCohomology C y i E (tY C y t i)) (l : List (bT D c × L))
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) (hn : x ∉ C.Bc y i) (hEx : E *ᵥ x ∈ C.Bc y i) :
    ∃ z ∈ C.GeneralizedEigenvectorsAtPoint y i, z ∉ C.Bc y i ∧ E *ᵥ z ∈ C.Bc y i ∧
      ∀ p ∈ l, Eqv y C i (tY C y p.1 i *ᵥ z) (y p.1 • z) := by
  induction l with
  | nil => exact ⟨x, hx, hn, hEx, fun p hp => absurd hp (List.not_mem_nil)⟩
  | cons q l ih =>
    obtain ⟨z, hz, hzn, hzE, hzl⟩ := ih
    set N : DegreeSquareMatrix C y i := tY C y q.1 i - y q.1 • 1 with hN
    have nN : Nice C y i N := (preservesCycles_heckeOperator hR _ _).sub_smul_one_preserves _
    have hex : ∃ k, N ^ k *ᵥ z ∈ C.Bc y i := hz.2 q.1
    have h0 : Nat.find hex ≠ 0 := fun h => hzn (by simpa [h] using Nat.find_spec hex)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have cN : ∀ t, CommuteOnCohomology C y i (tY C y t i) (N ^ k) := fun t => CommuteOnCohomology.pow nN ((com_tY_tY hR t q.1 i).commute_sub_smul_one _) k
    have hkn : N ^ k *ᵥ z ∉ C.Bc y i := Nat.find_min hex (by omega)
    refine ⟨N ^ k *ᵥ z, ge_map hR (nN.pow k) (fun t => (cN t).symm) hz, hkn, ?_, fun p hp => ?_⟩
    · have e := CommuteOnCohomology.pow nN ((hE q.1).commute_sub_smul_one _) k z hz.1
      have := (C.Bc y i).add_mem e ((nN.pow k).2 _ hzE)
      rwa [sub_add_cancel] at this
    rcases List.mem_cons.1 hp with rfl | hp
    · have h1 : N *ᵥ (N ^ k *ᵥ z) ∈ C.Bc y i := by
        rw [mulVec_mulVec, ← pow_succ']
        have := Nat.find_spec hex
        rwa [hk] at this
      rw [hN, sub_mulVec, smul_mulVec, one_mulVec] at h1
      exact h1
    · have e1 := cN p.1 z hz.1
      have e2 := (nN.pow k).eqv (hzl p hp)
      rw [mulVec_smul] at e2
      exact e1.trans e2

theorem ge_fix (hR : RanksAttained y C) (hnE : Nice C y i E) (hid : E * E = E) (hE : ∀ t, CommuteOnCohomology C y i E (tY C y t i))
    (l : List (bT D c × L)) (hl : ∀ x ∈ C.CyclesAtPoint y i, Eqv y C i (E *ᵥ x) (heckeListOperatorAtPoint C y l i *ᵥ x))
    (hs : (l.map fun p => p.2 * y p.1).sum ≠ 0) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) :
    Eqv y C i x (E *ᵥ x) := by
  by_contra hn
  have nI : Nice C y i (1 - E) := by
    rw [show (1 : DegreeSquareMatrix C y i) - E = algebraMap L _ 1 + algebraMap L _ (-1) * E by simp [sub_eq_add_neg]]
    exact (nice_algebraMap 1).add ((nice_algebraMap _).mul hnE)
  have cI : ∀ t, CommuteOnCohomology C y i (1 - E) (tY C y t i) := fun t z hz => by
    simp only [sub_mulVec, one_mulVec, mulVec_sub]
    have := (C.Bc y i).neg_mem (hE t z hz)
    show _ - _ ∈ C.Bc y i
    convert this using 1
    abel
  have hx0 : (1 - E) *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y i := ge_map hR nI cI hx
  have hn0 : (1 - E) *ᵥ x ∉ C.Bc y i := by rwa [sub_mulVec, one_mulVec]
  have hE0 : E *ᵥ ((1 - E) *ᵥ x) ∈ C.Bc y i := by
    rw [mulVec_mulVec, mul_sub, mul_one, hid, sub_self, zero_mulVec]
    exact zero_mem _
  obtain ⟨z, hz, hzn, hzE, hzl⟩ := eigen_exists hR hE l hx0 hn0 hE0
  have hsum : ∀ l' : List (bT D c × L), (∀ p ∈ l', Eqv y C i (tY C y p.1 i *ᵥ z) (y p.1 • z)) →
      Eqv y C i (heckeListOperatorAtPoint C y l' i *ᵥ z) ((l'.map fun p => p.2 * y p.1).sum • z) := by
    intro l'
    induction l' with
    | nil => intro _; simp [heckeListOperatorAtPoint, Eqv]
    | cons q l' ih =>
      intro h
      simp only [heckeListOperatorAtPoint, List.map_cons, List.sum_cons, add_mulVec, add_smul, smul_mulVec, mul_smul]
      exact (Eqv.smul q.2 (h q List.mem_cons_self)).add (ih fun p hp => h p (List.mem_cons_of_mem q hp))
  have h1 : Eqv y C i (E *ᵥ z) _ := (hl z hz.1).trans (hsum l hzl)
  have h2 := (C.Bc y i).sub_mem hzE h1
  rw [sub_sub_cancel] at h2
  exact hzn (by simpa [smul_smul, inv_mul_cancel₀ hs] using (C.Bc y i).smul_mem ((l.map fun p => p.2 * y p.1).sum)⁻¹ h2)

end ArtinGaloisProofs.UnobstructedNeighbours
end
