import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
section
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def SelfDual (t : ℕ) (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (c : F) : Prop := ∀ v : RankFourIndex → F,
  (∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ) ↔
    ∀ v' ∈ Λ, ∃ (s : ℕ) (x : 𝓞 F), s.Coprime t ∧ (s : F) * (c * hermitianProduct₂ v v') = algebraMap (𝓞 F) F x
variable {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {c : F}
theorem pair_mem (h : SelfDual t Λ c) {v v' : RankFourIndex → F} (hv : v ∈ localisedLattice₂ t Λ) (hv' : v' ∈ localisedLattice₂ t Λ) :
    c * hermitianProduct₂ v v' ∈ primeToDenominatorRing F t := by
  obtain ⟨s', hs', h'⟩ := hv'
  obtain ⟨s, x, hs, hx⟩ := (h v).1 hv _ h'
  refine (mem_primeToDenominatorRing F).2 ⟨s * s', x, Nat.Coprime.mul_left hs hs', ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul F, hermitianProduct_smul_right]
  push_cast
  ring
theorem pair_conj_mem (h : SelfDual t Λ c) {v v' : RankFourIndex → F} (hv : v ∈ localisedLattice₂ t Λ) (hv' : v' ∈ localisedLattice₂ t Λ) :
    cmConj F c * hermitianProduct₂ v v' ∈ primeToDenominatorRing F t := by
  have := conj_mem_primeToDenominatorRing (pair_mem h hv' hv)
  rwa [map_mul, conj_hermitianProduct₂] at this
theorem mem_of_pair (h : SelfDual t Λ c) {v : RankFourIndex → F} (hv : ∀ v' ∈ Λ, c * hermitianProduct₂ v v' ∈ primeToDenominatorRing F t) :
    v ∈ localisedLattice₂ t Λ := by
  refine (h v).2 fun v' hv' => ?_
  obtain ⟨s, a, hs, ha⟩ := (mem_primeToDenominatorRing F).1 (hv v' hv')
  exact ⟨s, a, hs, ha⟩
theorem pairing (h : SelfDual t Λ c) (hc : c ≠ 0) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) {ρ : ℕ} (w z : Fin ρ → RankFourIndex → F)
    (hwz : ∀ i j, hermitianProduct₂ (w i) (z j) = if i = j then 1 else 0) :
    ∃ (u y : Fin ρ → RankFourIndex → F) (B C : Matrix (Fin ρ) (Fin ρ) F), (∀ i, u i ∈ localisedLattice₂ t Λ) ∧ (∀ i, y i ∈ localisedLattice₂ t Λ) ∧
      (∀ i j, c * hermitianProduct₂ (u i) (y j) = if i = j then 1 else 0) ∧ (∀ i, u i = ∑ j, B i j • w j) ∧
      ∀ i, w i = ∑ j, C i j • u j := by
  let πF : (RankFourIndex → F) →ₗ[F] (Fin ρ → F) := LinearMap.pi fun i => hermitianLinearForm (w i)
  have hπ : ∀ v i, πF v i = hermitianProduct₂ (w i) v := fun _ _ => rfl
  let P : Submodule (primeToDenominatorRing F t) (Fin ρ → F) := (localisedLattice₂ t Λ).map (πF.restrictScalars (primeToDenominatorRing F t))
  have : Module.Finite (primeToDenominatorRing F t) (localisedLattice₂ t Λ) := localisedLattice_finite₂ hfg
  have : Module.Finite (primeToDenominatorRing F t) P := Module.Finite.map _ _
  have hsp : Submodule.span F (P : Set (Fin ρ → F)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = πF (∑ j, x j • z j) := by
      ext i
      simp [hπ, hermitianProduct_sum_right₂, hermitianProduct_smul_right, hwz]
    rw [hx]
    have h1 : (∑ j, x j • z j) ∈ Submodule.span F (Λ : Set (RankFourIndex → F)) := hspan ▸ Submodule.mem_top
    have h2 : (Submodule.span F (Λ : Set (RankFourIndex → F))).map πF ≤ Submodule.span F (P : Set (Fin ρ → F)) :=
      (Submodule.map_span_le _ _ _).2 fun m hm => Submodule.subset_span ⟨m, mem_localisedLattice_of_mem₂ hm, rfl⟩
    exact h2 (Submodule.mem_map_of_mem h1)
  obtain ⟨β, hβ, hR⟩ := exists_basis P hsp
  choose y hy hyπ using fun j => Submodule.mem_map.1 (hβ j)
  have hyπ' : ∀ j, πF (y j) = β j := hyπ
  let A : Matrix (Fin ρ) (Fin ρ) F := fun j i => β.repr (Pi.single i 1) j
  have hA : ∀ x j, β.repr x j = ∑ i, A j i * x i := by
    intro x j
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin ρ → F) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, Finsupp.finsetSum_apply, A, mul_comm]
  let u : Fin ρ → RankFourIndex → F := fun j => ∑ i, cmConj F (A j i / c) • w i
  have hK : ∀ v j, c * hermitianProduct₂ (u j) v = β.repr (πF v) j := by
    intro v j
    simp only [u, hermitianProduct_sum_left₂, hermitianProduct_smul_left₂, cmConj_cmConj, hA, hπ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  let Y : Matrix (Fin ρ) (Fin ρ) F := fun i j => β j i
  have hAY : A * Y = 1 := by
    ext j k
    have := hA (β k) j
    rw [Module.Basis.repr_self_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Y]
    rw [← this]
    simp [eq_comm]
  have hYA : Y * A = 1 := mul_eq_one_comm.1 hAY
  refine ⟨u, y, fun j i => cmConj F (A j i / c), fun i j => cmConj F (c * Y i j), fun j => ?_, hy, fun i j => ?_,
    fun _ => rfl, fun i => ?_⟩
  · refine mem_of_pair h fun v' hv' => ?_
    rw [hK]
    exact hR _ ⟨v', mem_localisedLattice_of_mem₂ hv', rfl⟩ j
  · rw [hK, hyπ', Module.Basis.repr_self_apply]
    simp [eq_comm]
  · simp only [u, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, (cmConj F (c * Y i j) * cmConj F (A j k / c)) • w k = (if i = k then (1 : F) else 0) • w k := by
      intro k
      rw [← Finset.sum_smul]
      congr 1
      have h1 := congrFun (congrFun hYA i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [← map_one (cmConj F), ← map_zero (cmConj F), ← apply_ite, ← h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_mul]
      congr 1
      field_simp
    simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem isotropic (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) {ρ : ℕ} (u y : Fin ρ → RankFourIndex → F)
    (hu : ∀ i, u i ∈ localisedLattice₂ t Λ) (hy : ∀ i, y i ∈ localisedLattice₂ t Λ)
    (huy : ∀ i j, c * hermitianProduct₂ (u i) (y j) = if i = j then 1 else 0) (huu : ∀ i j, hermitianProduct₂ (u i) (u j) = 0) :
    ∃ y' : Fin ρ → RankFourIndex → F, (∀ i, y' i ∈ localisedLattice₂ t Λ) ∧
      (∀ i j, c * hermitianProduct₂ (u i) (y' j) = if i = j then 1 else 0) ∧ ∀ i j, hermitianProduct₂ (y' i) (y' j) = 0 := by
  have h2c : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm ht)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hcc : cmConj F c ≠ 0 := by simpa using hc
  have hc2 : cmConj F (2 : F) = 2 := map_ofNat _ 2
  let m : Fin ρ → Fin ρ → F := fun k i => cmConj F c / 2 * hermitianProduct₂ (y k) (y i)
  have hm : ∀ k i, m k i ∈ primeToDenominatorRing F t := by
    intro k i
    have h1 : ((2 : ℕ) : F)⁻¹ ∈ primeToDenominatorRing F t := inv_mem_primeToDenominatorRing h2c
    have h3 := mul_mem h1 (pair_conj_mem h (hy k) (hy i))
    have : m k i = ((2 : ℕ) : F)⁻¹ * (cmConj F c * hermitianProduct₂ (y k) (y i)) := by
      simp only [m]
      push_cast
      field_simp
    rwa [this]
  have hyu : ∀ i j, hermitianProduct₂ (y i) (u j) = (if i = j then 1 else 0) / cmConj F c := by
    intro i j
    have h1 := congrArg (cmConj F) (huy j i)
    rw [map_mul, conj_hermitianProduct₂, apply_ite (cmConj F), map_one, map_zero] at h1
    rw [eq_div_iff hcc, mul_comm, h1]
    simp [eq_comm]
  have hyy : ∀ i j, hermitianProduct₂ (u i) (y j) = (if i = j then 1 else 0) / c := by
    intro i j
    rw [eq_div_iff hc, mul_comm, huy]
  refine ⟨fun i => y i - ∑ k, m k i • u k, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine Submodule.sub_mem _ (hy i) (Submodule.sum_mem _ fun k _ => ?_)
    exact Submodule.smul_mem (localisedLattice₂ t Λ) (⟨m k i, hm k i⟩ : primeToDenominatorRing F t) (hu k)
  · simp only [hermitianProduct_sub_right₂, hermitianProduct_sum_right₂, hermitianProduct_smul_right, huu, mul_zero, Finset.sum_const_zero,
      sub_zero, huy]
  · simp only [hermitianProduct_sub_right₂, hermitianProduct_sub_left₂, hermitianProduct_sum_right₂, hermitianProduct_sum_left₂, hermitianProduct_smul_right,
      hermitianProduct_smul_left₂, huu, hyu, hyy, mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    simp only [m, map_mul, map_div₀, cmConj_cmConj, conj_hermitianProduct₂, hc2]
    field_simp
    ring
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem wt_cases (one : Bool) (i : RankFourIndex) : wtW one i = 1 ∨ wtW one i = 0 ∨ wtW one i = -1 := by
  rcases i with i | i <;> simp only [wtW] <;> split_ifs <;> simp
theorem wt_swap (one : Bool) (i : RankFourIndex) : wtW one i.swap = -wtW one i := by
  rcases i with i | i <;> simp only [wtW, Sum.swap_inl, Sum.swap_inr] <;> split_ifs <;> simp
def weightIndicator₂ (F : Type) [Field F] (one : Bool) (w : ℤ) : RankFourIndex → F := fun i => if wtW one i = w then 1 else 0
def weightProjector₂ (g : GL RankFourIndex F) (one : Bool) (w : ℤ) : Matrix RankFourIndex RankFourIndex F := g.val * diagonal (weightIndicator₂ F one w) * g⁻¹.val
theorem gl_val_mul_inv_val (g : GL RankFourIndex F) : g.val * g⁻¹.val = 1 := by simp [← Units.val_mul]
theorem gl_inv_val_mul_val (g : GL RankFourIndex F) : g⁻¹.val * g.val = 1 := by simp [← Units.val_mul]
theorem weightProjector_sum_eq_one (g : GL RankFourIndex F) (one : Bool) : weightProjector₂ g one 1 + weightProjector₂ g one 0 + weightProjector₂ g one (-1) = 1 := by
  have h : diagonal (weightIndicator₂ F one 1) + diagonal (weightIndicator₂ F one 0) + diagonal (weightIndicator₂ F one (-1)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator₂, h]
    · simp [hij]
  simp only [weightProjector₂, ← add_mul, ← mul_add, h, mul_one, gl_val_mul_inv_val]
theorem levi_eq_sum_smul_weightProjector (g : GL RankFourIndex F) (one : Bool) (T : ℕ) :
    leviElement g one T = (T : F) • weightProjector₂ g one 1 + weightProjector₂ g one 0 + (T : F)⁻¹ • weightProjector₂ g one (-1) := by
  have h : diagonal (fun i => (T : F) ^ wtW one i) = (T : F) • diagonal (weightIndicator₂ F one 1) + diagonal (weightIndicator₂ F one 0) +
      (T : F)⁻¹ • diagonal (weightIndicator₂ F one (-1)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator₂, h]
    · simp [hij]
  simp only [leviElement, weightProjector₂, h, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
theorem weightProjector_mulVec₂ {g : GL RankFourIndex F} (hg : IsUni g) (one : Bool) (w : ℤ) (v : RankFourIndex → F) :
    weightProjector₂ g one w *ᵥ v = ∑ k, (weightIndicator₂ F one w k * hermitianProduct₂ (basisColumn g k.swap) v) • basisColumn g k := by
  rw [weightProjector₂, ← mulVec_mulVec, ← mulVec_mulVec]
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisColumn_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := inv_mulVec hg v k
  simp only [mulVec, dotProduct] at this
  rw [← this]
  simp [diagonal_apply, weightIndicator₂]
  ring_nf
theorem weightProjector_mulVec_mem₂ {t : ℕ} [Fact t.Prime] {g : GL RankFourIndex F} (hg : IsUni g) (one : Bool)
    (L : Submodule (primeToDenominatorRing F t) (RankFourIndex → F))
    (hk : ∀ k, wtW one k ≠ 0 → ∀ v ∈ L, hermitianProduct₂ (basisColumn g k.swap) v • basisColumn g k ∈ L)
    {w : ℤ} (hw : w = 1 ∨ w = 0 ∨ w = -1) {v : RankFourIndex → F} (hv : v ∈ L) : weightProjector₂ g one w *ᵥ v ∈ L := by
  have h1 : ∀ w : ℤ, w ≠ 0 → weightProjector₂ g one w *ᵥ v ∈ L := by
    intro w hw
    rw [weightProjector_mulVec₂ hg]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h : wtW one k = w
    · simpa [weightIndicator₂, h] using hk k (h ▸ hw) v hv
    · simp [weightIndicator₂, h]
  rcases hw with rfl | rfl | rfl
  · exact h1 1 one_ne_zero
  · have h2 : weightProjector₂ g one 0 *ᵥ v = v - weightProjector₂ g one 1 *ᵥ v - weightProjector₂ g one (-1) *ᵥ v := by
      have h3 := congrArg (· *ᵥ v) (weightProjector_sum_eq_one g one)
      simp only [add_mulVec, one_mulVec] at h3
      have key : ∀ a b d x : RankFourIndex → F, a + b + d = x → b = x - a - d := by
        rintro a b d x rfl
        abel
      exact key _ _ _ _ h3
    rw [h2]
    exact L.sub_mem (L.sub_mem hv (h1 1 one_ne_zero)) (h1 (-1) (by norm_num))
  · exact h1 (-1) (by norm_num)
theorem std_zero {one : Bool} {e : RankFourIndex → F} (he : e ∈ standardIsotropicSubspace₂ F one) {k : RankFourIndex} (hk : wtW one k ≠ 1) : e k = 0 := by
  let Z : Submodule F (RankFourIndex → F) :=
    { carrier := {e | ∀ k, wtW one k ≠ 1 → e k = 0}
      add_mem' := fun {a b} ha hb k hk => by simp [ha k hk, hb k hk]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c a ha k hk => by simp [ha k hk] }
  have hZ : standardIsotropicSubspace₂ F one ≤ Z := by
    refine Submodule.span_le.2 ?_
    cases one
    · rintro x hx k hk
      simp only [Bool.false_eq_true, if_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases k with i | i
      · simp [wtW] at hk
      · rcases hx with rfl | rfl <;> simp
    · rintro x hx k hk
      simp only [if_true, Set.mem_singleton_iff] at hx
      subst hx
      have : k ≠ Sum.inl 0 := by
        rintro rfl
        simp [wtW] at hk
      simp [this]
  exact hZ he k hk
theorem single_mem_std {one : Bool} {l : RankFourIndex} (hl : wtW one l = 1) : Pi.single l (1 : F) ∈ standardIsotropicSubspace₂ F one := by
  refine Submodule.subset_span ?_
  cases one
  · rcases l with i | i
    · fin_cases i <;> simp
    · simp [wtW] at hl
  · rcases l with i | i
    · fin_cases i
      · simp
      · simp [wtW] at hl
    · fin_cases i <;> simp [wtW] at hl
theorem col_mem (g : GL RankFourIndex F) {one : Bool} {l : RankFourIndex} (hl : wtW one l = 1) : basisColumn g l ∈ cuspSubspace₂ g one :=
  Submodule.mem_map_of_mem (f := g.val.mulVecLin) (single_mem_std hl)
theorem cusp_coord {g : GL RankFourIndex F} (hg : IsUni g) {one : Bool} {y : RankFourIndex → F} (hy : y ∈ cuspSubspace₂ g one) {k : RankFourIndex}
    (hk : wtW one k ≠ 1) : hermitianProduct₂ (basisColumn g k.swap) y = 0 := by
  obtain ⟨e, he, rfl⟩ := hy
  rw [← inv_mulVec hg, Matrix.mulVecLin_apply, mulVec_mulVec, gl_inv_val_mul_val, one_mulVec]
  exact std_zero he hk
def conjSubOne₂ (g γ : GL RankFourIndex F) : Matrix RankFourIndex RankFourIndex F := g⁻¹.val * (γ.val - 1) * g.val
theorem conjSubOne_eq_zero_of_weight_lt₂ {g γ : GL RankFourIndex F} (hg : IsUni g) (hγ : IsUni γ) {one : Bool}
    (hst : ∀ v, γ.val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) {k l : RankFourIndex} (hkl : wtW one k < wtW one l) :
    conjSubOne₂ g γ k l = 0 := by
  have hne : k ≠ l := fun h => by simp [h] at hkl
  have h0 : conjSubOne₂ g γ k l = hermitianProduct₂ (basisColumn g k.swap) (γ.val *ᵥ basisColumn g l) - hermitianProduct₂ (basisColumn g k.swap) (basisColumn g l) := by
    rw [← hermitianProduct_sub_right₂, ← inv_mulVec hg]
    have h5 : conjSubOne₂ g γ k l = (conjSubOne₂ g γ *ᵥ Pi.single l 1) k := by simp
    rw [h5, conjSubOne₂, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
    rfl
  have h1 : hermitianProduct₂ (basisColumn g k.swap) (basisColumn g l) = 0 := by
    rw [← inv_mulVec hg, basisColumn, mulVec_mulVec, gl_inv_val_mul_val, one_mulVec]
    simp [hne]
  have h2 : hermitianProduct₂ (basisColumn g k.swap) (γ.val *ᵥ basisColumn g l) = 0 := by
    rcases wt_cases one l with hl | hl | hl
    · exact cusp_coord hg ((hst _).2 (col_mem g hl)) (by omega)
    · have hk : wtW one k = -1 := by
        rcases wt_cases one k with h | h | h <;> omega
      have hc : basisColumn g k.swap ∈ cuspSubspace₂ g one := col_mem g (by rw [wt_swap, hk]; norm_num)
      have hy : (γ⁻¹.val *ᵥ basisColumn g k.swap) ∈ cuspSubspace₂ g one := by
        rw [← hst, mulVec_mulVec, gl_val_mul_inv_val, one_mulVec]
        exact hc
      have h3 : basisColumn g k.swap = γ.val *ᵥ (γ⁻¹.val *ᵥ basisColumn g k.swap) := by
        rw [mulVec_mulVec, gl_val_mul_inv_val, one_mulVec]
      rw [h3, hermitianProduct_mulVec_of_unitary hγ, ← conj_hermitianProduct₂]
      have h4 := cusp_coord hg hy (k := l.swap) (by rw [wt_swap, hl]; norm_num)
      rw [Sum.swap_swap] at h4
      rw [h4, map_zero]
    · rcases wt_cases one k with h | h | h <;> omega
  rw [h0, h1, h2, sub_zero]
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem den_one {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) (M : Matrix RankFourIndex RankFourIndex F)
    (hM : ∀ v ∈ Λ, M *ᵥ v ∈ localisedLattice₂ t Λ) : ∃ s : ℕ, s.Coprime t ∧ ∀ v ∈ Λ, s • (M *ᵥ v) ∈ Λ := by
  obtain ⟨G, hG⟩ := hfg
  have h1 : ∀ x ∈ G, ∃ s : ℕ, s.Coprime t ∧ s • (M *ᵥ x) ∈ Λ := fun x hx =>
    hM x (hG ▸ Submodule.subset_span hx)
  choose! f hf1 hf2 using h1
  refine ⟨∏ x ∈ G, f x, Nat.Coprime.prod_left hf1, fun v hv => ?_⟩
  rw [← hG] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f hx
    rw [hq, mul_comm, mul_smul]
    have := hf2 x hx
    exact Submodule.smul_of_tower_mem Λ q (hG ▸ this)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mulVec_add, smul_add]
    exact Λ.add_mem hx hy
  | smul a x _ hx =>
    have h2 : M *ᵥ (a • x) = a • (M *ᵥ x) := by
      ext i
      simp only [mulVec, dotProduct, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def]
      ring
    rw [h2, smul_comm]
    exact Λ.smul_mem a hx
theorem choose_r {s t : ℕ} (hs : s.Coprime t) (ht : t.Prime) (T₀ : ℕ) :
    ∃ r m : ℕ, T₀ ≤ t ^ r ∧ t ^ r = 1 + s ^ 2 * m := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ht.one_lt.ne' (by simpa using hs)
  have hs2 : 0 < s ^ 2 := by positivity
  have hcop : Nat.Coprime t (s ^ 2) := (Nat.Coprime.pow_left 2 hs).symm
  have h1 := Nat.ModEq.pow_totient hcop
  have hφ : 0 < Nat.totient (s ^ 2) := Nat.totient_pos.2 hs2
  refine ?_
  have h2 : t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) ≡ 1 [MOD s ^ 2] := by
    rw [pow_mul]
    simpa using h1.pow (T₀ + 1)
  have h3 : 1 ≤ t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) := Nat.one_le_pow _ _ ht.pos
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' h3).1 h2.symm
  refine ⟨Nat.totient (s ^ 2) * (T₀ + 1), m, ?_, by omega⟩
  have h4 : Nat.totient (s ^ 2) * (T₀ + 1) < t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) := Nat.lt_pow_self ht.one_lt
  have h5 : T₀ + 1 ≤ Nat.totient (s ^ 2) * (T₀ + 1) := Nat.le_mul_of_pos_left _ hφ
  omega
theorem Sfm_apply (k l : RankFourIndex) : Sfm F k l = if k.swap = l then 1 else 0 := by
  have h : Sfm F k l = (Sfm F *ᵥ Pi.single l 1) k := by simp
  rw [h, Sfm_mulVec, Pi.single_apply]
theorem uni_mul {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConj F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConj F))ᵀ * Sfm F * b.val = Sfm F := hb
  change ((a * b).val.map (cmConj F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']
theorem uni_inv {a : GL RankFourIndex F} (ha : IsUni a) : IsUni a⁻¹ := by
  have ha' : (a.val.map (cmConj F))ᵀ * Sfm F * a.val = Sfm F := ha
  change ((a⁻¹).val.map (cmConj F))ᵀ * Sfm F * (a⁻¹).val = Sfm F
  have h1 : (a⁻¹.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, gl_val_mul_inv_val]
    simp
  conv_lhs => rw [← ha']
  calc _ = ((a⁻¹.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ) * Sfm F * (a.val * a⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, gl_val_mul_inv_val]; simp
def dgG (one : Bool) (T : ℕ) (hT : T ≠ 0) : GL RankFourIndex F :=
  ⟨diagonal fun i => (T : F) ^ wtW one i, diagonal fun i => (T : F) ^ (-wtW one i),
    by
      have : (T : F) ≠ 0 := by exact_mod_cast hT
      have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ this
      simp [diagonal_mul_diagonal, _root_.zpow_neg, this, hz],
    by
      have : (T : F) ≠ 0 := by exact_mod_cast hT
      have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ this
      simp [diagonal_mul_diagonal, _root_.zpow_neg, this, hz]⟩
theorem weightDiagonal_isUnitary (one : Bool) (T : ℕ) (hT : T ≠ 0) : IsUni (dgG (F := F) one T hT) := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  change (((dgG (F := F) one T hT).val).map (cmConj F))ᵀ * Sfm F * (dgG (F := F) one T hT).val = Sfm F
  have h1 : ((dgG (F := F) one T hT).val).map (cmConj F) = (dgG (F := F) one T hT).val := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [dgG, map_zpow₀]
    · simp [dgG, h]
  rw [h1]
  ext k l
  simp only [dgG, diagonal_transpose, diagonal_mul, mul_diagonal, Sfm_apply]
  by_cases h : k.swap = l
  · subst h
    have hz : (T : F) ^ wtW one k ≠ 0 := zpow_ne_zero _ hTF
    simp [wt_swap, _root_.zpow_neg, hTF, hz]
  · simp [h]
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem diagonal_conj_expand_by_weight (one : Bool) {T : F} (hT : T ≠ 0) (N : Matrix RankFourIndex RankFourIndex F)
    (hN : ∀ k l, wtW one k < wtW one l → N k l = 0) :
    diagonal (fun i => T ^ wtW one i) * N * diagonal (fun i => T ^ (-wtW one i)) =
      N + (T - 1) • (diagonal (weightIndicator₂ F one 1) * N * diagonal (weightIndicator₂ F one 0)) +
        (T - 1) • (diagonal (weightIndicator₂ F one 0) * N * diagonal (weightIndicator₂ F one (-1))) +
        (T ^ 2 - 1) • (diagonal (weightIndicator₂ F one 1) * N * diagonal (weightIndicator₂ F one (-1))) := by
  ext k l
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, weightIndicator₂]
  by_cases hlt : wtW one k < wtW one l
  · simp [hN k l hlt]
  · rcases wt_cases one k with a | a | a <;> rcases wt_cases one l with b | b | b <;>
      first
      | (exfalso; omega)
      | (simp [a, b]; try field_simp; try ring)
def levUnit (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (hT : T ≠ 0) : GL RankFourIndex F := g * dgG one T hT * g⁻¹
theorem levUnit_val (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (hT : T ≠ 0) : (levUnit g one T hT).val = leviElement g one T := rfl
theorem levUnit_inv_val (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT)⁻¹.val = g.val * diagonal (fun i => (T : F) ^ (-wtW one i)) * g⁻¹.val := by
  simp only [levUnit, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  rfl
theorem levUnit_inv_eq (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT)⁻¹.val = (T : F)⁻¹ • weightProjector₂ g one 1 + weightProjector₂ g one 0 + (T : F) • weightProjector₂ g one (-1) := by
  have h : diagonal (fun i => (T : F) ^ (-wtW one i)) = (T : F)⁻¹ • diagonal (weightIndicator₂ F one 1) +
      diagonal (weightIndicator₂ F one 0) + (T : F) • diagonal (weightIndicator₂ F one (-1)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator₂, h]
    · simp [hij]
  rw [levUnit_inv_val]
  simp only [weightProjector₂, h, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
theorem conj_val {g γ : GL RankFourIndex F} (hg : IsUni g) (hγ : IsUni γ) {one : Bool}
    (hst : ∀ v, γ.val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT * γ * (levUnit g one T hT)⁻¹).val = 1 + (γ.val - 1) +
      ((T : F) - 1) • (weightProjector₂ g one 1 * (γ.val - 1) * weightProjector₂ g one 0) +
      ((T : F) - 1) • (weightProjector₂ g one 0 * (γ.val - 1) * weightProjector₂ g one (-1)) +
      ((T : F) ^ 2 - 1) • (weightProjector₂ g one 1 * (γ.val - 1) * weightProjector₂ g one (-1)) := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  have h1 := diagonal_conj_expand_by_weight one hTF (conjSubOne₂ g γ) fun k l h => conjSubOne_eq_zero_of_weight_lt₂ hg hγ hst h
  have h2 : γ.val = g.val * (conjSubOne₂ g γ + 1) * g⁻¹.val := by
    have : g.val * conjSubOne₂ g γ * g⁻¹.val = γ.val - 1 := by
      simp only [conjSubOne₂, Matrix.mul_assoc, gl_val_mul_inv_val, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, gl_val_mul_inv_val, Matrix.one_mul]
    rw [mul_add, add_mul, this]
    simp [gl_val_mul_inv_val]
  have h3 : diagonal (fun i => (T : F) ^ wtW one i) * diagonal (fun i => (T : F) ^ (-wtW one i)) = 1 := by
    have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ hTF
    simp [diagonal_mul_diagonal, _root_.zpow_neg, hz]
  have h4 : (levUnit g one T hT * γ * (levUnit g one T hT)⁻¹).val = 1 +
      g.val * (diagonal (fun i => (T : F) ^ wtW one i) * conjSubOne₂ g γ * diagonal (fun i => (T : F) ^ (-wtW one i))) *
        g⁻¹.val := by
    rw [Units.val_mul, Units.val_mul, levUnit_inv_val, levUnit_val, leviElement]
    conv_lhs => rw [h2]
    have e : ∀ D D' N : Matrix RankFourIndex RankFourIndex F, D * D' = 1 →
        g.val * D * g⁻¹.val * (g.val * (N + 1) * g⁻¹.val) * (g.val * D' * g⁻¹.val) =
          1 + g.val * (D * N * D') * g⁻¹.val := by
      intro D D' N hD
      have e1 : g.val * D * g⁻¹.val * (g.val * (N + 1) * g⁻¹.val) * (g.val * D' * g⁻¹.val) =
          g.val * (D * (N + 1) * D') * g⁻¹.val := by
        calc _ = g.val * D * (g⁻¹.val * g.val) * (N + 1) * (g⁻¹.val * g.val) * D' * g⁻¹.val := by
              simp only [Matrix.mul_assoc]
          _ = _ := by simp only [gl_inv_val_mul_val, Matrix.mul_one, Matrix.mul_assoc]
      rw [e1, mul_add, add_mul, mul_one, hD, mul_add, add_mul, mul_one, gl_val_mul_inv_val, add_comm]
    exact e _ _ _ h3
  rw [h4, h1]
  have h5 : g.val * conjSubOne₂ g γ * g⁻¹.val = γ.val - 1 := by
    simp only [conjSubOne₂, Matrix.mul_assoc, gl_val_mul_inv_val, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, gl_val_mul_inv_val, Matrix.one_mul]
  have h6 : ∀ w w' : ℤ, g.val * (diagonal (weightIndicator₂ F one w) * conjSubOne₂ g γ * diagonal (weightIndicator₂ F one w')) * g⁻¹.val =
      weightProjector₂ g one w * (γ.val - 1) * weightProjector₂ g one w' := by
    intro w w'
    simp only [weightProjector₂, conjSubOne₂, Matrix.mul_assoc]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h5, h6]
  abel
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem cast_nsmul_mem {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (n : ℕ) {x : RankFourIndex → F} (hx : x ∈ Λ) : (n : F) • x ∈ Λ := by
  rw [Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_of_tower_mem Λ n hx
theorem scale_mem {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {s m T : ℕ} (hT : T = 1 + s ^ 2 * m)
    {A B M : Matrix RankFourIndex RankFourIndex F} (hM : M = 1 + ((T : F) ^ 2 - 1) • A + ((T : F) - 1) • B)
    (hA : ∀ v ∈ Λ, s • (A *ᵥ v) ∈ Λ) (hB : ∀ v ∈ Λ, s • (B *ᵥ v) ∈ Λ) {v : RankFourIndex → F} (hv : v ∈ Λ) :
    M *ᵥ v ∈ Λ := by
  have hTF : (T : F) = 1 + (s : F) ^ 2 * m := by
    rw [hT]
    push_cast
    ring
  have e1 : (T : F) ^ 2 - 1 = ((s * (m * (T + 1)) : ℕ) : F) * s := by
    push_cast
    linear_combination ((T : F) + 1) * hTF
  have e2 : (T : F) - 1 = ((s * m : ℕ) : F) * s := by
    push_cast
    linear_combination hTF
  have h1 : M *ᵥ v = v + ((s * (m * (T + 1)) : ℕ) : F) • (s • (A *ᵥ v)) + ((s * m : ℕ) : F) • (s • (B *ᵥ v)) := by
    rw [hM, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, e1, e2, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul F s, Nat.cast_smul_eq_nsmul F s]
  rw [h1]
  exact Λ.add_mem (Λ.add_mem hv (cast_nsmul_mem _ (hA v hv))) (cast_nsmul_mem _ (hB v hv))
theorem term_mem {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {s n : ℕ} {A B G : Matrix RankFourIndex RankFourIndex F}
    (hA : ∀ v ∈ Λ, s • (A *ᵥ v) ∈ Λ) (hB : ∀ v ∈ Λ, s • (B *ᵥ v) ∈ Λ)
    (hG : ∀ v ∈ Λ, ∃ v' ∈ Λ, G *ᵥ v = n • v') {v : RankFourIndex → F} (hv : v ∈ Λ) :
    ∃ x ∈ Λ, ((s : F) ^ 2) • ((A * G * B) *ᵥ v) = n • x := by
  obtain ⟨v', hv', h⟩ := hG _ (hB v hv)
  refine ⟨_, hA v' hv', ?_⟩
  have h' : (s : F) • (G *ᵥ (B *ᵥ v)) = n • v' := by
    rw [← mulVec_smul, Nat.cast_smul_eq_nsmul]
    exact h
  rw [← mulVec_mulVec, ← mulVec_mulVec, pow_two, mul_smul, ← mulVec_smul A (s : F), h', mulVec_smul,
    Nat.cast_smul_eq_nsmul, smul_comm]
theorem final_T {s m T : ℕ} (hm : T = 1 + s ^ 2 * m) (hT : T ≠ 0) {g : GL RankFourIndex F} (hg : IsUni g)
    {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {one : Bool}
    (hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, s • (weightProjector₂ g one w *ᵥ v) ∈ Λ) :
    ∃ a : GL RankFourIndex F, IsUni a ∧ a.val = leviElement g one T ∧
      (∀ v ∈ Λ, T • (a.val *ᵥ v) ∈ Λ ∧ T • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
      ∀ (n : ℕ) (γ : GL RankFourIndex F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) →
        (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v' := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  have hE1 := hE 1 (Or.inl rfl)
  have hE0 := hE 0 (Or.inr (Or.inl rfl))
  have hEm := hE (-1) (Or.inr (Or.inr rfl))
  have hsum := weightProjector_sum_eq_one g one
  have mat : ∀ (M : Matrix RankFourIndex RankFourIndex F) (v : RankFourIndex → F), T • (M *ᵥ v) = ((T : F) • M) *ᵥ v := fun M v => by
    rw [smul_mulVec, Nat.cast_smul_eq_nsmul]
  refine ⟨levUnit g one T hT, uni_mul (uni_mul hg (weightDiagonal_isUnitary one T hT)) (uni_inv hg), levUnit_val _ _ _ _,
    fun v hv => ⟨?_, ?_⟩, ?_⟩
  · rw [mat]
    refine scale_mem hm (A := weightProjector₂ g one 1) (B := weightProjector₂ g one 0) ?_ hE1 hE0 hv
    rw [levUnit_val, levi_eq_sum_smul_weightProjector, ← hsum]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hTF, one_smul]
    module
  · rw [mat]
    refine scale_mem hm (A := weightProjector₂ g one (-1)) (B := weightProjector₂ g one 0) ?_ hEm hE0 hv
    rw [levUnit_inv_eq, ← hsum]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hTF, one_smul]
    module
  · intro n γ hγ hst hl v hv
    have hG : ∀ v ∈ Λ, ∃ v' ∈ Λ, (γ.val - 1) *ᵥ v = n • v' := fun v hv => by
      simpa [sub_mulVec] using hl v hv
    obtain ⟨v0, hv0, e0⟩ := hG v hv
    obtain ⟨x1, hx1, e1⟩ := term_mem hE1 hE0 hG hv
    obtain ⟨x2, hx2, e2⟩ := term_mem hE0 hEm hG hv
    obtain ⟨x3, hx3, e3⟩ := term_mem hE1 hEm hG hv
    have hTs : (T : F) = 1 + (s : F) ^ 2 * m := by
      rw [hm]
      push_cast
      ring
    have hc : (T : F) - 1 = (m : F) * (s : F) ^ 2 := by linear_combination hTs
    have hd : (T : F) ^ 2 - 1 = ((m * (T + 1) : ℕ) : F) * (s : F) ^ 2 := by
      push_cast
      linear_combination ((T : F) + 1) * hTs
    have key : ∀ (d : F) (k : ℕ) (p x : RankFourIndex → F), d = (k : F) * (s : F) ^ 2 → ((s : F) ^ 2) • p = n • x →
        d • p = n • (k • x) := by
      intro d k p x h1 h2
      rw [h1, mul_smul, h2, Nat.cast_smul_eq_nsmul, smul_comm]
    refine ⟨v0 + m • x1 + m • x2 + (m * (T + 1)) • x3, ?_, ?_⟩
    · have hn : ∀ (k : ℕ) {x : RankFourIndex → F}, x ∈ Λ → k • x ∈ Λ := fun k x hx => Submodule.smul_of_tower_mem Λ k hx
      exact Λ.add_mem (Λ.add_mem (Λ.add_mem hv0 (hn _ hx1)) (hn _ hx2)) (hn _ hx3)
    · rw [conj_val hg hγ hst T hT]
      simp only [add_mulVec, one_mulVec, smul_mulVec]
      rw [e0, key _ _ _ _ hc e1, key _ _ _ _ hc e2, key _ _ _ _ hd e3]
      simp only [smul_add]
      abel
theorem final_core {t s : ℕ} (ht : t.Prime) (hs : s.Coprime t) {g : GL RankFourIndex F} (hg : IsUni g)
    {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {one : Bool}
    (hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, s • (weightProjector₂ g one w *ᵥ v) ∈ Λ) (T₀ : ℕ) :
    ∃ (a : GL RankFourIndex F) (r : ℕ), IsUni a ∧ T₀ ≤ t ^ r ∧ a.val = leviElement g one (t ^ r) ∧
      (∀ v ∈ Λ, (t ^ r) • (a.val *ᵥ v) ∈ Λ ∧ (t ^ r) • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
      ∀ (n : ℕ) (γ : GL RankFourIndex F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) →
        (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v' := by
  obtain ⟨r, m, hr, hm⟩ := choose_r hs ht T₀
  obtain ⟨a, h1, h2, h3, h4⟩ := final_T hm (pow_ne_zero _ ht.ne_zero) hg hE
  exact ⟨a, r, h1, hr, h2, h3, h4⟩
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {c : F}
theorem dual_data (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) {ρ : ℕ} (w z : Fin ρ → RankFourIndex → F)
    (hwz : ∀ i j, hermitianProduct₂ (w i) (z j) = if i = j then 1 else 0) (hww : ∀ i j, hermitianProduct₂ (w i) (w j) = 0) :
    ∃ (u y : Fin ρ → RankFourIndex → F) (B C : Matrix (Fin ρ) (Fin ρ) F), (∀ i, u i ∈ localisedLattice₂ t Λ) ∧ (∀ i, y i ∈ localisedLattice₂ t Λ) ∧
      (∀ i j, c * hermitianProduct₂ (u i) (y j) = if i = j then 1 else 0) ∧ (∀ i j, hermitianProduct₂ (u i) (u j) = 0) ∧
      (∀ i j, hermitianProduct₂ (y i) (y j) = 0) ∧ (∀ i, u i = ∑ j, B i j • w j) ∧ ∀ i, w i = ∑ j, C i j • u j := by
  obtain ⟨u, y, B, C, hu, hy, huy, hB, hC⟩ := pairing h hc hfg hspan w z hwz
  have huu : ∀ i j, hermitianProduct₂ (u i) (u j) = 0 := by
    intro i j
    simp [hB, hermitianProduct_sum_left₂, hermitianProduct_sum_right₂, hermitianProduct_smul_left₂, hermitianProduct_smul_right, hww]
  obtain ⟨y', hy', huy', hyy⟩ := isotropic h hc ht u y hu hy huy huu
  exact ⟨u, y', B, C, hu, hy', huy', huu, hyy, hB, hC⟩
theorem loc_a (h : SelfDual t Λ c) {u y v : RankFourIndex → F} (hu : u ∈ localisedLattice₂ t Λ) (hy : y ∈ localisedLattice₂ t Λ) (hv : v ∈ localisedLattice₂ t Λ) :
    hermitianProduct₂ (c • y) v • u ∈ localisedLattice₂ t Λ := by
  rw [hermitianProduct_smul_left₂]
  exact Submodule.smul_mem (localisedLattice₂ t Λ) (⟨_, pair_conj_mem h hy hv⟩ : primeToDenominatorRing F t) hu
theorem loc_b (h : SelfDual t Λ c) {u y v : RankFourIndex → F} (hu : u ∈ localisedLattice₂ t Λ) (hy : y ∈ localisedLattice₂ t Λ) (hv : v ∈ localisedLattice₂ t Λ) :
    hermitianProduct₂ u v • (c • y) ∈ localisedLattice₂ t Λ := by
  rw [smul_smul, mul_comm]
  exact Submodule.smul_mem (localisedLattice₂ t Λ) (⟨_, pair_mem h hu hv⟩ : primeToDenominatorRing F t) hy
theorem cusp_le (g : GL RankFourIndex F) (one : Bool) (N : Submodule F (RankFourIndex → F))
    (h : ∀ l, wtW one l = 1 → basisColumn g l ∈ N) : cuspSubspace₂ g one ≤ N := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  cases one
  · rintro x hx
    simp only [Bool.false_eq_true, if_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h (Sum.inl 0) (by simp [wtW])
    · exact h (Sum.inl 1) (by simp [wtW])
  · rintro x hx
    simp only [if_true, Set.mem_singleton_iff] at hx
    subst hx
    exact h (Sum.inl 0) (by simp [wtW])
theorem wt_false {l : RankFourIndex} (h : wtW false l = 1) : ∃ i, l = Sum.inl i := by
  rcases l with i | i
  · exact ⟨i, rfl⟩
  · simp [wtW] at h
theorem wt_true {l : RankFourIndex} (h : wtW true l = 1) : l = Sum.inl 0 := by
  rcases l with i | i
  · fin_cases i
    · rfl
    · simp [wtW] at h
  · fin_cases i <;> simp [wtW] at h
theorem adapted_false (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) {g : GL RankFourIndex F} (hg : IsUni g) :
    ∃ g' : GL RankFourIndex F, IsUni g' ∧ cuspSubspace₂ g' false = cuspSubspace₂ g false ∧
      ∀ k, wtW false k ≠ 0 → ∀ v ∈ localisedLattice₂ t Λ, hermitianProduct₂ (basisColumn g' k.swap) v • basisColumn g' k ∈ localisedLattice₂ t Λ := by
  obtain ⟨u, y, B, C, hu, hy, huy, huu, hyy, hB, hC⟩ := dual_data h hc ht hfg hspan
    (fun i : Fin 2 => basisColumn g (Sum.inl i)) (fun i => basisColumn g (Sum.inr i))
    (fun i j => by simp [gram hg, Sfm_apply]) (fun i j => by simp [gram hg, Sfm_apply])
  have hyu : ∀ i j, hermitianProduct₂ (c • y i) (u j) = if i = j then 1 else 0 := by
    intro i j
    rw [← conj_hermitianProduct₂, hermitianProduct_smul_right, huy j i]
    by_cases h1 : i = j
    · subst h1
      simp
    · simp [h1, Ne.symm h1]
  obtain ⟨g', hg', hcol⟩ := of_gram (Sum.elim u fun i => c • y i) (by
    rintro (i | i) (j | j)
    · simp [huu, Sfm_apply]
    · simp [hermitianProduct_smul_right, huy, Sfm_apply]
    · simp [hyu, Sfm_apply]
    · simp [hermitianProduct_smul_right, hermitianProduct_smul_left₂, hyy, Sfm_apply])
  refine ⟨g', hg', le_antisymm ?_ ?_, ?_⟩
  · refine cusp_le _ _ _ fun l hl => ?_
    obtain ⟨i, rfl⟩ := wt_false hl
    rw [hcol, Sum.elim_inl, hB]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (col_mem g (by simp [wtW]))
  · refine cusp_le _ _ _ fun l hl => ?_
    obtain ⟨i, rfl⟩ := wt_false hl
    have h3 : basisColumn g (Sum.inl i) = ∑ j, C i j • u j := hC i
    rw [h3]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h2 := col_mem g' (one := false) (l := Sum.inl j) (by simp [wtW])
    rwa [hcol, Sum.elim_inl] at h2
  · rintro (i | i) _ v hv
    · simpa [hcol] using loc_a h (hu i) (hy i) hv
    · simpa [hcol] using loc_b h (hu i) (hy i) hv
def correctedBasis (u d x z : RankFourIndex → F) : RankFourIndex → RankFourIndex → F :=
  Sum.elim ![u, x - hermitianProduct₂ d x • u] ![d, z - hermitianProduct₂ d z • u]
theorem gram_true {u d x z : RankFourIndex → F} (h00 : hermitianProduct₂ u u = 0) (h01 : hermitianProduct₂ u d = 1) (h11 : hermitianProduct₂ d d = 0)
    (hux : hermitianProduct₂ u x = 0) (huz : hermitianProduct₂ u z = 0) (hxx : hermitianProduct₂ x x = 0) (hzz : hermitianProduct₂ z z = 0) (hxz : hermitianProduct₂ x z = 1)
    (k l : RankFourIndex) : hermitianProduct₂ (correctedBasis u d x z k) (correctedBasis u d x z l) = Sfm F k l := by
  have h10 : hermitianProduct₂ d u = 1 := by rw [← conj_hermitianProduct₂, h01, map_one]
  have hxu : hermitianProduct₂ x u = 0 := by rw [← conj_hermitianProduct₂, hux, map_zero]
  have hzu : hermitianProduct₂ z u = 0 := by rw [← conj_hermitianProduct₂, huz, map_zero]
  have hzx : hermitianProduct₂ z x = 1 := by rw [← conj_hermitianProduct₂, hxz, map_one]
  have hdx : hermitianProduct₂ x d = cmConj F (hermitianProduct₂ d x) := (conj_hermitianProduct₂ d x).symm
  have hdz : hermitianProduct₂ z d = cmConj F (hermitianProduct₂ d z) := (conj_hermitianProduct₂ d z).symm
  rcases k with i | i <;> rcases l with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [correctedBasis, Sfm_apply, hermitianProduct_sub_left₂, hermitianProduct_sub_right₂, hermitianProduct_smul_left₂, hermitianProduct_smul_right,
      h00, h01, h11, h10, hux, huz, hxu, hzu, hxx, hzz, hxz, hzx, hdx, hdz]
theorem adapted_true (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) {g : GL RankFourIndex F} (hg : IsUni g) :
    ∃ g' : GL RankFourIndex F, IsUni g' ∧ cuspSubspace₂ g' true = cuspSubspace₂ g true ∧
      ∀ k, wtW true k ≠ 0 → ∀ v ∈ localisedLattice₂ t Λ, hermitianProduct₂ (basisColumn g' k.swap) v • basisColumn g' k ∈ localisedLattice₂ t Λ := by
  obtain ⟨u, y, B, C, hu, hy, huy, huu, hyy, hB, hC⟩ := dual_data h hc ht hfg hspan
    (fun _ : Fin 1 => basisColumn g (Sum.inl 0)) (fun _ => basisColumn g (Sum.inr 0))
    (fun i j => by simp [gram hg, Sfm_apply, Subsingleton.elim i j])
    (fun i j => by simp [gram hg, Sfm_apply])
  have hu0 := hu 0
  have hy0 := hy 0
  have h01 : hermitianProduct₂ (u 0) (c • y 0) = 1 := by
    rw [hermitianProduct_smul_right, huy]
    simp
  have h10 : hermitianProduct₂ (c • y 0) (u 0) = 1 := by
    rw [← conj_hermitianProduct₂, h01, map_one]
  have h11 : hermitianProduct₂ (c • y 0) (c • y 0) = 0 := by
    simp [hermitianProduct_smul_left₂, hermitianProduct_smul_right, hyy]
  have h00 := huu 0 0
  have hB0 : u 0 = B 0 0 • basisColumn g (Sum.inl 0) := by
    simpa using hB 0
  have hx : hermitianProduct₂ (u 0) (basisColumn g (Sum.inl 1)) = 0 := by
    rw [hB0, hermitianProduct_smul_left₂, gram hg]
    simp [Sfm_apply]
  have hz : hermitianProduct₂ (u 0) (basisColumn g (Sum.inr 1)) = 0 := by
    rw [hB0, hermitianProduct_smul_left₂, gram hg]
    simp [Sfm_apply]
  have hx' : hermitianProduct₂ (basisColumn g (Sum.inl 1)) (u 0) = 0 := by
    rw [← conj_hermitianProduct₂, hx, map_zero]
  have hz' : hermitianProduct₂ (basisColumn g (Sum.inr 1)) (u 0) = 0 := by
    rw [← conj_hermitianProduct₂, hz, map_zero]
  obtain ⟨g', hg', hcol⟩ := of_gram _ (gram_true h00 h01 h11 hx hz
    (by simp [gram hg, Sfm_apply]) (by simp [gram hg, Sfm_apply]) (by simp [gram hg, Sfm_apply]))
  have c0 : basisColumn g' (Sum.inl 0) = u 0 := by simp [hcol, correctedBasis]
  have c1 : basisColumn g' (Sum.inr 0) = c • y 0 := by simp [hcol, correctedBasis]
  refine ⟨g', hg', le_antisymm ?_ ?_, ?_⟩
  · refine cusp_le _ _ _ fun l hl => ?_
    rw [wt_true hl, c0, hB0]
    exact Submodule.smul_mem _ _ (col_mem g (by simp [wtW]))
  · refine cusp_le _ _ _ fun l hl => ?_
    rw [wt_true hl]
    have h3 : basisColumn g (Sum.inl 0) = C 0 0 • u 0 := by simpa using hC 0
    rw [h3, ← c0]
    exact Submodule.smul_mem _ _ (col_mem g' (by simp [wtW]))
  · rintro (i | i) hk v hv
    · fin_cases i
      · have := loc_a h hu0 hy0 hv
        simpa [c0, c1] using this
      · simp [wtW] at hk
    · fin_cases i
      · have := loc_b h hu0 hy0 hv
        simpa [c0, c1] using this
      · simp [wtW] at hk
end IntegersPrimeTo
theorem adaptBasis : AdaptBasis := by
  intro F _ _ _ Λ t g one T₀ hfg hspan ht ht2 hU hg
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨c, hc, hSD⟩ := hU
  have hSD' : IntegersPrimeTo.SelfDual t Λ c := hSD
  obtain ⟨g', hg', hW, hloc⟩ : ∃ g' : GL RankFourIndex F, IsUni g' ∧ cuspSubspace₂ g' one = cuspSubspace₂ g one ∧
      ∀ k, wtW one k ≠ 0 → ∀ v ∈ IntegersPrimeTo.localisedLattice₂ t Λ,
        hermitianProduct₂ (IntegersPrimeTo.basisColumn g' k.swap) v • IntegersPrimeTo.basisColumn g' k ∈ IntegersPrimeTo.localisedLattice₂ t Λ := by
    cases one
    · exact IntegersPrimeTo.adapted_false hSD' hc ht2 hfg hspan hg
    · exact IntegersPrimeTo.adapted_true hSD' hc ht2 hfg hspan hg
  have hM : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, IntegersPrimeTo.weightProjector₂ g' one w *ᵥ v ∈ IntegersPrimeTo.localisedLattice₂ t Λ :=
    fun w hw v hv => IntegersPrimeTo.weightProjector_mulVec_mem₂ hg' one _ hloc hw (IntegersPrimeTo.mem_localisedLattice_of_mem₂ hv)
  obtain ⟨s₁, h₁, e₁⟩ := IntegersPrimeTo.den_one hfg _ (hM 1 (Or.inl rfl))
  obtain ⟨s₂, h₂, e₂⟩ := IntegersPrimeTo.den_one hfg _ (hM 0 (Or.inr (Or.inl rfl)))
  obtain ⟨s₃, h₃, e₃⟩ := IntegersPrimeTo.den_one hfg _ (hM (-1) (Or.inr (Or.inr rfl)))
  have hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, (s₁ * s₂ * s₃) • (IntegersPrimeTo.weightProjector₂ g' one w *ᵥ v) ∈ Λ := by
    rintro w (rfl | rfl | rfl) v hv
    · rw [show s₁ * s₂ * s₃ = (s₂ * s₃) * s₁ by ring, mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₁ v hv)
    · rw [show s₁ * s₂ * s₃ = (s₁ * s₃) * s₂ by ring, mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₂ v hv)
    · rw [mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₃ v hv)
  obtain ⟨a, r, k₁, k₂, k₃, k₄, k₅⟩ := IntegersPrimeTo.final_core ht
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left h₁ h₂) h₃) hg' hE T₀
  refine ⟨g', a, r, hg', k₁, hW, k₂, k₃, k₄, ?_⟩
  rw [← hW]
  exact k₅
end UniformisedCompactification
end
end
