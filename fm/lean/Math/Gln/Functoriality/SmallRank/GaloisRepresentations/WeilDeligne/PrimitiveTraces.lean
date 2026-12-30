import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open scoped Classical
open Module LinearMap Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

def KerInfRangePow₂ (N : End E V) (j : ℕ) : Submodule E V := ker N ⊓ LinearMap.range (N ^ j)
def pr (A N : End E V) (j : ℕ) : E := tO A (KerInfRangePow₂ N j) - tO A (KerInfRangePow₂ N (j + 1))
def IsStableUnderEnd (A : End E V) (U : Submodule E V) : Prop := ∀ v ∈ U, A v ∈ U
section rel
variable {A N : End E V} {ν : E}
theorem rel_pow (h : A * N = ν • (N * A)) (j : ℕ) : A * N ^ j = ν ^ j • (N ^ j * A) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      pow_succ, mul_assoc]
theorem rel_ap (h : A * N = ν • (N * A)) (j : ℕ) (v) : A ((N ^ j) v) = ν ^ j • (N ^ j) (A v) :=
  congr($(rel_pow h j) v)
theorem st_range (h : A * N = ν • (N * A)) (j : ℕ) : IsStableUnderEnd A (LinearMap.range (N ^ j)) := by
  rintro _ ⟨v, rfl⟩; exact ⟨ν ^ j • A v, by rw [rel_ap h, map_smul]⟩
theorem st_ker (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (j : ℕ) : IsStableUnderEnd A (ker (N ^ j)) := fun v hv => by
  have := rel_ap h j v
  rw [mem_ker.1 hv, map_zero] at this
  exact (smul_eq_zero_iff_right (pow_ne_zero j hν)).1 this.symm
theorem IsStableUnderEnd.inf {U U' : Submodule E V} (h : IsStableUnderEnd A U) (h' : IsStableUnderEnd A U') : IsStableUnderEnd A (U ⊓ U') :=
  fun v hv => ⟨h v hv.1, h' v hv.2⟩
theorem IsStableUnderEnd.sup {U U' : Submodule E V} (h : IsStableUnderEnd A U) (h' : IsStableUnderEnd A U') : IsStableUnderEnd A (U ⊔ U') := fun v hv => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]; exact Submodule.add_mem_sup (h a ha) (h' b hb)
theorem IsStableUnderEnd.map (h : A * N = ν • (N * A)) (j : ℕ) {U : Submodule E V} (hU : IsStableUnderEnd A U) :
    IsStableUnderEnd A (U.map (N ^ j)) := by
  rintro _ ⟨v, hv, rfl⟩; exact ⟨ν ^ j • A v, U.smul_mem _ (hU v hv), by rw [rel_ap h, map_smul]⟩
theorem stable_kerInfRangePow (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (j : ℕ) : IsStableUnderEnd A (KerInfRangePow₂ N j) :=
  IsStableUnderEnd.inf (by simpa using st_ker h hν 1) (st_range h j)
theorem kk_succ_le₂ (N : End E V) (j) : KerInfRangePow₂ N (j + 1) ≤ KerInfRangePow₂ N j :=
  inf_le_inf_left _ (by rw [pow_succ]; exact LinearMap.range_comp_le_range _ _)
theorem traceOn_eq_ker_add_inv_mul_map (h : A * N = ν • (N * A)) (hν : ν ≠ 0) {U : Submodule E V} (hU : IsStableUnderEnd A U) :
    tO A U = tO A (ker N ⊓ U) + ν⁻¹ * tO A (U.map N) := by
  rw [traceOn_eq_ker_inf_add_map (A' := ν⁻¹ • A) N hU, traceOn_smul (by simpa only [pow_one, IsStableUnderEnd] using IsStableUnderEnd.map h 1 hU)]
  intro v _
  have := rel_ap h 1 v
  simp only [pow_one] at this
  simp [this, smul_smul, hν]
theorem traceOn_kerInfRangePow {n : ℕ} (hn : N ^ n = 0) (j : ℕ) : tO A (KerInfRangePow₂ N j) = ∑ i ∈ Ico j n, pr A N i := by
  by_cases hj : j ≤ n
  · have : KerInfRangePow₂ N n = ⊥ := by simp [KerInfRangePow₂, hn]
    simp only [pr]
    have h2 := Finset.sum_Ico_sub (fun i => -tO A (KerInfRangePow₂ N i)) hj
    simp only [neg_sub_neg] at h2
    rw [h2, this, traceOn_bot, sub_zero]
  · have : KerInfRangePow₂ N j = ⊥ := by simp [KerInfRangePow₂, pow_eq_zero_of_le (not_le.1 hj).le hn]
    rw [this, traceOn_bot, Ico_eq_empty (by omega), sum_empty]
theorem trace_eq_sum_primitiveTrace (h : A * N = ν • (N * A)) (hν : ν ≠ 0) {n : ℕ} (hn : N ^ n = 0) :
    trace E V A = ∑ j ∈ range n, pr A N j * ∑ i ∈ range (j + 1), ν⁻¹ ^ i := by
  have : ∀ m, trace E V A = ∑ j ∈ range m, ν⁻¹ ^ j * tO A (KerInfRangePow₂ N j) +
      ν⁻¹ ^ m * tO A (LinearMap.range (N ^ m)) := by
    intro m
    induction m with
    | zero => simp [End.one_eq_id, traceOn_top]
    | succ m ih =>
      rw [ih, sum_range_succ, traceOn_eq_ker_add_inv_mul_map h hν (st_range h m), ← LinearMap.range_comp, ← End.mul_eq_comp,
        ← pow_succ', KerInfRangePow₂]; ring
  rw [this n, hn]
  simp only [LinearMap.range_zero, traceOn_bot, mul_zero, add_zero, traceOn_kerInfRangePow hn, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [mul_comm] <;> omega
end rel

structure EquivariantJordanDecomposition (N : End E V) (P : ℕ → Submodule E V) : Prop where
  le : ∀ j, P j ≤ ker (N ^ (j + 1))
  sup : ∀ j, ker (N ^ (j + 1)) ≤ (ker (N ^ j) ⊔ (ker (N ^ (j + 2))).map N) ⊔ P j
  dis : ∀ j, Disjoint (ker (N ^ j) ⊔ (ker (N ^ (j + 2))).map N) (P j)
theorem exists_equivariantJordanDecomposition {ι : Type} (A : ι → End E V) (ν : ι → E) (N : End E V) (hν : ∀ i, ν i ≠ 0)
    (h : ∀ i, A i * N = ν i • (N * A i))
    (hc : ∀ U, (∀ i, IsStableUnderEnd (A i) U) → ∃ U', (∀ i, IsStableUnderEnd (A i) U') ∧ IsCompl U U') :
    ∃ P, EquivariantJordanDecomposition N P ∧ ∀ i j, IsStableUnderEnd (A i) (P j) := by
  choose D hD hD' using fun j => hc (ker (N ^ j) ⊔ (ker (N ^ (j + 2))).map N) fun i =>
    (st_ker (h i) (hν i) j).sup (by simpa using IsStableUnderEnd.map (h i) 1 (st_ker (h i) (hν i) (j + 2)))
  refine ⟨fun j => D j ⊓ ker (N ^ (j + 1)), ⟨fun j => inf_le_right, fun j => ?_, fun j =>
    (hD' j).disjoint.mono_right inf_le_left⟩, fun i j => (hD j i).inf (st_ker (h i) (hν i) _)⟩
  rw [← sup_inf_assoc_of_le, (hD' j).sup_eq_top, top_inf_eq]
  refine sup_le (fun v hv => ?_) ?_
  · rw [mem_ker, pow_succ', End.mul_apply, mem_ker.1 hv, map_zero]
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_ker, ← End.mul_apply, ← pow_succ]; exact hv
namespace EquivariantJordanDecomposition
variable {N : End E V} {P : ℕ → Submodule E V}
theorem zero (J : EquivariantJordanDecomposition N P) {i j} (hi : j < i) {p} (hp : p ∈ P j) : (N ^ i) p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show j + k + 1 = k + (j + 1) by ring, pow_add, End.mul_apply, mem_ker.1 (J.le j hp), map_zero]
theorem inj (J : EquivariantJordanDecomposition N P) {j p} (hp : p ∈ P j) (h : (N ^ j) p ∈ KerInfRangePow₂ N (j + 1)) : p = 0 := by
  obtain ⟨h1, y, hy⟩ := h
  refine Submodule.disjoint_def.1 (J.dis j) p ?_ hp
  rw [← sub_add_cancel p (N y)]
  refine Submodule.add_mem_sup ?_ ⟨y, ?_, rfl⟩
  · rw [mem_ker, map_sub, ← End.mul_apply, ← pow_succ, hy, sub_self]
  · change (N ^ (j + 1 + 1)) y = 0
    rw [pow_succ', End.mul_apply, hy]; exact h1
theorem kk_eq_succ_sup_map_pow (J : EquivariantJordanDecomposition N P) (j) : KerInfRangePow₂ N j = KerInfRangePow₂ N (j + 1) ⊔ (P j).map (N ^ j) := by
  refine le_antisymm ?_ (sup_le (kk_succ_le₂ N j) ?_)
  · rintro _ ⟨h1, y, rfl⟩
    have : y ∈ ker (N ^ (j + 1)) := by rw [mem_ker, pow_succ']; exact h1
    obtain ⟨a, ha, p, hp, rfl⟩ := Submodule.mem_sup.1 (J.sup j this)
    obtain ⟨a, ha', _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
    rw [map_add, map_add, mem_ker.1 ha', zero_add]
    refine Submodule.add_mem_sup ⟨?_, b, by rw [pow_succ]; rfl⟩ ⟨p, hp, rfl⟩
    change (N * (N ^ j * N)) b = 0
    rw [← pow_succ, ← pow_succ']; exact hb
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨by change (N * N ^ j) p = 0; rw [← pow_succ']; exact J.le j hp, p, rfl⟩
theorem primitiveTrace_eq_pow_mul_trace (J : EquivariantJordanDecomposition N P) {A : End E V} {ν : E} (h : A * N = ν • (N * A)) (hν : ν ≠ 0) {j}
    (hP : IsStableUnderEnd A (P j)) : pr A N j = ν ^ j * tO A (P j) := by
  rw [pr, J.kk_eq_succ_sup_map_pow j, traceOn_sup_of_disjoint (stable_kerInfRangePow h hν _) (IsStableUnderEnd.map h j hP), add_sub_cancel_left, ← traceOn_smul hP]
  · exact traceOn_map_of_injOn _ (fun v hv => (P j).smul_mem _ (hP v hv))
      (fun v hv h0 => J.inj hv (h0 ▸ Submodule.zero_mem _)) fun v _ => by simp [rel_ap h]
  · rw [Submodule.disjoint_def]
    rintro _ h1 ⟨p, hp, rfl⟩
    rw [J.inj hp h1, map_zero]
abbrev JordanBlockIndex (n : ℕ) : Type := Σ j : Fin n, Fin (j + 1)
def ι (N : End E V) (P : ℕ → Submodule E V) (j i : ℕ) : P j →ₗ[E] V := (N ^ i) ∘ₗ (P j).subtype
def Φ (N : End E V) (P : ℕ → Submodule E V) (n : ℕ) : ((x : JordanBlockIndex n) → P x.1) →ₗ[E] V :=
  ∑ x : JordanBlockIndex n, ι N P x.1 x.2 ∘ₗ LinearMap.proj x
theorem Φ_single {n} (x : JordanBlockIndex n) (p : P x.1) : Φ N P n (Pi.single x p) = (N ^ (x.2 : ℕ)) p := by
  simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [sum_eq_single x] <;> simp +contextual [ι, Pi.single_eq_of_ne]
theorem P_bot (J : EquivariantJordanDecomposition N P) {n j} (hn : N ^ n = 0) (hj : n ≤ j) {p} (hp : p ∈ P j) : p = 0 :=
  J.inj hp (by rw [pow_eq_zero_of_le hj hn]; exact Submodule.zero_mem _)
theorem mem_range (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) (j i) {p} (hp : p ∈ P j) :
    (N ^ i) p ∈ LinearMap.range (Φ N P n) := by
  by_cases hj : j < n
  · by_cases hi : i < j + 1
    · exact ⟨_, Φ_single ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨p, hp⟩⟩
    · rw [J.zero (by omega) hp]; exact Submodule.zero_mem _
  · rw [J.P_bot hn (by omega) hp, map_zero]; exact Submodule.zero_mem _
theorem surj (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) : LinearMap.range (Φ N P n) = ⊤ := by
  set S := LinearMap.range (Φ N P n)
  have h1 : ∀ j, ker (N ^ j) ≤ S ⊔ LinearMap.range N := by
    intro j
    induction j with
    | zero => simp [End.one_eq_id]
    | succ j ih =>
      refine (J.sup j).trans (sup_le (sup_le ih (le_sup_of_le_right LinearMap.map_le_range))
        (le_sup_of_le_left fun p hp => J.mem_range hn j 0 hp))
  have h2 : IsStableUnderEnd N S := by
    rintro _ ⟨m, rfl⟩
    simp only [Φ, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    have := J.mem_range hn x.1 (x.2 + 1) (m x).2
    rwa [pow_succ'] at this
  have h3 : ∀ k, ∀ v, v ∈ S ⊔ LinearMap.range (N ^ k) := by
    intro k
    induction k with
    | zero => intro v; exact Submodule.mem_sup_right ⟨v, rfl⟩
    | succ k ih =>
      intro v
      obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h1 n (x := v) (by simp [hn]))
      obtain ⟨c, hc, _, ⟨d, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (ih b)
      rw [map_add, ← add_assoc]
      exact Submodule.add_mem_sup (S.add_mem ha (h2 c hc)) ⟨d, by rw [pow_succ']; rfl⟩
  exact eq_top_iff.2 fun v _ => by simpa [hn] using h3 n v
theorem traceOn_one (U : Submodule E V) : tO (1 : End E V) U = finrank E U := by
  rw [tO, dif_pos (show ∀ v ∈ U, (1 : End E V) v ∈ U from fun v hv => hv), ← trace_id]; rfl
theorem bij [CharZero E] (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) : Function.Bijective (Φ N P n) := by
  have hs := LinearMap.range_eq_top.1 (J.surj hn)
  refine ⟨(injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  have := trace_eq_sum_primitiveTrace (A := 1) (ν := 1) (by simp) one_ne_zero hn
  rw [trace_one] at this
  simp only [J.primitiveTrace_eq_pow_mul_trace (A := 1) (ν := 1) (by simp) one_ne_zero fun v hv => hv, traceOn_one] at this
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  apply Nat.cast_injective (R := E)
  rw [this, Finset.sum_range]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  change ∑ _i : Fin (x + 1), (finrank E (P x) : E) = _
  simp [mul_comm]
theorem comp [CharZero E] (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) : ∃ q : ∀ x : JordanBlockIndex n, V →ₗ[E] P x.1,
    (∀ x, q x ∘ₗ ι N P x.1 x.2 = LinearMap.id) ∧ (∀ x y, x ≠ y → q x ∘ₗ ι N P y.1 y.2 = 0) ∧
    ∑ x, ι N P x.1 x.2 ∘ₗ q x = LinearMap.id := by
  let e := LinearEquiv.ofBijective _ (J.bij hn)
  have he : ∀ (y : JordanBlockIndex n) p, e.symm (ι N P y.1 y.2 p) = Pi.single y p := fun y p =>
    e.symm_apply_eq.2 (Φ_single y p).symm
  refine ⟨fun x => LinearMap.proj x ∘ₗ e.symm.toLinearMap, fun x => ?_, fun x y h => ?_, ?_⟩
  · ext1 p; simp [he]
  · ext1 p; simp [he, Pi.single_eq_of_ne h]
  · ext1 v
    have : Φ N P n (e.symm v) = v := e.apply_symm_apply v
    simpa [Φ] using this
theorem ext (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) {V' : Type} [AddCommGroup V'] [Module E V']
    {X Y : V →ₗ[E] V'} (h : ∀ j i, i ≤ j → j < n → ∀ p ∈ P j, X ((N ^ i) p) = Y ((N ^ i) p)) : X = Y := by
  ext v
  obtain ⟨m, rfl⟩ := LinearMap.range_eq_top.1 (J.surj hn) v
  simp only [Φ, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun x _ => h x.1 x.2 (Nat.lt_succ_iff.1 x.2.2) x.1.2 _ (m x).2
theorem define [CharZero E] (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) {V' : Type} [AddCommGroup V'] [Module E V']
    (g : ∀ j, ℕ → P j →ₗ[E] V') (hg : ∀ j i, j < i → g j i = 0) :
    ∃ X : V →ₗ[E] V', ∀ j i (p : P j), X ((N ^ i) p) = g j i p := by
  obtain ⟨q, h1, h2, -⟩ := J.comp hn
  refine ⟨∑ x : JordanBlockIndex n, g x.1 x.2 ∘ₗ q x, fun j i p => ?_⟩
  by_cases hj : j < n
  · by_cases hi : i < j + 1
    · rw [LinearMap.sum_apply, sum_eq_single (⟨⟨j, hj⟩, ⟨i, hi⟩⟩ : JordanBlockIndex n)]
      · exact congrArg _ congr($(h1 ⟨⟨j, hj⟩, ⟨i, hi⟩⟩) p)
      · intro y _ hy
        exact (congrArg (g y.1 y.2) congr($(h2 _ _ hy) p)).trans (map_zero (g y.1 y.2))
      · simp
    · rw [J.zero (by omega) p.2, map_zero, hg j i (by omega)]; rfl
  · have : p = 0 := Subtype.ext (J.P_bot hn (by omega) p.2)
    simp [this]
end EquivariantJordanDecomposition
end WeilDeligneTheory.P
end
end
section
open scoped Classical
open Module LinearMap Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

structure Gr {I : Type} [Fintype I] (h : End E V) (w : I → ℤ) (q : I → End E V) : Prop where
  l : ∀ x, h * q x = (w x : E) • q x
  r : ∀ x, q x * h = (w x : E) • q x
  sum : ∑ x, q x = 1
namespace Gr
variable {I : Type} [Fintype I] {e h f : End E V} {w : I → ℤ} {q : I → End E V}
def π (w : I → ℤ) (q : I → End E V) (m : ℤ) : End E V := ∑ x, if w x = m then q x else 0
theorem q_mem (G : Gr h w q) (x v) : q x v ∈ wt h (w x) := mem_wt.2 congr($(G.l x) v)
theorem q_zero [CharZero E] (G : Gr h w q) {x m v} (hv : v ∈ wt h m) (hx : w x ≠ m) : q x v = 0 := by
  have := congr($(G.r x) v)
  simp only [End.mul_apply, mem_wt.1 hv, map_smul, LinearMap.smul_apply] at this
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, Int.cast_inj] at this
  exact this.resolve_left hx.symm
theorem sum_ap (G : Gr h w q) (v) : ∑ x, q x v = v := by simpa using congr($(G.sum) v)
theorem π_mem (G : Gr h w q) (m v) : π w q m v ∈ wt h m := by
  rw [π, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs with hx
  · exact hx ▸ G.q_mem x v
  · exact Submodule.zero_mem _
theorem π_self [CharZero E] (G : Gr h w q) {m v} (hv : v ∈ wt h m) : π w q m v = v := by
  rw [π, LinearMap.sum_apply]
  refine (sum_congr rfl fun x _ => ?_).trans (G.sum_ap v)
  split_ifs with hx
  · rfl
  · exact (G.q_zero hv hx).symm
theorem π_ne [CharZero E] (G : Gr h w q) {m m' v} (hv : v ∈ wt h m) (hm : m' ≠ m) : π w q m' v = 0 := by
  rw [π, LinearMap.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · exact G.q_zero hv (hx ▸ hm)
  · rfl
theorem fin [CharZero E] (G : Gr h w q) :
    ∃ T : ℕ, ∀ (m : ℤ) v, h v = (m : E) • v → (T : ℤ) ≤ |m| → v = 0 := by
  refine ⟨univ.sup (fun x => (w x).natAbs) + 1, fun m v hv hm => ?_⟩
  rw [← G.sum_ap v]
  refine sum_eq_zero fun x _ => G.q_zero (mem_wt.2 hv) fun hx => ?_
  have := le_sup (f := fun x => (w x).natAbs) (mem_univ x)
  simp only [hx] at this
  rw [Int.abs_eq_natAbs] at hm
  omega
theorem π_shift [CharZero E] (G : Gr h w q) {X : End E V} {d : ℤ}
    (hX : ∀ m, ∀ v ∈ wt h m, X v ∈ wt h (m + d)) (m v) : π w q (m + d) (X v) = X (π w q m v) := by
  rw [← G.sum_ap v]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : w x = m
  · rw [G.π_self (hx ▸ hX _ _ (G.q_mem x v)), G.π_self (hx ▸ G.q_mem x v)]
  · rw [G.π_ne (hX _ _ (G.q_mem x v)) (by omega), G.π_ne (G.q_mem x v) (by omega), map_zero]
end Gr
namespace SlTwoRepresentations
variable {I : Type} [Fintype I] {e h f : End E V} {w : I → ℤ} {q : I → End E V}
theorem e_f (S : SlTwoRepresentations e h f) {m v} (hv : v ∈ wt h m) (h0 : e v = 0) (s : ℕ) :
    e ((f ^ (s + 1)) v) = ((s + 1 : E) * (m - s)) • (f ^ s) v := by
  induction s with
  | zero => simpa [h0, mem_wt.1 hv] using congr($(S.ef) v)
  | succ s ih =>
    have h1 := mem_wt.1 (wt_neg.1 (S.symm.pow_wt ((wt_neg (m := -m)).2 (by simpa using hv)) (s + 1)))
    have := congr($(S.ef) ((f ^ (s + 1)) v))
    simp only [End.mul_apply, LinearMap.add_apply, ih, h1, map_smul] at this
    rw [pow_succ' f (s + 1), End.mul_apply, this, ← End.mul_apply f, ← pow_succ']
    push_cast; module
theorem prim_range [CharZero E] (S : SlTwoRepresentations e h f) {m v} (hv : v ∈ wt h m) (h0 : e v = 0) (r : ℕ)
    (hr : (r : ℤ) ≤ m) : v ∈ LinearMap.range (e ^ r) := by
  have : ∀ r : ℕ, (r : ℤ) ≤ m → ∃ c : E, c ≠ 0 ∧ (e ^ r) ((f ^ r) v) = c • v := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨c, hc, h1⟩ := ih (by omega)
      refine ⟨(r + 1 : E) * (m - r) * c, mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero r) ?_) hc, ?_⟩
      · rw [sub_ne_zero]; norm_cast; omega
      · rw [pow_succ e, End.mul_apply, S.e_f hv h0, map_smul, h1, smul_smul]
  obtain ⟨c, hc, h1⟩ := this r hr
  exact ⟨c⁻¹ • (f ^ r) v, by rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
theorem weightProjection_kerInfRangePow [CharZero E] (S : SlTwoRepresentations e h f) (G : Gr h w q) {j : ℕ} {v} (hv : v ∈ KerInfRangePow₂ e j) (m : ℤ) :
    e (Gr.π w q m v) = 0 ∧ (m < j → Gr.π w q m v = 0) := by
  have h0 : e (Gr.π w q m v) = 0 := by
    rw [← G.π_shift (fun _ _ => S.e_wt), mem_ker.1 hv.1, map_zero]
  refine ⟨h0, fun hm => ?_⟩
  obtain ⟨-, u, rfl⟩ := hv
  have := G.π_shift (X := e ^ j) (fun _ _ hv => S.pow_wt hv j) (m - 2 * j) u
  rw [sub_add_cancel] at this
  rw [this] at h0 ⊢
  exact S.prim_zero (G.π_mem _ _) hm h0
theorem primitiveTrace_eq_trace_sub_trace [CharZero E] (S : SlTwoRepresentations e h f) (G : Gr h w q) {A : End E V} {ν : E}
    (hA : A * e = ν • (e * A)) (hν : ν ≠ 0) (hh : A * h = h * A) (j : ℕ) :
    pr A e j = trace E V (A * Gr.π w q j) - ν⁻¹ * trace E V (A * Gr.π w q (j + 2)) := by
  have st : ∀ m, IsStableUnderEnd A (wt h m) := fun m v hv => mem_wt.2 (by
    rw [← End.mul_apply, ← hh, End.mul_apply, mem_wt.1 hv, map_smul])
  have h1 : KerInfRangePow₂ e j = KerInfRangePow₂ e (j + 1) ⊔ (ker e ⊓ wt h j) := by
    refine le_antisymm (fun v hv => ?_)
      (sup_le (kk_succ_le₂ e j) fun v hv => ⟨hv.1, S.prim_range hv.2 hv.1 j le_rfl⟩)
    have : v = ∑ m ∈ univ.image w, Gr.π w q m v := by
      simp only [Gr.π, LinearMap.sum_apply]
      rw [sum_comm]
      refine (G.sum_ap v).symm.trans (sum_congr rfl fun x _ => ?_)
      rw [sum_eq_single (w x)] <;> simp +contextual [eq_comm]
    rw [this]
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨a, b⟩ := S.weightProjection_kerInfRangePow G hv m
    rcases lt_trichotomy m j with hm | rfl | hm
    · rw [b hm]; exact Submodule.zero_mem _
    · exact Submodule.mem_sup_right ⟨a, G.π_mem _ _⟩
    · exact Submodule.mem_sup_left ⟨a, S.prim_range (G.π_mem _ _) a _ (by push_cast; omega)⟩
  rw [pr, h1, traceOn_sup_of_disjoint (stable_kerInfRangePow hA hν _) (IsStableUnderEnd.inf (by simpa using st_ker hA hν 1) (st j)), add_sub_cancel_left,
    ← traceOn_eq_trace_mul_proj (st _) (G.π_mem _) fun v => G.π_self, ← traceOn_eq_trace_mul_proj (st _) (G.π_mem _) fun v => G.π_self,
    traceOn_eq_ker_add_inv_mul_map hA hν (st j), S.surj (by omega), add_sub_cancel_right]
  rw [Submodule.disjoint_def]
  intro v h1 h2
  rw [← G.π_self h2.2]
  exact (S.weightProjection_kerInfRangePow G h1 j).2 (by push_cast; omega)
end SlTwoRepresentations

theorem EquivariantJordanDecomposition.sl2 [CharZero E] {N : End E V} {P : ℕ → Submodule E V} (J : EquivariantJordanDecomposition N P) {n} (hn : N ^ n = 0) :
    ∃ (h f : End E V) (q : EquivariantJordanDecomposition.JordanBlockIndex n → End E V), SlTwoRepresentations N h f ∧
      Gr h (fun x => 2 * (x.2 : ℕ) - (x.1 : ℕ)) q ∧ ∀ (A : End E V) (ν : E), A * N = ν • (N * A) →
        (∀ j, IsStableUnderEnd A (P j)) → A * h = h * A ∧ ∀ x, trace E V (A * q x) = ν ^ (x.2 : ℕ) * tO A (P x.1) := by
  have z : ∀ j i, j < i → EquivariantJordanDecomposition.ι N P j i = 0 := fun j i hi => by ext p; exact J.zero hi p.2
  obtain ⟨h, hh⟩ := J.define hn (fun j i => ((2 * i - j : ℤ) : E) • EquivariantJordanDecomposition.ι N P j i)
    fun j i hi => by rw [z j i hi, smul_zero]
  obtain ⟨f, hf⟩ := J.define hn (fun j i => ((i : E) * (j + 1 - i)) • EquivariantJordanDecomposition.ι N P j (i - 1)) fun j i hi => by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | h2
    · simp
    · rw [z j _ (by omega), smul_zero]
  have hh' : ∀ j i : ℕ, ∀ p ∈ P j, h ((N ^ i) p) = ((2 * i - j : ℤ) : E) • (N ^ i) p :=
    fun j i p hp => hh j i ⟨p, hp⟩
  have hf' : ∀ j i : ℕ, ∀ p ∈ P j, f ((N ^ i) p) = ((i : E) * (j + 1 - i)) • (N ^ (i - 1)) p :=
    fun j i p hp => hf j i ⟨p, hp⟩
  have hN : ∀ i v, N ((N ^ i) v) = (N ^ (i + 1)) v := fun i v => by rw [pow_succ']; rfl
  obtain ⟨c, c1, c2, c3⟩ := J.comp hn
  have k1 : ∀ (x : EquivariantJordanDecomposition.JordanBlockIndex n), ∀ p ∈ P x.1, EquivariantJordanDecomposition.ι N P x.1 x.2 (c x ((N ^ (x.2 : ℕ)) p)) = (N ^ (x.2 : ℕ)) p :=
    fun x p hp => congrArg (EquivariantJordanDecomposition.ι N P x.1 x.2) congr($(c1 x) ⟨p, hp⟩)
  have k2 : ∀ (x y : EquivariantJordanDecomposition.JordanBlockIndex n), x ≠ y → ∀ p ∈ P y.1, c x ((N ^ (y.2 : ℕ)) p) = 0 :=
    fun x y hxy p hp => congr($(c2 x y hxy) ⟨p, hp⟩)
  have G : Gr h (fun x : EquivariantJordanDecomposition.JordanBlockIndex n => 2 * (x.2 : ℕ) - (x.1 : ℕ)) fun x => EquivariantJordanDecomposition.ι N P x.1 x.2 ∘ₗ c x := by
    refine ⟨fun x => ?_, fun x => J.ext hn fun j i hi hj p hp => ?_, c3⟩
    · ext v; exact hh _ _ (c x v)
    · simp only [End.mul_apply, hh' j i p hp, map_smul, LinearMap.smul_apply, LinearMap.comp_apply]
      by_cases hx : x = ⟨⟨j, hj⟩, ⟨i, Nat.lt_succ_of_le hi⟩⟩
      · subst hx; rfl
      · rw [k2 x _ hx p hp]; simp
  refine ⟨h, f, _, ⟨J.ext hn fun j i _ _ p hp => ?_, J.ext hn fun j i _ _ p hp => ?_,
    J.ext hn fun j i _ _ p hp => ?_, G.fin⟩, G, fun A ν hA hP => ⟨J.ext hn fun j i _ _ p hp => ?_, fun x => ?_⟩⟩
  · simp only [End.mul_apply, LinearMap.add_apply, two_mul N, hN, hh' j _ p hp, map_smul]
    push_cast; module
  · simp only [End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, two_mul f, hh' j _ p hp,
      hf' j _ p hp, map_smul]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; module
  · simp only [End.mul_apply, LinearMap.add_apply, hN, hh' j _ p hp, hf' j _ p hp, map_smul]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; module
  · simp only [End.mul_apply, hh' j _ p hp, map_smul, rel_ap hA, hh' j _ _ (hP j p hp)]
    rw [smul_comm]
  · have : A * (EquivariantJordanDecomposition.ι N P x.1 x.2 ∘ₗ c x) =
        ν ^ (x.2 : ℕ) • (EquivariantJordanDecomposition.ι N P x.1 x.2 ∘ₗ (A.restrict (hP x.1) ∘ₗ c x)) := by
      ext v; exact rel_ap hA _ _
    rw [this, map_smul, trace_comp_comm', LinearMap.comp_assoc, c1, tO, dif_pos (show ∀ v ∈ P x.1, A v ∈ P x.1 from hP x.1)]
    rfl
end WeilDeligneTheory.P
end
end
section
open scoped Classical
open Module Finset
open LinearMap hiding range mem_range
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem semisimplePart_mul_eq_smul [CharZero E] {A N s n : End E V} {ν : E} (h : A * N = ν • (N * A)) (hs : s.IsSemisimple)
    (hn : IsNilpotent n) (hc : Commute n s) (e : A = n + s) : s * N = ν • (N * s) := by
  have sq := hs.minpoly_squarefree
  have hL : End.IsSemisimple (LinearMap.mulLeft E s) := End.isSemisimple_of_squarefree_aeval_eq_zero sq (by
    have := Polynomial.aeval_algHom_apply (Algebra.lmul E (End E V)) s (minpoly E s)
    rw [minpoly.aeval, map_zero] at this; exact this)
  have hR : End.IsSemisimple (LinearMap.mulRight E s) := End.isSemisimple_of_squarefree_aeval_eq_zero sq (by
    have : ∀ p : Polynomial E, Polynomial.aeval (LinearMap.mulRight E s) p =
        LinearMap.mulRight E (Polynomial.aeval s p) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q a b => rw [map_add, map_add, a, b]; ext1; simp [mul_add]
      | monomial k a =>
        ext1; simp [Polynomial.aeval_monomial, LinearMap.pow_mulRight, ← Algebra.smul_def]
    rw [this, minpoly.aeval]; ext1; simp)
  set S : End E (End E V) := LinearMap.mulLeft E s - ν • LinearMap.mulRight E s
  set T : End E (End E V) := LinearMap.mulLeft E n - ν • LinearMap.mulRight E n
  have hS : S.IsSemisimple := End.IsSemisimple.sub_of_commute
    (Commute.smul_right (LinearMap.commute_mulLeft_right s s) ν) hL (End.IsSemisimple_smul ν hR)
  have hT : IsNilpotent T := (Commute.smul_right (LinearMap.commute_mulLeft_right n n) ν).isNilpotent_sub
    ((LinearMap.isNilpotent_mulLeft_iff E n).2 hn) (((LinearMap.isNilpotent_mulRight_iff E n).2 hn).smul ν)
  have hc' : ∀ Y, n * (s * Y) = s * (n * Y) := fun Y => by rw [← mul_assoc, hc.eq, mul_assoc]
  have hST : Commute S T := by
    ext1 X
    simp only [S, T, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hc.eq, hc' ]
    module
  have h0 : S N = -T N := by
    simp only [S, T, LinearMap.sub_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply]
    rw [e, add_mul, mul_add, smul_add] at h
    linear_combination (norm := module) h
  have h1 : ∀ k, (S ^ k) N = ((-T) ^ k) N := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', End.mul_apply, ih, ← End.mul_apply, (hST.neg_right.pow_right k).eq, End.mul_apply, h0,
        pow_succ]; rfl
  obtain ⟨k, hk⟩ := hT.neg
  have h2 : N ∈ S.maxGenEigenspace 0 := (End.mem_maxGenEigenspace _ _ _).2 ⟨k, by simp [h1, hk]⟩
  rw [hS.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.mem_eigenspace_iff, zero_smul] at h2
  simpa [S, sub_eq_zero] using h2
theorem primitiveTrace_eq_of_isNilpotent_sub {A B N : End E V} {ν : E} (hA : A * N = ν • (N * A)) (hB : B * N = ν • (N * B)) (hν : ν ≠ 0)
    (hn : IsNilpotent (A - B)) (j) : pr A N j = pr B N j := by
  have : ∀ j, tO A (KerInfRangePow₂ N j) = tO B (KerInfRangePow₂ N j) := fun j => by
    have st : IsStableUnderEnd (A - B) (KerInfRangePow₂ N j) := fun v hv => (KerInfRangePow₂ N j).sub_mem (stable_kerInfRangePow hA hν j v hv) (stable_kerInfRangePow hB hν j v hv)
    rw [← sub_add_cancel A B, traceOn_add₂ st (stable_kerInfRangePow hB hν j), traceOn_eq_zero_of_isNilpotent st hn, zero_add]
  rw [pr, pr, this, this]
theorem exists_equivariantJordanDecomposition₂ [CharZero E] {A N : End E V} {ν : E} (h : A * N = ν • (N * A)) (hν : ν ≠ 0) :
    ∃ s P, IsNilpotent (A - s) ∧ Commute A s ∧ s * N = ν • (N * s) ∧ EquivariantJordanDecomposition N P ∧ ∀ j, IsStableUnderEnd s (P j) := by
  obtain ⟨n, h1, s, h2, hn, hs, e⟩ := A.exists_isNilpotent_isSemisimple
  have hc : Commute n s := Algebra.commute_of_mem_adjoin_singleton_of_commute h2
    (Algebra.commute_of_mem_adjoin_self h1).symm
  have r := semisimplePart_mul_eq_smul h hs hn hc e
  obtain ⟨P, J, hP⟩ := exists_equivariantJordanDecomposition (fun _ : Unit => s) (fun _ => ν) N (fun _ => hν) (fun _ => r) fun U hU => by
    obtain ⟨q, hq, hc⟩ := End.isSemisimple_iff.1 hs U (hU ())
    exact ⟨q, fun _ => hq, hc⟩
  exact ⟨s, P, by simpa [e] using hn, Algebra.commute_of_mem_adjoin_self h2, r, J, hP ()⟩

theorem cg {ν : E} (hν : ν ≠ 0) (a b c : ℕ) :
    ∑ i ∈ range (a + 1), ∑ i' ∈ range (b + 1),
      ((if 2 * (i : ℤ) - a + (2 * i' - b) = c then ν ^ i * ν ^ i' else 0) -
        ν⁻¹ * if 2 * (i : ℤ) - a + (2 * i' - b) = c + 2 then ν ^ i * ν ^ i' else 0) =
    ∑ k ∈ range (min a b + 1), if a + b - 2 * k = c then ν ^ a * ν ^ b * ν⁻¹ ^ k else 0 := by
  let G : ℤ → E := fun u => if 2 * u = a + b + c then ν ^ u else 0
  have h1 : ∀ i : ℕ, ∑ i' ∈ range (b + 1),
      ((if 2 * (i : ℤ) - a + (2 * i' - b) = c then ν ^ i * ν ^ i' else 0) -
        ν⁻¹ * if 2 * (i : ℤ) - a + (2 * i' - b) = c + 2 then ν ^ i * ν ^ i' else 0) =
      G (i + b) - G (i - 1) := fun i => by
    have := sum_range_sub (fun i' : ℕ => G (i + i' - 1)) (b + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, add_sub_cancel_right] at this
    rw [← this]
    refine sum_congr rfl fun i' _ => ?_
    simp only [G, mul_ite, mul_zero]
    congr 1
    · exact if_congr (by omega) (by rw [zpow_add₀ hν]; simp) rfl
    · exact if_congr (by omega) (by rw [zpow_sub₀ hν, zpow_add₀ hν]; simp [div_eq_inv_mul]) rfl
  have h2 : ∀ k ∈ range (min a b + 1), (if a + b - 2 * k = c then ν ^ a * ν ^ b * ν⁻¹ ^ k else 0) =
      G (a + b - k) := fun k hk => by
    rw [mem_range] at hk
    exact if_congr (by omega) (by rw [zpow_sub₀ hν, zpow_add₀ hν]; simp [div_eq_mul_inv]) rfl
  rw [sum_congr rfl fun i _ => h1 i, sum_congr rfl h2, sum_sub_distrib]
  by_cases hp : ∃ s : ℕ, 2 * s = a + b + c
  · obtain ⟨s, hs⟩ := hp
    have k : ∀ (m : ℕ) (g : ℕ → ℤ) (i₀ : ℕ) (p : Prop), (∀ i < m, g i = s ↔ i = i₀ ∧ p) →
        ∑ i ∈ range m, G (g i) = if i₀ < m ∧ p then ν ^ s else 0 := fun m g i₀ p hg => by
      rw [sum_congr rfl (g := fun i => if i = i₀ then (if p then ν ^ s else 0) else 0) fun i hi => ?_]
      · simp [ite_and]
      · rw [← ite_and]
        have := hg i (mem_range.1 hi)
        by_cases h3 : g i = s
        · rw [if_pos (this.1 h3)]; simp only [G, h3]; rw [if_pos (by omega), zpow_natCast]
        · rw [if_neg (mt this.2 h3)]; exact if_neg (by omega)
    rw [k _ (fun i => i + b) (s - b) (b ≤ s) (by omega), k _ (fun i => i - 1) (s + 1) True (by simp; omega),
      k _ (fun i => a + b - i) (a + b - s) (s ≤ a + b) (by omega)]
    split_ifs <;> first | (exfalso; simp at *; omega) | simp
  · have : ∀ u, G u = 0 := fun u => if_neg fun h => hp ⟨u.toNat, by omega⟩
    simp [this]

theorem primitiveTrace_tensor [CharZero E] {V' U : Type} [AddCommGroup V'] [Module E V'] [FiniteDimensional E V']
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] (κ : End E V →ₗ[E] End E V' →ₗ[E] End E U)
    (hm : ∀ a a' b b', κ a b * κ a' b' = κ (a * a') (b * b')) (h1 : κ 1 1 = 1)
    (ht : ∀ a b, trace E U (κ a b) = trace E V a * trace E V' b) {A N : End E V} {A' N' : End E V'} {ν : E}
    (hν : ν ≠ 0) (h : A * N = ν • (N * A)) (h' : A' * N' = ν • (N' * A')) {n n'} (hn : N ^ n = 0)
    (hn' : N' ^ n' = 0) (c : ℕ) : pr (κ A A') (κ N 1 + κ 1 N') c = ∑ a ∈ range n, ∑ b ∈ range n',
      ∑ k ∈ range (min a b + 1), if a + b - 2 * k = c then pr A N a * pr A' N' b * ν⁻¹ ^ k else 0 := by
  obtain ⟨s, P, s1, s2, s3, J, s4⟩ := exists_equivariantJordanDecomposition₂ h hν
  obtain ⟨s', P', s1', s2', s3', J', s4'⟩ := exists_equivariantJordanDecomposition₂ h' hν
  obtain ⟨H, f, q, S, G, hq⟩ := J.sl2 hn
  obtain ⟨H', f', q', S', G', hq'⟩ := J'.sl2 hn'
  have rel : ∀ {A A'}, A * N = ν • (N * A) → A' * N' = ν • (N' * A') →
      κ A A' * (κ N 1 + κ 1 N') = ν • ((κ N 1 + κ 1 N') * κ A A') := fun h h' => by
    simp [mul_add, add_mul, hm, h, h']
  have pw : ∀ a b k, κ a b ^ k = κ (a ^ k) (b ^ k) := fun a b k => by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, ih, hm, pow_succ, pow_succ]
  have nil : IsNilpotent (κ A A' - κ s s') := by
    rw [show κ A A' - κ s s' = κ (A - s) A' + κ s (A' - s') by simp]
    refine Commute.isNilpotent_add ?_ (s1.imp fun k hk => by rw [pw, hk]; simp)
      (s1'.imp fun k hk => by rw [pw, hk]; simp)
    rw [Commute, SemiconjBy, hm, hm, (s2.sub_left (Commute.refl s)).eq, ((Commute.refl A').sub_right s2').eq]
  have GU : Gr (κ H 1 + κ 1 H') (fun x : EquivariantJordanDecomposition.JordanBlockIndex n × EquivariantJordanDecomposition.JordanBlockIndex n' =>
      (2 * (x.1.2 : ℕ) - (x.1.1 : ℕ)) + (2 * (x.2.2 : ℕ) - (x.2.1 : ℕ))) fun x => κ (q x.1) (q' x.2) := by
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · simp only [add_mul, hm, G.l, G'.l, one_mul, map_smul, LinearMap.smul_apply, Int.cast_add, add_smul]
    · simp only [mul_add, hm, G.r, G'.r, mul_one, map_smul, LinearMap.smul_apply, Int.cast_add, add_smul]
    · rw [Fintype.sum_prod_type, ← h1, ← G.sum, ← G'.sum]; simp only [map_sum, LinearMap.sum_apply]
      rw [sum_comm]
  have SU : SlTwoRepresentations (κ N 1 + κ 1 N') (κ H 1 + κ 1 H') (κ f 1 + κ 1 f') := by
    refine ⟨?_, ?_, ?_, GU.fin⟩
    · simp only [add_mul, mul_add, hm, S.he, S'.he, two_mul, map_add, LinearMap.add_apply, mul_one, one_mul]; abel
    · simp only [add_mul, mul_add, hm, S.hf, S'.hf, two_mul, map_add, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply, mul_one, one_mul]; abel
    · simp only [add_mul, mul_add, hm, S.ef, S'.ef, map_add, LinearMap.add_apply, mul_one, one_mul]; abel
  obtain ⟨c1, c2⟩ := hq s ν s3 s4
  obtain ⟨c1', c2'⟩ := hq' s' ν s3' s4'
  rw [primitiveTrace_eq_of_isNilpotent_sub (rel h h') (rel s3 s3') hν nil, SU.primitiveTrace_eq_trace_sub_trace GU (rel s3 s3') hν (by simp [mul_add, add_mul, hm, c1, c1'])]
  simp only [primitiveTrace_eq_of_isNilpotent_sub h s3 hν s1, primitiveTrace_eq_of_isNilpotent_sub h' s3' hν s1', J.primitiveTrace_eq_pow_mul_trace s3 hν (s4 _), J'.primitiveTrace_eq_pow_mul_trace s3' hν (s4' _),
    Gr.π, mul_sum, map_sum, mul_ite, apply_ite (trace E U), mul_zero, map_zero, hm, ht, c2, c2',
    ← sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_sigma]
  rw [Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, Finset.sum_range]
  refine sum_congr rfl fun b _ => ?_
  have := congrArg (· * (tO s (P a) * tO s' (P' b))) (cg hν a b c)
  simp only [Finset.sum_range, sum_mul] at this ⊢
  convert this using 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
    split_ifs <;> ring
  · refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
end WeilDeligneTheory.P
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {n : ℕ} {b : Prop}

def cjH (s : G) (H' H : Subgroup G) (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H) : H' →* H where
  toFun g := ⟨s⁻¹ * g * s, h g g.2⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [mul_assoc]
lemma character_comp_conj {E : Type} [Field E] {s : G} {H' H : Subgroup G} (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H)
    (ρ : H →* Mat n E) : ch (ρ.comp (cjH s H' H h)) = subgroupExtendByZero₃ fun g : H' => ch ρ (s⁻¹ * g * s) := by
  unfold ch; congr 1; funext g; rw [subgroupExtendByZero_of_mem₂ _ (h g g.2)]; rfl
lemma Smooth.cj {E : Type} [Field E] {k k' P P' s} (h1 : ∀ g ∈ WW k' P', s⁻¹ * g * s ∈ WW k P)
    (h2 : ∀ g ∈ LocalInertiaGroup k' P', s⁻¹ * g * s ∈ LocalInertiaGroup k P) {ρ : WW k P →* Mat n E} (h : Smooth ρ) :
    Smooth (ρ.comp (cjH s _ _ h1)) := by
  obtain ⟨N, a, h⟩ := h
  obtain ⟨M, c, d, e, -⟩ := exists_normal_gal_le_gal a a
  exact ⟨M, c, fun g u v => h _ (h2 g u) (e (by simpa [cjH] using d.conj_mem _ v s⁻¹))⟩
lemma IsSmoothCharacterBounded.res {k k' P P' s θ} (h1 : ∀ g ∈ WW k' P', s⁻¹ * g * s ∈ WW k P)
    (h2 : ∀ g ∈ LocalInertiaGroup k' P', s⁻¹ * g * s ∈ LocalInertiaGroup k P) (h : IsSmoothCharacterBounded b k P n θ) : IsSmoothCharacterBounded b k' P' n (restrictConjCharacter (WW k' P') s θ) := by
  obtain ⟨ρ, a, c, rfl⟩ := h
  exact ⟨_, a.cj h1 h2, fun hb => (c hb).imp fun C h g => h _, (character_comp_conj h1 ρ).symm⟩
lemma restrictConjCharacter_of_mem {H s θ g} (h : g ∈ H) : restrictConjCharacter H s θ g = θ (s⁻¹ * g * s) := subgroupExtendByZero_of_mem₂ _ h
lemma restrictConjCharacter_of_not_mem {H s θ g} (h : g ∉ H) : restrictConjCharacter H s θ g = 0 := subgroupExtendByZero_of_not_mem _ h
lemma Z_not (x : Pt) (φ t) {g} (h : g ∉ x.W) : Z x φ t g = 0 := by simp [Z_apply, TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ h]

structure Ov (x y : Pt) (s : G) : Prop where
  le : x.k ≤ y.k
  mem : s ∈ Gal x.k
  eq : y.P = s • x.P
def restrictParameter₂ (x y : Pt) (s : G) (φ : Par x) : Par y := φ.bind fun a => (restrictIndecomposable x y s a.1).map fun c => (c, a.2)
def induceParameter₂ (x y : Pt) (s : G) (φ : Par y) : Par x := φ.bind fun a => (induceIndecomposable x y s a.1).map fun c => (c, a.2)

variable {x y : Pt} {s : G}
def Ov.mid (h : Ov x y s) : Pt := ⟨x.k, x.fd, x.v, y.P, y.max, (Same.under ⟨s, h.mem, h.eq⟩).symm.trans x.ov⟩
lemma Ov.mid_le (h : Ov x y s) : h.mid.IsLocalExtension y := ⟨h.le, rfl⟩
lemma Ov.memI (h : Ov x y s) {g} : g ∈ LocalInertiaGroup x.k y.P ↔ s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P := by
  rw [h.eq, LocalInertiaGroup, LocalInertiaGroup, Subgroup.mem_inf, Subgroup.mem_inf, mem_Ine_smul, Subgroup.mul_mem_cancel_right _ h.mem,
    Subgroup.mul_mem_cancel_left _ (inv_mem h.mem)]
lemma Ov.leI (h : Ov x y s) : LocalInertiaGroup y.k y.P ≤ LocalInertiaGroup x.k y.P := inf_le_inf_left _ (Gal_anti h.le)
lemma Ov.q (h : Ov x y s) : GaloisComparison.qq x.k y.P = x.q := by
  unfold Pt.q GaloisComparison.qq; rw [Same.under ⟨s, h.mem, h.eq⟩]
variable (hW : T.Weil)
include hW
lemma Z_cls (φ t) {d} (hd : d ∈ x.D) (g) : Z x φ t (d⁻¹ * g * d) = Z x φ t g := by
  simp only [Z_apply, TwistedIrreducibleInvariant, Pi.mul_apply, BoundedIrreducibleWeilCharacter.cls hW _ hd, nrm_conj hW _ hd]
lemma Ov.memW (h : Ov x y s) {g} : g ∈ WW x.k y.P ↔ s⁻¹ * g * s ∈ x.W := h.eq ▸ (hW.conj x s g h.mem).1
lemma Ov.deg (h : Ov x y s) (g) : deg x.k y.P g = deg x.k x.P (s⁻¹ * g * s) := h.eq ▸ (hW.conj x s g h.mem).2
lemma Ov.eqW (h : Ov x y s) : y.W = WW x.k y.P ⊓ Gal y.k := (hW.sub _ _ h.mid_le).1
lemma Ov.leW (h : Ov x y s) : y.W ≤ WW x.k y.P := h.eqW hW ▸ inf_le_left
lemma Ov.nrm (h : Ov x y s) (z) {g} (hg : g ∈ y.W) : nrm y.k y.P z g = nrm x.k x.P z (s⁻¹ * g * s) := by
  obtain ⟨f, -, h1, h2, -⟩ := (hW.sub _ _ h.mid_le).2
  have := nrm_nat hW y
  rw [WeilDeligneTheory.nrm, WeilDeligneTheory.nrm, ← h.deg hW, show WeilDeligneTheory.deg x.k y.P g = _ from h2 g hg, show GaloisComparison.qq y.k y.P = _ from h1,
    show h.mid.q = _ from h.q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 1; push_cast; ring
lemma Ov.res (h : Ov x y s) {θ} (hθ : IsSmoothCharacterBounded b x.k x.P n θ) : IsSmoothCharacterBounded b y.k y.P n (restrictConjCharacter y.W s θ) :=
  hθ.res (fun _ hg => (h.memW hW).1 (h.leW hW hg)) fun _ hg => h.memI.1 (h.leI hg)
lemma Ov.back (h : Ov x y s) {θ} (hθ : IsSmoothCharacterBounded b x.k y.P n θ) : IsSmoothCharacterBounded b x.k x.P n (restrictConjCharacter x.W s⁻¹ θ) :=
  hθ.res (fun _ hg => (h.memW hW).2 (by simpa [mul_assoc] using hg))
    fun _ hg => h.memI.2 (by simpa [mul_assoc] using hg)
lemma Ov.reps (h : Ov x y s) : ∃ (T : Type) (_ : Fintype T) (r : T → G), Reps (WW x.k y.P) y.W r :=
  let ⟨_, _, _, _, h, _⟩ := (hW.sub _ _ h.mid_le).2; exists_reps _ _ h
lemma IsSmoothCharacterBounded.ind (h : x.IsLocalExtension y) {θ} (hθ : IsSmoothCharacterBounded b y.k y.P n θ) :
    IsSmoothCharacterBounded b x.k x.P (y.W.relIndex x.W * n) (induceCharacter x.W y.W θ) := by
  have h' : Ov x y 1 := ⟨h.1, one_mem _, by simp [h.2]⟩
  obtain ⟨T, _, r, hr⟩ := h'.reps hW
  rw [← h.2] at hr
  obtain ⟨ρ, ⟨N, a, a'⟩, c, rfl⟩ := hθ
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal a y.fd
  obtain ⟨σ, e, h1, h2, h3⟩ := exists_fin (inducedMatrixRep₃ hr ρ) (m := y.W.relIndex x.W * n) (by simp [hr.card])
  refine ⟨σ, ⟨M, m1, fun g u v => h2 g ?_⟩, fun hb => ?_, funext fun g => ?_⟩
  · rw [← map_one (inducedMatrixRep₃ hr ρ)]
    ext p q
    have k1 : (r p.1)⁻¹ * g * r p.1 ∈ Gal M := by simpa using m2.conj_mem _ v (r p.1)⁻¹
    have k2 : (r p.1)⁻¹ * g * r p.1 ∈ LocalInertiaGroup y.k y.P := ⟨by
      show _ ∈ Ine y.P
      rw [← h.2, ← mem_Ine_smul, mem_Dec.1 ((hW.le x).2 (hr.mem _)).1]; exact u.1, m4 k1⟩
    have := subgroupExtendByZero_coe_mul ρ ⟨_, (hW.le y).1 k2⟩ ((r p.1)⁻¹ * r q.1)
    rw [a' _ k2 (m3 k1), one_mul] at this
    simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one, ← this]
    simp [mul_assoc]
  · obtain ⟨C, hC⟩ := c hb
    refine ⟨max C 0, fun g i j => ?_⟩
    simp only [h1, inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, subgroupExtendByZero₃]
    split_ifs
    · exact (hC _ _ _).trans (le_max_left _ _)
    · simp
  · by_cases hg : g ∈ x.W
    · rw [induceCharacter_eq_sum hr _ (fun u _ hu => character_conj₃ ρ hu) hg, show ch σ g = _ from subgroupExtendByZero_of_mem₂ _ hg, h3, trace_inducedMatrixRep₂]
    · exact (subgroupExtendByZero_of_not_mem _ hg).trans (subgroupExtendByZero_of_not_mem _ hg).symm
lemma Ov.ind (h : Ov x y s) {θ} (hθ : IsSmoothCharacterBounded b y.k y.P n θ) : IsSmoothCharacterBounded b x.k x.P (y.W.relIndex (WW x.k y.P) * n)
    (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)) := h.back hW (hθ.ind hW h.mid_le)
lemma Ov.ind_eq (h : Ov x y s) {T} [Fintype T] {r : T → G} (hr : Reps (WW x.k y.P) y.W r) {θ}
    (hθ : IsSmoothCharacterBounded b y.k y.P n θ) (g) : restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ) g =
      ∑ τ, θ ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := by
  by_cases hg : g ∈ x.W
  · rw [restrictConjCharacter_of_mem hg, induceCharacter_eq_sum hr _ (fun u _ hu => hθ.cls hW ((hW.le y).2 hu))
      ((h.memW hW).2 (by simpa [mul_assoc] using hg))]
    simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem hg, Finset.sum_eq_zero fun τ _ => hθ.not_mem fun e => hg ?_]
    have := (h.memW hW).1 (mul_mem (mul_mem (hr.mem τ) (h.leW hW e)) (inv_mem (hr.mem τ)))
    simpa [mul_assoc] using this

lemma Z_res (h : Ov x y s) (φ : Par x) (t g) : Z y (restrictParameter₂ x y s φ) t g = restrictConjCharacter y.W s (Z x φ t) g := by
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, Z_apply x]
    refine (Z_bind ..).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_))
    obtain ⟨n, -, ha⟩ := a.1.1.isB (b := True)
    refine (invariant_boundedConstituents y (h.res hW ha) ..).trans ?_
    rw [restrictConjCharacter_of_mem hg, h.nrm hW _ hg]; rfl
  · rw [restrictConjCharacter_of_not_mem hg, Z_not _ _ _ hg]
lemma Z_ind (h : Ov x y s) {T} [Fintype T] {r : T → G} (hr : Reps (WW x.k y.P) y.W r) (φ : Par y) (t g) :
    Z x (induceParameter₂ x y s φ) t g = ∑ τ, Z y φ t ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := by
  simp only [Z_apply y, ← Multiset.sum_map_sum]
  refine (Z_bind ..).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_))
  obtain ⟨n, -, ha⟩ := a.1.1.isB (b := True)
  refine (invariant_boundedConstituents x (h.ind hW ha) ..).trans ?_
  rw [h.ind_eq hW hr ha, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
  · rw [TwistedIrreducibleInvariant, Pi.mul_apply, h.nrm hW _ e, ← nrm_conj hW _ ((hW.le x).2 ((h.memW hW).1 (hr.mem τ))) g]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · simp only [TwistedIrreducibleInvariant, Pi.mul_apply, BoundedIrreducibleWeilCharacter.not_mem _ e, zero_mul]

lemma dim_restrictParameter (h : Ov x y s) (φ : Par x) : parameterDim (restrictParameter₂ x y s φ) = parameterDim φ :=
  Nat.cast_injective (R := ℂ) (by rw [Z_dim hW, Z_dim hW, Z_res hW h, restrictConjCharacter_of_mem (one_mem _)]; simp)
lemma dim_induceParameter (h : Ov x y s) (φ : Par y) : parameterDim (induceParameter₂ x y s φ) = y.W.relIndex (WW x.k y.P) * parameterDim φ := by
  obtain ⟨T, _, r, hr⟩ := h.reps hW
  exact Nat.cast_injective (R := ℂ) (by
    rw [Nat.cast_mul, Z_dim hW, Z_dim hW, Z_ind hW h hr, ← hr.card]; simp)
lemma resQ_tenP (h : Ov x y s) (φ ψ : Par x) :
    restrictParameter₂ x y s (tenP φ ψ) = tenP (restrictParameter₂ x y s φ) (restrictParameter₂ x y s ψ) := Z_inj hW y (by
  funext t g
  rw [z_tenP hW, Z_res hW h, Z_res hW h, Z_res hW h]
  by_cases hg : g ∈ y.W
  · simp only [restrictConjCharacter_of_mem hg, z_tenP hW]
  · simp only [restrictConjCharacter_of_not_mem hg, mul_zero])
lemma restrictParameter_dual (h : Ov x y s) (φ : Par x) : restrictParameter₂ x y s (dualP φ) = dualP (restrictParameter₂ x y s φ) := Z_inj hW y (by
  funext t g
  rw [Z_dual hW, Z_res hW h, Z_res hW h]
  by_cases hg : g ∈ y.W
  · simp only [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (inv_mem hg), Z_dual hW, mul_inv_rev, inv_inv, mul_assoc]
  · simp only [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem (mt inv_mem_iff.1 hg)])
lemma induceParameter_dual (h : Ov x y s) (φ : Par y) : induceParameter₂ x y s (dualP φ) = dualP (induceParameter₂ x y s φ) := Z_inj hW x (by
  funext t g
  obtain ⟨T, _, r, hr⟩ := h.reps hW
  rw [Z_dual hW, Z_ind hW h hr, Z_ind hW h hr]
  simp only [Z_dual hW, mul_inv_rev, inv_inv, mul_assoc])
lemma tensor_induceParameter (h : Ov x y s) (φ : Par x) (ψ : Par y) :
    tenP φ (induceParameter₂ x y s ψ) = induceParameter₂ x y s (tenP (restrictParameter₂ x y s φ) ψ) := Z_inj hW x (by
  funext t g
  obtain ⟨T, _, r, hr⟩ := h.reps hW
  rw [z_tenP hW, Z_ind hW h hr, Z_ind hW h hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [z_tenP hW, Z_res hW h]
  by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
  · rw [restrictConjCharacter_of_mem e, ← Z_cls hW φ t ((hW.le x).2 ((h.memW hW).1 (hr.mem τ))) g]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · simp only [Z_not _ _ _ e, mul_zero])
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {n : ℕ} {b : Prop}

lemma Reps.conj' {Γ T : Type} [Group Γ] {S S' U : Subgroup Γ} {r : T → Γ} (h : Reps S U r) [hU : U.Normal]
    {s : Γ} (hs : ∀ x, s⁻¹ * x * s ∈ S' ↔ x ∈ S) : Reps S' U fun t => s⁻¹ * r t * s where
  mem t := (hs _).2 (h.mem t)
  ex x hx := by
    obtain ⟨t, ht⟩ := h.ex (s * x * s⁻¹) ((hs _).1 (by simpa [mul_assoc] using hx))
    exact ⟨t, by simpa [mul_assoc] using hU.conj_mem _ ht s⁻¹⟩
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using hU.conj_mem _ e s)
lemma Reps.sum_sub' {Γ T T' : Type} [Group Γ] {S S' U : Subgroup Γ} {r : T → Γ} {r' : T' → Γ} [Fintype T]
    [Fintype T'] (h : Reps S U r) (h' : Reps S' U r') (hle : S' ≤ S) (hU : ∀ u ∈ S, u ∈ U → u ∈ S')
    (F : Γ → ℂ) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) (h0 : ∀ s ∈ S, s ∉ S' → F s = 0) :
    ∑ t, F (r t) = ∑ t, F (r' t) := by
  have := h.sum_sub h' hle hU (fun s => if s ∈ S then F s else 0)
    (fun s hs u hu hu' => by simp [hs, S.mul_mem hs hu, hF s hs u hu hu'])
    fun s hs => by split_ifs with e; exacts [h0 s e hs, rfl]
  simpa [h.mem, hle (h'.mem _)] using this

lemma roots_prod {f : ℕ} (hf : 0 < f) (α : ℂ) (m : Multiset ℂ)
    (h : ∀ k : ℕ, (m.map (· ^ k)).sum = if f ∣ k then f * α ^ (k / f) else 0) {z : ℂ} (hz : z ≠ 0) :
    (m.map fun β => 1 - β * z).prod = 1 - α * z ^ f := by
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α hf
  have hω := Complex.isPrimitiveRoot_exp f hf.ne'
  generalize Complex.exp _ = ω at hω
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have : m = (Finset.range f).val.map fun i => ω ^ i * β := multiset_map_sum_injective li (funext fun k => by
    refine (multiset_map_sum_apply₃ ..).trans (((h k.toAdd).trans ?_).trans (multiset_map_sum_apply₃ ..).symm)
    generalize hk : k.toAdd = j
    rw [Multiset.map_map]
    show _ = ∑ i ∈ Finset.range f, (ω ^ i * β) ^ k.toAdd
    simp only [hk, mul_pow, ← Finset.sum_mul, pow_right_comm ω _ j]
    split_ifs with e
    · rw [(hω.pow_eq_one_iff_dvd j).2 e, ← pow_mul, Nat.mul_div_cancel' e]; simp
    · have := mul_geom_sum (ω ^ j) f
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rw [this.resolve_left (mt (hω.pow_eq_one_iff_dvd j).1 e), zero_mul])
  have e := congrArg (Polynomial.eval z⁻¹) (X_pow_sub_C_eq_prod hω hf (rfl : β ^ f = _))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at e
  rw [this, Multiset.map_map]
  show ∏ i ∈ Finset.range f, (1 - ω ^ i * β * z) = _
  rw [Finset.prod_congr rfl fun i _ => show 1 - ω ^ i * β * z = z * (z⁻¹ - ω ^ i * β) by field_simp,
    Finset.prod_mul_distrib, ← e]
  simp; field_simp

variable (hW : T.Weil) {x y : Pt} {s : G}
include hW
lemma mem_localInertiaGroup_iff_deg_eq_zero {g} (hg : g ∈ x.W) : g ∈ LocalInertiaGroup x.k x.P ↔ deg x.k x.P g = 0 := (hW.ker x g hg).1.symm
lemma BoundedIrreducibleWeilCharacter.avg (c : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N : Fld, (Gal N).Normal →
    Gal N ≤ Gal N₀ → (∀ g, ∀ u ∈ LocalInertiaGroup x.k x.P, u ∈ Gal N → c.1 (g * u) = c.1 g) ∧
    ∀ (T : Type) [Fintype T] (r : T → G), Reps (LocalInertiaGroup x.k x.P) (Gal N) r → ∀ g ∈ x.W,
      ∑ t, c.1 (g * r t) = if IsUnramifiedIrreducible c then Fintype.card T * c.1 g else 0 := by
  obtain ⟨n, ρ, ⟨N₀, a1, a2⟩, a3, -, e⟩ := c.2
  refine ⟨N₀, a1, fun N hN hle => ⟨fun g u hu hu' => ?_, fun T _ r hr g hg => ?_⟩⟩
  · by_cases hg : g ∈ x.W
    · have := subgroupExtendByZero_coe_mul ρ ⟨g, hg⟩ u
      rw [subgroupExtendByZero_of_mem₂ _ ((hW.le x).1 hu), a2 ⟨u, (hW.le x).1 hu⟩ hu (hle hu'), mul_one] at this
      rw [e, character_eq_trace_extendByZero₂, character_eq_trace_extendByZero₂, this, subgroupExtendByZero_of_mem₂ _ hg]
    · rw [c.not_mem hg, c.not_mem (mt (Subgroup.mul_mem_cancel_right _ ((hW.le x).1 hu)).1 hg)]
  have hm := fun t => (hW.le x).1 (hr.mem t)
  split_ifs with h
  · rw [Finset.sum_congr rfl fun t _ => show c.1 (g * r t) = c.1 g by
      rw [h.val hW x hg, h.val hW x (mul_mem hg (hm t)), hW.mul x _ hg _ (hm t),
        (mem_localInertiaGroup_iff_deg_eq_zero hW (hm t)).1 (hr.mem t), add_zero]]
    simp
  have hI : ∀ g : x.W, g ∈ (LocalInertiaGroup x.k x.P).subgroupOf x.W ↔ dg hW x g = 1 := fun g => mem_localInertiaGroup_iff_deg_eq_zero hW g.2
  have : ((LocalInertiaGroup x.k x.P).subgroupOf x.W).Normal := ⟨fun a ha g => (hI _).2 (by simp [(hI _).1 ha])⟩
  have hr' : Reps ((LocalInertiaGroup x.k x.P).subgroupOf x.W) ((Gal N).subgroupOf x.W) fun t => ⟨r t, hm t⟩ :=
    ⟨hr.mem, fun s hs => hr.ex s hs, hr.inj⟩
  rcases avg_irr hr' a3 fun u hu hu' => a2 u hu (hle hu') with h0 | h0
  · have : ∀ t, c.1 (g * r t) = (ρ ⟨g, hg⟩ * ρ ⟨r t, hm t⟩).trace := fun t => by
      rw [e, ← map_mul]; exact subgroupExtendByZero_of_mem₂ _ (mul_mem hg (hm t))
    simp only [this, ← Matrix.trace_sum, ← Finset.mul_sum, h0, mul_zero, Matrix.trace_zero]
  · obtain rfl : n = 1 := a3.eq_one fun g g' => by
      rw [← map_mul, ← map_mul, ← one_mul (ρ (g' * g)), ← h0 (g * g' * g⁻¹ * g'⁻¹) ((hI _).2 (by simp)),
        ← map_mul]; simp
    exact absurd (fun g hg => by rw [e, ch, subgroupExtendByZero_of_mem₂ _ ((hW.le x).1 hg), h0 _ hg]; simp) h

lemma Ov.exf (h : Ov x y s) : ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧ 
    (∀ g ∈ y.W, WeilDeligneTheory.deg x.k y.P g = f * WeilDeligneTheory.deg y.k y.P g) ∧
    y.W.relIndex (WW x.k y.P) = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) * f :=
  let ⟨f, h0, h1, h2, _, h3⟩ := (hW.sub _ _ h.mid_le).2; ⟨f, h0, h1.trans (congrArg (· ^ f) h.q), h2, h3⟩

theorem unr_sum (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) * f) (a : BoundedIrreducibleWeilCharacter y.k y.P) {g}
    (hg : g ∈ x.W) : (((boundedConstituents x.k x.P (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W a.1))).filter IsUnramifiedIrreducible).map
      fun c => c.1 g).sum = if IsUnramifiedIrreducible a ∧ (f : ℤ) ∣ deg x.k x.P g then
        f * a.1 (Phi y.k y.P) ^ (-(deg x.k x.P g / f)) else 0 := by
  obtain ⟨n, -, ha⟩ := a.isB (b := True)
  have e0 := (h.ind hW ha).sum_boundedConstituents
  generalize boundedConstituents x.k x.P _ = M at e0
  obtain ⟨T, _, r, hr⟩ := h.reps hW
  choose Nc c1 c2 using fun c : BoundedIrreducibleWeilCharacter x.k x.P => c.avg hW
  obtain ⟨Na, a1, a2⟩ := a.avg hW
  obtain ⟨N₁, n1, -, n2⟩ := exists_big (fun c : M.toFinset => Nc c) fun c => c1 c
  obtain ⟨N₂, n3, -, n4, n5⟩ := exists_normal_gal_le_gal a1 y.fd
  obtain ⟨N, n6, hN, n7, n8⟩ := exists_normal_gal_le_gal n1 n3
  have := gal_fi n6
  obtain ⟨T₁, _, r₁, hr₁⟩ := exists_reps (LocalInertiaGroup x.k x.P) (Gal N) inferInstance
  obtain ⟨T₂, _, r₂, hr₂⟩ := exists_reps (LocalInertiaGroup y.k y.P) (Gal N) inferInstance
  obtain ⟨a3, a4⟩ := a2 N hN (n8.trans n4)
  have hIy : ∀ u ∈ LocalInertiaGroup x.k y.P, u ∈ Gal N → u ∈ LocalInertiaGroup y.k y.P := fun u a b => ⟨a.1, n5 (n8 b)⟩
  have hc : ∀ τ, Reps (LocalInertiaGroup x.k y.P) (Gal N) fun t => (s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ) := fun τ =>
    hr₁.conj' fun z => by
      have h1 := (hW.le h.mid).2 (hr.mem τ)
      have h2 : Ov h.mid h.mid (r τ) := ⟨le_rfl, h1.2, (mem_Dec.1 h1.1).symm⟩
      have h3 := (h2.memI (g := s * z * s⁻¹)).symm.trans (h.memI (g := s * z * s⁻¹))
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h3 ⊢
      exact h3
  have L : ∑ t, (M.map fun c => c.1).sum (g * r₁ t) =
      Fintype.card T₁ * ((M.filter IsUnramifiedIrreducible).map fun c => c.1 g).sum := by
    simp only [multiset_map_sum_apply₃, ← Multiset.sum_map_sum]
    rw [Multiset.map_congr rfl fun c hc => (c2 c N hN (n7.trans (n2 ⟨c, Multiset.mem_toFinset.2 hc⟩))).2
      T₁ r₁ hr₁ g hg, ← Multiset.sum_map_mul_left]
    clear e0 n2
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih => by_cases e : IsUnramifiedIrreducible c <;> simp [e, ih]
  have R : ∀ τ, ∑ t, a.1 ((s⁻¹ * r τ)⁻¹ * (g * r₁ t) * (s⁻¹ * r τ)) =
      if IsUnramifiedIrreducible a ∧ (f : ℤ) ∣ deg x.k x.P g then
        Fintype.card T₂ * a.1 (Phi y.k y.P) ^ (-(deg x.k x.P g / f)) else 0 := fun τ => by
    have hu := (hW.le x).2 ((h.memW hW).1 (hr.mem τ))
    have k1 : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ WW x.k y.P := (h.memW hW).2 (by
      simpa [mul_assoc] using (conj_D hW hu g).1.2 hg)
    have k2 : deg x.k y.P ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) = deg x.k x.P g := by
      rw [h.deg hW, ← (conj_D hW hu g).2]; simp [mul_assoc]
    have k3 : ∀ t, (s⁻¹ * r τ)⁻¹ * (g * r₁ t) * (s⁻¹ * r τ) = (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) *
      ((s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ)) := fun t => by group
    obtain ⟨r', hr', k4⟩ : ∃ r', Reps (LocalInertiaGroup x.k y.P) (Gal N) r' ∧
      ∀ t, (s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ) = r' t := ⟨_, hc τ, fun _ => rfl⟩
    simp only [k3, k4]
    generalize (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) = z at k1 k2
    have hm := hW.mul h.mid
    have hI := fun g (hg : g ∈ LocalInertiaGroup x.k y.P) => (hW.le h.mid).1 hg
    by_cases e : (f : ℤ) ∣ deg x.k x.P g
    · obtain ⟨j, hj⟩ := e
      have p1 : Phi y.k y.P ^ (-j) ∈ y.W := zpow_mem (hW.phi y).1 _
      have p2 : deg y.k y.P (Phi y.k y.P ^ (-j)) = j := by
        rw [weil_deg_zpow₃ hW y (hW.phi y).1, (hW.phi y).2.1]; simp
      have p3 : (Phi y.k y.P ^ (-j))⁻¹ * z ∈ LocalInertiaGroup x.k y.P :=
        (mem_localInertiaGroup_iff_deg_eq_zero hW (x := h.mid) (mul_mem (inv_mem (h.leW hW p1)) k1)).2 (by
          refine (hm _ (inv_mem (h.leW hW p1)) _ k1).trans ?_
          rw [weil_deg_inv₂ hW h.mid (h.leW hW p1)]
          show -deg x.k y.P _ + deg x.k y.P _ = 0
          rw [h2 _ p1, p2, k2, hj]; simp)
      have := (hr'.mul_left p3).sum_sub' hr₂ h.leI hIy (fun u => a.1 (Phi y.k y.P ^ (-j) * u))
        (fun u _ v hv hv' => by rw [← mul_assoc, a3 _ v (hIy v hv hv') hv']) fun u hu hu' =>
          a.not_mem fun e => hu' ⟨hu.1, ((hW.le y).2 ((Subgroup.mul_mem_cancel_left _ p1).1 e)).2⟩
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at this
      rw [this, a4 T₂ r₂ hr₂ _ p1, hj, Int.mul_ediv_cancel_left _ (by omega)]
      by_cases ha : IsUnramifiedIrreducible a
      · rw [if_pos ha, if_pos ⟨ha, j, rfl⟩, ha.val hW y p1, p2]
      · rw [if_neg ha, if_neg fun e => ha e.1]
    · rw [if_neg fun e' => e e'.2]
      refine Finset.sum_eq_zero fun t _ => a.not_mem fun e' => e ⟨deg y.k y.P (z * r' t), ?_⟩
      rw [← h2 _ e', ← k2]
      have := hm _ k1 _ (hI _ (hr'.mem t))
      rw [(mem_localInertiaGroup_iff_deg_eq_zero hW (x := h.mid) (hI _ (hr'.mem t))).1 (hr'.mem t), add_zero] at this
      exact this.symm
  simp only [e0, h.ind_eq hW hr ha] at L
  rw [Finset.sum_comm, Finset.sum_congr rfl fun τ _ => R τ, Finset.sum_const, Finset.card_univ] at L
  obtain ⟨τ, -⟩ := hr.ex 1 (one_mem _)
  obtain ⟨t, -⟩ := hr₁.ex 1 (one_mem _)
  have c0 : (Fintype.card T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨t⟩).ne'
  have cc : Fintype.card T * Fintype.card T₂ = Fintype.card T₁ * f := by
    have := Subgroup.relIndex_mul_relIndex (Gal N ⊓ LocalInertiaGroup y.k y.P) _ _ inf_le_right h.leI
    rw [Subgroup.inf_relIndex_right, show Gal N ⊓ LocalInertiaGroup y.k y.P = Gal N ⊓ LocalInertiaGroup x.k y.P from
      le_antisymm (inf_le_inf_left _ h.leI) fun u hu => ⟨hu.1, hIy u hu.2 hu.1⟩,
      Subgroup.inf_relIndex_right] at this
    rw [hr.card, hr₂.card, (hc τ).card, h3, ← this]; ring
  refine mul_left_cancel₀ c0 (L.symm.trans ?_)
  split_ifs
  · rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, cc, Nat.cast_mul]
  · simp
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable (hW : T.Weil) {x y : Pt} {s : G}
include hW

lemma unr_pow (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) * f) (a : BoundedIrreducibleWeilCharacter y.k y.P) (k : ℕ) :
    ((((boundedConstituents x.k x.P (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W a.1))).filter IsUnramifiedIrreducible).map
      fun c => c.1 (Phi x.k x.P)).map (· ^ k)).sum =
      if IsUnramifiedIrreducible a ∧ f ∣ k then f * a.1 (Phi y.k y.P) ^ (k / f) else 0 := by
  have hd : deg x.k x.P (Phi x.k x.P ^ (k : ℤ)) = -k := by
    rw [weil_deg_zpow₃ hW x (hW.phi x).1, (hW.phi x).2.1]; simp
  have := unr_sum hW h f0 h2 h3 a (zpow_mem (hW.phi x).1 (k : ℤ))
  rw [Multiset.map_congr rfl fun c hc => (Multiset.of_mem_filter hc).val hW x (zpow_mem (hW.phi x).1 _),
    hd] at this
  simp only [neg_neg, zpow_natCast, dvd_neg, Int.natCast_dvd_natCast] at this
  rw [Multiset.map_map]
  refine this.trans ?_
  split_ifs with e
  · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.2 e.2), neg_neg, ← Int.natCast_ediv, zpow_natCast]
  · rfl

lemma parameterLFactorInv_induceParameter (h : Ov x y s) (φ : Par y) (z : ℂ) : ParameterLFactorInv (induceParameter₂ x y s φ) z = ParameterLFactorInv φ z := by
  obtain ⟨f, f0, h1, h2, h3⟩ := h.exf hW
  rw [ParameterLFactorInv, induceParameter₂, Multiset.map_bind, Multiset.prod_bind, ParameterLFactorInv]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  have key := unr_pow hW h f0 h2 h3 a.1.1
  have hz : (x.q : ℂ) ^ (-(z + a.2 + (a.1.2 : ℂ) / 2)) ≠ 0 := fun e =>
    q_ne hW x ((Complex.cpow_eq_zero_iff _ _).1 e).1
  simp only [induceIndecomposable, Multiset.map_map]
  generalize boundedConstituents x.k x.P _ = M at key
  have e : (M.map fun c => (locOf x).Linv (c, a.1.2) (z + a.2)).prod =
      (((M.filter IsUnramifiedIrreducible).map fun c => c.1 (Phi x.k x.P)).map
        fun β => 1 - β * (x.q : ℂ) ^ (-(z + a.2 + (a.1.2 : ℂ) / 2))).prod := by
    clear key
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih]
      by_cases e : IsUnramifiedIrreducible c <;> simp [e, locOf]
  refine e.trans ?_
  by_cases ha : IsUnramifiedIrreducible a.1.1
  · rw [roots_prod f0 _ _ (fun k => by simpa [ha] using key k) hz]
    refine Eq.trans ?_ (if_pos ha).symm
    rw [h1, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · have := key 0
    simp only [ha, false_and, if_false, pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one, Nat.cast_eq_zero, Multiset.card_eq_zero] at this
    rw [this]; exact (if_neg ha).symm

lemma induceIndecomposable_unramified (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) * f)
    (h4 : (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) = 1) (a : IrrF y) (ha : (locOf y).unr a) :
    (∀ c ∈ induceIndecomposable x y s a, (locOf x).unr c) ∧ ∀ k : ℕ, DirichletSeriesPositivity.trPow ((induceIndecomposable x y s a).map (locOf x).ev) k
      = if f ∣ k then f * (locOf y).ev a ^ (k / f) else 0 := by
  have key := unr_pow hW h f0 h2 h3 a.1
  have hb := h.ind hW ha.2.isB
  have e0 := (multiset_map_sum_apply₃ _ _ 1).symm.trans ((congrFun hb.sum_boundedConstituents 1).trans hb.one)
  simp only [induceIndecomposable, Multiset.map_map]
  generalize boundedConstituents x.k x.P _ = M at key e0
  have e : M.filter IsUnramifiedIrreducible = M := by
    choose m m0 m1 using fun c : BoundedIrreducibleWeilCharacter x.k x.P => c.isB (b := False)
    have k0 := key 0
    simp only [ha.2, dvd_zero, and_self, if_true, pow_zero, Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, mul_one, Nat.zero_div, Nat.cast_inj, Multiset.card_map] at k0
    rw [Multiset.map_congr rfl fun c _ => (m1 c).one, h3, h4, one_mul, mul_one,
      ← Function.comp_def Nat.cast m, ← Multiset.map_map, ← Nat.cast_multiset_sum, Nat.cast_inj] at e0
    have := Multiset.card_nsmul_le_sum (s := M.map m) (a := 1) fun b hb => by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb; exact m0 c
    refine Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ?_
    simpa [e0, k0] using this
  refine ⟨fun c hc => ?_, fun k => ?_⟩
  · obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨ha.1, Multiset.filter_eq_self.1 e c hc'⟩
  · have := key k
    rw [e] at this
    simpa [ha.2, DirichletSeriesPositivity.trPow, locOf] using this

lemma restrictIndecomposable_unramified (h : Ov x y s) {f : ℕ} (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g) (a : IrrF x)
    (ha : (locOf x).unr a) : ∃ c, restrictIndecomposable x y s a = {c} ∧ (locOf y).unr c ∧
      (locOf y).ev c = (locOf x).ev a ^ f := by
  let c : BoundedIrreducibleWeilCharacter y.k y.P := ⟨_, (h.res hW ha.2.isB).isIrr⟩
  refine ⟨(c, a.2), ?_, ⟨ha.1, fun g hg => ?_⟩, ?_⟩
  · rw [restrictIndecomposable, boundedConstituents_eq_of_sum_eq hW (M := {c}) (by simp [c])]; rfl
  · exact (restrictConjCharacter_of_mem ((hW.le y).1 hg)).trans (ha.2 _ (h.memI.1 (h.leI hg)))
  · refine (restrictConjCharacter_of_mem (hW.phi y).1).trans ?_
    rw [ha.2.val hW x ((h.memW hW).1 (h.leW hW (hW.phi y).1)), ← h.deg hW, h2 _ (hW.phi y).1, (hW.phi y).2.1]
    simp; rfl

omit hW in
lemma isIrr_restrictConjCharacter {k k' P P' s} (h1 : ∀ g, g ∈ WW k' P' ↔ s⁻¹ * g * s ∈ WW k P)
    (h2 : ∀ g ∈ LocalInertiaGroup k' P', s⁻¹ * g * s ∈ LocalInertiaGroup k P) (a : BoundedIrreducibleWeilCharacter k P) : IsIrr k' P' (restrictConjCharacter (WW k' P') s a.1) := by
  obtain ⟨n, ρ, a1, a2, a3, e⟩ := a.2
  refine ⟨n, _, a1.cj (fun g => (h1 g).1) h2, a2.comp _ fun g => ⟨⟨s * g * s⁻¹, (h1 _).2 ?_⟩, ?_⟩,
    a3.imp fun C h g => h _, e ▸ (character_comp_conj _ ρ).symm⟩
  · simp [mul_assoc]
  · ext1; simp [cjH, mul_assoc]
lemma split0 (h : Ov x y s) (h1 : y.W.relIndex (WW x.k y.P) = 1) :
    ∃ e : IrrF x ≃ IrrF y, ∀ a, restrictIndecomposable x y s a = {e a} ∧ (locOf y).cu (e a) = e ((locOf x).cu a) ∧
      (locOf y).len (e a) = (locOf x).len a ∧ ((locOf y).unr (e a) ↔ (locOf x).unr a) := by
  have eW : y.W = WW x.k y.P := le_antisymm (h.leW hW) (Subgroup.relIndex_eq_one.1 h1)
  have k1 : ∀ g, g ∈ y.W ↔ s⁻¹ * g * s ∈ x.W := fun g => eW ▸ h.memW hW
  have k2 : ∀ g, g ∈ LocalInertiaGroup y.k y.P ↔ s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P := fun g => Iff.trans
    ⟨fun e => h.leI e, fun e => ⟨e.1, ((hW.le y).2 (eW ▸ (hW.le h.mid).1 e)).2⟩⟩ h.memI
  have k3 : ∀ g, g ∈ x.W ↔ s⁻¹⁻¹ * g * s⁻¹ ∈ y.W := fun g => by simp [k1, mul_assoc]
  have k4 : ∀ g, g ∈ LocalInertiaGroup x.k x.P ↔ s⁻¹⁻¹ * g * s⁻¹ ∈ LocalInertiaGroup y.k y.P := fun g => by simp [k2, mul_assoc]
  let e : BoundedIrreducibleWeilCharacter x.k x.P ≃ BoundedIrreducibleWeilCharacter y.k y.P :=
    { toFun := fun a => ⟨_, isIrr_restrictConjCharacter k1 (fun g => (k2 g).1) a⟩
      invFun := fun a => ⟨_, isIrr_restrictConjCharacter k3 (fun g => (k4 g).1) a⟩
      left_inv := fun a => Subtype.ext (funext fun g => by
        by_cases hg : g ∈ x.W
        · simp only [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem ((k3 g).1 hg)]; simp [mul_assoc]
        · simp only [restrictConjCharacter_of_not_mem hg, a.not_mem hg])
      right_inv := fun a => Subtype.ext (funext fun g => by
        by_cases hg : g ∈ y.W
        · simp only [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem ((k1 g).1 hg)]; simp [mul_assoc]
        · simp only [restrictConjCharacter_of_not_mem hg, a.not_mem hg]) }
  refine ⟨e.prodCongr (Equiv.refl ℕ), fun a => ⟨?_, rfl, rfl, and_congr_right fun _ => ?_⟩⟩
  · rw [restrictIndecomposable, boundedConstituents_eq_of_sum_eq hW (M := {e a.1}) (by simp [e])]; rfl
  · refine ⟨fun H g hg => ?_, fun H g hg => (restrictConjCharacter_of_mem ((hW.le y).1 hg)).trans (H _ ((k2 g).1 hg))⟩
    have := (restrictConjCharacter_of_mem ((hW.le y).1 ((k4 g).1 hg))).symm.trans (H _ ((k4 g).1 hg))
    simpa [mul_assoc] using this

open SymmetricPowerDeduction
omit hW in
lemma under_below {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) {P : Ideal Zb}
    (hP : P.under (𝓞 K.K) = w.asIdeal) : P.under (𝓞 F.K) = (finitePlaceBelow h w).asIdeal := by
  ext a
  show _ ↔ NumberField.RingOfIntegers.mapRingHom (incl h) a ∈ w.asIdeal
  rw [← hP]; rfl
lemma liesOver_point_below {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) :
    Ov (pt F (finitePlaceBelow h w)) (pt K w) (mv (pt F (finitePlaceBelow h w)) (pt K w)) :=
  have := hW.mv (pt F (finitePlaceBelow h w)) (pt K w) h (under_below h w (pt K w).ov)
  ⟨h, this.1, this.2⟩
lemma relIndex_weilGroup_eq_inertia_mul_fIdx {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : 0 < placeResidueDeg h w ∧ qv w = qv (finitePlaceBelow h w) ^ placeResidueDeg h w ∧
    (∀ g ∈ (pt K w).W, WeilDeligneTheory.deg F.K (pt K w).P g = placeResidueDeg h w * WeilDeligneTheory.deg K.K (pt K w).P g) ∧
    (pt K w).W.relIndex (WW F.K (pt K w).P) =
      (LocalInertiaGroup K.K (pt K w).P).relIndex (LocalInertiaGroup F.K (pt K w).P) * placeResidueDeg h w := by
  obtain ⟨f, f0, h1, h2, h3⟩ := (liesOver_point_below hW h w).exf hW
  have q1 := hW.phi (pt F (finitePlaceBelow h w))
  rw [q1.2.2.2, (hW.phi (pt K w)).2.2.2] at h1
  have : placeResidueDeg h w = f := (congrArg _ h1).trans (Nat.log_pow (q1.2.2.1.trans_eq q1.2.2.2) f)
  rw [this]; exact ⟨f0, h1, h2, h3⟩
end WeilDeligneTheory
end
end
section
open scoped Classical Matrix Kronecker
open Module Finset CharactersWithLocalConditions
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
section
variable {E : Type} [Field E] {n : ℕ}
abbrev L (A : Mat n E) : End E (Fin n → E) := A.mulVecLin
theorem L_mul (A B : Mat n E) : L (A * B) = L A * L B := Matrix.mulVecLin_mul A B
theorem L_pow (A : Mat n E) (j : ℕ) : L (A ^ j) = L A ^ j := map_pow (Matrix.toLinAlgEquiv' (R := E)) A j
theorem L_smul (c : E) (A : Mat n E) : L (c • A) = c • L A := map_smul (Matrix.toLin' (R := E)) c A
theorem L_inj {A B : Mat n E} (h : L A = L B) : A = B := (Matrix.toLin' (R := E)).injective h
theorem L_trace (A : Mat n E) : LinearMap.trace E _ (L A) = A.trace := Matrix.trace_toLin'_eq A
theorem nil_pow {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] {N : End E V}
    (h : IsNilpotent N) : N ^ finrank E V = 0 := by
  have := N.aeval_self_charpoly
  rwa [N.isNilpotent_iff_charpoly.1 h, map_pow, Polynomial.aeval_X] at this
variable {k : Fld} {P : Ideal Zb} (V : WeilDeligneRep₂ k P E n)
theorem N_pow : L V.N ^ n = 0 := by
  simpa using nil_pow (N := L V.N) (V.nil.map (Matrix.toLinAlgEquiv' (R := E)))
theorem K_eq (j) : V.K j = KerInfRangePow₂ (L V.N) j := by rw [WeilDeligneRep₂.K, KerInfRangePow₂, ← L_pow]
theorem rel (w) : L (V.ρ w) * L V.N = (GaloisComparison.qq k P : E) ^ deg k P w • (L V.N * L (V.ρ w)) := by
  rw [← L_mul, V.rel, L_smul, L_mul]
theorem prim_eq (j) (w : WW k P) : V.prim j w = pr (L (V.ρ w)) (L V.N) j := by
  rw [WeilDeligneRep₂.prim, subgroupExtendByZero_coe, K_eq, K_eq]; rfl
theorem prim_big {j} (hj : n ≤ j) : V.prim j = 0 := by
  funext g
  by_cases hg : g ∈ WW k P
  · have : ∀ i, n ≤ i → KerInfRangePow₂ (L V.N) i = ⊥ := fun i hi => by simp [KerInfRangePow₂, pow_eq_zero_of_le hi (N_pow V)]
    rw [show g = (⟨g, hg⟩ : WW k P) from rfl, prim_eq, pr, this j hj, this _ (by omega), sub_self]; rfl
  · exact subgroupExtendByZero_of_not_mem _ hg
end
variable {x : Pt} {n : ℕ}
theorem nu_ne (E : Type) [Field E] [CharZero E] (x : Pt) (a : ℤ) : (GaloisComparison.qq x.k x.P : E) ^ a ≠ 0 :=
  zpow_ne_zero _ (Nat.cast_ne_zero.2 (by have := (weil.phi x).2.2.1; unfold Pt.q at this; omega))
theorem isSmoothCharacterBounded_prim (V : WeilDeligneRep₂ x.k x.P ℂ n) (j) : ∃ m, IsSmoothCharacterBounded False x.k x.P m (V.prim j) := by
  obtain ⟨m, h⟩ := exists_chA_subquotient (coef_iff_smooth_and_bounded.2 ⟨V.smooth, False.elim⟩ : Coef (AA False x.k x.P) V.ρ)
    (U := V.K (j + 1)) (U' := V.K j) (fun g => by rw [K_eq]; exact stable_kerInfRangePow (rel V g) (nu_ne ℂ x _) _)
    (fun g => by rw [K_eq]; exact stable_kerInfRangePow (rel V g) (nu_ne ℂ x _) _) (by rw [K_eq, K_eq]; exact kk_succ_le₂ _ _)
  exact ⟨m, isSmoothCharacterBounded_iff.2 ⟨_, h, rfl⟩⟩
theorem Z_par (V : WeilDeligneRep₂ x.k x.P ℂ n) {M} (hM : n ≤ M) (t g) : Z x V.par t g =
    ∑ j ∈ range M, V.prim j g * nrm x.k x.P (-(j / 2)) g * sg j t := by
  rw [WeilDeligneRep₂.par, map_sum, Finset.sum_apply, Finset.sum_apply,
    ← sum_subset (range_subset_range.2 hM) fun j _ hj => by
      rw [prim_big V (by simpa using hj)]; simp]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨m, h⟩ := isSmoothCharacterBounded_prim V j
  simpa [sub_eq_add_neg] using Z_dec weil x h j (-(j / 2)) t g
theorem nrm_neg (x : Pt) (i : ℕ) (g) : nrm x.k x.P (-i) g = ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P g)⁻¹ ^ i := by
  rw [show (-i : ℂ) = i * (-1) by ring, nrm_nat weil, nrm, mul_neg, mul_one, Complex.cpow_neg, Complex.cpow_intCast]
theorem character_par (V : WeilDeligneRep₂ x.k x.P ℂ n) : chP x V.par = ch V.ρ := by
  funext g
  refine (parameterCharacter_eq_invariant weil x V.par g).trans ?_
  rw [Z_par V le_rfl]
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [ch, subgroupExtendByZero_coe, ← L_trace, trace_eq_sum_primitiveTrace (rel V g) (nu_ne ℂ x _) (N_pow V)]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← seg_eq, prim_eq, seg, Finset.sum_apply]
    simp [nrm_neg]
  · simp [WeilDeligneRep₂.prim, ch, subgroupExtendByZero_of_not_mem _ hg]
theorem par_dim (V : WeilDeligneRep₂ x.k x.P ℂ n) : SymmetricPowerDeduction.Loc.parameterDim (l := locOf x) V.par = n := by
  have h1 := (parameterCharacter_eq_invariant weil x V.par 1).symm.trans (congrFun (character_par V) 1)
  have : tau weil x 1 = 1 := Units.ext (by simp [tau, nrm, deg_one weil])
  rw [this, (IsSmoothCharacterBounded.one (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩)] at h1
  exact_mod_cast (Z_dim weil x V.par).trans h1
theorem par_ext {n'} {V : WeilDeligneRep₂ x.k x.P ℂ n} {V' : WeilDeligneRep₂ x.k x.P ℂ n'} (h : ∀ j, V.prim j = V'.prim j) :
    V.par = V'.par := Z_inj weil x (by
  funext t g; rw [Z_par V (le_max_left n n'), Z_par V' (le_max_right n n')]; simp only [h])
theorem prim_of_par {n'} {V : WeilDeligneRep₂ x.k x.P ℂ n} {V' : WeilDeligneRep₂ x.k x.P ℂ n'} (h : V.par = V'.par) (j) :
    V.prim j = V'.prim j := by
  funext g
  have h1 : ∀ t, ∑ j ∈ range (n + n' + j + 1), (V.prim j g * nrm x.k x.P (-(j / 2)) g -
      V'.prim j g * nrm x.k x.P (-(j / 2)) g) * sg j t = 0 := fun t => by
    simp only [sub_mul, sum_sub_distrib]
    rw [← Z_par V (by omega), ← Z_par V' (by omega), h, sub_self]
  have := linearIndependent_iff'.1 linearIndependent_sg _ _ (funext fun t => by simpa using h1 t) j (by simp)
  exact mul_right_cancel₀ (nrm_ne weil x _ g) (sub_eq_zero.1 this)
theorem primitiveTrace_eq_of_equiv {E V V' : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] (e : V ≃ₗ[E] V') {A N : End E V}
    {A' N' : End E V'} {ν : E} (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (hA : ∀ v, e (A v) = A' (e v))
    (hN : ∀ v, e (N v) = N' (e v)) (j) : pr A N j = pr A' N' j := by
  have hp : ∀ j v, e ((N ^ j) v) = (N' ^ j) (e v) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro v; simp [pow_succ', hN, ih]
  have : ∀ j, tO A' (KerInfRangePow₂ N' j) = tO A (KerInfRangePow₂ N j) := fun j => by
    rw [← traceOn_map_of_injOn (A' := A') e.toLinearMap (stable_kerInfRangePow h hν j) (fun v _ => by simp) fun v _ => hA v]
    congr 1
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    constructor
    · rintro ⟨h1, u, hu⟩
      obtain ⟨u, rfl⟩ := e.surjective u
      exact ⟨v, ⟨e.injective (by rw [hN, map_zero]; exact h1), u, e.injective (by rw [hp, hu])⟩, rfl⟩
    · rintro ⟨v', ⟨h1, u, rfl⟩, h2⟩
      exact h2 ▸ ⟨show N' (e _) = 0 by rw [← hN, show N _ = 0 from h1, map_zero], e u, (hp _ _).symm⟩
  rw [pr, pr, this, this]
theorem prim_iso {E : Type} [Field E] [CharZero E] {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.Iso V') (j) :
    V.prim j = V'.prim j := by
  obtain ⟨X, h1, h2⟩ := h
  funext g
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [prim_eq, prim_eq]
    exact primitiveTrace_eq_of_equiv (Matrix.GeneralLinearGroup.toLin X).toLinearEquiv (rel V g) (nu_ne E x _)
      (fun v => by simp [Matrix.GeneralLinearGroup.toLin, h2]) (fun v => by simp [Matrix.GeneralLinearGroup.toLin, h1]) j
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
def kap (E : Type) [Field E] (n n' : ℕ) :
    End E (Fin n → E) →ₗ[E] End E (Fin n' → E) →ₗ[E] End E (Fin (n * n') → E) :=
  ((Matrix.kroneckerBilinear (R := E)).compl₁₂ LinearMap.toMatrix'.toLinearMap LinearMap.toMatrix'.toLinearMap).compr₂
    (Matrix.toLin'.toLinearMap ∘ₗ (Matrix.reindexLinearEquiv E E finProdFinEquiv finProdFinEquiv).toLinearMap)
theorem kap_L {E : Type} [Field E] {n n' : ℕ} (A : Mat n E) (B : Mat n' E) : kap E n n' (L A) (L B) =
    L (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  simp [kap, L, ← Matrix.toLin'_apply']; rfl
theorem L_surj {E : Type} [Field E] {n : ℕ} (a : End E (Fin n → E)) : ∃ A, L A = a :=
  (Matrix.toLin' (R := E)).surjective a
theorem parTen : T.ClebschGordanParameter := by
  intro x n n' V V' U h1 h2
  refine Z_inj weil x ?_
  funext t g
  refine Eq.trans ?_ (z_tenP weil x V.par V'.par t g).symm
  rw [Z_par U (M := n * n' + (n + n')) (by omega), Z_par V le_rfl, Z_par V' le_rfl]
  by_cases hg : g ∈ x.W
  swap
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
  lift g to x.W using hg
  have e1 : L (U.ρ g) = kap ℂ n n' (L (V.ρ g)) (L (V'.ρ g)) := by rw [kap_L, h1]
  have e2 : L U.N = kap ℂ n n' (L V.N) 1 + kap ℂ n n' 1 (L V'.N) := by
    rw [h2, End.one_eq_id, End.one_eq_id, ← Matrix.mulVecLin_one, ← Matrix.mulVecLin_one, kap_L, kap_L,
      ← Matrix.mulVecLin_add]; rfl
  have key := primitiveTrace_tensor (kap ℂ n n') (fun a a' b b' => by
      obtain ⟨a, rfl⟩ := L_surj a; obtain ⟨a', rfl⟩ := L_surj a'
      obtain ⟨b, rfl⟩ := L_surj b; obtain ⟨b', rfl⟩ := L_surj b'
      simp only [← L_mul, kap_L, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
    (by rw [End.one_eq_id, End.one_eq_id, ← Matrix.mulVecLin_one, ← Matrix.mulVecLin_one, kap_L]
        simp [End.one_eq_id])
    (fun a b => by
      obtain ⟨a, rfl⟩ := L_surj a; obtain ⟨b, rfl⟩ := L_surj b
      rw [kap_L, L_trace, L_trace, L_trace, ← Matrix.trace_kronecker]
      exact (Equiv.sum_comp finProdFinEquiv.symm fun i => (a ⊗ₖ b) i i))
    (nu_ne ℂ x _) (rel V g) (rel V' g) (N_pow V) (N_pow V')
  simp only [prim_eq, e1, e2, key, sum_mul, mul_sum, ite_mul, zero_mul]
  rw [sum_comm, sum_comm (s := range n')]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_mul_mul_comm, symmetricPowerCharacter_mul, mul_sum, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at ha hb hi
  have e : nrm x.k x.P (-i) g * nrm x.k x.P (-((a + b - 2 * i : ℕ) / 2)) g =
      nrm x.k x.P (-(a / 2)) g * nrm x.k x.P (-(b / 2)) g := by
    rw [← Pi.mul_apply (nrm _ _ _), ← nrm_add weil, ← Pi.mul_apply (nrm _ _ _), ← nrm_add weil,
      Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega)), ← nrm_neg]
  linear_combination (pr (L (V.ρ g)) (L V.N) a * pr (L (V'.ρ g)) (L V'.N) b * sg (a + b - 2 * i) t) * e
end WeilDeligneTheory.P
end
end
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
section alg
variable {E R : Type} [Field E] [CharZero E] [Ring R] [Algebra E R]
include E in
theorem geom_unit {a b : R} (hc : Commute a b) (hn : IsNilpotent (a - b)) (hb : IsUnit b) {m : ℕ}
    (hm : m ≠ 0) : IsUnit (∑ i ∈ range m, a ^ i * b ^ (m - 1 - i)) := by
  have h1 : ∀ i ∈ range m, IsNilpotent (a ^ i * b ^ (m - 1 - i) - b ^ (m - 1)) ∧
      ∃ c, Commute c (a - b) ∧ a ^ i * b ^ (m - 1 - i) - b ^ (m - 1) = c * (a - b) := fun i hi => by
    have e : a ^ i * b ^ (m - 1 - i) - b ^ (m - 1) =
        (b ^ (m - 1 - i) * ∑ j ∈ range i, a ^ j * b ^ (i - 1 - j)) * (a - b) := by
      rw [mul_assoc, hc.geom_sum₂_mul, mul_sub, ← pow_add, (hc.pow_pow i _).eq]
      congr 2; have := mem_range.1 hi; omega
    have k : Commute (b ^ (m - 1 - i) * ∑ j ∈ range i, a ^ j * b ^ (i - 1 - j)) (a - b) := by
      have ka : Commute a (a - b) := (Commute.refl a).sub_right hc
      have kb : Commute b (a - b) := hc.symm.sub_right (Commute.refl b)
      exact (kb.pow_left _).mul_left (Commute.sum_left _ _ _ fun j _ => (ka.pow_left _).mul_left (kb.pow_left _))
    exact ⟨e ▸ k.isNilpotent_mul_left hn, _, k, e⟩
  choose! c hc1 hc2 using fun i hi => (h1 i hi).2
  have e : ∑ i ∈ range m, a ^ i * b ^ (m - 1 - i) = (m : E) • b ^ (m - 1) + (∑ i ∈ range m, c i) * (a - b) := by
    rw [sum_mul, ← sum_congr rfl hc2, sum_sub_distrib, sum_const, card_range, Nat.cast_smul_eq_nsmul]; abel
  have k := Commute.sum_left _ _ _ hc1
  have hu : IsUnit ((m : E) • b ^ (m - 1)) := by
    rw [Algebra.smul_def]
    exact ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 hm)).map _).mul (hb.pow _)
  rw [e]
  refine IsNilpotent.isUnit_add_left_of_commute (k.isNilpotent_mul_left hn) hu ?_
  have : (∑ i ∈ range m, c i) * (a - b) = ∑ i ∈ range m, a ^ i * b ^ (m - 1 - i) - (m : E) • b ^ (m - 1) := by
    rw [e]; abel
  rw [this]
  refine Commute.sub_left (Commute.sum_left _ _ _ fun i _ => Commute.smul_right ?_ _) (Commute.refl _)
  exact (hc.pow_pow _ _).mul_left (Commute.pow_pow_self _ _ _)
include E in
theorem eq_of_pow {a b : R} (hc : Commute a b) (hn : IsNilpotent (a - b)) (hb : IsUnit b) {m : ℕ}
    (hm : m ≠ 0) (h : a ^ m = b ^ m) : a = b := by
  have := hc.geom_sum₂_mul m
  rw [h, sub_self, (geom_unit (E := E) hc hn hb hm).mul_right_eq_zero] at this
  exact sub_eq_zero.1 this
end alg
section
variable {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
theorem comm_of_pow {u X : End E V} (hu : IsNilpotent (u - 1)) {m : ℕ} (hm : m ≠ 0)
    (h : Commute (u ^ m) X) : Commute u X := by
  have hc := LinearMap.commute_mulLeft_right (R := E) u u
  have hn : IsNilpotent (LinearMap.mulLeft E u - LinearMap.mulRight E u) := by
    rw [show LinearMap.mulLeft E u - LinearMap.mulRight E u =
      LinearMap.mulLeft E (u - 1) - LinearMap.mulRight E (u - 1) by ext1; simp [sub_mul, mul_sub]]
    exact (LinearMap.commute_mulLeft_right _ _).isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff E _).2 hu)
      ((LinearMap.isNilpotent_mulRight_iff E _).2 hu)
  obtain ⟨v, hv⟩ : IsUnit u := by simpa using hu.isUnit_add_one
  have hb : IsUnit (LinearMap.mulRight E u) := isUnit_iff_exists.2 ⟨LinearMap.mulRight E v⁻¹.val, by
    constructor <;> ext1 <;> simp [← hv]⟩
  obtain ⟨w, hw⟩ := geom_unit (E := E) hc hn hb hm
  have := congr($(hc.geom_sum₂_mul m) X)
  rw [← hw, End.mul_apply] at this
  simp only [LinearMap.sub_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, h.eq, sub_self] at this
  have h2 := congrArg w⁻¹.val this
  rw [← End.mul_apply, Units.inv_mul, map_zero] at h2
  exact sub_eq_zero.1 h2
theorem st_inv {A B : End E V} (h : A * B = 1) {U : Submodule E V} (hU : IsStableUnderEnd B U) : IsStableUnderEnd A U := fun v hv => by
  have hi : Function.Injective (B.restrict hU) := fun a b e => Subtype.ext (by
    have : A (B a) = A (B b) := congrArg (fun z : U => A z) e
    rwa [← End.mul_apply, ← End.mul_apply, h] at this)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hi ⟨v, hv⟩
  have : A v = u := by rw [← show B u = v from congrArg Subtype.val hu, ← End.mul_apply, h]; rfl
  exact this ▸ u.2
theorem isSemisimple_of_mul_eq_one {A B : End E V} (h : A * B = 1) (hA : A.IsSemisimple) : B.IsSemisimple :=
  End.isSemisimple_iff.2 fun U hU => by
    obtain ⟨q, hq, hc⟩ := End.isSemisimple_iff.1 hA U (st_inv h hU)
    exact ⟨q, st_inv (mul_eq_one_comm.1 h) hq, hc⟩
theorem jc {A : End E V} (hA : IsUnit A) : ∃ s : End E V, s.IsSemisimple ∧ IsUnit s ∧ IsNilpotent (A - s) ∧
    Commute A s := by
  obtain ⟨n, -, s, h2, hn, hs, e⟩ := A.exists_isNilpotent_isSemisimple
  have hc := Algebra.commute_of_mem_adjoin_self h2
  have : s = A + -n := by rw [e]; abel
  refine ⟨s, hs, this ▸ IsNilpotent.isUnit_add_left_of_commute hn.neg hA ?_, by simpa [e] using hn, hc⟩
  rw [show -n = s - A by rw [e]; abel]
  exact hc.symm.sub_left (Commute.refl A)
theorem nil_pow_sub {A s : End E V} (hn : IsNilpotent (A - s)) (hc : Commute A s) (m : ℕ) :
    IsNilpotent (A ^ m - s ^ m) := by
  rw [← hc.geom_sum₂_mul]
  refine Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun j _ => ?_) hn
  exact (((Commute.refl A).sub_right hc).pow_left _).mul_left ((hc.symm.sub_right (Commute.refl s)).pow_left _)
theorem isSemisimple_of_isUnit_of_pow {A : End E V} (hA : IsUnit A) {m : ℕ} (hm : m ≠ 0) (h : (A ^ m).IsSemisimple) :
    A.IsSemisimple := by
  obtain ⟨s, h1, h2, h3, h4⟩ := jc hA
  rw [eq_of_pow (E := E) h4 h3 h2 hm (sub_eq_zero.1 (End.eq_zero_of_isNilpotent_isSemisimple
    (nil_pow_sub h3 h4 m) (End.IsSemisimple.sub_of_commute (h4.pow_pow m m) h (h1.pow m))))]
  exact h1
end
variable {x : Pt} {n : ℕ} {E : Type} [Field E] [CharZero E]
def ToEndHom₂ (ρ : x.W →* Mat n E) : x.W →* End E (Fin n → E) :=
  (Matrix.toLinAlgEquiv' (R := E) (n := Fin n)).toMonoidHom.comp ρ
theorem toEndHom_apply₂ (ρ : x.W →* Mat n E) (w) : ToEndHom₂ ρ w = L (ρ w) := rfl
theorem central {ρ : x.W →* Mat n E} (h : Smooth ρ) : ∃ m : ℕ, m ≠ 0 ∧
    (∀ w g, Commute (ρ (w ^ m)) (ρ g)) ∧ (∀ w w' : x.W, deg x.k x.P w = deg x.k x.P w' → ρ (w ^ m) = ρ (w' ^ m)) := by
  obtain ⟨N₀, a, h1⟩ := h
  obtain ⟨N, hN, hn, hle, -⟩ := exists_normal_gal_le_gal a a
  have hI : ∀ g : x.W, dg weil x g = 1 → (g : G) ∈ LocalInertiaGroup x.k x.P := fun g e =>
    (weil.ker x g g.2).1.1 (congrArg Multiplicative.toAdd e)
  have hp : ∀ w : x.W, ((w ^ (Gal N).index : x.W) : G) ∈ Gal N := fun w => Subgroup.pow_index_mem _ _
  refine ⟨(Gal N).index, (gal_fi hN).index_ne_zero, fun w g => ?_, fun w w' e => ?_⟩
  · have := h1 (g * w ^ _ * g⁻¹ * (w ^ _)⁻¹) (hI _ (by simp))
      (hle (mul_mem (hn.conj_mem _ (hp w) g) (inv_mem (hp w))))
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← one_mul (ρ (_ * g)), ← this, ← map_mul]; simp
  · have e' : dg weil x w = dg weil x w' := congrArg Multiplicative.ofAdd e
    have := h1 (w ^ _ * (w' ^ _)⁻¹) (hI _ (by simp [e'])) (hle (mul_mem (hp w) (inv_mem (hp w'))))
    rw [← one_mul (ρ (w' ^ _)), ← this, ← map_mul]; simp
theorem deg_F {F : x.W} (h : IsFrob x.k x.P (F : G)⁻¹) : deg x.k x.P F = -1 := by
  have := (weil.ker x _ F⁻¹.2).2.2 h
  rw [Subgroup.coe_inv, weil_deg_inv₂ weil x F.2] at this; omega
theorem isSemisimple_of_frobenius_isSemisimple {ρ : x.W →* Mat n E} (h : Smooth ρ) {F : x.W} (hF : deg x.k x.P F = -1)
    (hs : (L (ρ F)).IsSemisimple) (w : x.W) (hw : (w : G) ∉ LocalInertiaGroup x.k x.P) : (L (ρ w)).IsSemisimple := by
  obtain ⟨m, hm, -, h2⟩ := central h
  have hz : ∀ j : ℤ, (ToEndHom₂ ρ (F ^ j)).IsSemisimple := fun j => by
    rcases j with j | j
    · rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]; exact hs.pow j
    · refine isSemisimple_of_mul_eq_one (A := ToEndHom₂ ρ (F ^ (j + 1))) (by rw [← map_mul]; simp) ?_
      rw [map_pow]; exact hs.pow _
  refine isSemisimple_of_isUnit_of_pow ((Group.isUnit w).map (ToEndHom₂ ρ)) hm ?_
  rw [← L_pow, ← map_pow, h2 w (F ^ (-deg x.k x.P w)) (by
    rw [Subgroup.coe_zpow, weil_deg_zpow₃ weil x F.2, hF]; ring), map_pow, L_pow]
  exact (hz _).pow m
theorem isFrobeniusSemisimplification_comm {V V' : WeilDeligneRep₂ x.k x.P E n} {F : x.W} {u : GL (Fin n) E} (hF : deg x.k x.P F = -1)
    (hc : Commute u.val (V.ρ F)) (h : ∀ w, V'.ρ w = V.ρ w * (u ^ deg x.k x.P w).val) (w : x.W) :
    Commute u.val (V.ρ w) := by
  have hσ : ∀ σ : x.W, deg x.k x.P σ = 0 → Commute u.val (V.ρ σ) := fun σ h0 => by
    have := map_mul V'.ρ F σ
    rw [h, h, h, Subgroup.coe_mul, weil.mul x _ F.2 _ σ.2, hF, h0, map_mul, mul_assoc, mul_assoc] at this
    have := ((Group.isUnit F).map V.ρ).mul_left_cancel this
    simp only [add_zero, zpow_neg_one, zpow_zero, Units.val_one, mul_one] at this
    exact (Commute.units_inv_left_iff.1 this.symm)
  have hz : Commute u.val (V.ρ (F ^ (-deg x.k x.P w))) := by
    have : Commute u.val (V.ρ.toHomUnits F).val := hc
    have := (Commute.units_val_iff.1 this).zpow_right (-deg x.k x.P w)
    rw [← map_zpow] at this
    exact Commute.units_val_iff.2 this
  rw [show w = F ^ (-deg x.k x.P w) * ((F ^ (-deg x.k x.P w))⁻¹ * w) by group, map_mul]
  refine hz.mul_right (hσ _ ?_)
  rw [Subgroup.coe_mul, weil.mul x _ (_ : x.W).2 _ w.2, Subgroup.coe_inv, weil_deg_inv₂ weil x (_ : x.W).2,
    Subgroup.coe_zpow, weil_deg_zpow₃ weil x F.2, hF]; ring
theorem nil_zpow {u : GL (Fin n) E} (h : IsNilpotent (u.val - 1)) (j : ℤ) : IsNilpotent ((u ^ j).val - 1) := by
  have hp : ∀ (v : GL (Fin n) E) (i : ℕ), IsNilpotent (v.val - 1) → IsNilpotent ((v ^ i).val - 1) := fun v i h => by
    rw [Units.val_pow_eq_pow_val, ← geom_sum_mul]
    exact Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun j _ =>
      ((Commute.refl _).sub_right (Commute.one_right _)).pow_left _) h
  rcases j with j | j
  · simpa using hp u j h
  · rw [zpow_negSucc, ← inv_pow]
    refine hp _ _ ?_
    rw [show u⁻¹.val - 1 = -u⁻¹.val * (u.val - 1) by simp [mul_sub]; abel]
    exact Commute.isNilpotent_mul_left (((Commute.refl u.val).units_inv_left.sub_right
      (Commute.one_right _)).neg_left) h
theorem isFrobeniusSemisimplification_spec {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.IsFrobeniusSemisimplification V') : V'.IsFrobeniusSemisimple ∧ ∀ j, V'.prim j = V.prim j := by
  obtain ⟨hN, F, u, h1, h2, h3, h4, h5⟩ := h
  refine ⟨isSemisimple_of_frobenius_isSemisimple V'.smooth (deg_F h1) h4, fun j => funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [prim_eq, prim_eq, ← hN]
    refine primitiveTrace_eq_of_isNilpotent_sub (rel V' g) (hN ▸ rel V g) (nu_ne E x _) ?_ j
    have : IsNilpotent (V'.ρ g - V.ρ g) := by
      rw [h5, ← mul_sub_one]
      exact Commute.isNilpotent_mul_left (((isFrobeniusSemisimplification_comm (deg_F h1) h3 h5 g).units_zpow_left _).symm.sub_right
        (Commute.one_right _)) (nil_zpow h2 _)
    have := this.map (Matrix.toLinAlgEquiv' (R := E))
    rwa [map_sub] at this
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
theorem exists_isFrobeniusSemisimplification (V : WeilDeligneRep₂ x.k x.P E n) : ∃ V', V.IsFrobeniusSemisimplification V' := by
  let F : x.W := ⟨_, (weil.phi x).1⟩
  have hF : deg x.k x.P F = -1 := (weil.phi x).2.1
  obtain ⟨s, h1, ⟨s, rfl⟩, h3, h4⟩ := jc ((Group.isUnit F).map (ToEndHom₂ V.ρ))
  obtain ⟨m, hm, h5, -⟩ := central V.smooth
  let e := Matrix.toLinAlgEquiv' (R := E) (n := Fin n)
  set A := ToEndHom₂ V.ρ F
  have hc : Commute (A - s) s := h4.sub_left (Commute.refl _)
  have un : IsNilpotent (s⁻¹.val * A - 1) := by
    rw [show s⁻¹.val * A - 1 = s⁻¹.val * (A - s) by simp [mul_sub]]
    exact Commute.isNilpotent_mul_left hc.units_inv_right.symm h3
  have c1 : ∀ g, Commute (s⁻¹.val * A) (ToEndHom₂ V.ρ g) := fun g => by
    have k : Commute (A ^ m) (ToEndHom₂ V.ρ g) := by rw [← map_pow]; exact (h5 F g).map e
    have k2 := semisimplePart_mul_eq_smul (A := A ^ m) (N := ToEndHom₂ V.ρ g) (ν := 1) (s := s.val ^ m) (n := A ^ m - s.val ^ m)
      (by rw [one_smul]; exact k) (h1.pow m) (nil_pow_sub h3 h4 m)
      ((h4.pow_pow m m).sub_left (Commute.refl _)) (by abel)
    rw [one_smul] at k2
    refine comm_of_pow un hm ?_
    rw [h4.symm.units_inv_left.mul_pow, ← Units.val_pow_eq_pow_val, inv_pow]
    exact (Commute.units_inv_left (u := s ^ m) k2).mul_left k
  have c2 : Commute (s⁻¹.val * A) (L V.N) := by
    have k := semisimplePart_mul_eq_smul (rel V F) h1 h3 hc (by abel)
    have k1 : A * L V.N = _ := rel V F
    refine s.isUnit.mul_left_cancel ?_
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, k, k1, smul_mul_assoc, mul_assoc,
      Units.mul_inv_cancel_left]; rfl
  obtain ⟨u, hu⟩ : IsUnit (e.symm (s⁻¹.val * A)) := (s⁻¹.isUnit.mul ((Group.isUnit F).map _)).map e.symm
  have d1 : ∀ g, Commute u.val (V.ρ g) := fun g => by
    have := (c1 g).map e.symm
    rwa [← hu, show e.symm (ToEndHom₂ V.ρ g) = V.ρ g from e.symm_apply_apply _] at this
  have d2 : Commute u.val V.N := by
    have := c2.map e.symm
    rwa [← hu, show e.symm (L V.N) = V.N from e.symm_apply_apply _] at this
  refine ⟨⟨⟨⟨fun w => V.ρ w * (u ^ deg x.k x.P w).val, by simp [deg_one weil]⟩, fun a b => ?_⟩, V.N, ?_, V.nil,
    fun w => ?_⟩, rfl, F, u, (weil.ker x _ F⁻¹.2).2.1 ?_, ?_, d1 F, ?_, fun _ => rfl⟩
  · simp only [Subgroup.coe_mul, weil.mul x _ a.2 _ b.2, map_mul, zpow_add, Units.val_mul, mul_assoc]
    rw [← mul_assoc (u ^ _).val, ((d1 b).units_zpow_left _).eq, mul_assoc]
  · exact V.smooth.imp fun N h => ⟨h.1, fun g a b => by
      simp [h.2 g a b, (weil.ker x g g.2).1.2 a]⟩
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [mul_assoc, (d2.units_zpow_left _).eq, ← mul_assoc, V.rel, smul_mul_assoc, mul_assoc]
  · rw [Subgroup.coe_inv, weil_deg_inv₂ weil x F.2, hF]; rfl
  · simpa [hu] using un.map e.symm
  · change End.IsSemisimple (e (V.ρ F * (u ^ deg x.k x.P F).val))
    have : e u.val = s⁻¹.val * A := by rw [hu]; simp
    have h6 : A * e u⁻¹.val = s := by
      have : s.val * e u.val = A := by rw [this]; simp
      rw [← this, mul_assoc, ← map_mul]; simp
    rw [hF, zpow_neg_one, map_mul]
    exact h6 ▸ h1
end WeilDeligneTheory.P
end
end
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
theorem tri {E : Type} [Field E] [IsAlgClosed E] : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (A : End E V), finrank E V = n → ∃ M : Multiset E,
    (∀ c d : E, LinearMap.det (d • 1 - c • A) = (M.map fun β => d - c * β).prod) ∧
      ∀ k, LinearMap.trace E V (A ^ k) = (M.map (· ^ k)).sum := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ A h
    have := finrank_zero_iff.1 h
    exact ⟨0, fun c d => by simp [LinearMap.det_eq_one_of_subsingleton], fun k => by
      rw [Subsingleton.elim (A ^ k) 0]; simp⟩
  | succ n ih =>
    intro V _ _ _ A h
    have : Nontrivial V := finrank_pos_iff.1 (show 0 < finrank E V by omega)
    obtain ⟨μ, hμ⟩ := A.exists_eigenvalue
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h1 := finrank_span_singleton (K := E) hv.2
    have sc : ∀ (B : End E V) (b : E), B v = b • v → ∀ u ∈ E ∙ v, B u = b • u := fun B b hB u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul, hB, smul_comm]
    have st : ∀ (B : End E V) (b : E), B v = b • v → (E ∙ v) ≤ (E ∙ v).comap B := fun B b hB u hu => by
      rw [Submodule.mem_comap, sc B b hB u hu]; exact Submodule.smul_mem _ _ hu
    obtain ⟨M, h2, h3⟩ := ih (V ⧸ E ∙ v) ((E ∙ v).mapQ _ A (st A μ hv.apply_eq_smul)) (by
      have := (E ∙ v).finrank_quotient_add_finrank; omega)
    refine ⟨μ ::ₘ M, fun c d => ?_, fun k => ?_⟩
    · have hB : (d • 1 - c • A : End E V) v = (d - c * μ) • v := by
        simp [hv.apply_eq_smul, sub_smul, mul_smul]
      rw [LinearMap.det_eq_det_mul_det (E ∙ v) _ (st _ _ hB), Multiset.map_cons, Multiset.prod_cons, ← h2]
      congr 1
      · rw [show LinearMap.restrict (d • 1 - c • A : End E V) (st _ _ hB) = (d - c * μ) • LinearMap.id from
          LinearMap.ext fun u => Subtype.ext (by exact sc (d • 1 - c • A) _ hB u u.2), LinearMap.det_smul, h1]; simp
      · congr 1; ext u; simp
    · rw [← traceOn_top, traceOn_eq_ker_inf_add_map (A' := (E ∙ v).mapQ _ A (st A μ hv.apply_eq_smul) ^ k) (E ∙ v).mkQ (by simp),
        Submodule.ker_mkQ, inf_top_eq, Submodule.map_top, Submodule.range_mkQ, traceOn_top, h3,
        traceOn_congr₂ (B := μ ^ k • 1) (sc _ _ (hv.pow_apply k)), traceOn_smul (fun v hv => hv), EquivariantJordanDecomposition.traceOn_one, h1]
      · simp
      · intro u _
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih]; rfl
variable {x : Pt} {n : ℕ}
theorem inv_mem {E : Type} [Field E] {V : WeilDeligneRep₂ x.k x.P E n} {v} :
    v ∈ V.inv ↔ ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → L (V.ρ σ) v = v := by
  simp [WeilDeligneRep₂.inv, Submodule.mem_iInf, Matrix.sub_mulVec, sub_eq_zero]
theorem conj_mem_inertia₂ (w : x.W) {σ : x.W} (h : (σ : G) ∈ LocalInertiaGroup x.k x.P) : ((w⁻¹ * σ * w : x.W) : G) ∈ LocalInertiaGroup x.k x.P := by
  rw [mem_localInertiaGroup_iff_deg_eq_zero weil (Subtype.prop _)]
  have := (mem_localInertiaGroup_iff_deg_eq_zero weil σ.2).1 h
  have e : dg weil x σ = 1 := congrArg Multiplicative.ofAdd this
  exact congrArg Multiplicative.toAdd (show dg weil x (w⁻¹ * σ * w) = 1 by simp [e])
theorem st_inv' {E : Type} [Field E] (V : WeilDeligneRep₂ x.k x.P E n) (w) : IsStableUnderEnd (L (V.ρ w)) V.inv := fun v hv =>
  inv_mem.2 fun σ hσ => by
    conv_rhs => rw [← inv_mem.1 hv _ (conj_mem_inertia₂ w hσ)]
    rw [← End.mul_apply, ← End.mul_apply, ← L_mul, ← L_mul, ← map_mul, ← map_mul]; simp [mul_assoc]
theorem det_inv (V : WeilDeligneRep₂ x.k x.P ℂ n) {U : Submodule ℂ (Fin n → ℂ)} (hU : ∀ w, IsStableUnderEnd (L (V.ρ w)) U)
    (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ))
    (hM : ∀ w : x.W, (M.map fun a => a.1.1 w * nrm x.k x.P a.2 w).sum = tO (L (V.ρ w)) U) (c d : ℂ) :
    detOn (d • 1 - c • V.Fr) (V.inv ⊓ U) = (M.map fun a => if IsUnramifiedIrreducible a.1 then
      d - c * (a.1.1 (Phi x.k x.P) * nrm x.k x.P a.2 (Phi x.k x.P)) else 1).prod := by
  let F : x.W := ⟨_, (weil.phi x).1⟩
  have hFr : V.Fr = V.ρ F := subgroupExtendByZero_of_mem₂ _ F.2
  have st : ∀ w, IsStableUnderEnd (L (V.ρ w)) (V.inv ⊓ U) := fun w => (st_inv' V w).inf (hU w)
  obtain ⟨M', h1, h2⟩ := tri _ ↥(V.inv ⊓ U) ((L (V.ρ F)).restrict (st F)) rfl
  choose N₀ k1 k2 using fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.avg weil
  obtain ⟨N₁, a1, a2⟩ := V.smooth
  obtain ⟨N, hN, hn, hle⟩ := exists_big (fun i : Option M.toFinset => i.elim N₁ fun a => N₀ a.1.1)
    (by rintro (_ | a); exacts [a1, k1 _])
  have := gal_fi hN
  obtain ⟨T, _, r, hr⟩ := exists_reps (LocalInertiaGroup x.k x.P) (Gal N) inferInstance
  let r' : T → x.W := fun t => ⟨r t, (weil.le x).1 (hr.mem t)⟩
  have hT : (Fintype.card T : ℂ) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 (one_mem _)
    have : Nonempty T := ⟨t⟩
    simp
  have e1 : ∀ v ∈ U, (∑ t, L (V.ρ (r' t))) v ∈ V.inv ⊓ U := fun v hv => by
    refine ⟨inv_mem.2 fun σ hσ => ?_, by
      rw [LinearMap.sum_apply]; exact U.sum_mem fun t _ => hU _ v hv⟩
    have := hr.sum_eq (hr.mul_left hσ) (fun g => L (subgroupExtendByZero₃ V.ρ g) v) fun s hs u hu hu' => by
      lift s to x.W using (weil.le x).1 hs
      lift u to x.W using (weil.le x).1 hu
      rw [← Subgroup.coe_mul, subgroupExtendByZero_coe, subgroupExtendByZero_coe, map_mul, a2 u hu (hle none hu'), mul_one]
    simp only [subgroupExtendByZero_coe_mul, L_mul, End.mul_apply] at this
    simp only [LinearMap.sum_apply, map_sum]
    simp only [show ∀ t, subgroupExtendByZero₃ V.ρ (r t) = V.ρ (r' t) from fun t => subgroupExtendByZero_coe V.ρ (r' t)] at this
    exact this.symm
  have e2 : ∀ w : x.W, Fintype.card T * tO (L (V.ρ w)) (V.inv ⊓ U) = ∑ t, tO (L (V.ρ (w * r' t))) U := fun w => by
    have : ∀ s : Finset T, ∑ t ∈ s, tO (L (V.ρ (w * r' t))) U = tO (∑ t ∈ s, L (V.ρ (w * r' t))) U := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using (traceOn_eq_zero_of_isNilpotent (A := 0) (U := U) (by simp) IsNilpotent.zero).symm
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, ih, traceOn_add₂ (hU _) fun v hv => ?_]
        rw [LinearMap.sum_apply]; exact U.sum_mem fun t _ => hU _ v hv
    rw [this]
    simp only [map_mul, L_mul, ← mul_sum]
    rw [traceOn_eq_of_mapsTo_le (B := L (V.ρ w) * ∑ t, L (V.ρ (r' t))) inf_le_right fun v hv => st w _ (e1 v hv), ← traceOn_smul (st w)]
    refine traceOn_congr₂ fun v hv => ?_
    simp only [End.mul_apply, LinearMap.sum_apply, fun t => inv_mem.1 hv.1 (r' t) (hr.mem t)]
    rw [sum_const, card_univ, map_nsmul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  have e3 : M' = (M.filter fun a => IsUnramifiedIrreducible a.1).map fun a =>
      a.1.1 (Phi x.k x.P) * nrm x.k x.P a.2 (Phi x.k x.P) := by
    have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
    refine multiset_map_sum_injective li (funext fun k => (multiset_map_sum_apply₃ ..).trans (Eq.trans ?_ (multiset_map_sum_apply₃ ..).symm))
    change (M'.map (· ^ k.toAdd)).sum = (Multiset.map (· ^ k.toAdd) _).sum
    generalize k.toAdd = j
    rw [← h2, End.pow_restrict _ (st F), ← tO.eq_1 _ _ |>.trans (dif_pos _)]
    apply mul_left_cancel₀ hT
    rw [← L_pow, ← map_pow, e2]
    simp only [← hM, ← Multiset.sum_map_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
    rw [← Multiset.filter_add_not (fun a => IsUnramifiedIrreducible a.1) M, Multiset.map_add, Multiset.sum_add,
      Multiset.filter_add_not, Multiset.sum_eq_zero (s := Multiset.map _ (M.filter fun a => ¬ _)), add_zero]
    · refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      obtain ⟨ha, hu⟩ := Multiset.mem_filter.1 ha
      have := (k2 a.1 N hn (hle (some ⟨a, Multiset.mem_toFinset.2 ha⟩))).2 T r hr _ (F ^ j).2
      have hn' : ∀ t, nrm x.k x.P a.2 ((F ^ j * r' t : x.W) : G) = nrm x.k x.P a.2 (Phi x.k x.P) ^ j := fun t => by
        have := map_mul (weilNormHom weil x a.2) (F ^ j) (r' t)
        rw [map_pow] at this
        exact this.trans (by simp [weilNormHom, nrm_I weil x _ (hr.mem t), r', F])
      simp only [hn', ← sum_mul]
      rw [if_pos hu, hu.val weil x (F ^ j).2, Subgroup.coe_pow, ← zpow_natCast, weil_deg_zpow₃ weil x F.2,
        (weil.phi x).2.1] at this
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, r', ← zpow_natCast (F : G), this]
      simp [mul_pow, mul_assoc]
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨ha, hu⟩ := Multiset.mem_filter.1 ha
      have := (k2 a.1 N hn (hle (some ⟨a, Multiset.mem_toFinset.2 ha⟩))).2 T r hr _ (F ^ j).2
      have hn' : ∀ t, nrm x.k x.P a.2 ((F ^ j * r' t : x.W) : G) = nrm x.k x.P a.2 (F ^ j : x.W) := fun t => by
        have := map_mul (weilNormHom weil x a.2) (F ^ j) (r' t)
        exact this.trans (by simp [weilNormHom, nrm_I weil x _ (hr.mem t), r'])
      simp only [hn', ← sum_mul]
      rw [if_neg hu] at this
      simp only [Subgroup.coe_mul, r', this, zero_mul]
  have st' : ∀ v ∈ V.inv ⊓ U, (d • 1 - c • V.Fr).mulVecLin v ∈ V.inv ⊓ U := fun v hv => by
    simpa [hFr, Matrix.sub_mulVec, Matrix.smul_mulVec] using
      Submodule.sub_mem _ (Submodule.smul_mem _ d hv) (Submodule.smul_mem _ c (st F v hv))
  rw [detOn, dif_pos st', show (d • 1 - c • V.Fr).mulVecLin.restrict st' =
    d • 1 - c • (L (V.ρ F)).restrict (st F) by
      ext1 v; ext1; simp [hFr, Matrix.sub_mulVec, Matrix.smul_mulVec]; rfl, h1, e3, Multiset.map_map]
  clear * -
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => by_cases h : IsUnramifiedIrreducible a.1 <;> simpa [h] using by first | exact Or.inl ih | exact ih
end WeilDeligneTheory.P
end
end
