import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem sph_ev (I : In) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π m => by simp at m
  | cons π A ih =>
    rcases isEmpty_or_nonempty (Pl k) with e | ⟨⟨v⟩⟩
    · exact .of_forall fun v => e.elim v
    filter_upwards [ih, (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2] with v a b ρ m
    rcases Multiset.mem_cons.1 m with rfl | m
    exacts [b, a ρ m]
theorem isobaric_spherical_singleton_iff {π : CF k} {v} : SphI {π} v ↔ (π.f.loc v).Sph := by simp [SphI]
theorem support_singleton_eq_local_support (π : CF k) (v) : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
theorem isobaric_satake_singleton (π : CF k) (v) : satI {π} v = sat (π.f.loc v) := by simp [satI]
theorem wten_unique_of_unitary (I : In) {X Z A B : Isob k} (a : Unit A) (b : Unit B) (h : IsWeakTensorProduct₂ X Z A) (h' : IsWeakTensorProduct₂ X Z B) : A = B :=
  I.smo k A B a b (by filter_upwards [h, h'] with v e e'; rw [e, e'])
variable [IsCMField k]
theorem split_conj_place {v : Pl k} (h : Split v) : Split (cv v) := by unfold Split at *; rw [conjPlace_conjPlace₂]; exact h.symm
def hull (U : Finset (Pl k)) : Finset (Pl k) := U ∪ U.image cv
theorem mem_hull {U : Finset (Pl k)} {v} : v ∈ hull U ↔ v ∈ U ∨ cv v ∈ U := by
  simp only [hull, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨w, a, b⟩ => by rw [← b, conjPlace_conjPlace₂]; exact a, fun h => ⟨_, h, conjPlace_conjPlace₂ v⟩⟩
theorem cst_hull (U : Finset (Pl k)) : CSt (hull U) := fun v h => by rw [mem_hull] at h ⊢; rw [conjPlace_conjPlace₂]; exact h.symm
theorem split_hull {U : Finset (Pl k)} (h : ∀ v ∈ U, Split v) : ∀ v ∈ hull U, Split v := fun v m =>
  (mem_hull.1 m).elim (h v) fun m => conjPlace_conjPlace₂ v ▸ split_conj_place (h _ m)
theorem exists_isExactTensorFamily (b7 : B7) (eo : ExactOf) (hk : IsUnramifiedCMField k) {n : ℕ} (n1 : 1 ≤ n) (hp : (2 * n + 1).Prime) {T : Types k (2 * n + 1)} {l u}
    {Y : Isob k} (hu : u ∈ T.S1) (ai : AIt u (2 * n + 1) (T.τ0 u)) (uY : Unit Y) (sY : ∀ v ∉ T.S, SphI Y v) (pY : AllUnitaryChars (isobaricSupport Y u))
    (h : ∀ τ, Tw T l τ → ∃ A, IsConverseTensorProduct T.S Y {cfT τ} A) : ∃ A, IsExactTensorFamily T l Y A ∧ ∀ τ, Tw T l τ → IsConverseTensorProduct T.S Y {cfT τ} (A τ) ∧
      Unit (A τ) ∧ ∀ ρ ∈ A τ, 3 ≤ ρ.rk := by
  choose! A hA using h
  have : ∀ τ, Tw T l τ → Unit (A τ) ∧ ∀ ρ ∈ A τ, 3 ≤ ρ.rk := fun τ t => by
    obtain ⟨z, tz⟩ := t
    have := b7 k hk u _ _ Y (A τ) (cfT τ) (z u) hp ai uY tz.1 (tz.2.2.2 u hu) pY (hA τ ⟨z, tz⟩).2.1
    exact ⟨this.1, fun ρ m => le_trans (by omega) (Nat.le_of_dvd ρ.2 (this.2 ρ m))⟩
  exact ⟨A, fun τ t => ⟨(this τ t).1, (hA τ t).1.trans (by rw [rank_one]), (hA τ t).2.1, fun v hv =>
    eo k T.S Y _ _ uY (this τ t).1 t.unit (hA τ t) v hv (sY v hv)⟩, fun τ t => ⟨hA τ t, this τ t⟩⟩
theorem tensorMaassType_of_inputs (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : Tens) (b7 : B7) (b70 : WeakProductUnitaryCharSupport) (eo : ExactOf) (so : SphOf) (ab : ArchimedeanMaassTypeFamily) :
    TensorMaassType := fun k _ _ π u₁ u₂ Y B M uY sY hi => by
  by_cases nY : Y = 0
  · subst nY
    exact ⟨0, by simp [Unit], by simp [rank], fun v _ _ _ _ => ⟨by simp [SphI], by simp [satI, tens]⟩⟩
  let p : CF k := cf π two_pos
  have up : Unit {p} := unit_one.2 M.1
  have key : ∀ bad : Finset (Pl k), CSt bad → (∀ v ∈ bad, (π.loc v).Sph ∧ SphI Y v) →
      ∃ S C, Disjoint S bad ∧ Unit C ∧ IsConverseTensorProduct S {p} Y C := fun bad cb sb => by
    obtain ⟨u, ⟨su, yu, pu⟩, ub⟩ := hi.exists_notMem_finset bad
    have fin : {v | ¬ (SphI {p} v ∧ SphI Y v)}.Finite := (sph_ev I {p}).and (sph_ev I Y)
    obtain ⟨n, _, a1, a2, a3, w2⟩ := w2 (2 * rank Y) (rank Y)
    have mem : ∀ v, v ∈ insert u fin.toFinset ↔ v = u ∨ ¬ (SphI {p} v ∧ SphI Y v) := fun v => by simp
    obtain ⟨T, t1, t2, t3, t4, w2⟩ := w2 k (hull (insert u fin.toFinset)) bad u B (split_hull fun v m => by
        rcases (mem v).1 m with rfl | m
        · exact su
        · by_contra h
          exact m ⟨isobaric_spherical_singleton_iff.2 ((M.2.2.2 v).resolve_left h), (sY v).resolve_left h⟩)
      (cst_hull _) (mem_hull.2 (.inl ((mem u).2 (.inl rfl)))) (Finset.disjoint_left.2 fun v m b => by
        have : ∀ v ∈ bad, v ∉ insert u fin.toFinset := fun v b m => ((mem v).1 m).elim (fun e => ub (e ▸ b))
          fun m => m ⟨isobaric_spherical_singleton_iff.2 (sb v b).1, (sb v b).2⟩
        exact (mem_hull.1 m).elim (this v b) (this _ (cb v b))) cb (.inl (hf k B))
    have out : ∀ v ∉ T.S, SphI {p} v ∧ SphI Y v := fun v h => by
      by_contra m; exact h (t1 (mem_hull.2 (.inl ((mem v).2 (.inr m)))))
    obtain ⟨κ, tn⟩ := tn k n T B.1 a3
    obtain ⟨l, hl, w2⟩ := w2 κ
    obtain ⟨A, fA, hA⟩ := exists_isExactTensorFamily b7 eo B.1 a2 a3 t2 t3 uY (fun v h => (out v h).2) yu
      (w2 Y uY nY le_rfl fun v h => (out v h).2)
    obtain ⟨C, hC⟩ := tn l (fun φ => (hl φ).2) {p} Y A up uY (by simp) nY (by rw [rank_one]; exact a1)
      (fun v h => (out v h).1) fA (ab k n T l π u₁ u₂ Y A M.1 M.2.1 M.2.2.1 uY fun τ t => (hA τ t).2)
    exact ⟨T.S, C, t4, (b70 k u {p} Y C up uY (support_singleton_eq_local_support p u ▸ pu) yu hC.2.1).1, hC⟩
  obtain ⟨S, C, -, uC, hC⟩ := key ∅ (by simp [CSt]) (by simp)
  refine ⟨C, uC, hC.1.trans (by rw [rank_one]), fun v a b c d => ?_⟩
  obtain ⟨S', C', e, uC', hC'⟩ := key (hull {v}) (cst_hull _) fun w m => by
    rcases mem_hull.1 m with m | m <;> rw [Finset.mem_singleton] at m
    · exact m ▸ ⟨a, c⟩
    · obtain rfl : w = cv v := by rw [← m, conjPlace_conjPlace₂]
      exact ⟨b, d⟩
  obtain rfl := wten_unique_of_unitary I uC uC' hC.2.1 hC'.2.1
  have := so k S' {p} Y C up uY uC hC' v (fun m => Finset.disjoint_left.1 e m (mem_hull.2 (.inl (by simp)))) (isobaric_spherical_singleton_iff.2 a) c
  rwa [isobaric_satake_singleton] at this
end AutomorphicTensorProduct
