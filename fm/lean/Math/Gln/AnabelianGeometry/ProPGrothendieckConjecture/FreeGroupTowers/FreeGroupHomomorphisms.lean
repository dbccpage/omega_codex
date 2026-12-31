import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound
section
variable {F A : Type} [Group F] [AddCommGroup A]
theorem iteratedDifference_map (φ : A →+ A) (r : F →* F) (l : List F) : ∀ g g' : F → A, (∀ z, g' (r z) = φ (g z)) → dif (l.map r) g' = φ (dif l g) := by
  induction l with
  | nil => intro g g' h; simpa [dif] using h 1
  | cons v l ih => intro g g' h; exact ih _ _ fun z => by simp only [← map_mul, h, map_sub]
theorem iteratedDifference_add₃ (l : List F) : ∀ g g' : F → A, dif l (fun z => g z + g' z) = dif l g + dif l g' := by
  induction l with
  | nil => intro g g'; rfl
  | cons v l ih => intro g g'; simp only [dif, ← ih]; congr 1; funext y; abel
theorem iteratedDifference_append_singleton₅ (l : List F) (v : F) : ∀ g : F → A, dif (l ++ [v]) g + dif l g = dif l fun z => g (z * v) := by
  induction l with
  | nil => intro g; simp [dif]
  | cons u l ih => intro g; simp only [List.cons_append, dif, ih, mul_assoc]
theorem iteratedDifference_append_mul_cons (l l' : List F) (u v : F) : ∀ g : F → A,
    dif (l ++ (u * v) :: l') g = dif (l ++ u :: l') g + dif (l ++ v :: l') g + dif (l ++ u :: v :: l') g := by
  induction l with
  | nil => intro g; simp only [List.nil_append, dif, ← iteratedDifference_add₃, mul_assoc]; congr 1; funext y; abel
  | cons w l ih => intro g; exact ih _
variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace A] [IsTopologicalAddGroup A]
omit [IsTopologicalGroup F] in
theorem continuous_iteratedDifference_param (l : List F) : ∀ G : F → F → A, (∀ y, Continuous fun x => G x y) → Continuous fun x => dif l (G x) := by
  induction l with
  | nil => intro G h; exact h 1
  | cons v l ih => intro G h; exact ih (fun x y => G x (v * y) - G x y) fun y => (h _).sub (h _)
theorem continuous_iteratedDifference_append_cons (l l' : List F) : ∀ g : F → A, Continuous g → Continuous fun v => dif (l ++ v :: l') g := by
  induction l with
  | nil => intro g h; exact continuous_iteratedDifference_param l' (fun v y => g (v * y) - g y) fun y => by fun_prop
  | cons w l ih => intro g h; exact ih _ (by fun_prop)
end
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
  {H : Subgroup (padicInertiaSubgroup p)} {m : ℕ} {x : Fin m → V → ℂ_[p]} {w : Fin m → ℤ}

theorem cyclotomicCharPow_add (σ : padicInertiaSubgroup p) (a b : ℤ) : cyclotomicCharPow p σ (a + b) = cyclotomicCharPow p σ a * cyclotomicCharPow p σ b := by
  simp only [cyclotomicCharPow, zpow_add, Units.val_mul, map_mul]

theorem smul_eq_galoisExtendCompletion₂ (σ : padicInertiaSubgroup p) (z : ℂ_[p]) : σ • z = galoisExtendCompletion (σ : padicAbsGaloisGroup p) z := padicAbsGalois_smul_def _ _

theorem eq_zero_of_cyclotomic_equivariant_on_words (hp : p ≠ 2) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (h0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (hx : ∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i)) (hs : ∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x))
    (hi : LinearIndependent ℂ_[p] x) (n : ℕ) : ∀ (a : List V → ℂ_[p]) (k : ℤ), (k < 0 ∨ n < k) →
    (∀ l l' : List V, l.length + l'.length + 1 = n → isContinuousHomToCp p V fun v => a (l ++ v :: l')) →
    (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ r : V → V, (∀ v, (r v : F) = ρ σ v) → ∀ l : List V, l.length = n →
      a (l.map r) = cyclotomicCharPow p σ k * ((σ : padicInertiaSubgroup p) • a l)) → ∀ l : List V, l.length = n → a l = 0 := by
  classical
  induction n with
  | zero =>
    intro a k hk _ he l hl
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp H k _ hH (by omega) fun σ hσ =>
      (he ⟨σ, h0 hσ⟩ hσ (fun v => ⟨_, (hK ⟨σ, h0 hσ⟩ hσ v).2 v.2⟩) (fun _ => rfl) [] rfl).symm
  | succ n ih =>
    intro a k hk ha he l hl
    choose β hβ using fun i : Fin m => Finsupp.mem_span_range_iff_exists_finsupp.1
      ((span_flip_eq_top_iff_linearIndependent.2 hi).ge (Submodule.mem_top (x := Pi.single i (1 : ℂ_[p]))))
    let c : Fin m → List V → ℂ_[p] := fun i t => ∑ v ∈ (β i).support, β i v * a (v :: t)
    have hc : ∀ t : List V, ∀ d : Fin m → ℂ_[p], (∀ v, a (v :: t) = ∑ j, d j * x j v) → ∀ i, c i t = d i := fun t d hd i => by
      have e : ∀ j, ∑ v ∈ (β i).support, β i v * x j v = (Pi.single i 1 : Fin m → ℂ_[p]) j := fun j => by
        simpa [Finsupp.sum, flip] using congrFun (hβ i) j
      simp only [c, hd, Finset.mul_sum, mul_left_comm (β i _)]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, e, Pi.single_apply]
    have hd : ∀ t : List V, t.length = n → ∀ v, a (v :: t) = ∑ j, c j t * x j v := fun t ht => by
      obtain ⟨d, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hs _ (ha [] t (by simpa using ht)))
      have e' : ∀ v, a (v :: t) = ∑ j, d j * x j v := fun v => by simpa using (congrFun e v).symm
      simpa only [hc t d e'] using e'
    obtain ⟨v, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have ht : t.length = n := by simpa using hl
    rw [hd t ht]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (ih (c i) (k - w i) (by have := (hx i).1; omega) (fun l l' e => ?_)
      (fun σ hσ r hr t ht => ?_) t ht) _
    · have := fun u => ha (u :: l) l' (by simp; omega)
      exact ⟨continuous_finsetSum _ fun u _ => continuous_const.mul (this u).1, fun y z => by
        simp only [c, ← Finset.sum_add_distrib, ← mul_add]
        exact Finset.sum_congr rfl fun u _ => congrArg _ ((this u).2 y z)⟩
    · refine hc _ (fun j => cyclotomicCharPow p σ (k - w j) * ((σ : padicInertiaSubgroup p) • c j t)) (fun v => ?_) i
      obtain ⟨u, rfl⟩ : ∃ u, r u = v := ⟨⟨(ρ σ).symm v, (hK σ hσ _).1 (by simp)⟩, Subtype.ext ((hr _).trans (by simp))⟩
      refine (he σ hσ r hr (u :: t) (by simp [ht])).trans ?_
      rw [hd t ht, smul_eq_galoisExtendCompletion₂, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : x j (r u) = cyclotomicCharPow p σ (w j) * ((σ : padicInertiaSubgroup p) • x j u) :=
        (congrArg _ (Subtype.ext (hr u))).trans ((hx j).2.2 σ hσ u ((hK σ hσ u).2 u.2))
      rw [e, map_mul, ← smul_eq_galoisExtendCompletion₂, ← smul_eq_galoisExtendCompletion₂, show k = k - w j + w j by ring, cyclotomicCharPow_add, add_sub_cancel_right]
      ring

theorem jetWeightRange_of_freeProPSchreierTorsionFree {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {r : ℕ}
    (sch : FreeProPSchreierTorsionFree p G r) : JetWeightRange p G r := by
  intro hF H0 ρ hA hG hW hH V hN hV _ j
  obtain ⟨H, h1, h2, h3⟩ := hH V hN hV j
  obtain ⟨-, -, -, e, he⟩ := (sch hF).2.2 V hV
  obtain ⟨H', m, x, w, k1, k2, k3, k4, k5, k6⟩ := ClosedSurfaceGroupGalois.Ey.exists_weight_basis_homs ρ hG hW hV (b := fun i => (e i : V)) fun φ hφ h0 =>
    funext fun v => by simpa [h0] using SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_expand p hF.2.1 hV (ClosedSurfaceGroupGalois.CuspSections.freeSys_of_freeSys_top he) φ hφ v
  have key : ∀ (f : G → ℂ_[p]) (k : ℤ), Continuous f → SenOperatorTraceBound.HasCyclotomicWeightOn p ρ H k f → ∀ n : ℕ, (k < 0 ∨ n ≤ k) →
      (∀ l : List V, l.length = n → ∀ y, dif (l.map (↑)) (fun z => f (z * y)) = 0) → f = 0 := fun f k hf hw n => by
    induction n with
    | zero => intro _ h; exact funext fun y => by simpa [dif] using h [] rfl y
    | succ n ih =>
      intro hk h
      refine ih (by omega) fun l hl y => ?_
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := padicInertiaSubgroup p)
        (U := Subtype.val '' {σ : H0 | ρ σ y * y⁻¹ ∈ V}) ((Subgroup.isOpen_mono h2 h1).isOpenMap_subtype_val _
          (hV.preimage ((hA.comp (Continuous.prodMk_left y)).mul continuous_const))) ⟨1, by simp, rfl⟩
      refine eq_zero_of_cyclotomic_equivariant_on_words (H := H ⊓ H' ⊓ U.toSubgroup) hF.1 ((h1.inter k1).inter U.isOpen) (inf_le_left.trans (inf_le_left.trans h2))
        (fun σ hσ => k3 σ hσ.1.2) (fun i => ⟨(k4 i).1, (k4 i).2.1, fun σ hσ => (k4 i).2.2 σ hσ.1.2⟩) k5 k6 n
        (fun l => dif (l.map (↑)) fun z => f (z * y)) k (by omega) (fun a b e => ⟨?_, fun u v => ?_⟩) (fun σ hσ s hs l hl => ?_) l hl
      · simp only [List.map_append, List.map_cons]
        exact (continuous_iteratedDifference_append_cons (a.map (↑)) (b.map (↑)) (fun z => f (z * y)) (by fun_prop)).comp continuous_subtype_val
      · have := h (a ++ u :: v :: b) (by simp; omega) y
        simp only [List.map_append, List.map_cons, Subgroup.coe_mul] at this ⊢
        rw [iteratedDifference_append_mul_cons, this, add_zero]
      · obtain ⟨τ, hτ, e⟩ := hU hσ.2
        obtain rfl : τ = σ := Subtype.ext e
        have e1 := iteratedDifference_append_singleton₅ ((l.map s).map (↑)) (ρ τ y * y⁻¹) fun z => f (z * y)
        have e2 := h (l.map s ++ [⟨_, hτ⟩]) (by simp [hl]) y
        rw [List.map_append, List.map_singleton] at e2
        rw [e2, zero_add] at e1
        rw [e1, show (l.map s).map (↑) = (l.map (↑)).map (ρ τ : G →* G) by simp [hs]]
        exact iteratedDifference_map ((AddMonoidHom.mulLeft _).comp (galoisExtendCompletion ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) : ℂ_[p] →+ ℂ_[p])) _ _ _ _ fun z => by
          simpa [mul_assoc, smul_eq_galoisExtendCompletion₂] using hw τ hσ.1.1 (z * y)
  refine ⟨H, h1, h2, fun f hf => Submodule.span_le.2 ?_ (h3 f hf.1)⟩
  rintro f' ⟨a, k, b⟩
  by_cases hk : k < 0 ∨ (j + 1 : ℕ) ≤ k
  · rw [key f' k a.1 b _ hk fun l hl y => ?_]
    · exact Submodule.zero_mem _
    obtain ⟨l, v, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at hl)
    have e : ∀ y, dif (l.map (↑)) (fun z => f' (z * y)) = dif (l.map (↑)) f' := fun y => by
      have := iteratedDifference_add₃ (l.map (↑)) (fun z => f' (z * y) - f' z) f'
      rw [a.2.2.2 _ (fun u hu => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu; exact u.2) (by simpa using hl) y] at this
      simpa only [sub_add_cancel, zero_add] using this
    have e1 := iteratedDifference_append_singleton₅ (l.map (↑)) (v : G) fun z => f' (z * y)
    simp only [mul_assoc] at e1
    rw [e, e] at e1
    rw [List.map_append]
    exact add_eq_right.1 e1
  · exact Submodule.subset_span ⟨⟨a, fun s hs u _ y => by rw [Subgroup.mem_bot.1 hs, mul_one]⟩, k, by omega, by omega, b⟩
end ProPGrothendieck.FreeGroupTowers
