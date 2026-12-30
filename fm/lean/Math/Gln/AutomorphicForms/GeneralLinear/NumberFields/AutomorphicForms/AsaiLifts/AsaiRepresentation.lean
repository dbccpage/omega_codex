import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.TensorInductionFormulas

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted.AsaiLift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Main.Top AsaiTensorInduction

section
variable {Γ : Type} [Group Γ] {c : Γ} {n m : ℕ}
abbrev W (Γ : Type) [Group Γ] (n : ℕ) : Type := CompactLGroup Γ (fun _ : Unit => Γ) fun _ => n
def Two (c : Γ) (s : ℂ) (r : W Γ n →* UnitaryMatrixGroup₂ m) : Prop := ∀ G : W Γ n,
  (G.right = 1 → (r G).val.trace = cycleEntryTrace G () 1 1 * cycleEntryTrace G () c 1) ∧ (G.right = c → (r G).val.trace = s * cycleEntryTrace G () 1 2)

theorem sq (hc : c ≠ 1) (all : ∀ σ : Γ, σ = 1 ∨ σ = c) : c * c = 1 := (all _).resolve_right (by simpa using hc)

theorem two_one [Fintype Γ] (hc : c ≠ 1) (all : ∀ σ : Γ, σ = 1 ∨ σ = c) {r : W Γ n →* UnitaryMatrixGroup₂ m} (hr : TensorTraceFormula r) : Two c 1 r := fun G => by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have u : ((({1, c} : Finset Γ)) : Set Γ) = Set.univ := Set.eq_univ_of_forall fun σ => by simpa using all σ
    have p : ∀ y : Γ, minimalPeriod (G.right • ·) y = 1 := fun y => Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [Function.IsFixedPt, e])
    rw [hr G {1, c} (u ▸ reps_id _ _ fun y => by simp [e]), Finset.prod_pair hc.symm, p, p]
  · have p : minimalPeriod (G.right • ·) (1 : Γ) = 2 := by
      refine Function.minimalPeriod_eq_prime ?_ ?_
      · simp [Function.IsPeriodicPt, Function.IsFixedPt, e, sq hc all]
      · simpa [Function.IsFixedPt, e] using hc
    rw [hr G {1} ⟨Set.subset_univ _, fun x _ => ⟨1, ⟨by simp, ?_⟩, fun y hy => by simpa using hy.1⟩⟩, Finset.prod_singleton, p, one_mul]
    obtain rfl | rfl := all x
    exacts [⟨0, rfl⟩, ⟨1, by simp [e]⟩]

theorem exists_two [Fintype Γ] (ten : Ten) (hc : c ≠ 1) (all : ∀ σ : Γ, σ = 1 ∨ σ = c) (n : ℕ) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ∃ r : W Γ n →* UnitaryMatrixGroup₂ (n ^ Fintype.card Γ), IsContinuousOnDual r ∧ Two c s r := by
  obtain ⟨r, co, -, hr⟩ := ten Γ Γ n
  have t := two_one hc all hr
  obtain rfl | rfl := hs
  · exact ⟨r, co, t⟩
  refine ⟨MonoidHom.mk' (fun G => if G.right = 1 then r G else -r G) fun G G' => ?_, ?_, fun G => ⟨fun e => ?_, fun e => ?_⟩⟩
  · obtain e | e := all G.right <;> obtain e' | e' := all G'.right <;> simp [e, e', hc, sq hc all]
  · simpa [IsContinuousOnDual] using co
  · simpa [e] using (t G).1 e
  · simpa [e, hc, Unitary.coe_neg] using (t G).2 e
end

theorem ps_cons (j : ℕ) (z : ℂ) (a : Multiset ℂ) : FunctorialLifts₂.ps j (z ::ₘ a) = z ^ j + FunctorialLifts₂.ps j a := by simp [FunctorialLifts₂.ps]
theorem ps_mul (j : ℕ) (z : ℂ) (a : Multiset ℂ) : FunctorialLifts₂.ps j (a.map (z * ·)) = z ^ j * FunctorialLifts₂.ps j a := by simp [FunctorialLifts₂.ps, mul_pow, Multiset.sum_map_mul_left]
theorem ps_sq (j : ℕ) (a : Multiset ℂ) : FunctorialLifts₂.ps j (a.map (· ^ 2)) = FunctorialLifts₂.ps (2 * j) a := by simp [FunctorialLifts₂.ps, pow_mul]
theorem pairs_cons (z : ℂ) (a : Multiset ℂ) : pairs (z ::ₘ a) = pairs a + a.map (z * ·) := by
  simp [pairs, Multiset.powersetCard_cons, Multiset.powersetCard_one]
theorem ps_pairs (j : ℕ) (a : Multiset ℂ) : 2 * FunctorialLifts₂.ps j (pairs a) = FunctorialLifts₂.ps j a ^ 2 - FunctorialLifts₂.ps (2 * j) a := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs, FunctorialLifts₂.ps, Multiset.powersetCard_zero_right]
  | cons z a ih => rw [pairs_cons, FunctorialLifts₂.ps_add, ps_mul, ps_cons, ps_cons, mul_add, ih]; ring
theorem pairs_ne {a : Multiset ℂ} (h : 0 ∉ a) : 0 ∉ pairs a := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs]
  | cons z a ih =>
    rw [Multiset.mem_cons, not_or] at h
    simp [pairs_cons, ih h.2, h.2, Ne.symm h.1]
theorem ps_roots (j : ℕ) (hj : 0 < j) (a : Multiset ℂ) : FunctorialLifts₂.ps j (a.bind (Polynomial.nthRoots 2)) = if 2 ∣ j then 2 * FunctorialLifts₂.ps (j / 2) a else 0 := by
  rw [FunctorialLifts₂.ps_bind]
  simp only [FunctorialLifts₂.ps, eisenstein_sums_aux_two 2 j _ two_pos hj]
  split_ifs <;> simp [Multiset.sum_map_mul_left]
theorem roots_ne {d : ℕ} (U : UnitaryMatrixGroup₂ d) : 0 ∉ U.val.charpoly.roots := fun h =>
  (spectrum.zero_mem_iff ℂ).1 (ArtinRepresentations₂.mem_roots.1 h) ⟨Unitary.toUnits U, rfl⟩
theorem roots_eq {d : ℕ} (U : UnitaryMatrixGroup₂ d) {b : Multiset ℂ} (h0 : 0 ∉ b) (h : ∀ j, 0 < j → (U ^ j).val.trace = FunctorialLifts₂.ps j b) : b = U.val.charpoly.roots :=
  vandermonde_moment_uniqueness.2 _ _ (by rw [Multiset.mem_add, not_or]; exact ⟨h0, roots_ne U⟩) fun j hj => by rw [uni_pow, h j hj, FunctorialLifts₂.ps]

variable {K : Type} [Field K] [NumberField K]
theorem lr_ne (γ : Sys K) (v : Pl K) : 0 ∉ lr γ v := by
  unfold lr
  split_ifs with h
  · obtain ⟨_, _, _, _, p⟩ := h.choose_spec
    simpa using p 0
  · simp
theorem sat_ne (un : Main.Unramified K) {f : RealIsobaricSum K} {v a} (h : f.HasIsobaricSatakeParameters v a) : 0 ∉ a := by
  obtain ⟨b, hb, rfl⟩ := h
  simp only [Multiset.mem_sum, Multiset.mem_map]
  rintro ⟨i, -, z, hz, e⟩
  have := un _ _ _ (hb i) z hz
  have q0 : 0 < q v := Nat.cast_pos.2 (zero_lt_placeNorm v)
  obtain rfl | e := mul_eq_zero.1 e
  · simp at this
  · exact (Real.rpow_pos_of_pos q0 _).ne' (Complex.ofReal_eq_zero.1 e)

end GeneralLinearForms.Twisted.AsaiLift
