import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnPinning

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.OrbitP
attribute [local instance 100] LieRing.ofAssociativeRing
open McMullenTheorem₂ ActP GaussianFoundations.Lie
variable {d r l : ℕ}

theorem shift (h14 : St_wt) {T : RealCoordinateSpace₂ r → Mat d} (t : Toral T) {M : Mat d} (m : ∀ Z, Commute M (T Z)) {W} {s : ℂ}
    (h : ∀ Z, (M * NormedSpace.exp (I • T (Z + W))).trace = s * (M * NormedSpace.exp (I • T Z)).trace) {ν} {κ : ℂ} (k : κ ≠ 0) (n : sp T ν ≠ ⊥)
    (y : ∀ y ∈ sp T ν, M *ᵥ y = κ • y) : exp (ν W * I) = s := by
  obtain ⟨c, e, q⟩ := ((h14 r).2 d T t).2.2 M m
  have c0 : c ν ≠ 0 := q ν κ y ▸ mul_ne_zero k (Nat.cast_ne_zero.2 (mt Submodule.finrank_eq_zero.1 n))
  have := linearIndependent_iff'.1 (h14 r).1 c.support (fun μ => c μ * (exp (μ W * I) - s)) (funext fun Z => by
    have := sub_eq_zero.2 (h Z)
    rw [e, e, Finsupp.sum, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at this
    rw [Finset.sum_apply, Pi.zero_apply, ← this]
    exact Finset.sum_congr rfl fun μ _ => by simp [add_mul, Complex.exp_add]; ring) ν (Finsupp.mem_support_iff.2 c0)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left c0)

theorem peak_line {A M : Mat d} {c v} (p : Peak A c v) (m : Commute M A) (n : M *ᵥ v ≠ 0) : ∃ κ : ℂ, κ ≠ 0 ∧ M *ᵥ v = κ • v := by
  obtain ⟨κ, e⟩ := Submodule.mem_span_singleton.1 (p.2.2 c (M *ᵥ v) le_rfl (by rw [mulVec_mulVec, ← m.eq, ← mulVec_mulVec, p.2.1, mulVec_smul]))
  exact ⟨κ, fun z => n (by rw [← e, z, zero_smul]), e.symm⟩

theorem peak_trace (h14 : St_wt) {A M : Mat d} {c v} (a : A.IsHermitian) (p : Peak A c v) (m : Commute M A) (n : M *ᵥ v ≠ 0) :
    ∃ u : ℝ, (M * NormedSpace.exp (I • u • A)).trace ≠ 0 := by
  by_contra! h
  obtain ⟨κ, k, e⟩ := peak_line p m n
  refine exp_ne_zero _ (shift h14 (T := fun u : RealCoordinateSpace₂ 1 => u 0 • A) (W := 0) (s := 0) (ν := c • LinearMap.proj 0)
    ⟨⟨fun _ _ => add_smul _ _ _, fun _ _ => mul_smul _ _ _⟩, fun Z => ⟨?_, fun Z' => ((Commute.refl A).smul_left _).smul_right _⟩⟩
    (fun Z => m.smul_right _) (fun Z => by rw [h, zero_mul]) k (ne_bot_of_mem (mem_weightSpace_iff_mulVec.2 fun Z => ?_) p.1) fun y hy => ?_)
  · show (Z 0 • A)ᴴ = _
    rw [conjTranspose_smul, a.eq, star_trivial]
  · rw [smul_mulVec, p.2.1, smul_smul, Complex.coe_smul]; simp [mul_comm]
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (p.2.2 c y le_rfl (by simpa using mem_weightSpace_iff_mulVec.1 hy 1))
    rw [mulVec_smul, e, smul_comm]

theorem eig {ι : Type} {A M : Mat d} {y : ι → Fin d → ℂ} {f : ι → ℂ} {c κ : ℂ} (h : ∀ w, A *ᵥ y w = f w • y w) (u : ∀ w, f w = c → M *ᵥ y w = κ • y w) {x}
    (m : x ∈ Submodule.span ℂ (Set.range y)) (e : A *ᵥ x = c • x) : M *ᵥ x = κ • x := by
  have : Submodule.span ℂ (Set.range y) ≤ (End.eigenspace (toLin' M) κ ⊓ End.eigenspace (toLin' A) c) ⊔ ⨆ b ≠ c, End.eigenspace (toLin' A) b := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    have q : y w ∈ End.eigenspace (toLin' A) (f w) := by simpa using h w
    by_cases k : f w = c
    · exact Submodule.mem_sup_left ⟨by simpa using u w k, k ▸ q⟩
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem k q)))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (this m)
  obtain rfl : b = 0 := Submodule.disjoint_def.1 (End.eigenspaces_iSupIndep (toLin' A) c) b
    ((Submodule.add_mem_iff_right _ ha.2).1 (End.mem_eigenspace_iff.2 e)) hb
  simpa using ha.1

variable {G : Cpt}
theorem lower (ρ : Rep G d) (g : G) {e e' : Mat d} {v} (h : ∃ c : ℂ, c ≠ 0 ∧ (ρ g).1 * e = c • (e' * (ρ g).1)) (h' : ∃ κ : ℂ, κ ≠ 0 ∧ (ρ g).1 *ᵥ v = κ • v) :
    ∃ κ : ℂ, κ ≠ 0 ∧ (ρ g).1 *ᵥ eᴴ *ᵥ v = κ • e'ᴴ *ᵥ v := by
  obtain ⟨c, n, h⟩ := h
  obtain ⟨κ, n', h'⟩ := h'
  have : (ρ g).1 * eᴴ = star c • (e'ᴴ * (ρ g).1) := by
    have := congrArg (fun x => (ρ g).1 * xᴴ * (ρ g).1) h
    simp only [conjTranspose_mul, conjTranspose_smul, ← val_inv, mul_smul_comm, smul_mul_assoc] at this
    rwa [mul_assoc, mul_assoc, ← val_mul, inv_mul_cancel, val_one, mul_one, ← mul_assoc, ← val_mul, mul_inv_cancel, val_one, one_mul] at this
  exact ⟨star c * κ, mul_ne_zero (star_ne_zero.2 n) n', by rw [mulVec_mulVec, this, smul_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_smul]⟩

theorem sup_top {K : Subgroup G} {g g' : G} (h : Subgroup.zpowers g ⊔ K = ⊤) (m : g⁻¹ * g' ∈ K) : Subgroup.zpowers g' ⊔ K = ⊤ := by
  refine top_unique (h ▸ sup_le (Subgroup.zpowers_le.2 ?_) le_sup_right)
  simpa using Subgroup.mul_mem_sup (Subgroup.mem_zpowers g') (K.inv_mem m)

variable [IsLie G]
theorem commute_hermitianGenerator_of_ad_eq (ρ : Rep G d) {g : G} {X} (h : Ad g X = X) : Commute (ρ g).1 (HermitianGenerator ρ X) := by
  show _ = _
  nth_rw 2 [← h]
  rw [Hm_Ad_eq_conj, mul_assoc, ← val_mul, inv_mul_cancel, val_one, mul_one]
theorem Ad_pow {g : G} {X} (h : Ad g X = X) (k : ℕ) : Ad (g ^ k) X = X := by
  induction k with
  | zero => simp
  | succ k i => rw [pow_succ, Ad_mul, h, i]

end GeneralLinearForms.Unique.OrbitP

namespace GeneralLinearForms.Unique
open McMullenTheorem₂ ActP OrbitP GaussianFoundations.Lie
theorem s_orbit (h14 : St_wt) (h17 : St_words) (h21 : St_top) (h23 : SatoTateAuxiliaryProperty) (h28 : St_act) (h29 : St_cliff) : St_orbit := by
  intro G _ r j H P g k i W top gH gW fix hyp
  obtain ⟨-, β, σ, b, -, c, -, sol⟩ := h28 G r j H P g gH
  obtain ⟨-, β', σ', b', a', c', -⟩ := h28 G r j H P _ (Ad_pow gH k)
  have s' : σ' i = i := P.indep.injective (LinearMap.ext fun Z => by
    obtain ⟨Z, rfl⟩ := β'.surjective Z
    rw [a', fix Z _ (b' Z)])
  obtain ⟨d, ρ, μ, v, ir, hv, p, n⟩ := (h23 G r j H P).2 i
  have line : ∀ x : G, Ad x (j H) = j H → _ := fun x h => peak_line p (commute_hermitianGenerator_of_ad_eq ρ h) (vec_ne ρ x hv.1)
  have := normal_component (G := G)
  obtain ⟨u, hu⟩ := peak_trace h14 (isHermitian_Hm _ _) p (commute_hermitianGenerator_of_ad_eq ρ gH) (vec_ne ρ g hv.1)
  have ir' : IrrOn (G0 G) ρ := (h29 G (G0 G) d ρ).1 (g * Exp (u • j H)) (@Subgroup.finiteIndex_of_finite_quotient _ _ _ finite_components)
    (sup_top top (by simpa using Exp_mem_component _)) ir (by rwa [tr, val_mul, rep_Exp, hermitianGenerator_smul])
  have t := h21 G r j H P d ρ
  have q := h17 _ _ _ _ _ _ _ _ _ t.1 hv
  have gt := ((t.2.2 μ v hv).2 ir').1
  obtain ⟨s, hs⟩ := hyp d ρ ir'
  obtain ⟨κ₀, k₀, e₀⟩ := line _ (Ad_pow gH k)
  obtain ⟨κ, k₁, e₁⟩ := lower ρ _ (c' d ρ i) (line _ (Ad_pow gH k))
  rw [s'] at e₁
  let O n := (ρ (g ^ k)).1 *ᵥ (P.e ρ n)ᴴ *ᵥ v = κ • (P.e ρ n)ᴴ *ᵥ v
  obtain ⟨Z, bZ, aZ⟩ := sol (fun n => if O n then 1 else 2) (funext fun n => by
    obtain ⟨x, x0, e⟩ := lower ρ g (c d ρ n) (line g gH)
    have : (ρ g).1 *ᵥ ((ρ (g ^ k)).1 *ᵥ (P.e ρ n)ᴴ *ᵥ v - κ • (P.e ρ n)ᴴ *ᵥ v) = x • ((ρ (g ^ k)).1 *ᵥ (P.e ρ (σ n))ᴴ *ᵥ v - κ • (P.e ρ (σ n))ᴴ *ᵥ v) := by
      rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← val_mul, ← pow_succ', pow_succ, val_mul, ← mulVec_mulVec, e, mulVec_smul, smul_sub, smul_comm κ]
    refine if_congr ⟨fun o => ?_, fun o => ?_⟩ rfl rfl
    · by_contra o'
      exact vec_ne ρ g (sub_ne_zero.2 o') (by rw [this, sub_eq_zero.2 o, smul_zero])
    · rw [sub_eq_zero.2 o, mulVec_zero] at this
      exact sub_eq_zero.1 ((smul_eq_zero.1 this.symm).resolve_left x0))
  have a1 : ∀ n, 1 ≤ P.a n Z := fun n => by rw [aZ]; split_ifs <;> norm_num
  have a0 : ∀ w : List (Fin P.l), 0 ≤ (w.map P.a).sum Z := fun w => by
    induction w with
    | nil => simp
    | cons n w h => have := a1 n; simp only [List.map_cons, List.sum_cons, LinearMap.add_apply]; linarith
  let ι : RealCoordinateSpace₂ 2 →ₗ[ℝ] RealCoordinateSpace₂ r := (LinearMap.proj 0).smulRight Z + (LinearMap.proj 1).smulRight W
  have i0 : ι ![1, 0] = Z := by simp [ι]
  have i1 : ι ![0, 1] = W := by simp [ι]
  have fx : ∀ x, Ad g (j (ι x)) = j (ι x) := fun x => by simp [ι, gW, b Z, bZ]
  have key : ∀ (ν : RealWeightSpace r) (κ : ℂ) x, κ ≠ 0 → x ≠ 0 → x ∈ sp (HermitianGenerator ρ ∘ j) ν →
      (∀ w : List (Fin P.l), (μ - (w.map P.a).sum) Z = ν Z → (ρ (g ^ k)).1 *ᵥ word (P.e ρ) v w = κ • word (P.e ρ) v w) → exp (ν W * I) = s := fun ν κ x k0 x0 m h => by
    have := shift h14 (toral_hermitianGenerator_comp ρ (j ∘ₗ ι) fun _ _ => P.reg.1.lie _ _) (M := (ρ (g ^ k)).1) (fun x => commute_hermitianGenerator_of_ad_eq ρ (Ad_pow (fx x) k)) (W := ![0, 1]) (s := s)
      (fun x => by simpa only [tr, val_mul, rep_Exp, Function.comp_apply, LinearMap.comp_apply, ι.map_add, i1] using hs _ (fx x)) (ν := ν ∘ₗ ι) k0
      (ne_bot_of_mem (mem_weightSpace_iff_mulVec.2 fun y => mem_weightSpace_iff_mulVec.1 m (ι y)) x0) fun y hy =>
        eig (fun w => mem_weightSpace_iff_mulVec.1 (q.1 w) Z) (fun w e => h w (ofReal_injective e)) (show y ∈ gen (P.e ρ) v from gt ▸ trivial) (i0 ▸ mem_weightSpace_iff_mulVec.1 hy ![1, 0])
    rwa [LinearMap.comp_apply, i1] at this
  have k1 := key μ κ₀ v k₀ hv.1 hv.2.1 fun w e => by
    rcases w with _ | ⟨n, w⟩
    · simpa [word] using e₀
    have := a1 n; have := a0 w
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.sub_apply] at e; linarith
  have k2 := key _ κ _ k₁ (mt (q.2.2.1 i).1 n) (q.1 [i]) fun w e => by
    have ai : P.a i Z = 1 := by rw [aZ]; exact ite_eq_left e₁
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, LinearMap.sub_apply, ai, sub_right_inj] at e
    rcases w with _ | ⟨n, _ | ⟨m, w⟩⟩
    · simp at e
    · have : O n := by by_contra o; simp [aZ, o] at e
      simpa only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using this
    have := a1 n; have := a1 m; have := a0 w
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply] at e; linarith
  rw [← k1] at k2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, LinearMap.sub_apply, ofReal_sub, sub_mul, Complex.exp_sub] at k2
  rw [div_eq_iff (exp_ne_zero _)] at k2
  exact (mul_eq_left₀ (exp_ne_zero _)).1 k2.symm
end GeneralLinearForms.Unique
