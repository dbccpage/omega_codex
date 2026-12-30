import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.CochainHomotopy
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGalois.GaussianPrismHomotopy (sk pr)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {ε t : ℝ} (D : Dat X ε t) {n : ℕ}

def cnt {V : Type} (n : ℕ) (f : ℕ → V × Bool) : ℕ := ((Finset.range (n + 1)).filter fun k => (f k).2).card

theorem count_prism_face (g : ℕ → X.H) {i j : ℕ} (hi : i ≤ n) :
    cnt n (pr i (fun k => (g k, true)) (fun k => (g k, false)) ∘ sk j) = if j < i + 1 then i else i + 1 := by
  have h : ∀ k, (pr i (fun k => (g k, true)) (fun k => (g k, false)) k).2 = true ↔ k ≤ i := fun k => by
    unfold ArtinGalois.GaussianPrismHomotopy.pr
    split_ifs with hk <;> simp [hk]
  rw [cnt, show (Finset.range (n + 1)).filter (fun k => ((pr i (fun k => (g k, true)) (fun k => (g k, false)) ∘ sk j) k).2) =
    Finset.range (if j < i + 1 then i else i + 1) from ?_, Finset.card_range]
  ext k
  refine Finset.mem_filter.trans ?_
  rw [Finset.mem_range, Finset.mem_range, Function.comp_apply, h]
  unfold ArtinGalois.GaussianPrismHomotopy.sk
  split_ifs <;> omega

theorem cnt_pr' (g g' : ℕ → X.H) {i : ℕ} (hi : i < n) :
    cnt n (pr i (fun k => (g k, true)) (fun k => (g' k, false))) = i + 1 := by
  rw [cnt, show (Finset.range (n + 1)).filter (fun k => (pr i (fun k => (g k, true)) (fun k => (g' k, false)) k).2) =
    Finset.range (i + 1) from ?_, Finset.card_range]
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, ArtinGalois.GaussianPrismHomotopy.pr]
  split_ifs <;> simp <;> omega

theorem Dat.Psi_zero (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (g : ℕ → X.H) (hg : ∀ k ≤ n, g k ∈ X.cone) :
    D.Phi F a 0 g = X.straightSimplexDeRhamMap (D.eta F) a (fun k => g k.val) := by
  obtain ⟨S, hS⟩ := D.fits a ((Set.finite_range fun k : Fin (n + 1) => g k.val).isCompact_convexHull ℝ)
    (convexHull_min (Set.range_subset_iff.2 fun k => hg k.val (by omega)) (ArtinGaloisProofs.CapProductCycle.cone_convex X))
  rw [D.dRv_eta a F (fun k => hg k.val (by omega)) hS subset_rfl, Dat.Phi, if_pos (Nat.zero_le n), Nat.sub_zero]
  have e : (fun k : Fin (n + 1) => g (0 + k.val)) = fun k => g k.val := by simp
  rw [D.Psi_fin F a 0 n g hS (by rw [e]), e]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext k
  simp only [Dat.mix, Nat.not_lt_zero, if_false, Nat.sub_zero]
  congr 3
  apply Fin.ext
  simp only [cl]
  omega

theorem Dat.homotopy {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (a : FiniteAdelicGeneralLinear₂ K N) (g : ℕ → X.H)
    (hg : ∀ k ≤ n, g k ∈ X.cone) :
    X.straightSimplexDeRhamMap (D.eta F) a (fun k => g k.val) - F a (fun k => g k.val) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • D.B F a (g ∘ sk k) := by
  funext d
  let T : (ℕ → X.H × Bool) → ℂ := fun f => D.Phi F a (cnt n f) (fun k => (f k).1) d
  have hT : ∀ f f' : ℕ → X.H × Bool, (∀ k ≤ n, f k = f' k) → T f = T f' := fun f f' h => by
    have hc : cnt n f = cnt n f' := congrArg Finset.card (Finset.filter_congr fun k hk => by
      rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))])
    simp only [T, hc]
    rw [D.Phi_congr F a _ fun k hk => congrArg Prod.fst (h k hk)]
  have hP := ArtinGalois.GaussianPrismHomotopy.prism_holds (X.H × Bool) n T hT (fun k => (g k, true)) (fun k => (g k, false))
  have hL : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 2),
      (-1 : ℂ) ^ (i + j) * T (pr i (fun k => (g k, true)) (fun k => (g k, false)) ∘ sk j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hc := congrFun (D.mixedCochain_cocycle_identity hF a (b := i + 1) (by omega) (by omega) (pr i g g) fun k hk => by
      rw [prism_apply_self]; exact hg _ (by split_ifs <;> omega)) d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    simp only [pow_add, mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc)
    simp only [T, count_prism_face g (Nat.lt_succ_iff.1 hi), Nat.add_sub_cancel]
    congr 2
    funext k
    simp only [Function.comp, ArtinGalois.GaussianPrismHomotopy.pr]
    split_ifs <;> rfl
  rw [hL] at hP
  have hy : T (fun k => (g k, false)) = X.straightSimplexDeRhamMap (D.eta F) a (fun k => g k.val) d := by
    simp only [T, cnt]
    simp [D.Psi_zero F a g hg]
  have hx : T (fun k => (g k, true)) = F a (fun k => g k.val) d := by
    simp only [T, cnt]
    simp [Dat.Phi]
  have hR : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range n, (-1 : ℂ) ^ (k + i) *
      T (pr i ((fun k => (g k, true)) ∘ sk k) ((fun k => (g k, false)) ∘ sk k)) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • D.B F a (g ∘ sk k)) d := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Dat.B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [pow_add, mul_assoc]
    congr 2
    simp only [T]
    rw [show cnt n (pr i ((fun k => (g k, true)) ∘ sk k) ((fun k => (g k, false)) ∘ sk k)) = i + 1 from
      cnt_pr' (g ∘ sk k) (g ∘ sk k) hi]
    refine congrFun (congrArg (D.Phi F a _) (funext fun l => ?_)) d
    simp only [Function.comp, ArtinGalois.GaussianPrismHomotopy.pr]
    split_ifs <;> rfl
  rw [hy, hx, hR] at hP
  rw [Pi.sub_apply]
  exact sub_eq_zero.1 hP.symm

theorem Dat.Phi_act {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N}
    (hu : u ∈ X.U) (b : ℕ) (g : ℕ → X.H) (hg : ∀ k ≤ n, g k ∈ X.cone) :
    D.Phi F (iK K N γ * a * u) b (fun k => X.act γ (g k)) = X.ρ true γ *ᵥ D.Phi F a b g := by
  unfold Dat.Phi
  split_ifs with hb
  · have hy : ∀ k : Fin (n - b + 1), g (b + k.val) ∈ X.cone := fun k => hg _ (by omega)
    obtain ⟨S, hS⟩ := D.fits a ((Set.finite_range _).isCompact_convexHull ℝ)
      (convexHull_min (Set.range_subset_iff.2 hy) (ArtinGaloisProofs.CapProductCycle.cone_convex X))
    unfold Dat.Psi
    rw [← finsum_comp_equiv (shiftTuple γ (n - b))]
    have hm : ∀ i : Fin (n - b + 1) → PartitionOfUnityIndex K N,
        (F (iK K N γ * a * u) fun k => D.mix (iK K N γ * a * u) b (fun k => X.act γ (g k)) (shiftTuple γ (n - b) i) k.val) =
          X.ρ true γ *ᵥ F a fun k => D.mix a b g i k.val := fun i => by
      rw [← hF.eqv γ a u hu _ fun k => by unfold Dat.mix; split_ifs; exacts [hg _ (by omega), D.P.pcone _ a]]
      congr 1
      funext k
      unfold Dat.mix
      split_ifs
      · rfl
      · exact D.P.center_equivariant γ a u hu _
    simp only [hm, D.J_act γ a hu _ hy, ← Matrix.mulVec_smul]
    refine (((X.ρ true γ).mulVecLin.toAddMonoidHom).map_finsum ?_).symm
    refine (Set.Finite.pi (t := fun _ => (S : Set (PartitionOfUnityIndex K N))) fun _ => S.finite_toSet).subset fun i hi => ?_
    exact Set.mem_univ_pi.2 fun k => D.J_mem hS subset_rfl (left_ne_zero_of_smul hi) k
  · exact hF.eqv γ a u hu _ fun k => hg _ (by omega)

theorem Dat.B_act {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N}
    (hu : u ∈ X.U) (g : ℕ → X.H) (hg : ∀ k < n, g k ∈ X.cone) :
    D.B F (iK K N γ * a * u) (fun k => X.act γ (g k)) = X.ρ true γ *ᵥ D.B F a g := by
  unfold Dat.B
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Matrix.mulVec_smul, ← D.Phi_act hF γ a hu (i + 1) (pr i g g) fun k hk => by
    rw [prism_apply_self]; exact hg _ (by split_ifs <;> omega)]
  congr 2
  funext k
  rw [prism_apply_self, prism_apply_self]

theorem Dat.B_zero (hS : X.Std) (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) {c θ : ℝ} (hc : 0 < c)
    (hθ : (1 + t) * (1 + ε) / (1 - ε) * θ ≤ 1) {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (a : FiniteAdelicGeneralLinear₂ K N)
    (g : ℕ → X.H) (hg : ∀ k < n, g k ∈ X.cone) {v : Fin N → K} (hv : v ≠ 0) (hlat : Setup.InLat a v)
    (hlen : ∀ y ∈ convexHull ℝ (Set.range fun k : Fin n => g k.val), X.scaleFreeLength (y, QuotientGroup.mk a) v < θ * c) :
    D.B F a g = 0 := by
  set C := convexHull ℝ (Set.range fun k : Fin n => g k.val) with hC
  have hCc : C ⊆ X.cone := convexHull_min (Set.range_subset_iff.2 fun k => hg k.val k.isLt) (ArtinGaloisProofs.CapProductCycle.cone_convex X)
  have hlo : (1 - ε : ℝ) ≤ 1 := by linarith
  have hhi : (1 : ℝ) ≤ (1 + ε) * (1 + t) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hp : ∀ k ≤ n, pr i g g k ∈ C := fun k hk => by
    rw [prism_apply_self]
    exact subset_convexHull ℝ _ ⟨⟨if k ≤ i then k else k - 1, by split_ifs <;> omega⟩, rfl⟩
  have key : ∀ w : Fin (n + 1) → X.H, (∀ k, w k ∈ X.cone) →
      (∀ k, w k ∈ LoewnerNeighbourhood X (1 - ε) ((1 + ε) * (1 + t)) C) → F a w = 0 := fun w hw hwH => by
    refine hF.rel a w hw fun y hy => ?_
    obtain ⟨x, hx, hn⟩ := convexHull_min (Set.range_subset_iff.2 hwH) (convex_loewnerNeighbourhood X (convex_convexHull ℝ _)) hy
    refine ArtinGaloisProofs.CapProductCycle.short_of X hS hv hlat ?_
    refine lt_of_le_of_lt (scaleFreeLength_nr X (by linarith) (by linarith) (hCc hx) hn _ v) ?_
    have h0 : 0 < (1 + ε) * (1 + t) / (1 - ε) := div_pos (by linarith) (by linarith)
    refine lt_of_lt_of_le ((mul_lt_mul_iff_right₀ h0).2 (hlen x hx)) ?_
    rw [← mul_assoc, show (1 + ε) * (1 + t) = (1 + t) * (1 + ε) by ring]
    exact mul_le_of_le_one_left hc.le hθ
  rw [show D.Phi F a (i + 1) (pr i g g) = 0 from ?_, smul_zero]
  rw [Dat.Phi, if_pos (by omega)]
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  by_cases hJ : D.J a (fun k : Fin (n - (i + 1) + 1) => pr i g g (i + 1 + k.val)) j = 0
  · rw [hJ, zero_smul]
  obtain ⟨x, hx, hne⟩ := D.exists_mem_convexHull_ne_zero_of_J_ne_zero a hJ
  have hxC : x ∈ C :=
    convexHull_min (Set.range_subset_iff.2 fun k => hp _ (by omega)) (convex_convexHull ℝ _) hx
  rw [key _ (fun k => ?_) fun k => ?_, smul_zero]
  · unfold Dat.mix
    split_ifs
    exacts [hCc (hp _ (by omega)), D.P.pcone _ a]
  · unfold Dat.mix
    split_ifs
    · exact ⟨_, hp _ (by omega), nr_self X hlo hhi (hCc (hp _ (by omega)))⟩
    · exact ⟨x, hxC, (D.deep a (hCc hxC) hne _).1⟩

end ArtinGaloisProofs.RelativeWhitneyForms
