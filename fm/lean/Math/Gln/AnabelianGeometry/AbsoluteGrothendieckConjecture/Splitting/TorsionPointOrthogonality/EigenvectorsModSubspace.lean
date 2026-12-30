import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Evaluation

namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open Matrix
variable {K : Type} [Field K]

theorem pt_fixed_mem {V : Type} [AddCommGroup V] [Module K V] (Θ : V →ₗ[K] V) (F : Submodule K V)
    (hF : ∀ v ∈ F, Θ v ∈ F) (x : V) (hx : Θ x = x)
    (hs : x ∈ F ⊔ Submodule.span K {y | ∃ w : K, w ≠ 1 ∧ Θ y - w • y ∈ F}) : x ∈ F := by
  let Q : Module.End K (V ⧸ F) := F.mapQ F Θ hF
  have h1 : F.mkQ x ∈ Q.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    show F.mkQ (Θ x) = _
    rw [hx]
  have h2 : F.mkQ x ∈ ⨆ w, ⨆ (_ : w ≠ 1), Q.eigenspace w := by
    have hle : F ⊔ Submodule.span K {y | ∃ w : K, w ≠ 1 ∧ Θ y - w • y ∈ F} ≤
        (⨆ w, ⨆ (_ : w ≠ 1), Q.eigenspace w).comap F.mkQ := by
      refine sup_le (fun v hv => ?_) (Submodule.span_le.2 ?_)
      · rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero F).2 hv]
        exact zero_mem _
      · rintro y ⟨w, hw, hy⟩
        refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ?_)
        rw [Module.End.mem_eigenspace_iff]
        show F.mkQ (Θ y) = _
        rw [← map_smul]
        exact (Submodule.Quotient.eq F).2 hy
    exact hle hs
  have h3 := (Submodule.disjoint_def.1 (Q.eigenspaces_iSupIndep 1)) _ h1 h2
  exact (Submodule.Quotient.mk_eq_zero F).1 h3

theorem pt_mem_of_rows {R : ℕ} (W : Submodule K (Fin R → K)) (v : Fin R → K)
    (hv : ∀ x : Fin R → K, (∀ z ∈ W, x ⬝ᵥ z = 0) → x ⬝ᵥ v = 0) : v ∈ W := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).1 fun φ hφ => ?_
  have e : ∀ z : Fin R → K, φ z = (fun r => φ (Pi.single r 1)) ⬝ᵥ z := fun z => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp [dotProduct, mul_comm]
  rw [e]
  exact hv _ fun z hz => by rw [← e]; exact (Submodule.mem_dualAnnihilator φ).1 hφ z hz

theorem pt_dual_vecs {R m : ℕ} (a : Fin m → Fin R → K) (ha : ∀ c : Fin m → K, ∑ i, c i • a i = 0 → c = 0) :
    ∃ u : Fin m → Fin R → K, ∀ i l, a l ⬝ᵥ u i = if l = i then 1 else 0 := by
  let L : (Fin m → K) →ₗ[K] (Fin R → K) := Fintype.linearCombination K a
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c hc => ha c hc)
  refine ⟨fun i r => g (Pi.single r 1) i, fun i l => ?_⟩
  have h1 : g (a l) = Pi.single l 1 := by
    have := LinearMap.congr_fun hg (Pi.single l 1)
    simpa [L] using this
  have h2 : g (a l) i = a l ⬝ᵥ fun r => g (Pi.single r 1) i := by
    conv_lhs => rw [pi_eq_sum_univ' (a l)]
    simp [dotProduct]
  rw [← h2, h1, Pi.single_apply]
  simp [eq_comm]

theorem pt_eig_vecs {R m : ℕ} (M : Matrix (Fin R) (Fin R) K) (W : Submodule K (Fin R → K)) (a : Fin m → Fin R → K)
    (k : Fin m → K) (I : Finset (Fin m)) (ha : ∀ c : Fin m → K, ∑ i, c i • a i = 0 → c = 0)
    (hk : ∀ i ∈ I, ∀ z, a i ⬝ᵥ (M *ᵥ z) = k i * (a i ⬝ᵥ z)) (hW : ∀ v, (∀ i ∈ I, a i ⬝ᵥ v = 0) → v ∈ W) :
    ∃ u : Fin m → Fin R → K, (∀ i ∈ I, M *ᵥ u i - k i • u i ∈ W) ∧
      ∀ v, v - ∑ i ∈ I, (a i ⬝ᵥ v) • u i ∈ W := by
  obtain ⟨u, hu⟩ := pt_dual_vecs a ha
  refine ⟨u, fun i _ => hW _ fun l hl => ?_, fun v => hW _ fun l hl => ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, hk l hl, hu, smul_eq_mul]
    split_ifs with e
    · rw [e, sub_self]
    · simp
  · rw [dotProduct_sub, dotProduct_sum]
    simp [dotProduct_smul, hu, hl]

theorem pt_mem_smul_top {O : Type} [CommRing O] {R : ℕ} (I : Ideal O) (v : Fin R → O) :
    v ∈ I • (⊤ : Submodule O (Fin R → O)) ↔ ∀ r, v r ∈ I := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv (fun a ha n _ r => I.mul_mem_right _ ha) fun x y hx hy r =>
      I.add_mem (hx r) (hy r)
  · intro hv
    rw [pi_eq_sum_univ' v]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem_smul (hv r) Submodule.mem_top

end AbsoluteGrothendieck.WeightTowerSplitting.Pt
