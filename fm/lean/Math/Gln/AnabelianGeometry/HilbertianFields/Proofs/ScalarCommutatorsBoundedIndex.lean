import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.JointEigenvectors₃

theorem linearIndependent_joint_eigenvectors {k ι J W : Type} [Field k] [AddCommGroup W] [Module k W] (T : J → W →ₗ[k] W) (v : ι → W) (μ : ι → J → k)
    (hv : ∀ i, v i ≠ 0) (he : ∀ i j, T j (v i) = μ i j • v i) (hμ : Function.Injective μ) : LinearIndependent k v := by
  classical
  refine linearIndependent_iff'.2 fun s => ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    rw [Finset.sum_insert ha] at hg
    have h1 : ∀ i ∈ s, g i = 0 := fun i hi => by
      have ne : μ i ≠ μ a := fun h => ha (hμ h ▸ hi)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
      have e1 := congrArg (T j) hg
      have e2 := congrArg (fun x => μ a j • x) hg
      simp only [map_add, map_sum, map_smul, he, map_zero, smul_add, Finset.smul_sum, smul_zero, smul_smul] at e1 e2
      have e3 : ∑ i ∈ s, (g i * (μ i j - μ a j)) • v i = 0 := by
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
        rw [eq_neg_of_add_eq_zero_right e1, sub_eq_zero, mul_comm (g a), ← eq_neg_of_add_eq_zero_right e2]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      exact (mul_eq_zero.1 (ih (fun i => g i * (μ i j - μ a j)) e3 i hi)).resolve_right (sub_ne_zero.2 hj)
    rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_smul], add_zero] at hg
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (smul_eq_zero.1 hg).resolve_right (hv _)
    · exact h1 i hi

end HilbertianFields.HilbertianProofs.JointEigenvectors₃

theorem HilbertianFields.HilbertianProofs.scalar_commutators_bounded_index : HilbertianFields.ScalarCommutatorsBoundedIndex := by
  classical
  intro k G V _ _ _ _ _ _ ρ A hA inj sc
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨⊤, inferInstance, by rw [Subgroup.index_top]; exact Nat.factorial_pos _, le_top, fun g _ y _ => inj ?_⟩
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  have cen : ∀ z, HilbertianFields.ActsByScalar₅ ρ z → ∀ g, g * z = z * g := by
    rintro z ⟨c, hc⟩ g
    refine inj (LinearMap.ext fun v => ?_)
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc, hc, map_smul]
  let C : Subgroup G := Subgroup.centralizer (A : Set G)
  let π : G →* G ⧸ C := QuotientGroup.mk' C
  let H : Subgroup (G ⧸ C) := A.map π
  have hH : H.Normal := hA.map π (QuotientGroup.mk'_surjective C)
  let ψ : G →* MulAut H := (MulAut.conjNormal : G ⧸ C →* MulAut H).comp π
  have eqv : ∀ a a' : G, π a = π a' ↔ ∀ b ∈ A, b * (a⁻¹ * a') = a⁻¹ * a' * b := fun a a' =>
    QuotientGroup.eq.trans Subgroup.mem_centralizer_iff
  have mem : ∀ g, g ∈ ψ.ker ↔ ∀ y ∈ A, π (g * y * g⁻¹) = π y := fun g => by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h y hy
      have := congrArg (fun e : MulAut H => (e ⟨π y, y, hy, rfl⟩ : G ⧸ C)) h
      rw [map_mul, map_mul, map_inv]
      exact this
    · intro h
      refine MulEquiv.ext ?_
      rintro ⟨_, y, hy, rfl⟩
      have := h y hy
      rw [map_mul, map_mul, map_inv] at this
      exact Subtype.ext this
  have card : Nat.card H ≤ Module.finrank k V ^ 2 := by
    choose r hr hπ using fun h : H => Subgroup.mem_map.1 h.2
    choose μ hμ using fun (h : H) (b : A) => sc b b.2 (r h) (hr h)
    have li : LinearIndependent k fun h : H => ρ (r h) := by
      refine HilbertianFields.HilbertianProofs.JointEigenvectors₃.linearIndependent_joint_eigenvectors (fun b : A => (LinearMap.mulLeft k (ρ b)).comp (LinearMap.mulRight k (ρ (b : G)⁻¹))) _ μ
        (fun h => ((Group.isUnit (r h)).map ρ).ne_zero) (fun h b => LinearMap.ext fun v => ?_) fun h h' e => ?_
      · change (ρ b * (ρ (r h) * ρ (b : G)⁻¹)) v = μ h b • ρ (r h) v
        rw [← hμ, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul]
        congr 2
        group
      · refine Subtype.ext ?_
        rw [← hπ h, ← hπ h', eqv]
        intro b hb
        have t : b⁻¹ * r h * b⁻¹⁻¹ * (r h)⁻¹ = b⁻¹ * r h' * b⁻¹⁻¹ * (r h')⁻¹ :=
          inj (LinearMap.ext fun v => (hμ h ⟨b⁻¹, A.inv_mem hb⟩ v).trans (by rw [e]; exact (hμ h' ⟨b⁻¹, A.inv_mem hb⟩ v).symm))
        calc b * ((r h)⁻¹ * r h') = (r h)⁻¹ * b * (b⁻¹ * r h * b⁻¹⁻¹ * (r h)⁻¹) * r h' := by group
          _ = (r h)⁻¹ * r h' * b := by rw [t]; group
    have := Fintype.ofFinite H
    have t := li.fintype_card_le_finrank
    rwa [Module.finrank_linearMap, ← sq, ← Nat.card_eq_fintype_card] at t
  refine ⟨ψ.ker, inferInstance, ?_, fun g hg => (mem g).2 fun y hy => ?_, fun g hg y hy => ?_⟩
  · rw [Subgroup.index_ker]
    refine le_trans ?_ (Nat.factorial_le card)
    rw [← Nat.card_perm]
    exact Nat.card_le_card_of_injective (fun e : ψ.range => (e.1.toEquiv : Equiv.Perm H))
      fun e e' h => Subtype.ext (MulEquiv.toEquiv_injective h)
  · rw [eqv]
    intro b _
    have t : (g * y * g⁻¹)⁻¹ * y = g * y⁻¹ * g⁻¹ * y⁻¹⁻¹ := by group
    rw [t]
    exact cen _ (sc g hg _ (A.inv_mem hy)) b
  · have t := (eqv _ _).1 ((mem g).1 hg y hy).symm y hy
    calc g * y * g⁻¹ * y = y * (y⁻¹ * (g * y * g⁻¹) * y) := by group
      _ = y * (g * y * g⁻¹) := by rw [← t]; group
