import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.DegreeTwoDerivation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
variable {K : Type} [Field K] {g : ℕ} {U : Submodule K (Fin g × Bool → K)}
  {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) →ₗ[K] (Fin g × Bool → K)}

theorem intersectionFormOnCoords_add_left (a b c : Fin g × Bool → K) : intersectionFormOnCoords (a + b) c = intersectionFormOnCoords a c + intersectionFormOnCoords b c := by
  rw [intersectionFormOnCoords_antisymm, intersectionFormOnCoords_add_right, intersectionFormOnCoords_antisymm c, intersectionFormOnCoords_antisymm c]; ring

theorem intersectionFormOnCoords_eq_zero_of_weight_one (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) (hK : of_Key n)
    (h0 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, n (pureTripleTensor a b c) = 0)
    (hS : ∀ a b, n (pureTripleTensor a a b + pureTripleTensor a b a + pureTripleTensor b a a) = 0)
    {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (h : τ ∈ pureTripleTensorSpan ⊤ U U ⊔ pureTripleTensorSpan U ⊤ U ⊔ pureTripleTensorSpan U U ⊤)
    (h1 : ∀ c, of_con (fun a b => τ a b c) = 0) (h2 : ∀ a, of_con (τ a) = 0) : ∀ ψ ∈ U, intersectionFormOnCoords (n τ) ψ = 0 := by
  have main : ∀ A ∈ pureTripleTensorSpan ⊤ U U, ∀ B ∈ pureTripleTensorSpan U ⊤ U, ∀ C ∈ pureTripleTensorSpan U U ⊤,
      (∀ c, of_con (fun a b => (A + B + C) a b c) = 0) → (∀ a, of_con ((A + B + C) a) = 0) →
      (∀ a, of_con (C a) = 0) → ∀ ψ ∈ U, intersectionFormOnCoords (n (A + B + C)) ψ = 0 := by
    intro A hA B hB C hC k1 k2 k3 ψ hψ
    rw [map_add, intersectionFormOnCoords_add_left, intersectionFormOnCoords_eq_zero_of_top_thd hU hK h0 hC k3 ψ hψ, add_zero]
    refine intersectionFormOnCoords_add_eq_zero_of_top_snd hU hK h0 hA hB (fun c => ?_) (fun a => ?_) ψ hψ
    · have := (of_con_add (fun a b => (A + B) a b c) fun a b => C a b c).symm.trans (k1 c)
      rwa [contraction_fst_snd_eq_zero_of_pureTripleTensorSpan hU hC, add_zero] at this
    · have := (of_con_add ((A + B) a) (C a)).symm.trans (k2 a)
      rw [k3, add_zero] at this
      have := (of_con_add (A a) (B a)).symm.trans this
      rwa [contraction_snd_thd_eq_zero_of_pureTripleTensorSpan hU hA, zero_add] at this
  obtain ⟨D, hD, C, hC, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 hD
  have hχ := contraction_last_two_mem hC
  by_cases hz : ∀ b, intersectionFormOnCoords (fun a => of_con (C a)) b = 0
  · exact main A hA B hB C hC h1 h2 (congrFun (intersectionFormOnCoords_nondegenerate hz))
  obtain ⟨b, hb⟩ := not_forall.1 hz
  generalize hx : (fun a => of_con (C a)) = x at hχ hb
  have e23 : ∀ a b c : Fin g × Bool → K, ∀ r, of_con (pureTripleTensor a b c r) = a r * intersectionFormOnCoords b c := fun a b c r => by
    rw [intersectionFormOnCoords, ← of_con_mul]; exact of_con_congr fun _ _ => mul_assoc _ _ _
  have e12 : ∀ a b c : Fin g × Bool → K, ∀ r, of_con (fun s t => pureTripleTensor a b c s t r) = c r * intersectionFormOnCoords a b := fun a b c r => by
    rw [intersectionFormOnCoords, ← of_con_mul]; exact of_con_congr fun _ _ => mul_comm _ _
  set k : K := -(intersectionFormOnCoords x b)⁻¹ with hk
  have e : A + k • pureTripleTensor b x x + (B + k • pureTripleTensor x b x) + (C + k • pureTripleTensor x x b) =
      A + B + C + k • (pureTripleTensor x x b + pureTripleTensor x b x + pureTripleTensor b x x) := by module
  have := main _ (Submodule.add_mem _ hA (Submodule.smul_mem _ k (pureTripleTensor_mem (a := b) trivial hχ hχ)))
    _ (Submodule.add_mem _ hB (Submodule.smul_mem _ k (pureTripleTensor_mem (b := b) hχ trivial hχ)))
    _ (Submodule.add_mem _ hC (Submodule.smul_mem _ k (pureTripleTensor_mem (c := b) hχ hχ trivial))) (fun c => ?_) (fun a => ?_)
    (fun a => ?_)
  · rwa [e, map_add, map_smul, hS, smul_zero, add_zero] at this
  · rw [e]
    refine (of_con_add _ _).trans ?_
    rw [h1, zero_add]
    refine (of_con_mul k _).trans (mul_eq_zero_of_right _ ((of_con_add _ _).trans ?_))
    rw [e12]
    refine (congrArg (· + _) (of_con_add _ _)).trans ?_
    rw [e12, e12, hU x hχ x hχ, intersectionFormOnCoords_antisymm b x]; ring
  · rw [e]
    refine (of_con_add _ _).trans ?_
    rw [h2, zero_add]
    refine (of_con_mul k _).trans (mul_eq_zero_of_right _ ((of_con_add _ _).trans ?_))
    rw [e23]
    refine (congrArg (· + _) (of_con_add _ _)).trans ?_
    rw [e23, e23, hU x hχ x hχ, intersectionFormOnCoords_antisymm b x]; ring
  · refine (of_con_add _ _).trans ?_
    refine (congrArg (_ + ·) (of_con_mul k _)).trans ?_
    rw [e23, congrFun hx a, hk]
    field_simp
    ring

end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
