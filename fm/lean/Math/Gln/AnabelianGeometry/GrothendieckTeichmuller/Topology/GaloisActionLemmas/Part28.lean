import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem circleExp_inv_nat_pow_eq_one (N : ℕ) (h : 0 < N) : ex (1 / N) ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  field_simp

theorem rootOfUnity_pow_mul_pow₂ (N k : ℕ) (h : 0 < N) (z : ℂ) : (ex (1 / N) ^ k * z) ^ N = z ^ N := by
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, circleExp_inv_nat_pow_eq_one N h, one_pow, one_mul]

theorem exists_rotation_lift {S T T0 : Set ℂ} {b : ℂ} {N k : ℕ} {w : C(Lf T, Lf S)} {i : C(Lf T, Lf T0)}
    {R : C(Lf T0, Lf T0)} {o : Lf T0} (h : PowerCoverData S T T0 b N k w i R o) :
    ∃ Q : C(Lf T, Lf T), i.comp Q = R.comp i ∧ w.comp Q = w := by
  have hm : ∀ z : Lf T, ex (1 / N) ^ k * z.1 ∉ T := fun z hz => z.2 (by
    have e : ∀ y : ℂ, y ∈ T ↔ b + y ^ N ∈ S := fun y => by rw [h.hT]; rfl
    rw [e] at hz ⊢
    rwa [rootOfUnity_pow_mul_pow₂ N k h.pos] at hz)
  refine ⟨⟨fun z => ⟨ex (1 / N) ^ k * z.1, hm z⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩, ?_, ?_⟩
  · refine ContinuousMap.ext fun z => Subtype.ext ?_
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h.hi, h.hR, h.hi]
    rfl
  · refine ContinuousMap.ext fun z => Subtype.ext ?_
    rw [ContinuousMap.comp_apply, h.hw, h.hw]
    exact congrArg (b + ·) (rootOfUnity_pow_mul_pow₂ N k h.pos z.1)

theorem rotationImplication_holds : rotationImplication := by
  intro hF hP hA S T T0 b N w i o z γ hγ ⟨R0, h0⟩ v δ hδ
  obtain ⟨T', T0', w', i', o', hfin, hs, hk⟩ := hP S b N h0.fin h0.mem h0.pos
  obtain ⟨R', h'⟩ := hk 0
  obtain rfl : T' = T := h'.hT.trans h0.hT.symm
  obtain rfl : w' = w := ContinuousMap.ext fun y => Subtype.ext ((h'.hw y).trans (h0.hw y).symm)
  obtain ⟨v0, rfl⟩ := hs z
  obtain ⟨⟨η, hη, hη'⟩, δ0, hδ0, hα⟩ := hA S T' T0 b N w' i o v0 γ hγ ⟨R0, h0⟩
  obtain ⟨β, hβ, hβ'⟩ := (hF T0 T' i hfin h0.hi v0 v).1 (P.mul hδ (P.inv hδ0))
  refine ⟨profinitePathMap w' β, P.map w' hβ, ?_⟩
  intro k R h v' hv' α hαP hαi Γ _ _ _ _ ρ hΓ
  obtain ⟨Q, hQi, hQw⟩ := exists_rotation_lift h
  obtain ⟨v0', hv0', α0, hα0, hα0w, hα0i⟩ := hα k R h
  have inj : ∀ x y : Lf T', i y = R (i x) → y = Q x := fun x y e => Subtype.ext (by
    rw [← h.hi y, ← h.hi (Q x), e]
    exact congrArg Subtype.val (DFunLike.congr_fun hQi x).symm)
  obtain rfl := inj _ _ hv'
  obtain rfl := inj _ _ hv0'
  have key := (hF T0 T' i hfin h0.hi v (Q v)).2 Γ (ρ.comp (profinitePathMap w')) (fun c hc hc' => by
      obtain rfl : c = 0 := by
        by_contra hne
        exact hc' (h.hT0 ▸ ⟨hc, hne⟩)
      refine ⟨v0, η, hη, ?_⟩
      change ρ (profinitePathMap w' (cls η)) = 1
      rw [hη', map_pow, hΓ]) α hαP (profinitePathMap Q β * α0 * β⁻¹)
    (P.mul (P.mul (P.map Q hβ) hα0) (P.inv hβ)) (by
      rw [hαi, map_mul, map_mul, map_inv, ← profinitePathMap_comp, hQi, profinitePathMap_comp, hβ', hα0i, map_mul,
        map_inv]
      group)
  change ρ (profinitePathMap w' α) = ρ (profinitePathMap w' _) at key
  rw [key, map_mul (profinitePathMap w'), map_mul (profinitePathMap w'), map_inv (profinitePathMap w'), ← profinitePathMap_comp, hQw, hα0w]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
