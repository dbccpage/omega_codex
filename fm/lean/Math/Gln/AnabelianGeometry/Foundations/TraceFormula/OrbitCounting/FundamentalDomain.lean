import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.SubgroupIndex
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {A X : Type} [CommGroup A] [MulAction A X]

theorem stabilizer_subgroup_smul_eq (Γ : Subgroup A) (c : A) (r : X) : stabilizer Γ (c • r) = stabilizer Γ r := by
  ext γ
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Subgroup.smul_def, Subgroup.smul_def, smul_smul,
    mul_comm, mul_smul]
  exact (MulAction.injective c).eq_iff

theorem card_stabilizer_subgroup_eq_card_inf (Γ : Subgroup A) (r : X) :
    Nat.card (stabilizer Γ r) = Nat.card ↥(Γ ⊓ stabilizer A r) :=
  Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.1.2, mem_stabilizer_iff.2 (mem_stabilizer_iff.1 g.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, mem_stabilizer_iff.2 (mem_stabilizer_iff.1 y.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem relIndex_stabilizer_eq_ncard_orbit (U : Subgroup A) (r : X) :
    (stabilizer A r).relIndex U = (orbit U r).ncard := by
  rw [← MulAction.index_stabilizer]
  show ((stabilizer A r).subgroupOf U).index = _
  congr 1

theorem exists_finite_window_card_eq_index (U Γ : Subgroup A) (dg : A →* Multiplicative ℤ) (dX : X → ℤ) (a : A) (r : X)
    (t : ℤ) (hdX : ∀ c : A, dX (c • r) = dX r + (dg c).toAdd) (ha : 1 ≤ (dg a).toAdd)
    (hK : U ⊔ Γ ≤ dg.ker) (hidx : (Γ ⊔ stabilizer A r ⊔ Subgroup.zpowers a).index ≠ 0) :
    ∃ W : Finset X, (∀ x ∈ W, ∃ c : A, c • r = x) ∧
      (∀ x ∈ W, t ≤ dX x ∧ dX x < t + (dg a).toAdd) ∧
      (∀ x1 ∈ W, ∀ x2 ∈ W, ∀ γ : Γ, γ • x1 = x2 → x1 = x2) ∧
      (∀ c : A, t ≤ dX (c • r) → dX (c • r) < t + (dg a).toAdd → ∃ γ : Γ, γ • (c • r) ∈ W) ∧
      W.card = (Γ ⊔ stabilizer A r ⊔ Subgroup.zpowers a).index := by
  set m := (dg a).toAdd with hmd
  have hm : 0 < m := by omega
  set S := stabilizer A r with hSd
  set B1 := Γ ⊔ S ⊔ Subgroup.zpowers a with hB1
  haveI : B1.FiniteIndex := ⟨hidx⟩
  haveI := Fintype.ofFinite (A ⧸ B1)
  have hdg : ∀ (c : A) (k : ℤ), (dg (c * a ^ k)).toAdd = (dg c).toAdd + k * m := by
    intro c k
    rw [map_mul, toAdd_mul, map_zpow, toAdd_zpow, smul_eq_mul]
  let sh : A → A := fun c => c * a ^ (-((dX (c • r) - t) / m))
  have hsh : ∀ c, dX (sh c • r) = t + (dX (c • r) - t) % m := by
    intro c
    simp only [sh]
    rw [hdX, hdg, Int.emod_def, hdX c]
    ring
  have hwin : ∀ c, t ≤ dX (sh c • r) ∧ dX (sh c • r) < t + m := fun c => by
    rw [hsh]
    exact ⟨by linarith [Int.emod_nonneg (dX (c • r) - t) hm.ne'],
      by linarith [Int.emod_lt_of_pos (dX (c • r) - t) hm]⟩
  have hSB : S ≤ B1 := (le_sup_right : S ≤ Γ ⊔ S).trans le_sup_left
  have hΓB : Γ ≤ B1 := (le_sup_left : Γ ≤ Γ ⊔ S).trans le_sup_left
  have haB : ∀ k : ℤ, a ^ k ∈ B1 := fun k => (le_sup_right : Subgroup.zpowers a ≤ B1)
    (Subgroup.zpow_mem_zpowers a k)
  have hshB : ∀ c, (QuotientGroup.mk (sh c) : A ⧸ B1) = QuotientGroup.mk c := by
    intro c
    rw [QuotientGroup.eq]
    have : (sh c)⁻¹ * c = (a ^ (-((dX (c • r) - t) / m)))⁻¹ := by
      simp only [sh, mul_inv_rev, inv_mul_cancel_right]
    rw [this]
    exact B1.inv_mem (haB _)
  have sep : ∀ (c1 c2 : A) (γ : Γ), γ • (c1 • r) = c2 • r →
      (QuotientGroup.mk c1 : A ⧸ B1) = QuotientGroup.mk c2 := by
    intro c1 c2 γ h
    rw [Subgroup.smul_def] at h
    have hs : c2⁻¹ * (γ : A) * c1 ∈ S := by
      rw [hSd, mem_stabilizer_iff, mul_smul, mul_smul, h, inv_smul_smul]
    have h1 : ((c2⁻¹ * (γ : A) * c1 : A) : A ⧸ B1) = 1 := (QuotientGroup.eq_one_iff _).2 (hSB hs)
    have h2 : ((γ : A) : A ⧸ B1) = 1 := (QuotientGroup.eq_one_iff _).2 (hΓB γ.2)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h2, mul_one] at h1
    exact (inv_mul_eq_one.1 h1).symm
  have hinj : Function.Injective (fun q : A ⧸ B1 => sh q.out • r) := by
    intro q1 q2 h
    have := sep (sh q1.out) (sh q2.out) 1 (by rw [one_smul]; exact h)
    rwa [hshB, hshB, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  refine ⟨Finset.univ.image (fun q : A ⧸ B1 => sh q.out • r), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact hwin _
  · intro x1 h1 x2 h2 γ h
    obtain ⟨q1, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q2, -, rfl⟩ := Finset.mem_image.1 h2
    have := sep _ _ γ h
    rw [hshB, hshB, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    rw [this]
  · intro c hc1 hc2
    set c' := (QuotientGroup.mk c : A ⧸ B1).out with hc'd
    have hmem : c⁻¹ * c' ∈ B1 := by
      rw [← QuotientGroup.eq, hc'd, QuotientGroup.out_eq']
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 hmem
    obtain ⟨γ, hγ, s, hs, rfl⟩ := Subgroup.mem_sup.1 hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    set n := -((dX (c' • r) - t) / m) with hnd
    have hc' : c' = c * (γ * s * a ^ k) := by rw [hyz, mul_inv_cancel_left]
    have hx' : sh c' • r = (γ * a ^ (k + n)) • (c • r) := by
      have e : sh c' = (γ * a ^ (k + n) * c) * s := by
        show c' * a ^ n = _
        rw [hc', zpow_add]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      rw [e, mul_smul, (mem_stabilizer_iff.1 hs), mul_smul]
    have hγ1 : (dg γ).toAdd = 0 := by
      rw [MonoidHom.mem_ker.1 (hK (le_sup_right (a := U) hγ)), toAdd_one]
    have hd' : dX (sh c' • r) = dX (c • r) + (k + n) * m := by
      rw [hx', ← mul_smul, hdX, hdX c, map_mul, toAdd_mul, map_mul, toAdd_mul, hγ1, map_zpow,
        toAdd_zpow, smul_eq_mul]
      ring
    have he : k + n = 0 := by
      obtain ⟨w1, w2⟩ := hwin c'
      rw [hd'] at w1 w2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith
      · nlinarith
    refine ⟨⟨γ, hγ⟩, ?_⟩
    have : sh c' • r = γ • (c • r) := by rw [hx', he, zpow_zero, mul_one]
    rw [Subgroup.smul_def]
    show (γ : A) • (c • r) ∈ _
    rw [← this]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Subgroup.index_eq_card]

end
