import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

variable (𝔒 : Type) [CommRing 𝔒]

theorem G_reg [IsDomain 𝔒] (N : ModuleCat.{0} (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] :
    IsSMulRegular ((TailFunctor 𝔒).obj N) (DiscRing₂.γ 𝔒) ∧
      ∀ c ≠ (0 : 𝔒), IsSMulRegular ((TailFunctor 𝔒).obj N) (MvPowerSeries.C c : DiscRing₂ 𝔒) := by
  have τinj : ∀ (i j : ℕ) (hij : i ≤ j) (x : C 𝔒 N i), τ 𝔒 N i j hij x = 0 → x = 0 := by
    intro i j hij x hx
    refine Subtype.ext (funext fun b => ?_)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    have h1 := τ_mk hij x b hm.symm
    rw [hx] at h1
    have h2 : DiscRing₂.s 𝔒 ^ (j - i) • m ∈ J 𝔒 j b • (⊤ : Submodule (DiscRing₂ 𝔒) N) :=
      (Submodule.Quotient.mk_eq_zero _).1 h1.symm
    show x.1 b = 0
    rw [← hm, Submodule.Quotient.mk_eq_zero]
    refine flat_colon (DiscRing₂.s 𝔒 ^ (j - i)) (fun y hy => ?_) (fun y hy => ?_) h2
    · have := s_pow_mul_mem (k := j - i) hy
      rwa [Nat.add_sub_cancel' hij] at this
    · refine of_s_pow_mul_mem (k := j - i) ?_
      rwa [Nat.add_sub_cancel' hij]
  have key : ∀ r : DiscRing₂ 𝔒, (∀ (a : ℕ) (x : C 𝔒 N a), r • x = 0 → x = 0) →
      IsSMulRegular (TailModule 𝔒 N) r := by
    intro r hr
    have h0 : ∀ z : TailModule 𝔒 N, r • z = 0 → z = 0 := by
      intro z hz
      obtain ⟨a, x, rfl⟩ := exists_toDirectLimit_eq z
      rw [← map_smul] at hz
      obtain ⟨j, hj, hj'⟩ := exists_transition_eq_zero_of_toDirectLimit_eq_zero hz
      rw [hr a x (τinj a j hj _ hj'), map_zero]
    intro z w h
    have h' : r • z = r • w := h
    exact sub_eq_zero.1 (h0 (z - w) (by rw [smul_sub, h', sub_self]))
  refine ⟨key _ fun a x hx => ?_, fun c hc => key _ fun a x hx => ?_⟩
  · refine Subtype.ext (funext fun b => ?_)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
    have h1 : DiscRing₂.γ 𝔒 • x.1 (b + 1) = 0 := congrFun (congrArg Subtype.val hx) (b + 1)
    rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
    show x.1 b = 0
    rw [C_mk_of_le x (Nat.le_succ b) hm.symm, Submodule.Quotient.mk_eq_zero]
    exact flat_colon (DiscRing₂.γ 𝔒) (fun y hy => γ_mul_mem hy) (fun y hy => of_γ_mul_mem hy) h1
  · refine Subtype.ext (funext fun b => ?_)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    have h1 : (MvPowerSeries.C c : DiscRing₂ 𝔒) • x.1 b = 0 := congrFun (congrArg Subtype.val hx) b
    rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
    show x.1 b = 0
    rw [← hm, Submodule.Quotient.mk_eq_zero]
    exact flat_colon (MvPowerSeries.C c : DiscRing₂ 𝔒) (fun y hy => Ideal.mul_mem_left _ _ hy)
      (fun y hy => of_C_mul_mem hc hy) h1

theorem G_div (N : ModuleCat.{0} (DiscRing₂ 𝔒)) (v : (TailFunctor 𝔒).obj N) : ∃ w, DiscRing₂.s 𝔒 • w = v := by
  change TailModule 𝔒 N at v
  show ∃ w : TailModule 𝔒 N, DiscRing₂.s 𝔒 • w = v
  obtain ⟨a, u, rfl⟩ := exists_toDirectLimit_eq v
  let φ : ∀ b, Q 𝔒 (a + 1) b N →ₗ[DiscRing₂ 𝔒] Q 𝔒 a b N := fun b =>
    Submodule.mapQ _ _ LinearMap.id (fun _ hm => mem_smul_of_le (J_mono (Nat.le_succ a) le_rfl) hm)
  have φ_mk : ∀ b (m : N), φ b (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := fun _ _ => rfl
  obtain ⟨x, hx, hφ⟩ := lift_seq (fun b => ⇑(πQ 𝔒 N (a + 1) b)) (fun b => ⇑(φ b)) u.1
    ⟨0, (Q_zero (u.1 0)).symm ▸ map_zero (φ 0)⟩ (fun b x hx => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨m', hm'⟩ := Submodule.Quotient.mk_surjective _ (u.1 (b + 1))
      have hb : φ b (Submodule.Quotient.mk m) = u.1 b := hx
      rw [φ_mk, C_mk_of_le u (Nat.le_succ b) hm'.symm, Submodule.Quotient.eq] at hb
      obtain ⟨p, q, hpq⟩ := mem_J_smul_iff.1 hb
      refine ⟨Submodule.Quotient.mk (m' + DiscRing₂.s 𝔒 ^ a • p), ?_, ?_⟩
      · show πQ 𝔒 N (a + 1) b _ = _
        rw [πQ_mk, Submodule.Quotient.eq]
        have e : m' + DiscRing₂.s 𝔒 ^ a • p - m = -(DiscRing₂.γ 𝔒 ^ b • q) := by
          rw [eq_neg_iff_add_eq_zero,
            show m' + DiscRing₂.s 𝔒 ^ a • p - m + DiscRing₂.γ 𝔒 ^ b • q =
              m' - m + (DiscRing₂.s 𝔒 ^ a • p + DiscRing₂.γ 𝔒 ^ b • q) by abel, hpq]
          abel
        rw [e]
        exact neg_mem (mem_smul_of_mem (γ_pow_mem (a + 1) b) q)
      · show φ (b + 1) _ = _
        rw [φ_mk, ← hm', Submodule.Quotient.eq, add_sub_cancel_left]
        exact mem_smul_of_mem (s_pow_mem a (b + 1)) p)
  let y : C 𝔒 N (a + 1) := ⟨x, hx⟩
  refine ⟨ofG 𝔒 N (a + 1) y, ?_⟩
  rw [← map_smul, ← toDirectLimit_transition (Nat.le_succ a) u]
  refine congrArg _ (Subtype.ext (funext fun b => ?_))
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (u.1 b)
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x b)
  have hb : φ b (x b) = u.1 b := hφ b
  rw [← hw, φ_mk, ← hm, Submodule.Quotient.eq] at hb
  rw [τ_mk (Nat.le_succ a) u b hm.symm]
  show DiscRing₂.s 𝔒 • x b = _
  rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Nat.succ_sub (le_refl a),
    Nat.sub_self, pow_one, ← smul_sub]
  refine smul_mem_of_mul_mem (DiscRing₂.s 𝔒) (fun z hz => ?_) hb
  simpa using s_pow_mul_mem (k := 1) hz

end ArtinAllFieldsProofs.AdicTailFunctor
