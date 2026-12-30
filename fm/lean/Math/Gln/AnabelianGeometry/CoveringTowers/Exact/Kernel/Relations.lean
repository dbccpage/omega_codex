import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Stable
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Constants

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Characters DualModule

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} (h : Setting ρ Φ) (O : OpenSubgroup Φ.group)
  {R : Submodule (ZMod p) (DualModule Φ × DualModule Φ)}
  (hR : ∀ e ∈ O, ∀ r ∈ R, (act e r.1, act e r.2) ∈ R)

local notation "Λ" => Iwasawa p (Layer Φ.kernel)

include h hR

theorem exists_scalar_equation {x y : Λ} {η : DualModule Φ} (hη : (x • η, y • η) ∉ R) :
    ∃ a b : Λ, (∀ r ∈ R, a • r.1 + b • r.2 = 0) ∧ ¬(p : Λ) ∣ x * a + y * b := by
  classical
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  obtain ⟨n, span⟩ := M.exists_mem_span_act h O
  obtain ⟨d, mem, hd⟩ := M.exists_not_dvd_mem_pow n
  obtain ⟨f, hf, le⟩ := R.exists_le_ker_of_notMem hη
  obtain ⟨u, hu⟩ := M.exists_duality_apply_eq (f ∘ₗ .inl _ _ _)
  obtain ⟨v, hv⟩ := M.exists_duality_apply_eq (f ∘ₗ .inr _ _ _)
  have sum (s t) : f (s, t) = M.duality s u + M.duality t v := by simp [hu, hv, ← map_add]
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual Λ M.complex.module, ¬(p : Λ) ∣ l (x • u + y • v) := by
    refine not_forall.1 fun H => hf ?_
    obtain ⟨w, hw⟩ := M.complex.exists_eq_smul_of_dvd H
    rw [sum, M.duality_smul, M.duality_smul, ← map_add, hw, Nat.cast_smul_eq_nsmul, M.duality_p_smul]
  refine ⟨d * l u, d * l v, fun r hr => M.duality_ext fun w => ?_, fun H =>
    (Iwasawa.prime_p p _).not_dvd_mul hd hl (H.trans (dvd_of_eq ?_))⟩
  · obtain ⟨b, hb, e⟩ := span d mem (l.smulRight w) {r.1, r.2}
    have : (b r.1, b r.2) ∈ R := Submodule.mem_span.1 hb
      (R.comap ((LinearMap.applyₗ r.1).prod (LinearMap.applyₗ r.2)))
      (Set.image_subset_iff.2 fun e he => hR e he.1 r hr)
    simpa [sum, e, M.duality_smul, smul_smul] using le this
  · simp only [map_add, map_smul, smul_eq_mul]
    ring

theorem finite_of_stable_relation (h₁ : ∃ η, (η, 0) ∉ R) (h₂ : ∀ c : ZMod p, ∃ η, (c • η, η) ∉ R) :
    {η | ∃ η', (η', η) ∈ R}.Finite := by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  refine (finite_of_stable h O (A := R.map (.snd _ _ _)) (fun top => ?_) ?_).subset
    fun η ⟨η', H⟩ => ⟨_, H, rfl⟩
  swap
  · rintro e he _ ⟨r, hr, rfl⟩
    exact ⟨_, hR e he r hr, rfl⟩
  obtain ⟨η, hη⟩ := h₁
  obtain ⟨a, b, hab, ha⟩ := exists_scalar_equation h O hR (x := 1) (y := 0) (η := η) (by simpa)
  rw [one_mul, zero_mul, add_zero] at ha
  have det {a' b' : Λ} (H : ∀ r ∈ R, a' • r.1 + b' • r.2 = 0) : (p : Λ) ∣ a' * b - b' * a :=
    M.dvd_of_forall_smul_eq_zero fun t => by
      obtain ⟨r, hr, rfl : r.2 = t⟩ := Submodule.eq_top_iff'.1 top t
      linear_combination (norm := module) a' • hab r hr - a • H r hr
  obtain ⟨c, u, hu⟩ := exists_constant_of_fixed h.liesOver M.complex O ha fun e he => det fun r hr => by
    simpa [act_smul] using congrArg (act e) (hab _ (hR _ (inv_mem he) r hr))
  obtain ⟨η, hη⟩ := h₂ (-c).toZMod
  obtain ⟨a', b', H, hn⟩ := exists_scalar_equation h O hR (x := algebraMap _ _ (-c)) (y := 1) (η := η)
    (by rwa [DualModule.algebraMap_smul, one_smul])
  obtain ⟨v, hv⟩ := det H
  exact (Iwasawa.prime_p p _).not_dvd_mul ha hn ⟨a' * u - v, by rw [map_neg]; linear_combination a' * hu - hv⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
