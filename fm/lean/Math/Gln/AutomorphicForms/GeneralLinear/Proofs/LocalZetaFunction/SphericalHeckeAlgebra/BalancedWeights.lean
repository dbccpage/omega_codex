import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.WhittakerRays

variable {H : Type} [Group H] (K : Subgroup H)

def DoubleCosetSum₃ (t : H) (θ : H → ℂ) (g : H) : ℂ := ∑ᶠ h ∈ MulAction.orbit K (t : H ⧸ K), θ (g * h.out)
def IsLeftBalanced (t : H) (w : H →₀ ℂ) : Prop := (∀ x ∈ w.support, ∃ κ ∈ K, ∃ κ' ∈ K, x = κ * t * κ') ∧
  ∀ κ ∈ K, ∀ κ' ∈ K, (w.sum fun x c => if (κ * t * κ')⁻¹ * x ∈ K then c else 0) = 1
def IsRightBalanced (t : H) (w : H →₀ ℂ) : Prop := (∀ x ∈ w.support, ∃ κ ∈ K, ∃ κ' ∈ K, x = κ * t * κ') ∧
  ∀ κ ∈ K, ∀ κ' ∈ K, (w.sum fun x c => if x * (κ * t * κ')⁻¹ ∈ K then c else 0) = 1
def IsRightInvariant (θ : H → ℂ) : Prop := ∀ x ∈ K, ∀ g, θ (g * x) = θ g

variable {K}

theorem orb_iff (t : H) (h : H ⧸ K) : h ∈ MulAction.orbit K (t : H ⧸ K) ↔ ∃ κ ∈ K, h = ((κ * t : H) : H ⧸ K) := by
  constructor
  · rintro ⟨κ, rfl⟩; exact ⟨κ.1, κ.2, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩; exact ⟨⟨κ, hκ⟩, rfl⟩

theorem rightInvariant_apply_mul_out {θ : H → ℂ} (hθ : IsRightInvariant K θ) (g x : H) : θ (g * (QuotientGroup.mk x : H ⧸ K).out) = θ (g * x) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hh, ← mul_assoc, hθ _ h.2]

theorem lbA {t : H} {w : H →₀ ℂ} (h : IsLeftBalanced K t w) {θ : H → ℂ} (hθ : IsRightInvariant K θ) (g : H) : act w θ g = DoubleCosetSum₃ K t θ g := by
  have one : ∀ c ∈ MulAction.orbit K (t : H ⧸ K), (∑ x ∈ w.support, if (QuotientGroup.mk x : H ⧸ K) = c then w x else 0) = 1 := by
    intro c hc
    obtain ⟨κ, hκ, rfl⟩ := (orb_iff t c).1 hc
    have := h.2 κ hκ 1 K.one_mem
    rw [mul_one] at this
    rw [← this, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ((QuotientGroup.mk x : H ⧸ K) = ((κ * t : H) : H ⧸ K)) ↔ (κ * t)⁻¹ * x ∈ K := by rw [eq_comm, QuotientGroup.eq]
    simp only [e]
  have hf : (MulAction.orbit K (t : H ⧸ K)).Finite := by
    refine (w.support.image fun x => (QuotientGroup.mk x : H ⧸ K)).finite_toSet.subset fun c hc => ?_
    by_contra hn
    have := one c hc
    rw [Finset.sum_eq_zero] at this
    · exact zero_ne_one this
    · intro x hx
      rw [if_neg]
      rintro rfl
      exact hn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  unfold DoubleCosetSum₃
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  have hm : ∀ x ∈ w.support, (QuotientGroup.mk x : H ⧸ K) ∈ hf.toFinset := by
    intro x hx
    obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h.1 x hx
    rw [Set.Finite.mem_toFinset, orb_iff]
    exact ⟨κ, hκ, QuotientGroup.eq.2 (by simpa [mul_assoc] using K.inv_mem hκ')⟩
  calc act w θ g = ∑ x ∈ w.support, w x * θ (g * (QuotientGroup.mk x : H ⧸ K).out) := Finset.sum_congr rfl fun x _ => by rw [rightInvariant_apply_mul_out hθ]
    _ = ∑ c ∈ hf.toFinset, ∑ x ∈ w.support with (QuotientGroup.mk x : H ⧸ K) = c, w x * θ (g * (QuotientGroup.mk x : H ⧸ K).out) := (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ = ∑ c ∈ hf.toFinset, θ (g * c.out) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have e : ∀ x ∈ w.support.filter (fun x => (QuotientGroup.mk x : H ⧸ K) = c), w x * θ (g * (QuotientGroup.mk x : H ⧸ K).out) = w x * θ (g * c.out) := by
        intro x hx; rw [(Finset.mem_filter.1 hx).2]
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul, Finset.sum_filter, one c ((Set.Finite.mem_toFinset hf).1 hc), one_mul]

theorem sum_mapDomain_ite {f : H → H} (w : H →₀ ℂ) (P : H → Prop) : ((w.mapDomain f).sum fun x c => if P x then c else 0) = w.sum fun x c => if P (f x) then c else 0 :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

theorem act_mapDomain₃ {f : H → H} (w : H →₀ ℂ) (θ : H → ℂ) (g : H) : act (w.mapDomain f) θ g = w.sum fun x c => c * θ (g * f x) :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem exists_of_mem_support_mapDomain {f : H → H} {w : H →₀ ℂ} {x : H} (hx : x ∈ (w.mapDomain f).support) : ∃ y ∈ w.support, x = f y := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨y, hy, rfl⟩

theorem lb_aut (α : H →* H) (hα : ∀ x, α (α x) = x) (hK : ∀ x, x ∈ K ↔ α x ∈ K) {t : H} {w : H →₀ ℂ} (h : IsLeftBalanced K t w) : IsLeftBalanced K (α t) (w.mapDomain α) := by
  refine ⟨fun x hx => ?_, fun κ hκ κ' hκ' => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_support_mapDomain hx
    obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h.1 y hy
    exact ⟨α κ, (hK _).1 hκ, α κ', (hK _).1 hκ', by simp⟩
  · rw [sum_mapDomain_ite, ← h.2 (α κ) ((hK _).1 hκ) (α κ') ((hK _).1 hκ')]
    congr 1
    funext x c
    have : (κ * α t * κ')⁻¹ * α x = α ((α κ * t * α κ')⁻¹ * x) := by simp [hα]
    rw [this, ← hK]

theorem lb_inv {t : H} {w : H →₀ ℂ} (h : IsRightBalanced K t w) : IsLeftBalanced K t⁻¹ (w.mapDomain (·⁻¹)) := by
  refine ⟨fun x hx => ?_, fun κ hκ κ' hκ' => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_support_mapDomain hx
    obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h.1 y hy
    exact ⟨κ'⁻¹, K.inv_mem hκ', κ⁻¹, K.inv_mem hκ, by simp [mul_assoc]⟩
  · rw [sum_mapDomain_ite, ← h.2 κ'⁻¹ (K.inv_mem hκ') κ⁻¹ (K.inv_mem hκ)]
    congr 1
    funext x c
    have : (κ * t⁻¹ * κ')⁻¹ * x⁻¹ = (x * (κ'⁻¹ * t * κ⁻¹)⁻¹)⁻¹ := by simp [mul_assoc]
    rw [this, K.inv_mem_iff]

theorem lb_cen (z : H) (hz : ∀ x, z * x = x * z) {t : H} {w : H →₀ ℂ} (h : IsLeftBalanced K t w) : IsLeftBalanced K (z * t) (w.mapDomain (z * ·)) := by
  refine ⟨fun x hx => ?_, fun κ hκ κ' hκ' => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_support_mapDomain hx
    obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h.1 y hy
    exact ⟨κ, hκ, κ', hκ', by rw [← mul_assoc κ, ← hz κ]; simp only [mul_assoc]⟩
  · rw [sum_mapDomain_ite, ← h.2 κ hκ κ' hκ']
    congr 1
    funext x c
    have : (κ * (z * t) * κ')⁻¹ * (z * x) = (κ * t * κ')⁻¹ * x := by
      rw [← mul_assoc κ, ← hz κ, mul_assoc z, mul_assoc z, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [this]

theorem isLeftBalanced_of_doubleCoset_eq {t t' : H} {w : H →₀ ℂ} (h : IsLeftBalanced K t w) {κ₀ κ₁ : H} (h0 : κ₀ ∈ K) (h1 : κ₁ ∈ K) (e : t = κ₀ * t' * κ₁) : IsLeftBalanced K t' w := by
  refine ⟨fun x hx => ?_, fun κ hκ κ' hκ' => ?_⟩
  · obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h.1 x hx
    exact ⟨κ * κ₀, K.mul_mem hκ h0, κ₁ * κ', K.mul_mem h1 hκ', by rw [e]; group⟩
  · rw [← h.2 (κ * κ₀⁻¹) (K.mul_mem hκ (K.inv_mem h0)) (κ₁⁻¹ * κ') (K.mul_mem (K.inv_mem h1) hκ')]
    congr 1
    funext x c
    have : κ * κ₀⁻¹ * t * (κ₁⁻¹ * κ') = κ * t' * κ' := by rw [e]; group
    rw [this]

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
