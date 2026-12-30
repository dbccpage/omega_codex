import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafData.RelationVectors

namespace AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem st_cl_mono {K K' ε ε' : ℝ} {f0 f1 : PS m CC} (hc : HasNearComponents β β1 r K ε f0 f1) (hK : K ≤ K') (hε : ε ≤ ε') :
    HasNearComponents β β1 r K' ε' f0 f1 := by
  obtain ⟨T, g, g', a1, a2, a3⟩ := hc
  exact ⟨T, g, g', a1, a2, fun a ha => ⟨gaussLe_mono (a3 a ha).1 hK, gaussLe_mono (a3 a ha).2 hε⟩⟩

theorem st_cl_fam (hr : ∀ i, 0 ≤ r i) {ι : Type} (S : Finset ι) (a : ι → Fin (m + 1) → Fin h → ℤ_[p])
    (g g' : ι → PS m CC) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hb : ∀ x ∈ S, HasGaussNormLe r (g x) K ∧ HasGaussNormLe r (g' x - g x) ε) :
    HasNearComponents β β1 r K ε (∑ x ∈ S, br β (a x) * g x) (∑ x ∈ S, br β1 (a x) * g' x) := by
  classical
  have e : ∀ (γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (u : ι → PS m CC), ∑ x ∈ S, br γ (a x) * u x =
      ∑ b ∈ S.image a, br γ b * ∑ x ∈ S.filter (fun x => a x = b), u x := fun γ u => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem a hx)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  refine ⟨S.image a, fun b => ∑ x ∈ S.filter (fun x => a x = b), g x, fun b => ∑ x ∈ S.filter (fun x => a x = b), g' x,
    e β g, e β1 g', fun b _ => ⟨gaussLe_sum hr _ _ hK fun x hx => (hb x (Finset.mem_filter.1 hx).1).1, ?_⟩⟩
  rw [← Finset.sum_sub_distrib]
  exact gaussLe_sum hr _ _ hε fun x hx => (hb x (Finset.mem_filter.1 hx).1).2

theorem st_cl_mul (hr : ∀ i, 0 ≤ r i) (ha : ∀ i a b, β i (a + b) = β i a + β i b)
    (ha1 : ∀ i a b, β1 i (a + b) = β1 i a + β1 i b) {K K' ε : ℝ} {f0 f1 f0' f1' : PS m CC} (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : HasNearComponents β β1 r K ε f0 f1) (hc' : HasNearComponents β β1 r K' ε f0' f1') :
    HasNearComponents β β1 r (K * K') (ε * (K + K' + 1)) (f0 * f0') (f1 * f1') := by
  obtain ⟨T, g, g', rfl, rfl, a3⟩ := hc
  obtain ⟨T', u, u', rfl, rfl, b3⟩ := hc'
  have e : ∀ (γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC), (∀ i a b, γ i (a + b) = γ i a + γ i b) →
      ∀ v v' : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC, (∑ a ∈ T, br γ a * v a) * ∑ a ∈ T', br γ a * v' a =
      ∑ x ∈ T ×ˢ T', br γ (x.1 + x.2) * (v x.1 * v' x.2) := fun γ hγ v v' => by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : br γ (a + b) = br γ a * br γ b := by
      rw [expSeries_mul_expSeries]
      exact congrArg ex (funext fun i => hγ i _ _)
    rw [this]; ring
  rw [e β ha, e β1 ha1]
  refine st_cl_fam hr _ _ _ _ (mul_nonneg hK hK') (by positivity) fun x hx => ?_
  have c1 := a3 _ (Finset.mem_product.1 hx).1
  have c2 := b3 _ (Finset.mem_product.1 hx).2
  refine ⟨gaussLe_mul hr c1.1 c2.1, ?_⟩
  have e2 : g' x.1 * u' x.2 - g x.1 * u x.2 =
      (g' x.1 - g x.1) * (u' x.2 - u x.2) + (g' x.1 - g x.1) * u x.2 + g x.1 * (u' x.2 - u x.2) := by ring
  rw [e2]
  refine gaussLe_mono (gaussLe_add hr (gaussLe_add hr (gaussLe_mul hr c1.2 c2.2) (gaussLe_mul hr c1.2 c2.1))
    (gaussLe_mul hr c1.1 c2.2)) (max_le (max_le ?_ ?_) ?_) <;> nlinarith [mul_nonneg hε hK, mul_nonneg hε hK']

def isContinuousInForm (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (F : (Fin (m + 1) → (Fin h → ℤ_[p]) → CC) → PS m CC) : Prop :=
  ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, Lin io β1 →
    (∀ i a, ‖β1 i a - β i a‖ ≤ η) → HasNearComponents β β1 r K ε (F β) (F β1)

variable {io : ℂ_[p] →+* CC}

theorem isContinuousInForm_mul (hr : ∀ i, 0 ≤ r i) (hl : Lin io β) {F G : (Fin (m + 1) → (Fin h → ℤ_[p]) → CC) → PS m CC}
    (hF : isContinuousInForm io β r F) (hG : isContinuousInForm io β r G) : isContinuousInForm io β r fun γ => F γ * G γ := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨K', hK'⟩ := hG
  refine ⟨max K 0 * max K' 0, fun ε hε => ?_⟩
  have h1 : 0 < max K 0 + max K' 0 + 1 := by positivity
  have h2 : 0 < min 1 (ε / (max K 0 + max K' 0 + 1)) := by positivity
  obtain ⟨η, a1, a2⟩ := hK _ h2
  obtain ⟨η', b1, b2⟩ := hK' _ h2
  refine ⟨min η η', lt_min a1 b1, fun β1 l1 hb => st_cl_mono (st_cl_mul hr (beta_add_of_lin io hl)
    (beta_add_of_lin io l1) (le_max_right _ _) (le_max_right _ _) h2.le (min_le_left _ _)
    (st_cl_mono (a2 β1 l1 fun i a => (hb i a).trans (min_le_left _ _)) (le_max_left _ _) le_rfl)
    (st_cl_mono (b2 β1 l1 fun i a => (hb i a).trans (min_le_right _ _)) (le_max_left _ _) le_rfl)) le_rfl ?_⟩
  rw [← le_div_iff₀ h1]
  exact min_le_right _ _

theorem isContinuousInForm_zero : isContinuousInForm io β r fun _ => 0 :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ => ⟨∅, 0, 0, by simp, by simp, by simp⟩⟩⟩

theorem hasNearComponents_uniform_of_finite {ι : Type} [Fintype ι] (F : ι → (Fin (m + 1) → (Fin h → ℤ_[p]) → CC) → PS m CC)
    (hF : ∀ x, isContinuousInForm io β r (F x)) : ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, Lin io β1 → (∀ i a, ‖β1 i a - β i a‖ ≤ η) →
      ∀ x, HasNearComponents β β1 r K ε (F x β) (F x β1) := by
  choose K hK using hF
  obtain ⟨K0, hK0⟩ := (Set.finite_range K).bddAbove
  refine ⟨K0, fun ε hε => ?_⟩
  choose η a1 a2 using fun x => hK x ε hε
  obtain ⟨η0, b1, b2⟩ : ∃ η0 : ℝ, 0 < η0 ∧ ∀ x, η0 ≤ η x := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun x => (η x)⁻¹).bddAbove
    refine ⟨(max B 1)⁻¹, by positivity, fun x => ?_⟩
    rw [inv_le_comm₀ (by positivity) (a1 x)]
    exact (hB ⟨x, rfl⟩).trans (le_max_left _ _)
  exact ⟨η0, b1, fun β1 l1 hb x => st_cl_mono (a2 x β1 l1 fun i a => (hb i a).trans (b2 x)) (hK0 ⟨x, rfl⟩) le_rfl⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
