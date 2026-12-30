import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace MultiplicityOneHilbertSums
variable {Γ H ι : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Γ →* H ≃ₗᵢ[ℂ] H}

theorem cancel (g : Γ) (ξ : H) : U g (U g⁻¹ ξ) = ξ := by
  change (U g * U g⁻¹) ξ = ξ
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem orth {W : Submodule ℂ H} (h : IsSubrep U W) : IsSubrep U Wᗮ :=
  ⟨W.isClosed_orthogonal, fun g ξ m w hw => by
    rw [← cancel (U := U) g w, LinearIsometryEquiv.inner_map_map]; exact m _ (h.2 _ _ hw)⟩

theorem inf {W W' : Submodule ℂ H} (h : IsSubrep U W) (h' : IsSubrep U W') : IsSubrep U (W ⊓ W') :=
  ⟨h.1.inter h'.1, fun g ξ m => ⟨h.2 g ξ m.1, h'.2 g ξ m.2⟩⟩

theorem isSubrep_topologicalClosure {W : Submodule ℂ H} (h : ∀ g, ∀ ξ ∈ W, U g ξ ∈ W) : IsSubrep U W.topologicalClosure :=
  ⟨W.isClosed_topologicalClosure, fun g _ m => map_mem_closure (U g).continuous m (h g)⟩

theorem bot_of {W W' : Submodule ℂ H} (h : W ≤ W') (h' : W ≤ W'ᗮ) : W = ⊥ :=
  le_bot_iff.1 ((le_inf h h').trans W'.inf_orthogonal_eq_bot.le)

theorem proj {W : Submodule ℂ H} [W.HasOrthogonalProjection] (h : IsSubrep U W) (g : Γ) (x : H) :
    W.starProjection (U g x) = U g (W.starProjection x) :=
  Submodule.eq_starProjection_of_mem_orthogonal (h.2 g _ (W.starProjection_apply_mem x)) (by
    rw [← map_sub]; exact (orth h).2 g _ (W.sub_starProjection_mem_orthogonal x))

theorem count [SecondCountableTopology H] {S : ι → Submodule ℂ H} (h : ∀ i, S i ≠ ⊥) (o : Pairwise fun i j => S i ⟂ S j) : Countable ι := by
  have : ∀ i, ∃ x ∈ S i, ‖x‖ = 1 := fun i => by
    obtain ⟨x, m, hx⟩ := (Submodule.ne_bot_iff _).1 (h i)
    exact ⟨(‖x‖⁻¹ : ℂ) • x, (S i).smul_mem _ m, norm_smul_inv_norm hx⟩
  choose x m e using this
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (x i) (1 / 2)) (fun i j hij => Metric.ball_disjoint_ball ?_)
    (fun _ => Metric.isOpen_ball) fun i => ⟨x i, Metric.mem_ball_self (by norm_num)⟩
  have h0 : ⟪x i, x j⟫_ℂ = 0 := (o hij).inner_eq (m i) (m j)
  have h1 := norm_sub_sq (𝕜 := ℂ) (x i) (x j)
  rw [h0, e, e] at h1
  rw [dist_eq_norm]
  simp only [map_zero] at h1
  nlinarith [norm_nonneg (x i - x j)]
end MultiplicityOneHilbertSums

open MultiplicityOneHilbertSums in
theorem hilbert_sum_multiplicity_one : St_abs := by
  intro Γ H ι _ _ _ _ _ U S hS o hW
  have eq : ∀ i j, S j ≤ S i → j = i := fun i j l => by
    by_contra c
    exact (hS j).2 (bot_of l (o c))
  have sub : ∀ W, IsSubrep U W → (⨆ i, ⨆ _ : S i ≤ W, S i).topologicalClosure = W := fun W h => by
    set V := (⨆ i, ⨆ _ : S i ≤ W, S i).topologicalClosure with hV
    have l : V ≤ W := Submodule.topologicalClosure_minimal _ (iSup₂_le fun _ l => l) h.1
    have l' : ∀ i, S i ≤ W → S i ≤ V := fun i l =>
      (le_iSup₂ (f := fun i (_ : S i ≤ W) => S i) i l).trans (Submodule.le_topologicalClosure _)
    have s : IsSubrep U V := isSubrep_topologicalClosure fun g ξ m => by
      have : (⨆ i, ⨆ _ : S i ≤ W, S i) ≤ Submodule.comap (U g).toLinearEquiv.toLinearMap (⨆ i, ⨆ _ : S i ≤ W, S i) :=
        iSup₂_le fun i l ξ m => le_iSup₂ (f := fun i (_ : S i ≤ W) => S i) i l ((hS i).1.2 g ξ m)
      exact this m
    have : CompleteSpace V := s.1.completeSpace_coe
    have z : Vᗮ ⊓ W = ⊥ := by
      by_contra c
      obtain ⟨i, hi⟩ := hW _ (inf (orth s) h) c
      exact (hS i).2 (bot_of (l' i (hi.trans inf_le_right)) (hi.trans inf_le_left))
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection l, z, sup_bot_eq]
  refine ⟨count (fun i => (hS i).2) o, ⟨o, by simpa using sub ⊤ ⟨isClosed_univ, fun _ _ _ => trivial⟩⟩,
    ⟨fun i j e => eq j i e.le, fun W => ⟨fun h => ?_, ?_⟩⟩, sub, fun i T hT ξ => ?_⟩
  · obtain ⟨i, l⟩ := hW W h.1 h.2.1
    exact ⟨i, (h.2.2 _ l (hS i).1).resolve_left (hS i).2⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(hS i).1, (hS i).2, fun W' l h => or_iff_not_imp_left.2 fun c => ?_⟩
    obtain ⟨j, l'⟩ := hW W' h c
    obtain rfl := eq i j (l'.trans l)
    exact l.antisymm l'
  have : CompleteSpace (S i) := (hS i).1.1.completeSpace_coe
  let p : H →L[ℂ] S i := (S i).orthogonalProjection
  let P : H →L[ℂ] H := (S i).starProjection
  have pP : ∀ x, (p x).1 = P x := fun _ => rfl
  have Pm : ∀ x : S i, P x = x := fun x => Submodule.starProjection_eq_self_iff.2 x.2
  let A : H →L[ℂ] H := (1 - P) ∘L (1 - T ∘L p)
  have hA : ∀ x, A x = x - T (p x) - P (x - T (p x)) := fun _ => rfl
  have s : IsSubrep U (LinearMap.ker A.toLinearMap) := ⟨A.isClosed_ker, fun g x m => by
    have m' : A x = 0 := m
    change A _ = 0
    rw [hA, hT g (p x) (p (U g x)) (proj (hS i).1 g x), ← map_sub, proj (hS i).1, ← map_sub, ← hA, m', map_zero]⟩
  have PP : ∀ x, P (P x) = P x := fun x => Pm (p x)
  obtain ⟨x, m, hx⟩ := (Submodule.ne_bot_iff _).1 (hS i).2
  have e : P (x + (T ⟨x, m⟩ - P (T ⟨x, m⟩))) = x := by rw [map_add, map_sub, PP, sub_self, add_zero]; exact Pm ⟨x, m⟩
  obtain ⟨j, l⟩ := hW _ s ((Submodule.ne_bot_iff _).2 ⟨x + (T ⟨x, m⟩ - P (T ⟨x, m⟩)), by
    change A _ = 0
    rw [hA, show p _ = ⟨x, m⟩ from Subtype.ext e, map_sub P, e]; abel, fun c => hx (by rw [← e, c, map_zero])⟩)
  obtain rfl : j = i := by
    by_contra c
    refine (hS j).2 ((Submodule.eq_bot_iff _).2 fun y my => ?_)
    have h0 : p y = 0 := Submodule.orthogonalProjection_eq_zero_iff.2 (o c my)
    have h1 : A y = 0 := l my
    rwa [hA, h0, map_zero, sub_zero, ← pP, h0, Submodule.coe_zero, sub_zero] at h1
  have h1 : A ξ = 0 := l ξ.2
  rw [hA, show p ξ = ξ from Subtype.ext (Pm ξ), sub_eq_zero] at h1
  have h2 : ξ.1 - T ξ ∈ S j := h1 ▸ (p _).2
  simpa using (S j).sub_mem ξ.2 h2
end GeneralLinearForms.Spectrum
