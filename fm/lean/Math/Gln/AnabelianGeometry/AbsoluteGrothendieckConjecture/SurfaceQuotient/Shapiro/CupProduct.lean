import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.SurfaceDuality

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {s : Gen g 0 → V}
  {V' : Type} [Group V'] [TopologicalSpace V'] [IsTopologicalGroup V'] [CompactSpace V'] [T2Space V']
  [TotallyDisconnectedSpace V'] {g' : ℕ} {s' : Gen g' 0 → V'}
  {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] {ψ : V →* Rˣ}

theorem sh_res {V V' R : Type} [Group V] [TopologicalSpace V] [Group V'] [TopologicalSpace V'] [CommRing R]
    [TopologicalSpace R] {ψ : V →* Rˣ} {ψ' : V' →* Rˣ} (j : V' →* V) (hj : Continuous j)
    (h : ∀ w, ψ (j w) = ψ' w) {φ : V → R} (hφ : IsCoc ψ φ) : IsCoc ψ' (φ ∘ j) :=
  ⟨hφ.1.comp hj, fun v w => by simp only [Function.comp_apply, map_mul, hφ.2, h]⟩

theorem sh_conj (hP' : ProP p V') (hs' : Pres p s') (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R))
    (j : V' →* V) (hj : Continuous j) (t : V) (e : V' →* V') (he : Continuous e)
    (hje : ∀ w, j (e w) = t * j w * t⁻¹)
    (h1 : ∀ l l' : V' → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (e ∘ s') l l' = 1 * omG p s' l l')
    {γ : V' → R} (hγ : IsCoc (ψ.comp j) γ) {β : V → R} (hβ : IsCoc ψ⁻¹ β) :
    (ψ t⁻¹ : R) * ((γ ∘ e ∘ s') ⬝ᵥ (CupProductMatrix (ψ.comp j ∘ s') *ᵥ (β ∘ j ∘ s'))) =
      (γ ∘ s') ⬝ᵥ (CupProductMatrix (ψ.comp j ∘ s') *ᵥ (β ∘ j ∘ s')) := by
  have hψ' : Continuous fun v : V' => (ψ.comp j v : R) := hψ.comp hj
  have hpe : ∀ w, ψ.comp j (e w) = ψ.comp j w := fun w => by
    simp only [MonoidHom.comp_apply, hje, map_mul, map_inv, mul_inv_cancel_comm]
  have hβ' : IsCoc (ψ.comp j)⁻¹ (β ∘ j) := sh_res j hj (fun _ => rfl) hβ
  have e1 := cocycle_pairing_eq_degree_smul hP' hs' hR hψ' (s' := e ∘ s') (by rw [W71.Du.map_relG, hs'.1, map_one]) h1 hγ hβ'
  have e2 : ψ.comp j ∘ e ∘ s' = ψ.comp j ∘ s' := funext fun i => hpe _
  have e3 := sh_cob hP' hs' hR hψ' (sh_res e he hpe hγ)
  have e4 : (β ∘ j) ∘ e ∘ s' = (ψ t⁻¹ : R) • (β ∘ j ∘ s') - β t • bd (ψ.comp j ∘ s')⁻¹ := by
    funext i
    have a1 := isCoc_map_inv₂ hβ t
    have a2 : ((ψ t)⁻¹ : Rˣ) * (ψ t : R) = 1 := Units.inv_mul _
    simp only [Function.comp_apply, hje, hβ.2, a1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bd, Pi.inv_apply,
      MonoidHom.inv_apply, MonoidHom.comp_apply, map_mul, map_inv, inv_inv, _root_.mul_inv_rev, Units.val_mul]
    linear_combination (-(((ψ (j (s' i)))⁻¹ : Rˣ) : R) * β t) * a2
  rw [e2, e4, one_smul, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul] at e1
  change (γ ∘ e ∘ s') ⬝ᵥ _ = 0 at e3
  rw [e3, smul_zero, sub_zero, smul_eq_mul] at e1
  exact e1

theorem sh_core (hP : ProP p V) (hs : Pres p s) (hP' : ProP p V') (hs' : Pres p s') (hR : IsCoef p R)
    (hψ : Continuous fun v : V => (ψ v : R)) (j : V' →* V) (hj : Continuous j) {m : ℕ} (t : Fin m → V)
    (e : Fin m → V' →* V') (he : ∀ q, Continuous (e q)) (hje : ∀ q w, j (e q w) = t q * j w * (t q)⁻¹)
    (h1 : ∀ q, ∀ l l' : V' → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (e q ∘ s') l l' = 1 * omG p s' l l')
    {d : ℤ_[p]} (hd : ∀ l l' : V → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (j ∘ s') l l' = d * omG p s l l')
    {γ : V' → R} (hγ : IsCoc (ψ.comp j) γ) {C : V → R} (hC : IsCoc ψ C)
    (hCγ : ∀ w, C (j w) = ∑ q, (ψ (t q)⁻¹ : R) * γ (e q w)) {k : Gen g 0 → R} {β : V → R} (hβ : IsCoc ψ⁻¹ β)
    (hk : β ∘ s = ChainToCochainMatrix (ψ ∘ s) *ᵥ k) :
    (m : R) * ((γ ∘ s') ⬝ᵥ (CupProductMatrix (ψ.comp j ∘ s') *ᵥ (β ∘ j ∘ s'))) = d • ((C ∘ s) ⬝ᵥ k) := by
  have e1 := cocycle_pairing_eq_degree_smul hP hs hR hψ (s' := j ∘ s') (by rw [W71.Du.map_relG, hs'.1, map_one]) hd hC hβ
  rw [hk, gram_mulVec_dualityMatrix_mulVec (sh_rel hs ψ)] at e1
  rw [← e1]
  have e2 : C ∘ j ∘ s' = ∑ q, (ψ (t q)⁻¹ : R) • (γ ∘ e q ∘ s') := by
    funext i
    simp only [Function.comp_apply, hCγ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e2, sum_dotProduct]
  have e3 : ∀ q, ((ψ (t q)⁻¹ : R) • (γ ∘ e q ∘ s')) ⬝ᵥ (CupProductMatrix (ψ ∘ j ∘ s') *ᵥ (β ∘ j ∘ s')) =
      (γ ∘ s') ⬝ᵥ (CupProductMatrix (ψ.comp j ∘ s') *ᵥ (β ∘ j ∘ s')) := fun q => by
    rw [smul_dotProduct, smul_eq_mul]
    exact sh_conj hP' hs' hR hψ j hj (t q) (e q) (he q) (hje q) (h1 q) hγ hβ
  simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
