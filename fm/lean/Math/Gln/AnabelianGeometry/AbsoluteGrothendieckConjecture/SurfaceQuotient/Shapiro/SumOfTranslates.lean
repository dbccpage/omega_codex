import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.CupProduct

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {s : Gen g 0 → V}
  {V' : Type} [Group V'] [TopologicalSpace V'] [IsTopologicalGroup V'] [CompactSpace V'] [T2Space V']
  [TotallyDisconnectedSpace V'] {g' : ℕ} {s' : Gen g' 0 → V'}
  {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] {ψ : V →* Rˣ}
  {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [UniformSpace R'] [CompactSpace R'] {ψ' : V' →* R'ˣ}

theorem sh_main (hP : ProP p V) (hs : Pres p s) (hP' : ProP p V') (hs' : Pres p s') (hR : IsCoef p R)
    (hR' : IsCoef p R') (hψ : Continuous fun v : V => (ψ v : R)) (hψ' : Continuous fun v : V' => (ψ' v : R'))
    (j : V' →* V) (hj : Continuous j) (π : R' →+* R) (hπ : Continuous π) (hπψ : ∀ w, π (ψ' w) = ψ (j w))
    {m : ℕ} (hcan : ∀ x y : R, (m : R) * x = m * y → x = y) (t : Fin m → V)
    (e : Fin m → V' →* V') (he : ∀ q, Continuous (e q)) (hje : ∀ q w, j (e q w) = t q * j w * (t q)⁻¹)
    (h1 : ∀ q, ∀ l l' : V' → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (e q ∘ s') l l' = 1 * omG p s' l l')
    {ε : ℤ_[p]}
    (hd : ∀ l l' : V → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (j ∘ s') l l' = (ε * m) * omG p s l l')
    (hcor : ∀ γ : V' → R, IsCoc (ψ.comp j) γ → ∃ C : V → R, IsCoc ψ C ∧
      ∀ w, C (j w) = ∑ q, (ψ (t q)⁻¹ : R) * γ (e q w))
    {z z' : V'} (hz : ψ' z = 1) (hz' : ψ' z' = 1) (hzt : ∀ q, ψ' (e q z) = 1)
    {k h : Gen g 0 → R} (hk : ∀ φ, IsCoc ψ φ → φ (j z) = (φ ∘ s) ⬝ᵥ k)
    (hh : ∀ φ, IsCoc ψ⁻¹ φ → φ (j z') = (φ ∘ s) ⬝ᵥ h)
    {c : Fin m → Gen g' 0 → R'} {h' : Gen g' 0 → R'} (hc : ∀ q φ, IsCoc ψ' φ → φ (e q z) = (φ ∘ s') ⬝ᵥ c q)
    (hh' : ∀ φ, IsCoc ψ'⁻¹ φ → φ z' = (φ ∘ s') ⬝ᵥ h') :
    bf (ψ ∘ s) k h = ε • ∑ q, (ψ (t q)⁻¹ : R) * π (bf (ψ' ∘ s') (c q) h') := by
  have i1 := hR.2.1
  have i2 := hR.2.2.2.2.1
  have i3 := hR'.2.1
  have i4 := hR'.2.2.2.2.1
  have hψj : Continuous fun v : V' => (ψ.comp j v : R) := hψ.comp hj
  have hψi := DualityTheorem.as_cont_inv ψ' hψ'
  have hjz : ψ (j z) = 1 := Units.ext (by rw [← hπψ, hz, Units.val_one, map_one, Units.val_one])
  have hπi : ∀ w, π (ψ'⁻¹ w) = ((ψ.comp j)⁻¹ w : Rˣ) := fun w => by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ← map_inv, ← map_inv, hπψ]
    rfl
  obtain ⟨β, hβ, hβs⟩ := exists_cocycle_of_cycle hP hs hR hψ (sh_cyc hR hψ hk hjz)
  have hβj : IsCoc (ψ.comp j)⁻¹ (β ∘ j) := sh_res j hj (fun _ => rfl) hβ
  obtain ⟨a, ha, ha2⟩ := sh_nat hP' hs' π hπ ψ'⁻¹ (ψ.comp j)⁻¹ hπi z'
  obtain ⟨δ, hδ, hδs⟩ := exists_cocycle_of_cycle hP' hs' hR' hψi
    (sh_cyc hR' hψi ha (by rw [MonoidHom.inv_apply, hz', inv_one]))
  rw [inv_inv] at hδ
  have hb : ∀ q, bf (ψ' ∘ s') (c q) h' = -δ (e q z) := fun q => by
    have hcy := sh_cyc hR' hψ' (hc q) (hzt q)
    obtain ⟨α, hα, hαs⟩ := exists_cocycle_of_cycle hP' hs' hR' hψ' hcy
    have a1 : α z' = h' ⬝ᵥ (ChainToCochainMatrix (ψ' ∘ s') *ᵥ c q) :=
      (hh' α hα).trans ((dotProduct_comm _ _).trans (congrArg (h' ⬝ᵥ ·) hαs))
    have a2 : α z' = a ⬝ᵥ (ChainToCochainMatrix (ψ' ∘ s') *ᵥ c q) :=
      (ha α hα).trans ((dotProduct_comm _ _).trans (congrArg (a ⬝ᵥ ·) hαs))
    have a3 : δ (e q z) = c q ⬝ᵥ (ChainToCochainMatrix (ψ' ∘ s')⁻¹ *ᵥ a) :=
      (hc q δ hδ).trans ((dotProduct_comm _ _).trans (congrArg (c q ⬝ᵥ ·) hδs))
    exact a1.symm.trans (a2.trans ((sh_skew (sh_rel hs' ψ') hcy a).trans (congrArg Neg.neg a3.symm)))
  have hγ : IsCoc (ψ.comp j) (π ∘ δ) := ⟨hπ.comp hδ.1, fun v w => by
    simp only [Function.comp_apply, hδ.2, map_add, map_mul, hπψ, MonoidHom.comp_apply]⟩
  have hγs : (π ∘ δ) ∘ s' = ChainToCochainMatrix ((ψ.comp j ∘ s')⁻¹) *ᵥ (π ∘ a) := by
    have hB := (leafBaseOverGaussField_holds.1 R' R π g' 0 (ψ'⁻¹ ∘ s') ((ψ.comp j ∘ s')⁻¹) (sh_rel hs' ψ'⁻¹)
      (fun i => hπi (s' i))).2.2
    rw [hB, Function.comp_assoc, hδs]
    funext i
    exact RingHom.map_mulVec π _ _ i
  obtain ⟨C, hC, hCγ⟩ := hcor _ hγ
  have e1 := sh_core hP hs hP' hs' hR hψ j hj t e he hje h1 hd hγ hC hCγ hβ hβs
  rw [← hk C hC, mul_comm ε, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at e1
  have e2 := hcan _ _ e1
  have e3 := sh_skew (sh_rel hs' (ψ.comp j)) (cycle_of_cocycle hP' hs' hR hψj hβj) (π ∘ a)
  rw [dualityMatrix_mulVec_gram_mulVec (sh_rel hs' (ψ.comp j)), ← hγs] at e3
  have e4 : bf (ψ ∘ s) k h = β (j z') :=
    ((hh β hβ).trans ((dotProduct_comm _ _).trans (congrArg (h ⬝ᵥ ·) hβs))).symm
  refine e4.trans ((ha2 _ hβj).trans ((dotProduct_comm _ _).trans (e3.trans
    ((congrArg Neg.neg ((dotProduct_comm _ _).trans e2)).trans ?_))))
  rw [hCγ, ← smul_neg, ← Finset.sum_neg_distrib]
  simp only [hb, map_neg, mul_neg, Function.comp_apply]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
