import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.MackeyDisjoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

open DworkFamily.St (Fld)

theorem ae_of_pos {F : Type} [Field F] [NumberField F] {a b : Dat F} (h : ∀ v m, 0 < m → a v m = b v m) :
    EqAtAlmostAllPlaces a b := Eventually.of_forall fun v m hm => h v m hm

theorem triv_form (hB : Base) (K : Type) [Field K] [NumberField K] :
    ∃ o : RamanujanSelberg.Form K, o.n = 1 ∧ Sph o.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum o) 1 := by
  obtain ⟨o, ho, h1⟩ := (hB.tw K).2.2
  exact ⟨o, ho.1, ho.2.1, h1⟩

theorem isTw_self (hB : Base) {K : Type} [Field K] [NumberField K] (σ : RamanujanSelberg.Form K) (hσ : Sph σ.φ) : IsTw σ σ := by
  obtain ⟨o, h1, hs, ho⟩ := triv_form hB K
  refine ⟨hσ, o, h1, hs, ?_⟩
  filter_upwards [ho] with v hv m hm
  simp [Pi.mul_apply, hv m hm]

theorem automorphic_ind_mul_ind_one (hB : Base) (hA01 : ArtinGalois.FieldTowers.A01') (K₀ : Fld) [NumberField K₀] (σ : RamanujanSelberg.Form K₀) (hσ : Sph σ.φ)
    (hT : HasTowerBaseChanges σ) (k k' L : Fld) [NumberField k] [IsCMField k] [NumberField k'] [NumberField ↥(K₀ ⊔ k')]
    (hS : ArtinGalois.FieldTowers.Setting k k' L (K₀ ⊔ k')) (hbf : ArtinGalois.FieldTowers.BaseField' k)
    (hH : ArtinGalois.FieldTowers.H' k k' L (K₀ ⊔ k') (hS.le1.trans hS.le2)) (hG : IsGalois ℚ k')
    (hab : ∀ a b : k' ≃ₐ[ℚ] k', a * b = b * a)
    (hsp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K₀ → ArtinGalois.FieldTowers.SplitsCompletely p k') :
    Auto (ind ℚ (cuspFormDatum σ) * ind ℚ (1 : Dat k')) := by
  letI i0 : Algebra K₀ ↥(K₀ ⊔ k') := ArtinGalois.alg (le_sup_left : K₀ ≤ K₀ ⊔ k')
  obtain ⟨S, hS', hSa, -⟩ := hT σ (isTw_self hB σ hσ) ↥(K₀ ⊔ k') (tower_comp hB.towers K₀ k' hab)
  have hk : Auto (letI := ArtinGalois.alg (hS.le1.trans hS.le2); ind k (isobaricSumDatum S)) := by
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    have h1 : ∀ i, Auto (ind k (cuspFormDatum (S.f i))) := fun i => by
      obtain ⟨B, hBw⟩ := hA01 k k' L (K₀ ⊔ k') hS hbf hH (S.f i) (hS'.2 i)
      have hBs := (hB.dict k ↥(K₀ ⊔ k')).2.2.1 _ _ hBw
      exact ⟨B, hBs, ArtinGaloisProofs.SolvableBaseChangeClauses.ae_symm (((hB.dict k ↥(K₀ ⊔ k')).1 _ _ (hS'.2 i) hBs).1 hBw)⟩
    have := ArtinGaloisProofs.SolvableBaseChangeClauses.sum_auto _ h1
    rw [← ArtinGaloisProofs.SolvableBaseChangeClauses.ind_sum] at this
    rwa [show isobaricSumDatum S = fun w m => ∑ i, cuspFormDatum (S.f i) w m from funext₂ (ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum hS')]
  have hq : Auto (ind ℚ (res ↥(K₀ ⊔ k') (cuspFormDatum σ))) := by
    have h2 := (hB.solC ℚ k (Or.inr admissible_rat)).1 (tower_Q hB.towers k k' hS.le1 hab) |>.2 _ hk
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    rw [ind_ind] at h2
    exact auto_congr (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind hSa) h2
  have hd := ld K₀ k' hG (discr_coprime K₀ k' hsp)
  have hm := mackey_one K₀ k' hB.mackey hd 1
  have hproj0 := (hB.adj K₀ ↥(K₀ ⊔ k')).2.2.2.1
  have hproj1 := (hB.adj ℚ K₀).2.2.2.1
  rw [← ind_ind (K := K₀)] at hq
  refine auto_congr ?_ hq
  have e1 : EqAtAlmostAllPlaces (ind K₀ (res ↥(K₀ ⊔ k') (cuspFormDatum σ))) (cuspFormDatum σ * res K₀ (ind ℚ (1 : Dat k'))) := by
    refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans (ae_of_pos fun v m hm => ?_) (ae_mul (ae_refl _) (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_symm hm))
    have := hproj0 1 (cuspFormDatum σ) v m hm
    rw [one_mul] at this
    rw [this, Pi.mul_apply, Pi.mul_apply, mul_comm]
    rfl
  refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind e1) (ae_of_pos fun v m hm => ?_)
  rw [hproj1 _ _ v m hm]
  rfl

end ArtinGaloisProofs.WeakInductionTransitivity
