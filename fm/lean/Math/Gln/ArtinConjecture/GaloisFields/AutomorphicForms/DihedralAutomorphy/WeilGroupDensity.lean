import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralAutomorphy.UnramifiedParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.AwayFromP
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
open DworkFamily.St
open scoped NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.DihedralAutomorphy

theorem ker_ne_bot {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNilpotent A) :
    LinearMap.ker A.mulVecLin ≠ ⊥ := by
  intro h
  obtain ⟨k, hk⟩ := hA
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  have hA' : e A = A.mulVecLin := rfl
  have hinj : Function.Injective (e A) := by rw [hA']; exact LinearMap.ker_eq_bot.1 h
  have hpow : Function.Injective ((e A) ^ k) := by rw [Module.End.coe_pow]; exact hinj.iterate k
  rw [← map_pow, hk, map_zero] at hpow
  have h1 := @hpow (Pi.single (⟨0, hn⟩ : Fin n) 1) 0 (by simp)
  have h2 := congrFun h1 ⟨0, hn⟩
  simp at h2

theorem eq_zero_of_ker {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : LinearMap.ker A.mulVecLin = ⊤) : A = 0 := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  have h0 : A.mulVecLin = 0 := LinearMap.ker_eq_top.1 h
  exact e.injective (by rw [map_zero]; exact h0)

theorem zpow_inv {n : ℕ} (T : Submodule ℂ (Fin n → ℂ)) (u : GL (Fin n) ℂ) (h1 : ∀ x ∈ T, u.val *ᵥ x ∈ T)
    (h2 : ∀ x ∈ T, (u⁻¹).val *ᵥ x ∈ T) (m : ℤ) : ∀ x ∈ T, (u ^ m).val *ᵥ x ∈ T := by
  induction m using Int.induction_on with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec]
    exact ih _ (h1 x hx)
  | pred k ih =>
    intro x hx
    rw [zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec]
    exact ih _ (h2 x hx)

theorem exp_inv {n : ℕ} (T : Submodule ℂ (Fin n → ℂ)) {N : Matrix (Fin n) (Fin n) ℂ} (hN : IsNilpotent N) (c : ℂ)
    (h : ∀ x ∈ T, N *ᵥ x ∈ T) : ∀ x ∈ T, IsNilpotent.exp (c • N) *ᵥ x ∈ T := by
  obtain ⟨k, hk⟩ := hN
  have hk' : (c • N) ^ k = 0 := by rw [smul_pow, hk, smul_zero]
  have hp : ∀ i : ℕ, ∀ x ∈ T, N ^ i *ᵥ x ∈ T := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact ih _ (h x hx)
  rw [IsNilpotent.exp_eq_sum hk']
  refine Finset.sum_induction _ (fun A : Matrix (Fin n) (Fin n) ℂ => ∀ x ∈ T, A *ᵥ x ∈ T)
    (fun A B hA hB x hx => by rw [Matrix.add_mulVec]; exact T.add_mem (hA x hx) (hB x hx))
    (fun x _ => by rw [Matrix.zero_mulVec]; exact T.zero_mem) ?_
  intro i _ x hx
  rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec]
  exact Submodule.smul_of_tower_mem _ _ (T.smul_mem _ (hp i x hx))

theorem dens {F : Fld} [NumberField F] {p n : ℕ} [Fact p.Prime] (ρ : Rep p n) (hρ : IsRep F ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (S : Submodule (Ql p) (Fin n → Ql p))
    (hS : ∀ g ∈ WeilDeligneTheory.WW F P, ∀ y ∈ S, (ρ g).val *ᵥ y ∈ S) :
    ∀ h ∈ AutomorphyLiftingStatement.loc F P, ∀ y ∈ S, (ρ h).val *ᵥ y ∈ S := by
  intro h hh y hy
  by_contra hne
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hhF : h ∈ Gal F := hh.2
  have hcont : ContinuousWithinAt (fun g => f ((ρ g).val *ᵥ y)) (Gal F : Set AbsGaloisRat) h := by
    have c1 : Continuous fun A : Matrix (Fin n) (Fin n) (Ql p) => f (A *ᵥ y) :=
      (LinearMap.continuous_on_pi f).comp (Continuous.matrix_mulVec continuous_id continuous_const)
    exact c1.continuousAt.comp_continuousWithinAt (hρ.2 h hhF)
  have hmem : {g | f ((ρ g).val *ᵥ y) ≠ 0} ∈ nhdsWithin h (Gal F : Set AbsGaloisRat) :=
    hcont (isOpen_compl_singleton.mem_nhds hf)
  obtain ⟨U, hUo, hhU, hUs⟩ := mem_nhdsWithin.1 hmem
  have hU1 : (fun k : AbsGaloisRat => h * k) ⁻¹' U ∈ nhds (1 : AbsGaloisRat) :=
    (continuous_const_mul h).continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hhU)
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨a, σ, u, hσ, -, huE, e⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul inferInstance hP hφ E hE h hh
  have hg0 : σ * φ ^ a = h * u⁻¹ := by rw [e]; group
  have := hP
  have hφW : φ ∈ WeilDeligneTheory.WW F P := Subgroup.subset_closure (show φ ∈ {φ | CharactersWithLocalConditions.IsFrob F P φ} from hφ)
  have hWW : σ * φ ^ a ∈ WeilDeligneTheory.WW F P := mul_mem (WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ) (pow_mem hφW a)
  have hin : σ * φ ^ a ∈ U := by
    rw [hg0]; exact hEs (inv_mem huE)
  have hF : σ * φ ^ a ∈ Gal F := mul_mem hσ.2 (pow_mem hφ.1 a)
  have h1 : f ((ρ (σ * φ ^ a)).val *ᵥ y) ≠ 0 := hUs ⟨hin, hF⟩
  apply h1
  have h2 : f ((ρ (σ * φ ^ a)).val *ᵥ y) ∈ S.map f := Submodule.mem_map_of_mem (hS _ hWW y hy)
  rw [hfS] at h2
  exact (Submodule.mem_bot _).1 h2

end ArtinGaloisProofs.DihedralAutomorphy
