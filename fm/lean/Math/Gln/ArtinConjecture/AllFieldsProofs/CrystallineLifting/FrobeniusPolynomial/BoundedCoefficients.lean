import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusPolynomial.BoundedPeriods
set_option autoImplicit false
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.PointClosedness
namespace ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finite_bd (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {f : ℕ} (hr : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup f)
    (n a k : ℕ) (hk : k ≤ n) : ∃ c₁ : ℕ, ∀ {R : Type} [CommRing R] [Algebra ℤ_[p] R] {ι : Type} [Fintype ι]
    (y : ι → R →ₐ[ℤ_[p]] Qp p), (∀ i, ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ r, y i r ∈ E ∧ ‖y i r‖ ≤ 1) →
    ∀ (ρ : Γ p → GL (Fin n) R) (τ : ι → LRep p n),
    (∀ i, ∀ g ∈ K.fixingSubgroup, (τ i g).val = (ρ g).val.map (y i)) →
    (∀ i, Crys K.fixingSubgroup (τ i)) → ∀ M : Γ p → Multiset ℤ, (∀ γ, ∀ b ∈ M γ, -(a : ℤ) ≤ b ∧ b ≤ a) →
    (∀ i γ, HasHT K.fixingSubgroup (τ i) γ (M γ)) →
    ∀ A : ι → Matrix (Fin n) (Fin n) (Qp p), (∀ i, EichlerShimuraIwahori.HasFrobeniusMatrix K.fixingSubgroup (τ i) f (A i)) →
    ∃ r : R, ∀ i, y i r = (p : Qp p) ^ c₁ * (A i).charpoly.coeff k := by
  obtain ⟨c, hc⟩ := ub' p K (2 * a) inferInstance
  obtain ⟨c₁, hc₁⟩ := coeff_bd (p := p) (2 * a) c a f n k
  refine ⟨c₁, fun {R} _ _ {ι} _ y hy ρ τ hτ cr M hM ht A hA => ?_⟩
  choose E fd hE using hy
  let Y : R →ₐ[ℤ_[p]] ((i : ι) → OE (E i)) := Pi.algHom _ _ fun i => (y i).codRestrict (OE (E i)) fun r => hE i r
  let C := Y.range
  have ffE : ∀ i, FF p (OE (E i)) := fun i => ffO (fd i)
  have : ∀ i, Module.Finite ℤ_[p] (OE (E i)) := fun i => (ffE i).1
  have : ∀ i, Module.Free ℤ_[p] (OE (E i)) := fun i => (ffE i).2
  have ff : FF p C := ⟨inferInstanceAs (Module.Finite ℤ_[p] (Subalgebra.toSubmodule C)),
    inferInstanceAs (Module.Free ℤ_[p] (Subalgebra.toSubmodule C))⟩
  let x : ∀ i, C →ₐ[ℤ_[p]] OE (E i) := fun i => (Pi.evalAlgHom ℤ_[p] (fun i => OE (E i)) i).comp C.val
  have sep : ∀ z : C, (∀ i, x i z = 0) → z = 0 := fun z hz => Subtype.ext (funext hz)
  have red : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  let ρC : Γ p → GL (Fin n) C := psh Y.rangeRestrict.toRingHom ρ
  have hx : ∀ i r, ((x i (Y.rangeRestrict r) : OE (E i)) : Qp p) = y i r := fun i r => rfl
  have e : ∀ i, ∀ g ∈ K.fixingSubgroup, toL (psh (x i).toRingHom ρC) g = τ i g := fun i g hg => by
    refine Units.ext ?_
    rw [hτ i g hg]
    ext r s
    rfl
  have sl : ∀ i, SL K.fixingSubgroup K.fixingSubgroup (fun γ => (M γ).map (· + (a : ℤ)))
      (toL (psh (x i).toRingHom (tw (-(a : ℤ)) ρC))) := fun i => by
    rw [psh_tw _ (x i).commutes]
    exact (SL.tw_iff _ _).1 (SL.congr le_rfl (e i) ⟨cr i, (local_admissibility_laws p).cris_dR _ _ _ (cr i), ht i⟩)
  have ad : ∀ i, IsCrystallineWithBasis K.fixingSubgroup (psh (x i).toRingHom (tw (-(a : ℤ)) ρC)) (2 * a) := fun i =>
    (sl i).adm (int' p) (fd i) le_rfl fun γ b hb => by
      obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
      have := hM γ b' hb'
      omega
  have ho : IsOpen (K.fixingSubgroup : Set (Γ p)) := K.fixingSubgroup_isOpen
  have sepE : ∀ z : C, z ≠ 0 → ∃ i, x i z ≠ 0 := fun z h => by
    by_contra h'; push Not at h'; exact h (sep z h')
  have A1 : IsCrystallineWithBasis K.fixingSubgroup (tw (-(a : ℤ)) ρC) (2 * a) := by
    refine sq (rg p) (fn p) _ n _ _ _ ff red ho ?_ ?_
    · refine (ops p).pts _ n _ _ _ ff fun z hz => ?_
      obtain ⟨i, hi⟩ := sepE z hz
      exact ⟨E i, x i, fd i, hi, admS_imp_adm1 (ad i)⟩
    · refine (ops p).pts _ n _ _ _ ff fun z hz => ?_
      obtain ⟨i, hi⟩ := sepE z hz
      refine ⟨E i, x i, fd i, hi, ?_⟩
      rw [psh_detTwist _ (x i).commutes]
      exact admS_imp_adm1 ((ops p).dual _ n _ _ _ (coef_integers_of_finiteDimensional (fd i)) (ad i))
  obtain ⟨d, ⟨b⟩⟩ := LimitsOfData.exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨ρ₀, h0, hres, -⟩ := LimitsOfData.res b (ops p) (fn p C ff).1 (tw (-(a : ℤ)) ρC) K.fixingSubgroup (2 * a)
  obtain ⟨P, Q, hP, hPQ, sm⟩ := hc _ ρ₀ (hres A1)
  let xq : ι → C →ₐ[ℤ_[p]] Qp p := fun i => (OE (E i)).val.comp (x i) |>.restrictScalars ℤ_[p]
  have li : LinearIndependent ℤ_[p] fun j i => xq i (b j) := by
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    have : ∑ j, g j • b j = 0 := sep _ fun i => Subtype.ext (by
      have := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, ← map_smul, ← map_sum] at this
      simpa [xq] using this)
    exact Fintype.linearIndependent_iff.1 b.linearIndependent g this j
  obtain ⟨z, hz⟩ := hc₁ b xq li ho hr hk h0 hP hPQ sm τ (fun i g hg => by
    rw [← e i g hg, ← toL_tw_val, ← psh_tw _ (x i).commutes]
    ext r s
    rfl) A hA
  obtain ⟨r, hr'⟩ := z.2
  refine ⟨r, fun i => ?_⟩
  rw [← hz i, ← hx i r, show Y.rangeRestrict r = z from Subtype.ext hr']
  rfl

end
end ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
