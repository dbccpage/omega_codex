import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.GaloisChartTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal IsLocalRing

section Conj
variable {R M : Type} [CommRing R] [Ring M] [Algebra R M]

def conjAlg (U V : M) (hUV : U * V = 1) (hVU : V * U = 1) : M →ₐ[R] M where
  toFun x := V * x * U
  map_one' := by rw [mul_one, hVU]
  map_mul' x y := by
    calc V * (x * y) * U = V * x * (U * V) * y * U := by rw [hUV]; noncomm_ring
      _ = V * x * U * (V * y * U) := by noncomm_ring
  map_zero' := by simp
  map_add' x y := by noncomm_ring
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hVU]

theorem conj_smul_adjoin (I : Ideal R) (U V A x : M) (hUV : U * V = 1) (hVU : V * U = 1)
    (hx : x ∈ I • (Algebra.adjoin R {A}).toSubmodule) :
    V * x * U ∈ I • (Algebra.adjoin R {V * A * U}).toSubmodule := by
  obtain ⟨Q, hQ, rfl⟩ := (mem_smul_adjoin_iff I A x).1 hx
  refine (mem_smul_adjoin_iff I _ _).2 ⟨Q, hQ, ?_⟩
  have := Polynomial.aeval_algHom_apply (conjAlg (R := R) U V hUV hVU) A Q
  exact this.symm

end Conj

section Mark
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

theorem norm_p_lt : ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  push_cast
  exact (div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)).2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem p_mem_max (E : PField p) [FiniteDimensional ℚ_[p] E] : ((p : ℕ) : IntegerSubring₂ E) ∈ maximalIdeal (IntegerSubring₂ E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, IntegerSubring₂.not_isUnit]
  simpa using norm_p_lt (p := p)

theorem sum_mem_smul_adjoin {R M : Type} [CommRing R] [Ring M] [Algebra R M] (I : Ideal R) (A : M)
    (η : Fin (n + 1) → R) (hη : ∀ i, η i ∈ I) :
    ∑ i, η i • (A - 1) ^ i.1 ∈ I • (Algebra.adjoin R {A}).toSubmodule := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hη i) ?_
  refine (Subalgebra.mem_toSubmodule _).2 (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ ?_ (Subalgebra.one_mem _)) _)
  exact Algebra.subset_adjoin (Set.mem_singleton A)

theorem rho_chart {A : D.Cls} (S : A.Level) {E : PField p} [FiniteDimensional ℚ_[p] E]
    (P₀ : Sol D.K n (IntegerSubring₂ E)) (hsol : IsSol S.1 P₀) (ρ : 𝔾 p → Mat n (IntegerSubring₂ E))
    (hρx : ∀ g : D.K.G, ρ g = P₀.x g) (hlift : IsLift (fun g : D.k.toSubgroup => ρ g))
    (q : Marked p) (hq : q.w ∈ S.1.set) (ho : q.IsOver D.k) :
    ρ q.τ - 1 ∈ maximalIdeal (IntegerSubring₂ E) • (Algebra.adjoin (IntegerSubring₂ E) {ρ q.φ}).toSubmodule := by
  have hmulk : ∀ g ∈ D.k, ∀ h ∈ D.k, ρ (g * h) = ρ g * ρ h := fun g hg h hh => hlift.mul ⟨g, hg⟩ ⟨h, hh⟩
  have hresk : ∀ g ∈ D.k, (ρ g).map (residue (IntegerSubring₂ E)) = 1 := fun g hg => (res1_iff _).1 (hlift.res ⟨g, hg⟩)
  have h1 : ρ 1 = 1 := one_of_idem (hresk 1 (one_mem _)) (by rw [← hmulk 1 (one_mem _) 1 (one_mem _), mul_one])
  have hwp : q.w ∉ pPlaces p := ho.moving.not_mem_pPlaces
  have hwA : q.w ∈ A.set := (S.2.mem q.w hq).resolve_left hwp
  set v := D.K.prime q.w
  set u := v.place
  obtain ⟨γ, hγ, hγw⟩ : ∃ γ ∈ D.K.G, γ • q.w = u := (D.K.prime_eq_iff).1 (Fld.prime_place _ v)
  have hγk : γ ∈ D.k := D.K_le_k hγ
  have huA : u ∈ A.set := hγw ▸ (A.stable γ (D.K_le_F hγ) q.w hwA)
  have huD : u.D ≤ D.Γ := A.split u huA
  have huK : u.D ≤ D.K.G := huD.trans D.Γ_le_K
  have hID : u.I ≤ u.D := u.I_le_D
  have hmov : u.IsMoving := A.moving u huA
  have hwild : ¬ Wild v := fun h => hmov.not_mem_pPlaces h
  have hvS : v ∈ S.1.primes := by
    rw [Fld.Lev.mem_primes]
    show u ∈ S.1
    rw [← hγw]
    exact (S.1.isLevel.1.1.smul_mem_iff hγ).2 hq
  set τ₀ : 𝔾 p := (tau v : 𝔾 p)
  set φ₀ : 𝔾 p := (frob v : 𝔾 p)
  obtain ⟨hτ, htame⟩ := isTau_tau hwild
  have hτI : τ₀ ∈ u.I := hτ.1.1
  have ht1 : u.tame τ₀ = 1 := htame (hID.trans huK)
  have hφ₀ : φ₀ ∈ u.D := (isFrob_frob v).mem_D
  have hch := hsol.chart ⟨v, hwild⟩
  have comp_eq_chart : ρ τ₀ - 1 ∈ maximalIdeal (IntegerSubring₂ E) • (Algebra.adjoin (IntegerSubring₂ E) {ρ φ₀}).toSubmodule := by
    have e1 : ρ τ₀ = P₀.x (tau v) := hρx _
    have e2 : ρ φ₀ = P₀.x (frob v) := hρx _
    rw [e1, e2, hch, add_sub_cancel_left]
    exact sum_mem_smul_adjoin _ _ _ fun i => (mem_maximalIdeal _).2 (hsol.η_res _ i)
  set q' := γ • q
  have hq'w : q'.w = u := hγw
  have ho' : q'.IsOver D.k := ho.conj (Place.Aux.conj_iff hγk)
  have hσ : q'.τ ∈ u.I := hq'w ▸ ho'.isTau.1.1
  have hφ : q'.φ ∈ u.D := hq'w ▸ ho'.isFrob.mem_D
  have hsplit : u.Split D.k D.K.G := fun x hx => huK hx.1
  have hfK : u.IsFrob D.K.G q'.φ := (hsplit.isFrob_iff D.K_le_k).2 (hq'w ▸ ho'.isFrob)
  have hφφ : φ₀⁻¹ * q'.φ ∈ u.I := ((isFrob_frob v).isFrob_iff.1 hfK).1
  have hε : ∀ x ∈ u.I, eps p x = 1 := fun x hx => (D.mem_Γ.1 (huD (hID hx))).2
  have hdeep : u.IsDeep D.K.G := ⟨hmov, fun x hx => (D.mem_Γ.1 (huD hx.1)).2⟩
  have hT := chart_transport (O := IntegerSubring₂ E) (p := p) ?hp ρ hmov hε hτI ht1
    (fun g hg h hh => hmulk g (D.Γ_le_K.trans D.K_le_k (huD hg)) h (D.Γ_le_K.trans D.K_le_k (huD hh))) h1
    (fun g hg => hresk g (D.Γ_le_K.trans D.K_le_k (huD hg)))
    (fun g hg h hh => (hdeep.commute (K := D.K.K) ⟨hg, huK hg⟩ ⟨hh, huK hh⟩).eq) hφ₀ comp_eq_chart hσ hφ hφφ
  case hp =>
    exact p_mem_max E
  have hU : ρ γ * ρ γ⁻¹ = 1 := by rw [← hmulk _ hγk _ (inv_mem hγk), mul_inv_cancel, h1]
  have hV : ρ γ⁻¹ * ρ γ = 1 := by rw [← hmulk _ (inv_mem hγk) _ hγk, inv_mul_cancel, h1]
  have := conj_smul_adjoin _ (ρ γ) (ρ γ⁻¹) (ρ q'.φ) _ hU hV hT
  have hτe : ρ γ⁻¹ * ρ q'.τ * ρ γ = ρ q.τ := by
    have hq : q.τ ∈ D.k := ho.isTau.1.2
    rw [show q'.τ = γ * q.τ * γ⁻¹ from rfl, hmulk _ (mul_mem hγk hq) _ (inv_mem hγk), hmulk _ hγk _ hq]
    rw [show ρ γ⁻¹ * (ρ γ * ρ q.τ * ρ γ⁻¹) * ρ γ = (ρ γ⁻¹ * ρ γ) * ρ q.τ * (ρ γ⁻¹ * ρ γ) by noncomm_ring, hV]
    simp
  have hφe : ρ γ⁻¹ * ρ q'.φ * ρ γ = ρ q.φ := by
    have hq : q.φ ∈ D.k := ho.isFrob.mem
    rw [show q'.φ = γ * q.φ * γ⁻¹ from rfl, hmulk _ (mul_mem hγk hq) _ (inv_mem hγk), hmulk _ hγk _ hq]
    rw [show ρ γ⁻¹ * (ρ γ * ρ q.φ * ρ γ⁻¹) * ρ γ = (ρ γ⁻¹ * ρ γ) * ρ q.φ * (ρ γ⁻¹ * ρ γ) by noncomm_ring, hV]
    simp
  rw [hφe, show ρ γ⁻¹ * (ρ q'.τ - 1) * ρ γ = ρ γ⁻¹ * ρ q'.τ * ρ γ - ρ γ⁻¹ * ρ γ by noncomm_ring, hτe, hV] at this
  exact this

end Mark
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
