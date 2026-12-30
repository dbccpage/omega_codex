import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.CongruenceElements
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.a5_e1dlo
variable {n : ℕ}

section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem common_eig {ι : Type} (f : ι → Module.End ℂ V) (U : Submodule ℂ V) (hU : U ≠ ⊥)
    (hmap : ∀ i, ∀ v ∈ U, f i v ∈ U) (hc : ∀ i i', ∀ v ∈ U, f i (f i' v) = f i' (f i v)) :
    ∃ w ∈ U, w ≠ 0 ∧ ∀ i, ∃ μ : ℂ, f i w = μ • w := by
  induction hd : Module.finrank ℂ U using Nat.strong_induction_on generalizing U with
  | _ d ih =>
  by_cases hall : ∀ i, ∃ μ : ℂ, ∀ v ∈ U, f i v = μ • v
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨w, hw, hw0, fun i => let ⟨μ, h⟩ := hall i; ⟨μ, h w hw⟩⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    let T : Module.End ℂ U := (f i).restrict (fun v hv => hmap i v hv)
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨⟨v, hvU⟩, hv⟩ := hμ.exists_hasEigenvector
    have hvT : f i v = μ • v := by
      have := hv.apply_eq_smul
      exact congrArg Subtype.val this
    let U' : Submodule ℂ V := U ⊓ LinearMap.ker (f i - μ • (1 : Module.End ℂ V))
    have mem' : ∀ u, u ∈ U' ↔ u ∈ U ∧ f i u = μ • u := by
      intro u
      simp only [U', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero]
    have hU'ne : U' ≠ ⊥ := by
      intro h
      have : v ∈ U' := (mem' v).2 ⟨hvU, hvT⟩
      rw [h, Submodule.mem_bot] at this
      exact hv.2 (Subtype.ext this)
    have hlt : U' < U := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      obtain ⟨u, hu, hne⟩ := hi μ
      exact hne ((mem' u).1 (h ▸ hu)).2
    have hrank : Module.finrank ℂ U' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨w, hw, hw0, hwe⟩ := ih _ hrank U' hU'ne
      (fun i' u hu => by
        rw [mem'] at hu ⊢
        refine ⟨hmap i' u hu.1, ?_⟩
        rw [hc i i' u hu.1, hu.2, map_smul])
      (fun a b u hu => hc a b u ((mem' u).1 hu).1) rfl
    exact ⟨w, ((mem' w).1 hw).1, hw0, hwe⟩

theorem indep_eig {G : Type} [Monoid G] {ι : Type} [Fintype ι] (R : G → Module.End ℂ V) (χ : ι → G →* ℂ)
    (hχ : Function.Injective χ) (v : ι → V) (hv : ∀ i, v i ≠ 0) (he : ∀ i g, R g (v i) = χ i g • v i) :
    LinearIndependent ℂ v := by
  have hD := (linearIndependent_monoidHom G ℂ).comp χ hχ
  rw [Fintype.linearIndependent_iff] at hD ⊢
  intro c hc i
  by_contra hci
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ (v i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv i ((Module.forall_dual_apply_eq_zero_iff ℂ (v i)).1 h)
  have key := hD (fun j => c j * φ (v j)) (by
    funext g
    have h1 : φ (R g (∑ j, c j • v j)) = 0 := by rw [hc, map_zero, map_zero]
    simp only [map_sum, map_smul, he, smul_eq_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by ring) i
  exact hci ((mul_eq_zero.1 key).resolve_right hφ)
end lin

section cen
variable {k : Type} [Field k]

def Cen (β : Matrix (Fin n) (Fin n) k) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | A * β = β * A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [add_mul, mul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    rw [smul_mul_assoc, mul_smul_comm, ha]

theorem mem_Cen {β A : Matrix (Fin n) (Fin n) k} : A ∈ Cen β ↔ A * β = β * A := Iff.rfl

theorem cyc_inj {β : Matrix (Fin n) (Fin n) k} (hβ : Irreducible β.charpoly) {v₀ : Fin n → k} (hv : v₀ ≠ 0) :
    Function.Injective (fun c : Fin n → k => ∑ i, c i • ((β ^ (i : ℕ)) *ᵥ v₀)) := by
  let M : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun c => ∑ i, c i • ((β ^ (i : ℕ)) *ᵥ v₀)
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  show Function.Injective M
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  change ∑ i, c i • ((β ^ (i : ℕ)) *ᵥ v₀) = 0 at hc
  let p : Polynomial k := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hp : Polynomial.aeval β p *ᵥ v₀ = 0 := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Matrix.sum_mulVec]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec]
  have hp0 : p = 0 := by
    by_contra hne
    have hdeg : p.natDegree < n := by
      have : n ≠ 0 := by
        rintro rfl
        exact hv (Subsingleton.elim _ _)
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun i _ => ?_) (by omega)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hcop : IsCoprime β.charpoly p := by
      rw [Irreducible.coprime_iff_not_dvd hβ]
      intro hd
      have := Polynomial.natDegree_le_of_dvd hd hne
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      omega
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg (Polynomial.aeval β) hab
    rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at h1
    apply hv
    rw [← Matrix.one_mulVec v₀, ← h1, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
  funext i
  have := congrArg (fun q : Polynomial k => q.coeff i) hp0
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm))) (by simp)] at this
  simpa using this

theorem finrank_Cen_le {β : Matrix (Fin n) (Fin n) k} (hβ : Irreducible β.charpoly) :
    Module.finrank k (Cen β) ≤ n := by
  by_cases hn : n = 0
  · subst hn
    exact le_of_eq (Module.finrank_zero_of_subsingleton)
  let v₀ : Fin n → k := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
  have hv : v₀ ≠ 0 := by
    intro h
    have := congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩
    simp [v₀] at this
  let L : Cen β →ₗ[k] (Fin n → k) :=
    { toFun := fun A => (A : Matrix (Fin n) (Fin n) k) *ᵥ v₀
      map_add' := fun A B => by simp [Matrix.add_mulVec]
      map_smul' := fun c A => by simp [Matrix.smul_mulVec] }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have hA' : (A : Matrix (Fin n) (Fin n) k) *ᵥ v₀ = 0 := hA
    have hsurj : Function.Surjective (fun c : Fin n → k => ∑ i, c i • ((β ^ (i : ℕ)) *ᵥ v₀)) := by
      have hinj := cyc_inj hβ hv
      let M : (Fin n → k) →ₗ[k] (Fin n → k) :=
        { toFun := fun c => ∑ i, c i • ((β ^ (i : ℕ)) *ᵥ v₀)
          map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
      exact (LinearMap.injective_iff_surjective (f := M)).1 hinj
    have hcomm : ∀ m : ℕ, (A : Matrix (Fin n) (Fin n) k) * β ^ m = β ^ m * A :=
      fun m => ((Commute.pow_right (A.2 : Commute (A : Matrix (Fin n) (Fin n) k) β)) m).eq
    apply Subtype.ext
    show (A : Matrix (Fin n) (Fin n) k) = 0
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    obtain ⟨c, rfl⟩ := hsurj u
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hA', Matrix.mulVec_zero, smul_zero]
  simpa using LinearMap.finrank_le_finrank_of_injective hL
end cen
end ArtinGaloisProofs.a5_e1dlo
