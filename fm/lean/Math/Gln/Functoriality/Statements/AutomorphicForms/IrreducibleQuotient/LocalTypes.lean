import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
variable {H : Type} [Group H]
def LocalTypeFunctions (𝔞 : Set (H →₀ ℂ)) (Kl : Subgroup H) : Set (H → ℂ) := {f | ∀ x ∈ 𝔞, ∀ k ∈ Kl, actF x (rt k f) = 0}
theorem actF_apply (x : H →₀ ℂ) (φ : H → ℂ) (g : H) : actF x φ g = x.sum fun c a => a * φ (g * c) := by
  simp [actF, Finsupp.sum, Finset.sum_apply, SymplecticTransfer.rt]
theorem actF_mapDomain_mul_right (x : H →₀ ℂ) (k : H) (ψ : H → ℂ) : actF (x.mapDomain (· * k)) ψ = actF x (rt k ψ) := by
  funext g
  rw [actF_apply, actF_apply, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [SymplecticTransfer.rt, mul_assoc]
theorem actF_rt_mul_of_commute (x : H →₀ ℂ) (d m : H) (φ : H → ℂ) (hc : ∀ c ∈ x.support, d * c = c * d) (g : H) :
    actF x (rt (d * m) φ) g = actF x (rt m φ) (g * d) := by
  rw [actF_apply, actF_apply]
  refine Finset.sum_congr rfl fun c hc' => ?_
  simp only [SymplecticTransfer.rt]
  rw [← mul_assoc, mul_assoc g c d, ← hc c hc', ← mul_assoc]
theorem mapDomain_supp {x : H →₀ ℂ} {Kl : Subgroup H} (hx : ∀ c ∈ x.support, c ∈ Kl) {k : H} (hk : k ∈ Kl) :
    ∀ c ∈ (x.mapDomain (· * k)).support, c ∈ Kl := fun c hc => by
  obtain ⟨c', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  exact Kl.mul_mem (hx c' h1) hk
theorem projection_mem_localTypeFunctions {𝔞 : Set (H →₀ ℂ)} {Kl C : Subgroup H} {I : Set (H → ℂ)} {f : H → ℂ} {e : (H → ℂ) → (H → ℂ)}
    (hsupp : ∀ x ∈ 𝔞, ∀ c ∈ x.support, c ∈ Kl) (hKC : Kl ≤ C)
    (hdec : ∀ c ∈ C, ∃ d k0, k0 ∈ Kl ∧ c = d * k0 ∧ ∀ k ∈ Kl, d * k = k * d)
    (he : ∀ x : H →₀ ℂ, (∀ c ∈ x.support, c ∈ C) → (∀ c ∈ C, actF x (rt c f) = 0) → ∀ φ ∈ I, actF x (e φ) = 0)
    (hf : f ∈ LocalTypeFunctions 𝔞 Kl) : ∀ φ ∈ I, e φ ∈ LocalTypeFunctions 𝔞 Kl := fun φ hφ x hx k hk => by
  rw [← actF_mapDomain_mul_right]
  refine he _ (fun c hc => hKC (mapDomain_supp (hsupp x hx) hk c hc)) (fun c hc => ?_) φ hφ
  obtain ⟨d, k0, hk0, rfl, hd⟩ := hdec c hc
  rw [actF_mapDomain_mul_right]
  funext g
  have e1 : rt k (rt (d * k0) f) = rt (d * (k * k0)) f := by
    funext g'; simp only [SymplecticTransfer.rt]; rw [← mul_assoc d k k0, hd k hk]; simp only [mul_assoc]
  rw [e1, actF_rt_mul_of_commute x d _ f (fun c hc => hd c (hsupp x hx c hc)), hf x hx _ (Kl.mul_mem hk hk0)]
  rfl
theorem map_actF_of_comm_rt {e : (H → ℂ) →ₗ[ℂ] (H → ℂ)} {I : Submodule ℂ (H → ℂ)} {Kl : Subgroup H}
    (hcomm : ∀ k ∈ Kl, ∀ φ ∈ I, e (rt k φ) = rt k (e φ)) (x : H →₀ ℂ) (hx : ∀ c ∈ x.support, c ∈ Kl)
    (χ : H → ℂ) (hχ : χ ∈ I) : e (actF x χ) = actF x (e χ) := by
  simp only [actF, Finsupp.sum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun c hc => by rw [hcomm c (hx c hc) χ hχ]
theorem mem_localTypeFunctions_of_comm_rt {𝔞 : Set (H →₀ ℂ)} {e : (H → ℂ) →ₗ[ℂ] (H → ℂ)} {I : Submodule ℂ (H → ℂ)} {Kl : Subgroup H}
    (hcomm : ∀ k ∈ Kl, ∀ φ ∈ I, e (rt k φ) = rt k (e φ)) (hI : ∀ k ∈ Kl, ∀ φ ∈ I, rt k φ ∈ I)
    (hsupp : ∀ x ∈ 𝔞, ∀ c ∈ x.support, c ∈ Kl) {ψ : H → ℂ} (hψI : ψ ∈ I) (hψ : ψ ∈ LocalTypeFunctions 𝔞 Kl) :
    e ψ ∈ LocalTypeFunctions 𝔞 Kl := fun x hx k hk => by
  rw [← hcomm k hk ψ hψI, ← map_actF_of_comm_rt hcomm x (hsupp x hx) _ (hI k hk ψ hψI), hψ x hx k hk, map_zero]
def TyS (𝔞 : Set (H →₀ ℂ)) (Kl : Subgroup H) : Submodule ℂ (H → ℂ) where
  carrier := LocalTypeFunctions 𝔞 Kl
  add_mem' {a b} ha hb x hx k hk := by
    have e1 : rt k (a + b) = rt k a + rt k b := rfl
    have e2 : ∀ φ ψ : H → ℂ, actF x (φ + ψ) = actF x φ + actF x ψ := fun φ ψ => by
      simp only [actF, Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [← smul_add]; rfl
    rw [e1, e2, ha x hx k hk, hb x hx k hk, add_zero]
  zero_mem' x hx k hk := by
    have : rt k (0 : H → ℂ) = 0 := rfl
    rw [this]; simp [actF, Finsupp.sum]
  smul_mem' r a ha x hx k hk := by
    have e1 : rt k (r • a) = r • rt k a := rfl
    have e2 : actF x (r • rt k a) = r • actF x (rt k a) := by
      simp only [actF, Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [smul_comm]; rfl
    rw [e1, e2, ha x hx k hk, smul_zero]
end InducedModule.TypeSpaceFiniteDim
