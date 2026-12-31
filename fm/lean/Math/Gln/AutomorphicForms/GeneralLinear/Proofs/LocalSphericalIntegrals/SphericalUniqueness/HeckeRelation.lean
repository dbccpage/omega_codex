import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.PermutationMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def cf (v : Pl k) (I : Finset (Fin n)) : ℝ :=
  q v ^ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card

theorem hecke (hcos : St_cos) (hc : AdelicGLComponentProperties k n) (hm : ReductionTheory.MatApi (kv v) n) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ)
    (h0 : 0 < ‖ϖ.val‖) (h1 : ‖ϖ.val‖ ≤ 1) {a : Multiset ℂ} {ω : GL (Fin n) (kv v) → ℂ} (hS : Sph ϖ a ω)
    (hL : ∀ x ∈ KO v n, ∀ g, ω (x * g) = ω g) (l : Fin n → ℤ) (hl : Antitone l) (i : ℕ) (hi : i ≤ n) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard i, (cf v I : ℂ) * ω (dg fun j => ϖ ^ (l + ind I) j) =
      (√(q v) : ℂ) ^ (i * (n - i)) * a.esymm i * ω (dg fun j => ϖ ^ l j) := by
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  have h := hS.2 i hi (dg fun j => ϖ ^ l j)
  rw [← finsum_mem_eq_of_bijOn _ hbij
    (f := fun x : Finset (Fin n) × GL (Fin n) (kv v) => ω (dg fun j => ϖ ^ (l + ind x.1) j)) ?_] at h
  · refine Eq.trans ?_ h
    have hA : {x : Finset (Fin n) × GL (Fin n) (kv v) | x.1.card = i ∧ x.2 ∈ U x.1} =
        ↑((Finset.univ.powersetCard i).biUnion fun I => (U I).image fun u => (I, u)) := by
      ext ⟨I, u⟩
      simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
        Finset.mem_powersetCard, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨I, ⟨Finset.subset_univ _, h1⟩, u, h2, rfl, rfl⟩
      · rintro ⟨J, ⟨-, h1⟩, w, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    rw [hA, finsum_mem_coe_finset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_image (fun x _ y _ hxy => (Prod.mk.inj hxy).2)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 1
      unfold cf
      exact_mod_cast ((hU I).1).symm
    · intro I _ J _ hIJ
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image] at hx hx'
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨w, -, hw⟩ := hx'
      exact hIJ (congrArg Prod.fst hw).symm
  · rintro ⟨I, u⟩ ⟨-, hu⟩
    obtain ⟨huK, huU⟩ := (hU I).2 u hu
    obtain ⟨k0, hk0⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (u * dg fun j => if j ∈ I then ϖ else 1)
    dsimp only
    rw [hk0, ← mul_assoc, hS.1 _ k0.2, diagonal_zpow_add_indicator,
      show dg (fun j => ϖ ^ l j) * (u * dg fun j => if j ∈ I then ϖ else 1) =
        (dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹) * (dg (fun j => ϖ ^ l j) * dg fun j => if j ∈ I then ϖ else 1) by
        group,
      hL _ (conj_unipotent_mem_integralGL_of_antitone h0 h1 hc hm l hl u huK huU)]

end GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
