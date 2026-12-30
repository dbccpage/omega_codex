import Gln.AnabelianGeometry.Foundations.Curves.Residues.FiniteRankTrace

noncomputable section
namespace PadicSections.G.CommutatorTracePairing
open FiniteRankTrace₂ LinearMap
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def cm (p : K →ₗ[k] K) (g : K) : K →ₗ[k] K := p ∘ₗ mulLeft k g - mulLeft k g ∘ₗ p
theorem cm_ap (p : K →ₗ[k] K) (g x : K) : cm p g x = p (g * x) - g * p x := rfl

def tau (p : K →ₗ[k] K) (h : ∀ g, HasFiniteRank₂ (cm p g)) : K →ₗ[k] K →ₗ[k] k :=
  LinearMap.mk₂ k (fun f g => ft (cm p g ∘ₗ mulLeft k f))
    (fun a b c => by
      rw [← finiteRankTrace_add ((h _).right _) ((h _).right _)]; congr 1; ext x; simp [add_mul])
    (fun a b c => by
      rw [smul_eq_mul, ← finiteRankTrace_smul₂ ((h _).right _)]; congr 1; ext x; simp)
    (fun a b c => by
      rw [← finiteRankTrace_add ((h _).right _) ((h _).right _)]; congr 1; ext x; simp [add_mul, cm_ap]; ring)
    (fun a b c => by
      rw [smul_eq_mul, ← finiteRankTrace_smul₂ ((h _).right _)]; congr 1; ext x; simp [cm_ap, smul_sub])

theorem tau_ap (p : K →ₗ[k] K) (h : ∀ g, HasFiniteRank₂ (cm p g)) (f g : K) :
    tau p h f g = ft (cm p g ∘ₗ mulLeft k f) := rfl

theorem leib (p : K →ₗ[k] K) (h : ∀ g, HasFiniteRank₂ (cm p g)) (f g g' : K) :
    tau p h f (g * g') = tau p h (f * g') g + tau p h (f * g) g' := by
  have e : cm p g' ∘ₗ mulLeft k (f * g) = (cm p g' ∘ₗ mulLeft k f) ∘ₗ mulLeft k g := by
    ext x; simp [mul_assoc]
  simp only [tau_ap]
  rw [e, ← ft_comp_comm ((h _).right _), ← finiteRankTrace_add ((h _).right _) (((h _).right _).left _)]
  congr 1; ext x
  simp only [cm_ap, comp_apply, mulLeft_apply, LinearMap.add_apply]
  ring_nf

theorem exact0 (p : K →ₗ[k] K) (h : ∀ g, HasFiniteRank₂ (cm p g)) (hp : ∀ x, p (p x) = p x) (g : K) :
    tau p h 1 g = 0 := by
  have e : cm p g ∘ₗ mulLeft k 1 = (cm p g ∘ₗ p) ∘ₗ p + (cm p g ∘ₗ (LinearMap.id - p)) ∘ₗ (LinearMap.id - p) := by
    ext x; simp [hp]
  have e1 : p ∘ₗ (cm p g ∘ₗ p) = 0 := by ext x; simp [hp, cm_ap]
  have e2 : (LinearMap.id - p) ∘ₗ (cm p g ∘ₗ (LinearMap.id - p)) = 0 := by ext x; simp [hp, cm_ap]
  rw [tau_ap, e, finiteRankTrace_add (((h _).right _).right _) (((h _).right _).right _),
    ← ft_comp_comm ((h _).right _), ← ft_comp_comm ((h _).right _), e1, e2, finiteRankTrace_zero₂, add_zero]

theorem glob {ι : Type} (S : Finset ι) (p : ι → K →ₗ[k] K) (h : ∀ i g, HasFiniteRank₂ (cm (p i) g))
    (R L : Submodule k K) [FiniteDimensional k L] (f g : K) (hf : ∀ x ∈ R, f * x ∈ R)
    (hg : ∀ x ∈ R, g * x ∈ R) (h1 : ∀ i ∈ S, ∀ x, x - p i x ∈ R)
    (h2 : ∀ x ∈ R, ∑ i ∈ S, (x - p i x) - x ∈ L) : ∑ i ∈ S, tau (p i) (h i) f g = 0 := by
  have e : cm (∑ i ∈ S, (LinearMap.id - p i)) g = (-1 : k) • ∑ i ∈ S, cm (p i) g := by
    ext x
    simp only [cm_ap, LinearMap.sum_apply, LinearMap.sub_apply, id_apply, neg_smul, one_smul,
      LinearMap.neg_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hZ := ft_commutator_comp_eq_zero R (mulLeft k f) (mulLeft k g) (∑ i ∈ S, (LinearMap.id - p i))
    (fun x => mul_left_comm f g x) hf hg
    (fun x => by rw [LinearMap.sum_apply]; exact R.sum_mem fun i hi => h1 i hi x)
    (HasFiniteRank₂.of_le L fun x => by
      have := h2 x x.2
      simpa only [comp_apply, LinearMap.sub_apply, LinearMap.sum_apply, id_apply, Submodule.subtype_apply] using this)
    (by
      show HasFiniteRank₂ (cm _ g)
      rw [e]; exact (HasFiniteRank₂.sum S _ fun i => h i g).smul _)
  change ft (cm _ g ∘ₗ _) = 0 at hZ
  have e2 : (∑ i ∈ S, cm (p i) g) ∘ₗ mulLeft k f = ∑ i ∈ S, cm (p i) g ∘ₗ mulLeft k f := by
    ext x; simp [LinearMap.sum_apply]
  rw [e, smul_comp, finiteRankTrace_smul₂ ((HasFiniteRank₂.sum S _ fun i => h i g).right _), e2,
    finiteRankTrace_sum S _ fun i => (h i g).right _] at hZ
  simpa [tau_ap] using hZ
end PadicSections.G.CommutatorTracePairing
