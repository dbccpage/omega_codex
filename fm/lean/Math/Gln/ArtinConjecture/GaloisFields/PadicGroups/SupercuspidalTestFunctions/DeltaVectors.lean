import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ}

theorem sup_eq (u : Matrix (Fin n) (Fin n) x.K) :
    supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
theorem whittaker_unitriangular_mul₂ (hW : W ∈ σ.Wh ψ) {u : x.G n} (hu : UniT u) (g : x.G n) : W (u * g) = (ψ (supA u.val) : ℂ) * W g := by
  obtain ⟨Λ, a, h, rfl⟩ := hW
  show Λ (σ.π (u * g) a) = _
  rw [map_mul, Module.End.mul_apply, sup_eq, h u (fun i j (l : j < i) => by rw [hu i j l.le, one_apply_ne l.ne'])
    fun i => by rw [hu i i le_rfl, one_apply_eq]]
theorem const_mul_mem_whittakerModel₂ (hW : W ∈ σ.Wh ψ) (c : ℂ) : (fun g => c * W g) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, h, rfl⟩ := hW
  exact ⟨Λ, c • a, h, funext fun g => by simp⟩
theorem sum_translates_mem_whittakerModel (hW : W ∈ σ.Wh ψ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (r : ι → x.G n) :
    (fun g => ∑ i ∈ s, c i * W (g * r i)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, h, rfl⟩ := hW
  exact ⟨Λ, ∑ i ∈ s, c i • σ.π (r i) a, h, funext fun g => by simp [map_sum]⟩
theorem rightTranslate_mem_whittakerModel₃ (hW : W ∈ σ.Wh ψ) (r : x.G n) : (fun g => W (g * r)) ∈ σ.Wh ψ := by
  simpa using sum_translates_mem_whittakerModel hW {()} (fun _ => 1) fun _ => r
theorem whittaker_right_invariant_nhds_one (hW : W ∈ σ.Wh ψ) : ∃ V ∈ 𝓝 (1 : x.G n), ∀ g, ∀ h ∈ V, W (g * h) = W g := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  exact ⟨_, (σ.smooth a).mem_nhds (by simp), fun g h (e : σ.π h a = a) => by simp [map_mul, e]⟩
theorem isLocallyConstant_of_mem_whittakerModel (hW : W ∈ σ.Wh ψ) : IsLocallyConstant W := by
  obtain ⟨V, hV, h⟩ := whittaker_right_invariant_nhds_one hW
  refine (IsLocallyConstant.iff_eventually_eq W).2 fun g => ?_
  have t : Tendsto (fun y : x.G n => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const_mul g⁻¹).tendsto g
  filter_upwards [t hV] with y hy
  simpa using h g _ hy

theorem exists_J (hc : Continuous ψ) (hψ : ψ ≠ 1) (n : ℕ) : ∃ J : Subgroup (x.G n), IsOpen (J : Set (x.G n)) ∧
    J ≤ IntegralGLSubgroup x.v (Fin n) ∧ ∀ u ∈ J, ψ (supA u.val) = 1 := by
  have h := SymplecticTransfer.LB.psi_nhds hc hψ
  have hs : Continuous fun g : x.G n => supA g.val := by
    simp only [supA]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
      split_ifs
      · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv x.F x.v))).matrix_elem i j
      · exact continuous_const
  have h1 : supA (1 : x.G n).val = 0 := by
    simp only [supA]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with l
    · exact one_apply_ne l.lt.ne
    · rfl
  have hn : {g : x.G n | ψ (supA g.val) = 1} ∈ 𝓝 1 := hs.tendsto 1 (by rw [h1]; exact h)
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hn
  exact ⟨PrincipalCongruenceSubgroupGL x.v (Fin n) M, principalCongruenceSubgroupGL_open M, principalCongruenceSubgroupGL_le₄ M, fun u hu => hM u hu⟩

def Dl (ψ : AddChar x.K Circle) (J : Subgroup (x.G (m + 1))) (W : x.G (m + 1) → ℂ) : Prop :=
  ∀ p : x.G (m + 1), eA (m + 1) _ ᵥ* p.val = eA (m + 1) _ →
    (p ∈ J → W p = 1) ∧ (W p ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J)

theorem delta {σ : LocalCorrespondence.Irr x (m + 1)} (hg : σ.Generic) (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {J : Subgroup (x.G (m + 1))} (ho : IsOpen (J : Set (x.G (m + 1)))) (hK : J ≤ IntegralGLSubgroup x.v (Fin (m + 1)))
    (hJ : ∀ u ∈ J, ψ (supA u.val) = 1) : ∃ W ∈ σ.Wh ψ, Dl ψ J W ∧ W 1 = 1 := by
  obtain ⟨W₀, ⟨Λ, a, h, rfl⟩, h0⟩ := hg ψ hc hψ
  let T : σ.V →ₗ[ℂ] (x.G (m + 1) → ℂ) :=
    { toFun := fun a g => Λ (σ.π g a)
      map_add' := fun a b => funext fun g => by simp
      map_smul' := fun c a => funext fun g => by simp }
  let P : Submodule ℂ (FnL (m + 1) x.v) := LinearMap.range T
  have hmem : ∀ W ∈ P, W ∈ σ.Wh ψ := by
    rintro _ ⟨b, rfl⟩
    exact ⟨Λ, b, h, rfl⟩
  obtain ⟨W, hW, hd⟩ := WhittakerFunctionals.inKirS (ψ := ψ) (m + 1) hc hψ P
    (fun e => h0 (by
      have hm : T a ∈ P := LinearMap.mem_range_self T a
      rw [e, Submodule.mem_bot] at hm
      exact hm))
    (fun g W hW => by
      obtain ⟨b, rfl⟩ := hW
      exact ⟨σ.π g b, funext fun y => by show Λ (σ.π y (σ.π g b)) = Λ (σ.π (y * g) b); simp [map_mul]⟩)
    (fun W hW => by
      obtain ⟨V, hV, hh⟩ := whittaker_right_invariant_nhds_one (hmem W hW)
      refine isOpen_iff_mem_nhds.2 fun g (hg : SymplecticTransfer.rt g W = W) => ?_
      have t : Tendsto (fun y : x.G (m + 1) => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
        simpa using (continuous_const_mul g⁻¹).tendsto g
      filter_upwards [t hV] with y hy
      funext z
      have e := hh (z * g) _ hy
      rw [mul_assoc, mul_inv_cancel_left] at e
      exact e.trans (congrFun hg z))
    (fun W hW u hu g => whittaker_unitriangular_mul₂ (hmem W hW) hu g) J ho hK (fun u hu _ => hJ u hu)
  exact ⟨W, hmem W hW, hd, (hd 1 (by simp)).1 (one_mem J)⟩

end ArtinGaloisProofs.SupercuspidalFixedPlace
