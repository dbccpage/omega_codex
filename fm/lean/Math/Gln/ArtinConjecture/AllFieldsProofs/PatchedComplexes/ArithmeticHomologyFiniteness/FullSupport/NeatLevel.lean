import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Topology Matrix

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {p N : ℕ} {K : Type} [Field K] [NumberField K]

theorem continuous_nat (X : Side p K) : Continuous (X.nat : GA K N → GA K N) := by
  have hv : ∀ a : GA K N, ((X.nat a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) =
      idem X.P • ((a⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K))ᵀ + idem X.Pᶜ • (a : Matrix (Fin N) (Fin N) (Af K)) := fun a => rfl
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · change Continuous fun a : GA K N => ((X.nat a : GA K N) : Matrix (Fin N) (Fin N) (Af K))
    simp only [hv]
    have c1 : Continuous fun a : GA K N => ((a⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := Units.continuous_coe_inv
    have c2 : Continuous fun a : GA K N => (a : Matrix (Fin N) (Fin N) (Af K)) := Units.continuous_val
    exact (c1.matrix_transpose.const_smul (idem X.P)).add (c2.const_smul (idem X.Pᶜ))
  · change Continuous fun a : GA K N => (((X.nat a)⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K))
    simp only [← map_inv, hv, inv_inv]
    have c1 : Continuous fun a : GA K N => ((a⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := Units.continuous_coe_inv
    have c2 : Continuous fun a : GA K N => (a : Matrix (Fin N) (Fin N) (Af K)) := Units.continuous_val
    exact (c2.matrix_transpose.const_smul (idem X.P)).add (c1.const_smul (idem X.Pᶜ))

variable (p) in
def lev (S : Set (Pl K)) (J : Subgroup (GA K N)) : Subgroup (GA K N) := J ⊔ (cong p K N).map (part Sᶜ)

variable {S : Set (Pl K)} {J : Subgroup (GA K N)}

theorem part_compl_part (a : GA K N) : part Sᶜ (part S a) = 1 := by
  rw [part_part, Set.compl_inter_self, Lc.part_empty]

theorem part_part_compl (a : GA K N) : part S (part Sᶜ a) = 1 := by
  rw [part_part, Set.inter_compl_self, Lc.part_empty]

theorem part_compl_compl (a : GA K N) : part Sᶜ (part Sᶜ a) = part Sᶜ a := by
  rw [part_part, Set.inter_self]

theorem mem_lev (h : IsCompactOpenSubgroupAt S J) {a : GA K N} : a ∈ lev p S J ↔ part S a ∈ J ∧ part Sᶜ a ∈ (cong p K N).map (part Sᶜ) := by
  constructor
  · intro m
    have le : lev p S J ≤ J.comap (part S) ⊓ ((cong p K N).map (part Sᶜ)).comap (part Sᶜ) := by
      refine sup_le (fun j hj => Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩) ?_
      · rw [h.at_ j hj]; exact hj
      · rw [← h.at_ j hj, part_compl_part]; exact one_mem _
      · rintro _ ⟨u, hu, rfl⟩
        refine Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩
        · rw [part_part_compl]; exact one_mem _
        · rw [part_compl_compl]; exact ⟨u, hu, rfl⟩
    exact le m
  · rintro ⟨h1, h2⟩
    rw [← part_mul_compl S a]
    exact mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)

theorem lev_of_mem (h : IsCompactOpenSubgroupAt S J) {a : GA K N} (h1 : part S a ∈ J) (h2 : part Sᶜ a ∈ cong p K N) : a ∈ lev p S J :=
  (mem_lev h).2 ⟨h1, by rw [← part_compl_compl]; exact ⟨_, h2, rfl⟩⟩

theorem J_le_lev : J ≤ lev p S J := le_sup_left

theorem cong_le_lev (u : GA K N) (hu : u ∈ cong p K N) : part Sᶜ u ∈ lev p S J := Subgroup.mem_sup_right ⟨u, hu, rfl⟩

variable [Fact p.Prime]

theorem isOpen_lev (h : IsCompactOpenSubgroupAt S J) : IsOpen (lev p S J : Set (GA K N)) := by
  have o : IsOpen ((part S ⁻¹' (J : Set (GA K N))) ∩ (part Sᶜ ⁻¹' (cong p K N : Set (GA K N)))) :=
    h.isOpen.inter ((isLv_congruence_group (p := p)).isOpen.preimage (Lc.continuous_part Sᶜ))
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (o.mem_nhds (x := (1 : GA K N)) ⟨by rw [Set.mem_preimage, map_one]; exact one_mem _, by rw [Set.mem_preimage, map_one]; exact one_mem _⟩) ?_)
  intro a m
  exact lev_of_mem h m.1 m.2

theorem isCompact_lev (h : IsCompactOpenSubgroupAt S J) : IsCompact (lev p S J : Set (GA K N)) := by
  have e : (lev p S J : Set (GA K N)) = (fun x : GA K N × GA K N => x.1 * part Sᶜ x.2) '' ((J : Set (GA K N)) ×ˢ (cong p K N : Set (GA K N))) := by
    ext a; constructor
    · intro m
      obtain ⟨h1, u, hu, e⟩ := (mem_lev h).1 m
      exact ⟨(part S a, u), ⟨h1, hu⟩, by simp only; rw [e, part_mul_compl]⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact mul_mem (J_le_lev h1) (cong_le_lev _ h2)
  rw [e]
  exact (h.compact.prod Lc.isCompact_cong).image (continuous_fst.mul ((Lc.continuous_part Sᶜ).comp continuous_snd))

theorem isNeat_comap_lev (X : Side p K) (h : IsCompactOpenSubgroupAt S J) (neat : IsNeatAtPlaces X S J) : ArtinSoluble.L.Op.IsNeat ((lev p S J).comap X.nat) where
  isOpen := (isOpen_lev h).preimage (continuous_nat X)
  compact := by
    have e : (((lev p S J).comap X.nat : Subgroup (GA K N)) : Set (GA K N)) = X.nat '' (lev p S J : Set (GA K N)) := by
      ext a; constructor
      · intro m; exact ⟨X.nat a, m, X.nat_nat a⟩
      · rintro ⟨b, m, rfl⟩; change X.nat (X.nat b) ∈ lev p S J; rw [X.nat_nat]; exact m
    rw [e]; exact (isCompact_lev h).image (continuous_nat X)
  free γ a m fo := by
    refine neat (X.nat a) γ ?_ fo
    have : X.nat (a⁻¹ * ArtinGalois.Z.iK K N γ * a) ∈ lev p S J := m
    have e : ArtinGalois.Z.iK K N γ = rat γ := rfl
    rw [e, map_mul, map_mul, map_inv] at this
    exact this

end ArtinAllFieldsProofs.NeatLevelResolution
