import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace PadicIntIsomorphism
open Filter Topology

variable {l : ℕ} [hl : Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

def IntegersInPadicInt (l : ℕ) [Fact l.Prime] : Set ℤ_[l] := Set.range (Int.cast : ℤ → ℤ_[l])

def intOf (x : IntegersInPadicInt l) : ℤ := Classical.choose x.2

theorem intOf_spec (x : IntegersInPadicInt l) : ((intOf x : ℤ) : ℤ_[l]) = x := Classical.choose_spec x.2

theorem intOf_eq (n : ℤ) : intOf (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l) = n :=
  Int.cast_injective (intOf_spec (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l))

theorem dvd_of_norm {m : ℤ} (a : ℕ) (h : ‖(m : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(a : ℤ))) : (l : ℤ) ^ a ∣ m :=
  PadicInt.norm_int_le_pow_iff_dvd.1 h

theorem auxiliary_map_property₂ (hpro : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ N : Subgroup G, N.Normal ∧
      (N : Set G) ⊆ U ∧ ∃ a : ℕ, N.index = l ^ a) (g : G) :
    letI := IsTopologicalGroup.rightUniformSpace G
    UniformContinuous (fun x : IntegersInPadicInt l => g ^ intOf x) := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [UniformContinuous, uniformity_eq_comap_nhds_one', tendsto_comap_iff]
  rw [(nhds_basis_opens (1 : G)).tendsto_right_iff]
  rintro U ⟨h1U, hUo⟩
  obtain ⟨N, hNn, hNU, a, ha⟩ := hpro U hUo h1U
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(a : ℤ)) := zpow_pos (by exact_mod_cast hl.out.pos) _
  filter_upwards [Metric.dist_mem_uniformity hpos] with p hp
  apply hNU
  simp only [Function.comp_apply]
  have hd : (l : ℤ) ^ a ∣ intOf p.2 - intOf p.1 := by
    apply dvd_of_norm a
    have : ((intOf p.2 - intOf p.1 : ℤ) : ℤ_[l]) = (p.2 : ℤ_[l]) - p.1 := by
      push_cast [intOf_spec]; rfl
    rw [this]
    have hd' : dist p.1 p.2 < (l : ℝ) ^ (-(a : ℤ)) := hp
    rw [Subtype.dist_eq, dist_eq_norm] at hd'
    rw [norm_sub_rev]; exact hd'.le
  obtain ⟨m, hm⟩ := hd
  have hgN : g ^ (l ^ a) ∈ N := by
    have := Subgroup.pow_index_mem N g
    rwa [ha] at this
  have : g ^ intOf p.2 * (g ^ intOf p.1)⁻¹ = (g ^ (l ^ a)) ^ m := by
    rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, hm, zpow_mul]
    norm_cast
  rw [this]
  exact N.zpow_mem hgN m

theorem denseRange_integersInPadicInt_val : DenseRange (Subtype.val : IntegersInPadicInt l → ℤ_[l]) := by
  rw [DenseRange, Subtype.range_coe_subtype]
  exact PadicInt.denseRange_intCast

variable (hpro : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ N : Subgroup G, N.Normal ∧
      (N : Set G) ⊆ U ∧ ∃ a : ℕ, N.index = l ^ a) (g : G)
include hpro

def psi : ℤ_[l] → G :=
  letI := IsTopologicalGroup.rightUniformSpace G
  (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing (denseRange_integersInPadicInt_val (l := l))).extend
    (fun x : IntegersInPadicInt l => g ^ intOf x)

omit hpro in
theorem psi_def : psi (l := l) g = (letI := IsTopologicalGroup.rightUniformSpace G
  (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing (denseRange_integersInPadicInt_val (l := l))).extend
    (fun x : IntegersInPadicInt l => g ^ intOf x)) := rfl

theorem psi_cont : Continuous (psi (l := l) g) := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [psi_def]
  exact (uniformContinuous_uniformly_extend isUniformEmbedding_subtype_val.isUniformInducing
    denseRange_integersInPadicInt_val (auxiliary_map_property₂ hpro g)).continuous

theorem psi_int (n : ℤ) : psi (l := l) g (n : ℤ_[l]) = g ^ n := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [psi_def]
  have := uniformly_extend_of_ind isUniformEmbedding_subtype_val.isUniformInducing
    denseRange_integersInPadicInt_val (auxiliary_map_property₂ hpro g) (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l)
  rw [this, intOf_eq]

theorem psi_add (s t : ℤ_[l]) : psi (l := l) g (s + t) = psi g s * psi g t := by
  refine DenseRange.induction_on₂ PadicInt.denseRange_intCast ?_ (fun a b => ?_) s t
  · exact isClosed_eq ((psi_cont hpro g).comp continuous_add)
      (((psi_cont hpro g).comp continuous_fst).mul ((psi_cont hpro g).comp continuous_snd))
  · rw [← Int.cast_add, psi_int hpro, psi_int hpro, psi_int hpro, zpow_add]

def padicPowHom : Multiplicative ℤ_[l] →* G where
  toFun x := psi g x.toAdd
  map_one' := by
    have := psi_int hpro g 0
    simpa using this
  map_mul' x y := psi_add hpro g _ _

theorem continuous_padicPowHom : Continuous (padicPowHom hpro g) :=
  (psi_cont hpro g).comp continuous_toAdd

theorem psi_mul_zero {s : ℤ_[l]} (hs : psi (l := l) g s = 1) (t : ℤ_[l]) : psi g (t * s) = 1 := by
  refine DenseRange.induction_on PadicInt.denseRange_intCast t ?_ (fun n => ?_)
  · exact isClosed_eq ((psi_cont hpro g).comp (continuous_id.mul continuous_const)) continuous_const
  · have : ((n : ℤ_[l]) * s) = (n • s) := by simp [zsmul_eq_mul]
    rw [this]
    have h2 := map_zpow (padicPowHom hpro g) (Multiplicative.ofAdd s) n
    simp only [padicPowHom, MonoidHom.coe_mk, OneHom.coe_mk] at h2
    rw [← ofAdd_zsmul] at h2
    rw [toAdd_ofAdd] at h2
    rw [h2, toAdd_ofAdd, hs, one_zpow]

include hpro in
theorem psi_inj (hg : ∀ a : ℕ, g ^ (l ^ a) ≠ 1) : Function.Injective (padicPowHom hpro g) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  have hs : x.toAdd ≠ 0 := fun h => hne (by simpa using congrArg Multiplicative.ofAdd h)
  have h1 : psi (l := l) g x.toAdd = 1 := hx
  have h2 := psi_mul_zero hpro g h1 ((PadicInt.unitCoeff hs : ℤ_[l]ˣ)⁻¹ : ℤ_[l]ˣ)
  have key : (((PadicInt.unitCoeff hs)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * x.toAdd =
      (l : ℤ_[l]) ^ x.toAdd.valuation := by
    calc _ = (((PadicInt.unitCoeff hs)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) *
          ((PadicInt.unitCoeff hs : ℤ_[l]) * (l : ℤ_[l]) ^ x.toAdd.valuation) :=
          congrArg (fun y => (((PadicInt.unitCoeff hs)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * y) (PadicInt.unitCoeff_spec hs)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [key] at h2
  apply hg x.toAdd.valuation
  have := psi_int hpro g ((l ^ x.toAdd.valuation : ℕ) : ℤ)
  rw [zpow_natCast] at this
  rw [← this]
  convert h2 using 2
  push_cast; rfl

theorem psi_range : Set.range (psi (l := l) g) = ((Subgroup.zpowers g).topologicalClosure : Set G) := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    have hc : (psi (l := l) g) '' closure (Set.range (Int.cast : ℤ → ℤ_[l])) ⊆
        closure ((psi g) '' Set.range Int.cast) := image_closure_subset_closure_image (psi_cont hpro g)
    rw [PadicInt.denseRange_intCast.closure_range] at hc
    have hx := hc ⟨s, Set.mem_univ _, rfl⟩
    rw [Subgroup.topologicalClosure_coe]
    refine closure_mono ?_ hx
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [psi_int hpro]
    exact Subgroup.zpow_mem_zpowers g n
  · have hcl : IsClosed (Set.range (psi (l := l) g)) := (isCompact_range (psi_cont hpro g)).isClosed
    rw [Subgroup.topologicalClosure_coe]
    apply closure_minimal _ hcl
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ_[l]), psi_int hpro g n⟩

theorem nonempty_padicInt_equiv_closure_zpowers (hg : ∀ a : ℕ, g ^ (l ^ a) ≠ 1) :
    Nonempty (Multiplicative ℤ_[l] ≃ₜ* (Subgroup.zpowers g).topologicalClosure) := by
  have hmem : ∀ x, padicPowHom hpro g x ∈ (Subgroup.zpowers g).topologicalClosure := fun x => by
    have : padicPowHom hpro g x ∈ Set.range (psi (l := l) g) := ⟨x.toAdd, rfl⟩
    rw [psi_range hpro] at this
    exact this
  let f : Multiplicative ℤ_[l] →* (Subgroup.zpowers g).topologicalClosure :=
    (padicPowHom hpro g).codRestrict _ hmem
  have hfc : Continuous f := (continuous_padicPowHom hpro g).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => psi_inj hpro g hg (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    have : y ∈ Set.range (psi (l := l) g) := by rw [psi_range hpro]; exact hy
    obtain ⟨s, rfl⟩ := this
    exact ⟨Multiplicative.ofAdd s, rfl⟩
  let e := MulEquiv.ofBijective f hbij
  haveI : CompactSpace (Multiplicative ℤ_[l]) := inferInstanceAs (CompactSpace ℤ_[l])
  let h := (show Continuous e.toEquiv from hfc).homeoOfEquivCompactToT2
  exact ⟨{ e with continuous_toFun := hfc, continuous_invFun := h.continuous_invFun }⟩

end PadicIntIsomorphism
end G
end PadicSections
