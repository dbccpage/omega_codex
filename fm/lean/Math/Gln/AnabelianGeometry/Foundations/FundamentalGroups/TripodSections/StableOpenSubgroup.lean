import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem comap_index {G G' : Type} [Group G] [Group G'] (W : Subgroup G) (f : G' →* G)
    [W.FiniteIndex] : (W.comap f).index ≠ 0 := by
  have h1 : (W.normalCore.comap f).index ≠ 0 := by
    rw [Subgroup.index_comap]
    have := W.normalCore_normal
    exact fun h => Subgroup.FiniteIndex.index_ne_zero (H := W.normalCore)
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_normal _ _))
  exact fun h => h1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le
    (Subgroup.comap_mono W.normalCore_le)))

theorem exists_open_normal_inter_ker_le {E Γ0 : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group Γ0] [TopologicalSpace Γ0] [IsTopologicalGroup Γ0] [CompactSpace Γ0]
    (π : E →* Γ0) (hπ : Continuous π) [CompactSpace π.ker]
    (W : Subgroup Γ0) (hW : IsOpen (W : Set Γ0)) (s : W →* E) (hs : Continuous s)
    (hsπ : ∀ g, π (s g) = g)
    (U : Subgroup π.ker) (hUo : IsOpen (U : Set π.ker))
    (hUs : ∀ e : E, ∀ f : π.ker, f ∈ U → ∀ f' : π.ker, (f' : E) = e * f * e⁻¹ → f' ∈ U) :
    ∃ N : Subgroup E, N.Normal ∧ IsOpen (N : Set E) ∧ ∀ f : π.ker, (f : E) ∈ N → f ∈ U := by
  classical
  let UE : Subgroup E := U.map π.ker.subtype
  have hUEn : UE.Normal := ⟨fun n hn e => by
    obtain ⟨f, hf, rfl⟩ := hn
    have hm : e * (f : E) * e⁻¹ ∈ π.ker := (MonoidHom.normal_ker π).conj_mem _ f.2 e
    exact ⟨⟨_, hm⟩, hUs e f hf ⟨_, hm⟩ rfl, rfl⟩⟩
  let H : Subgroup E := s.range ⊔ UE
  have hmemH : ∀ e : E, e ∈ H ↔ ∃ g : W, ∃ b ∈ UE, s g * b = e := by
    intro e
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul]
    constructor
    · rintro ⟨a, ⟨g, rfl⟩, b, hb, rfl⟩; exact ⟨g, b, hb, rfl⟩
    · rintro ⟨g, b, hb, rfl⟩; exact ⟨s g, ⟨g, rfl⟩, b, hb, rfl⟩
  have htr : ∀ f : π.ker, (f : E) ∈ H → f ∈ U := by
    intro f hf
    obtain ⟨g, b, hb, hgb⟩ := (hmemH _).mp hf
    obtain ⟨b', hb', rfl⟩ := hb
    have hg : g = 1 := by
      have h1 := congrArg π hgb
      have hb1 : π (b' : E) = 1 := b'.2
      have hf1 : π (f : E) = 1 := f.2
      simp only [Subgroup.coe_subtype, map_mul, hsπ, hb1, hf1, mul_one] at h1
      exact Subtype.ext h1
    rw [hg, map_one, one_mul] at hgb
    have : b' = f := Subtype.ext hgb
    exact this ▸ hb'
  let Wt : Subgroup E := W.comap π
  have hWto : IsOpen (Wt : Set E) := hW.preimage hπ
  have hπW : ∀ e : Wt, π e ∈ W := fun e => e.2
  let ρ : Wt → E := fun e => (e : E) * (s ⟨π e, hπW e⟩)⁻¹
  have hρc : Continuous ρ := by
    have h1 : Continuous (fun e : Wt => (⟨π e, hπW e⟩ : W)) :=
      Continuous.subtype_mk (hπ.comp continuous_subtype_val) _
    exact continuous_subtype_val.mul ((hs.comp h1).inv)
  have hρk : ∀ e : Wt, ρ e ∈ π.ker := by
    intro e
    rw [MonoidHom.mem_ker]
    simp only [ρ, map_mul, map_inv, hsπ]
    exact mul_inv_cancel _
  obtain ⟨O, hOo, hOU⟩ := isOpen_induced_iff.mp hUo
  have hHo : IsOpen (H : Set E) := by
    apply Subgroup.isOpen_of_mem_nhds H (g := 1)
    have hA : IsOpen ((Subtype.val : Wt → E) '' (ρ ⁻¹' O)) :=
      hWto.isOpenMap_subtype_val _ (hOo.preimage hρc)
    refine Filter.mem_of_superset (hA.mem_nhds ⟨1, ?_, rfl⟩) ?_
    · show ρ 1 ∈ O
      have h1 : ((1 : π.ker) : E) ∈ O := by
        have : (1 : π.ker) ∈ ((π.ker.subtype) ⁻¹' O : Set π.ker) := by
          show (1 : π.ker) ∈ Subtype.val ⁻¹' O
          rw [hOU]; exact U.one_mem
        exact this
      have e1 : ρ 1 = 1 := by
        simp only [ρ]
        have : (⟨π ((1 : Wt) : E), hπW 1⟩ : W) = 1 := Subtype.ext (by simp)
        rw [this, map_one, inv_one, mul_one]; rfl
      rw [e1]; exact h1
    · rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, hmemH]
      refine ⟨⟨π e, hπW e⟩, (s ⟨π e, hπW e⟩)⁻¹ * ρ e * s ⟨π e, hπW e⟩, ?_, ?_⟩
      · have hk : ρ e ∈ π.ker := hρk e
        have hU : (⟨ρ e, hk⟩ : π.ker) ∈ U := by
          have : (⟨ρ e, hk⟩ : π.ker) ∈ (Subtype.val ⁻¹' O : Set π.ker) := he
          rw [hOU] at this; exact this
        have h := hUEn.conj_mem _ ⟨⟨ρ e, hk⟩, hU, rfl⟩ (s ⟨π e, hπW e⟩)⁻¹
        rw [inv_inv] at h
        exact h
      · simp only [ρ]; group
  have hWc : CompactSpace W :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen W hW).isCompact
  have hWtc : IsCompact (Wt : Set E) := by
    have hK : IsCompact (Set.range fun q : π.ker × W => (q.1 : E) * s q.2) :=
      isCompact_range ((continuous_subtype_val.comp continuous_fst).mul (hs.comp continuous_snd))
    convert hK using 1
    ext e; constructor
    · intro he
      exact ⟨(⟨ρ ⟨e, he⟩, hρk _⟩, ⟨π e, he⟩), by simp [ρ]⟩
    · rintro ⟨q, rfl⟩
      show π _ ∈ W
      have hq : π (q.1 : E) = 1 := q.1.2
      rw [map_mul, hsπ, hq, one_mul]; exact q.2.2
  have : CompactSpace Wt := isCompact_iff_compactSpace.mp hWtc
  have hfin1 : Finite (Wt ⧸ H.subgroupOf Wt) :=
    Subgroup.quotient_finite_of_isOpen _ (hHo.preimage continuous_subtype_val)
  have hWfi : W.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen W hW
    exact Subgroup.finiteIndex_of_finite_quotient
  have hWti : Wt.index ≠ 0 := comap_index W π
  have hHi : H.index ≠ 0 := by
    have h2 : (H ⊓ Wt).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right]
      refine mul_ne_zero ?_ hWti
      show (H.subgroupOf Wt).index ≠ 0
      exact Subgroup.index_ne_zero_of_finite
    exact fun h => h2 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le inf_le_left))
  have : H.FiniteIndex := ⟨hHi⟩
  refine ⟨H.normalCore, H.normalCore_normal, ?_, fun f hf => htr f (H.normalCore_le hf)⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hHo))

end G
end PadicSections
