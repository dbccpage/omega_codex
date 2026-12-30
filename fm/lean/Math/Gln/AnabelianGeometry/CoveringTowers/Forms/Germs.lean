import Gln.AnabelianGeometry.CoveringTowers.Forms.Steps
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Derived

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Filter Topology

variable {p g k : ℕ} [Fact p.Prime]

section

variable {G : ProfiniteGrp.{0}}

theorem OpenRep.exists_conjugate {H : OpenSubgroup G} (R : OpenRep p H) (γ : G) :
    ∃ (H' : OpenSubgroup G) (R' : OpenRep p H'), R'.character = fun σ => R.character (γ⁻¹ * σ * γ) := by
  let c : G →* G := (MulAut.conj γ).symm.toMonoidHom
  have hc : Continuous c := (by fun_prop : Continuous fun σ : G => γ⁻¹ * σ * γ)
  refine ⟨H.comap c hc, ⟨R.dim, R.rep.comp ⟨c.subgroupComap H.toSubgroup,
    (hc.comp continuous_subtype_val).subtype_mk _⟩⟩, funext fun σ => ?_⟩
  by_cases h : c σ ∈ H.toSubgroup
  · exact (Subtype.val_injective.extend_apply _ _ (⟨σ, h⟩ : (H.comap c hc).toSubgroup)).trans
      (Subtype.val_injective.extend_apply (fun x => (R.rep x).trace) 0 ⟨c σ, h⟩).symm
  · exact (Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact h a.2)).trans
      (Function.extend_apply' (f := Subtype.val) (fun x => (R.rep x).trace) 0 (c σ)
        fun ⟨a, ha⟩ => h (ha ▸ a.2)).symm

theorem eventually_character_eq_dim {X : Level p g k G} (θ : ArtinType p X) (h : X.group) :
    ∀ᶠ e in 𝓝 1, θ.character (h⁻¹ * e * h) = θ.dim := by
  have ho : IsOpen (θ.domain : Set X.group) := θ.base.isOpen.preimage X.proj.continuous
  filter_upwards [((ho.isOpenMap_subtype_val _ θ.isOpen_ker).preimage
    (by fun_prop : Continuous fun e => h⁻¹ * e * h)).mem_nhds (x := 1)
      ⟨(1 : θ.domain), θ.rep.map_one, by simp⟩]
  rintro e ⟨x, hx : θ.rep x = 1, he : _ = h⁻¹ * e * h⟩
  rw [← he]
  exact (Subtype.val_injective.extend_apply _ _ x).trans ((congrArg Matrix.trace hx).trans (by simp))

end

variable {K : Type} [Field K] [NumberField K] {X : Level p g k (galoisGroup K)}

theorem hasWeilGerm_comp_iff {Δ : Type} [Group Δ] [TopologicalSpace Δ] {Y : Extension Δ (galoisGroup K)}
    (f : Y.Surjection X) (s : X.group → PadicAlgCl p) :
    HasWeilGerm Y (fun y => s (f.hom y)) ↔ HasWeilGerm X s := by
  have : map f.hom (𝓝 1) = 𝓝 1 := by
    simpa using (Profinite.isOpenMap_of_surjective f.hom f.surjective).map_nhds_eq
      (x := 1) f.hom.continuous.continuousAt
  simp only [HasWeilGerm, ← this, eventually_map, f.proj_hom]

theorem hasWeilGerm_iff_of_eventually (hG : GermStep K p) {s : X.group → PadicAlgCl p}
    {t : galoisGroup K → PadicAlgCl p} (h : ∀ᶠ e in 𝓝 1, s e = t (X.proj e)) :
    HasWeilGerm X s ↔ IsWeilGerm t := by
  refine ⟨fun ⟨t', ht', h'⟩ => hG.congr t' t ?_ ht', fun ht => ⟨t, ht, h⟩⟩
  have := (Profinite.isOpenMap_of_surjective X.proj X.proj_surjective).nhds_le 1
  rw [map_one] at this
  exact this ((h.and h').mono fun _ h => h.2.symm.trans h.1)

theorem hasWeilGerm_inducedFamily_iff (hG : GermStep K p) (Θ : ArtinSystem p X)
    (R : ∀ i, OpenRep p (Θ.type i).base) {N : Subgroup X.group}
    (hN : {i | (Θ.type i).IsTrivialOn N}.Finite) :
    HasWeilGerm X (inducedFamily Θ R N) ↔ ∀ i, (Θ.type i).IsTrivialOn N → IsWeilGerm (R i).character := by
  let : Fintype {i // (Θ.type i).IsTrivialOn N} := hN.fintype
  let (i : Θ.index) : Fintype (X.group ⧸ (Θ.type i).domain) := @Fintype.ofFinite _ <|
    Subgroup.quotient_finite_of_isOpen _ ((Θ.type i).base.isOpen.preimage X.proj.continuous)
  let I := Σ i : {i // (Θ.type i).IsTrivialOn N}, (X.group ⧸ (Θ.type i).domain) × Fin (Θ.type i).dim
  choose H S hS using fun j : I => (R j.1).exists_conjugate (X.proj j.2.1.out)
  have : ∀ᶠ e in 𝓝 1, inducedFamily Θ R N e = ∑ j, (S j).character (X.proj e) := by
    filter_upwards [eventually_all.2 fun j : I => eventually_character_eq_dim (Θ.type j.1) j.2.1.out]
      with e he
    rw [inducedFamily, ArtinSystem.sum, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Fintype.sum_sigma]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun h => ?_
    rw [he ⟨i, h, 0, Θ.dim_pos i⟩]
    simp only [hS]
    exact ((Fin.sum_const _ _).trans (nsmul_eq_mul _ _)).symm
  rw [hasWeilGerm_iff_of_eventually hG (t := fun σ => ∑ j, (S j).character σ) this, hG.sum]
  refine ⟨fun h i hi => ?_, fun h j => hS j ▸ hG.conj _ _ (h _ j.1.2)⟩
  let j : I := ⟨⟨i, hi⟩, default, 0, Θ.dim_pos i⟩
  simpa [hS, mul_assoc] using hG.conj _ (X.proj j.2.1.out)⁻¹ (h j)

end MainClauses.AnabelianReciprocity.Tower.Forms
