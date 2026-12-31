import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem PQ_normal (n : ℕ) : (AuxiliaryBraidTypeOfRank n).Normal :=
  Subgroup.is_normal_topologicalClosure _

private theorem exists_left_inverse_of_bijOn_loops {X H : Type} [TopologicalSpace X] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H]
    (φ : G X →ₜ* H) (S : Subgroup H) (a : X) (hφ : Set.BijOn φ (P a a) S) :
    ∃ j : S →ₜ* G X, ∀ g ∈ P a a, ∀ h : S, h.1 = φ g → j h = g := by
  have : CompactSpace (P a a) := isCompact_iff_compactSpace.1 (P.compact a a)
  let e : P a a ≃ (S : Set H) := hφ.equiv φ
  have he : Continuous e :=
    (φ.continuous.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous
  have h1 : ∀ h : S, φ (e.symm h).1 = h.1 := fun h =>
    congrArg Subtype.val (e.apply_symm_apply h)
  refine ⟨⟨MonoidHom.mk' (fun h => (e.symm h).1) ?_, continuous_subtype_val.comp hc⟩, ?_⟩
  · intro x y
    refine hφ.injOn (e.symm _).2 (P.mul (e.symm x).2 (e.symm y).2) ?_
    rw [map_mul φ, h1, h1, h1]; rfl
  · intro g hg h hh
    exact hφ.injOn (e.symm h).2 hg ((h1 h).trans hh)

private def agreesAtStandardBasePoint (ρ : AuxiliaryTeichmullerType) (B : Fam) (β : BraidAuxiliaryType) : Prop :=
  ∀ n, ∀ g ∈ P (mk (e0 (n + 1))) (mk (e0 (n + 1))), ∀ h : AuxiliaryBraidTypeOfRank n, h.1 = ρ n g →
    β n h = ρ n (B (Fin (n + 1)) g)

section
variable {ρ : AuxiliaryTeichmullerType} {m : ProfiniteInt₃} {B : Fam} {β : BraidAuxiliaryType}

private theorem exists_agreesAtStandardBasePoint (hρ : ArtinModuliData ρ) (B : Fam) : ∃ β, agreesAtStandardBasePoint ρ B β := by
  choose j hj using fun n => exists_left_inverse_of_bijOn_loops (ρ n) (AuxiliaryBraidTypeOfRank n) (mk (e0 (n + 1))) (hρ.bij n _ _)
  refine ⟨fun n => (ρ n).comp ((B _).comp (j n)), fun n g hg h hh => ?_⟩
  change ρ n (B _ (j n h)) = _
  rw [hj n g hg h hh]

private theorem apply_mem_PQ_of_agrees (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n : ℕ) (h : AuxiliaryBraidTypeOfRank n) :
    β n h ∈ AuxiliaryBraidTypeOfRank n := by
  obtain ⟨g, hg, e⟩ := (hρ.bij n (mk (e0 _)) (mk (e0 _))).surjOn h.2
  rw [hK n g hg h e.symm]
  exact (hρ.bij n _ _).mapsTo ((hB.bij _ _ _).mapsTo hg)

private theorem injective_of_agreesAtStandardBasePoint (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n : ℕ) :
    Function.Injective (β n) := by
  intro h h' hh
  obtain ⟨g, hg, e⟩ := (hρ.bij n (mk (e0 _)) (mk (e0 _))).surjOn h.2
  obtain ⟨g', hg', e'⟩ := (hρ.bij n (mk (e0 _)) (mk (e0 _))).surjOn h'.2
  rw [hK n g hg h e.symm, hK n g' hg' h' e'.symm] at hh
  have h1 := (hρ.bij n _ _).injOn ((hB.bij _ _ _).mapsTo hg) ((hB.bij _ _ _).mapsTo hg') hh
  have h2 := (hB.bij _ _ _).injOn hg hg' h1
  exact Subtype.ext (by rw [← e, ← e', h2])

private theorem range_eq_PQ_of_agrees (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n : ℕ) :
    Set.range (β n) = AuxiliaryBraidTypeOfRank n := by
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    exact apply_mem_PQ_of_agrees hρ hB hK n h
  · intro hx
    obtain ⟨g, hg, e⟩ := (hρ.bij n (mk (e0 _)) (mk (e0 _))).surjOn hx
    obtain ⟨g', hg', e'⟩ := (hB.bij _ _ _).surjOn hg
    refine ⟨⟨ρ n g', (hρ.bij n _ _).mapsTo hg'⟩, ?_⟩
    rw [hK n g' hg' _ rfl, e', e]

private theorem exists_conj_gmap_fg_of_agrees (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (I : Type) [Finite I]
    (n : ℕ) (e : Fin (n + 1) ↪ I) (a : M I) : ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h : AuxiliaryBraidTypeOfRank n,
      h.1 = ρ n (profinitePathMap (fg e) g) → ρ n (profinitePathMap (fg e) (B I g)) = u * β n h * u⁻¹ := by
  obtain ⟨c, hc, hc'⟩ := hB.forgetAux I _ e a
  obtain ⟨q, hq, hq1⟩ := (hρ.bij n (fg e a) (mk (e0 _))).surjOn (AuxiliaryBraidTypeOfRank n).one_mem
  refine ⟨ρ n c * (ρ n (B _ q))⁻¹, (AuxiliaryBraidTypeOfRank n).mul_mem ((hρ.bij n _ _).mapsTo (mem_Pi.1 hc))
    ((AuxiliaryBraidTypeOfRank n).inv_mem ((hρ.bij n _ _).mapsTo ((hB.bij _ _ _).mapsTo hq))), fun g hg h hh => ?_⟩
  have hy := P.map (fg e) (mem_Pi.1 hg)
  have := hK n _ (P.mul (P.mul hq hy) (P.inv hq)) h (by
    rw [map_mul, map_mul, map_inv, hq1, hh]; group)
  rw [this, hc' g hg]
  simp only [map_mul, map_inv]
  group

private theorem exists_apply_conj_eq_of_agrees (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n : ℕ) (b : ProfiniteBraidModFullTwist n) :
    ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g g' : AuxiliaryBraidTypeOfRank n, g'.1 = b * g.1 * b⁻¹ → β n g' = u * b * β n g * (u * b)⁻¹ := by
  obtain ⟨τ, u, hu, hτ⟩ := hρ.all n (mk (e0 _)) b
  obtain ⟨v, hv, hl⟩ := exists_conj_gmap_fg_of_agrees hρ hB hK _ n τ.toEmbedding (mk (e0 _))
  refine ⟨(β n ⟨u, hu⟩)⁻¹ * v⁻¹ * u, (AuxiliaryBraidTypeOfRank n).mul_mem ((AuxiliaryBraidTypeOfRank n).mul_mem
    ((AuxiliaryBraidTypeOfRank n).inv_mem (apply_mem_PQ_of_agrees hρ hB hK n _)) ((AuxiliaryBraidTypeOfRank n).inv_mem hv)) hu, fun g g' hh => ?_⟩
  obtain ⟨y, hy, e⟩ := (hρ.bij n (mk (e0 _)) (mk (e0 _))).surjOn g.2
  have h1 := hl y (mem_Pi.2 hy) (⟨u, hu⟩ * g' * (⟨u, hu⟩ : AuxiliaryBraidTypeOfRank n)⁻¹) (by
    rw [hτ y (mem_Pi.2 hy), e]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hh]
    group)
  rw [hτ _ (mem_Pi.2 ((hB.bij _ _ _).mapsTo hy)), ← hK n y hy g e.symm, map_mul, map_mul,
    map_inv] at h1
  calc β n g' = (β n ⟨u, hu⟩)⁻¹ * v⁻¹ * (v * (β n ⟨u, hu⟩ * β n g' * (β n ⟨u, hu⟩)⁻¹) * v⁻¹) *
        v * β n ⟨u, hu⟩ := by group
    _ = _ := by rw [← h1]; group

private theorem aut_forget_last_conj_mem (eru : ErU) (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n : ℕ) :
    ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ (g : AuxiliaryBraidTypeOfRank (n + 1)) (h : AuxiliaryBraidTypeOfRank n), (g.1, h.1) ∈ EraseStrandGraphQuotient n →
      (β _ g, u * β n h * u⁻¹) ∈ EraseStrandGraphQuotient n := by
  obtain ⟨u, hu, hf⟩ := hρ.forgetAux n (mk (e0 _))
  obtain ⟨v, hv, hl⟩ := exists_conj_gmap_fg_of_agrees hρ hB hK _ n Fin.castSuccEmb (mk (e0 (n + 1 + 1)))
  refine ⟨u * v * (β n ⟨u, hu⟩)⁻¹, (AuxiliaryBraidTypeOfRank n).mul_mem ((AuxiliaryBraidTypeOfRank n).mul_mem hu hv)
    ((AuxiliaryBraidTypeOfRank n).inv_mem (apply_mem_PQ_of_agrees hρ hB hK n _)), fun g h hh => ?_⟩
  obtain ⟨y, hy, e⟩ := (hρ.bij (n + 1) (mk (e0 _)) (mk (e0 _))).surjOn g.2
  have h0 := hf y (mem_Pi.2 hy)
  rw [e] at h0
  have h2 := (EraseStrandGraphQuotient n).mul_mem ((EraseStrandGraphQuotient n).inv_mem hh) h0
  rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at h2
  have h3 := inv_mul_eq_one.1 (eru n _ h2)
  have h1 := hl y (mem_Pi.2 hy) ((⟨u, hu⟩ : AuxiliaryBraidTypeOfRank n)⁻¹ * h * ⟨u, hu⟩) (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, h3]
    group)
  have h4 := hf _ (mem_Pi.2 ((hB.bij _ _ _).mapsTo hy))
  rw [h1, ← hK _ y hy g e.symm, map_mul, map_mul, map_inv] at h4
  convert h4 using 2
  group

private theorem exists_set_fin_ncard_eq (n k : ℕ) (hk : k ≤ n) : ∃ A : Set (Fin n), A.ncard = k := by
  refine ⟨Set.range (Fin.castLE hk), ?_⟩
  rw [Set.ncard_range_of_injective (Fin.castLE_injective hk)]
  simp

private theorem exists_apply_om_eq_conj_lp (existenceProperty : TEx) (hρ : ArtinModuliData ρ) (hB : Sys m B) (hK : agreesAtStandardBasePoint ρ B β) (n k : ℕ)
    (hk : k ≤ n + 1) : ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g : AuxiliaryBraidTypeOfRank n, g.1 = om (sq n) k →
      β n g = u * lp g.1 m * u⁻¹ := by
  obtain ⟨A, rfl⟩ := exists_set_fin_ncard_eq _ k hk
  obtain ⟨y, hy⟩ := existenceProperty _ A (mk (e0 (n + 1)))
  obtain ⟨b, hb⟩ := isConj_iff.1 (hρ.tw n A _ y hy)
  obtain ⟨c, hc, hc'⟩ := hB.tw _ A _ y hy
  have hyP : y ∈ P (mk (e0 (n + 1))) (mk (e0 (n + 1))) := by
    obtain ⟨a, γ, -, t, ht, rfl⟩ := hy
    exact P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht)
  obtain ⟨u, hu, hj⟩ := exists_apply_conj_eq_of_agrees hρ hB hK n b⁻¹
  refine ⟨u * (b⁻¹ * ρ n c * b⁻¹⁻¹), (AuxiliaryBraidTypeOfRank n).mul_mem hu ((PQ_normal n).conj_mem _
    ((hρ.bij n _ _).mapsTo (mem_Pi.1 hc)) _), fun g hg => ?_⟩
  rw [hj ⟨ρ n y, (hρ.bij n _ _).mapsTo hyP⟩ g (by rw [hg]; change _ = b⁻¹ * ρ n y * _; rw [← hb]; group),
    hK n y hyP _ rfl, hc', map_mul, map_mul, map_inv, K.lp_map, ← hb, K.lp_conj, hg]
  group
end

theorem TA_holds : TA := by
  intro eru existenceProperty ρ m B hρ hB
  obtain ⟨β, hK⟩ := exists_agreesAtStandardBasePoint hρ B
  refine ⟨β, ⟨injective_of_agreesAtStandardBasePoint hρ hB hK, range_eq_PQ_of_agrees hρ hB hK, exists_apply_conj_eq_of_agrees hρ hB hK, aut_forget_last_conj_mem eru hρ hB hK,
    exists_apply_om_eq_conj_lp existenceProperty hρ hB hK⟩, fun I n e a => ?_⟩
  have : Finite I := Finite.of_equiv _ e
  exact exists_conj_gmap_fg_of_agrees hρ hB hK I n e.toEmbedding a

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
