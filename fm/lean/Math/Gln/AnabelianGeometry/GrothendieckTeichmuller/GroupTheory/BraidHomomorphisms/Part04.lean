import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem monoidHomClass_map_yy {A B F : Type} [Group A] [Group B] [FunLike F A B] [MonoidHomClass F A B]
    (φ : F) (σ : ℕ → A) (k : ℕ) : φ (yy σ k) = yy (fun i => φ (σ i)) k := by
  induction k with
  | zero => simp only [yy, map_one]
  | succ k ih => simp only [yy, map_mul, ih]

theorem monoidHomClass_map_om {A B F : Type} [Group A] [Group B] [FunLike F A B] [MonoidHomClass F A B]
    (φ : F) (σ : ℕ → A) (k : ℕ) : φ (om σ k) = om (fun i => φ (σ i)) k := by
  induction k with
  | zero => simp only [om, map_one]
  | succ k ih => simp only [om, map_mul, ih, monoidHomClass_map_yy]

theorem qq_pair_mem_DQ_of_mem_Dg (n : ℕ) (x : Hat (Br (n + 1))) (y : Hat (Br n))
    (h : (x, y) ∈ EraseStrandGraph n (sb (n + 1)) (sb n)) : (qq (n + 1) x, qq n y) ∈ EraseStrandGraphQuotient n := by
  have key : EraseStrandGraph n (sb (n + 1)) (sb n) ≤
      (EraseStrandGraphQuotient n).comap ((qq (n + 1)).toMonoidHom.prodMap (qq n).toMonoidHom) := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [Subgroup.closure_le]
      rintro z (⟨i, hi, rfl⟩ | hz)
      · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩))
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ?_))
        rw [Set.mem_singleton_iff]
        exact Prod.ext (map_pow (qq (n + 1)) _ _) (map_one (qq n))
    · exact (Subgroup.isClosed_topologicalClosure _).preimage
        ((qq (n + 1)).continuous.prodMap (qq n).continuous)
  exact key h

theorem gmap_fg_gmap_mk {I J : Type} (j : J ↪ I) (g : G (PlaneConfiguration I)) :
    profinitePathMap (fg j) (profinitePathMap mk g) = profinitePathMap mk (profinitePathMap (forgetConfiguration j) g) := by
  rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl

theorem forgetConf_basePoint (n : ℕ) : forgetConfiguration Fin.castSuccEmb (e0 (n + 2)) = e0 (n + 1) := rfl

section
variable (br : ∀ n, G (PlaneConfiguration (Fin (n + 1))) →ₜ* Hat (Br n)) (ρ : AuxiliaryTeichmullerType)

theorem exists_conj_eq_qq_br (ha : ArtinConfigurationData br)
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g))
    (n : ℕ) (a : PlaneConfiguration (Fin (n + 1))) :
    ∃ x : ProfiniteBraidModFullTwist n, ∀ g ∈ P a a, ρ n (profinitePathMap mk g) = x * qq n (br n g) * x⁻¹ := by
  have := ha.conn (n + 1)
  have hp := cls_mem (PathConnectedSpace.somePath (e0 (n + 1)) a)
  generalize cls (PathConnectedSpace.somePath (e0 (n + 1)) a) = p at hp
  refine ⟨ρ n (profinitePathMap mk p) * (qq n (br n p))⁻¹, fun g hg => ?_⟩
  have h := hc n _ (mem_Pi.2 (P.mul (P.mul (P.inv hp) hg) hp))
  simp only [map_mul, map_inv] at h
  calc ρ n (profinitePathMap mk g) = ρ n (profinitePathMap mk p) * ((ρ n (profinitePathMap mk p))⁻¹ * ρ n (profinitePathMap mk g) *
        ρ n (profinitePathMap mk p)) * (ρ n (profinitePathMap mk p))⁻¹ := by group
    _ = _ := by rw [h]; group

theorem braidRep_forget_last_conj_mem (ha : ArtinConfigurationData br) (hb : ∀ n a b, Set.BijOn (ρ n) (P a b) (AuxiliaryBraidTypeOfRank n))
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g)) (n : ℕ)
    (a : M (Fin (n + 1 + 1))) : ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a,
      (ρ (n + 1) g, u * ρ n (profinitePathMap (fg Fin.castSuccEmb) g) * u⁻¹) ∈ EraseStrandGraphQuotient n := by
  obtain ⟨q, hq, e⟩ := (hb (n + 1) (mk (e0 (n + 2))) a).surjOn (AuxiliaryBraidTypeOfRank (n + 1)).one_mem
  refine ⟨(ρ n (profinitePathMap (fg Fin.castSuccEmb) q))⁻¹,
    (AuxiliaryBraidTypeOfRank n).inv_mem ((hb n _ _).mapsTo (P.map _ hq)), fun g hg => ?_⟩
  obtain ⟨x, hx, ex⟩ := ha.onto (n + 2) _
    (mem_Pi.2 (P.mul (P.mul (P.inv hq) (mem_Pi.1 hg)) hq))
  have h := qq_pair_mem_DQ_of_mem_Dg n _ _ (ha.forgetAux n x hx)
  have hx' : profinitePathMap (forgetConfiguration Fin.castSuccEmb) x ∈ ProfiniteFundamentalGroup (e0 (n + 1)) := by
    rw [← forgetConf_basePoint]; exact mem_Pi.2 (P.map _ (mem_Pi.1 hx))
  rw [← hc _ x hx, ← hc _ _ hx', ← gmap_fg_gmap_mk, ex] at h
  simp only [map_mul, map_inv, e, inv_one, one_mul, mul_one] at h
  rw [inv_inv]
  exact h

theorem isConj_om_of_IsT (ha : ArtinConfigurationData br)
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g)) (n : ℕ)
    (A : Set (Fin (n + 1))) (a : M (Fin (n + 1))) (g : G (M (Fin (n + 1)))) (h : IsClusterTwist A a g) :
    IsConj (om (sq n) A.ncard) (ρ n g) := by
  obtain ⟨b, γ, hγ, t, -, rfl⟩ := h
  obtain ⟨x, hx⟩ := exists_conj_eq_qq_br br ρ ha hc n b
  obtain ⟨c, e⟩ := isConj_iff.1 (ha.tw n A b γ hγ)
  have e2 : qq n (om (sb n) A.ncard) = om (sq n) A.ncard := monoidHomClass_map_om (qq n) (sb n) _
  refine isConj_iff.2 ⟨ρ n t * x * qq n c, ?_⟩
  rw [map_mul, map_mul, map_inv, hx _ (cls_mem γ), ← e, map_mul, map_mul, map_inv, e2]
  group

theorem exists_conj_e3_eq_image_ev (ha : ArtinConfigurationData br)
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g))
    (b : PuncturedLine a01) (γ δ : Path b b) (h : Std b γ δ) (e : Fin 3 ≃ Option (Fin 2)) :
    ∃ c : ProfiniteBraidModFullTwist 2, ∀ w, ρ 2 (profinitePathMap (fg e.toEmbedding) (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w))) =
      c * e3 w * c⁻¹ := by
  obtain ⟨c, h1, h2⟩ := ha.tri b γ δ h e
  obtain ⟨x, hx⟩ := exists_conj_eq_qq_br br ρ ha hc 2 (((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) b)
  have k : ∀ y, profinitePathMap (fg e.toEmbedding) (profinitePathMap (inc a01) y) =
      profinitePathMap mk (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) y) := fun y => by
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
  refine ⟨x * qq 2 c, fun w => ?_⟩
  rw [K.ev_map, K.ev_map, K.ev_map, k, k, hx _ (P.map _ (cls_mem γ)), hx _ (P.map _ (cls_mem δ)),
    h1, h2, e3, ← K.ev_conj]
  simp only [map_mul, map_inv, map_pow, sq, mul_inv_rev, mul_assoc]

theorem braidRep_three_points_conj (hk : Ker) (ha : ArtinConfigurationData br) (hb : ∀ n a b, Set.BijOn (ρ n) (P a b) (AuxiliaryBraidTypeOfRank n))
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g)) :
    (∀ n a, ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a,
      (ρ (n + 1) g, u * ρ n (profinitePathMap (fg Fin.castSuccEmb) g) * u⁻¹) ∈ EraseStrandGraphQuotient n) ∧
    (∀ n A a g, IsClusterTwist A a g → IsConj (om (sq n) A.ncard) (ρ n g)) ∧
    (∀ b γ δ, Std b γ δ → ∀ e : Fin 3 ≃ Option (Fin 2), ∃ c : ProfiniteBraidModFullTwist 2, ∀ w,
      ρ 2 (profinitePathMap (fg e.toEmbedding) (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w))) = c * e3 w * c⁻¹) :=
  ⟨braidRep_forget_last_conj_mem br ρ ha hb hc, isConj_om_of_IsT br ρ ha hc, exists_conj_e3_eq_image_ev br ρ ha hc⟩
end

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
