import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.SecondCohomology

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem chain_comap_of_surjective {G Φ : Type} [Group G] [Group Φ] (pr : Φ →* G) (hs : Function.Surjective pr)
    {Z A B : Subgroup G} (h : IndexPCharacterChain p Z A B) : IndexPCharacterChain p (Z.comap pr) (A.comap pr) (B.comap pr) := by
  induction h with
  | refl hle => exact IndexPCharacterChain.refl (Subgroup.comap_mono hle)
  | step B B' lam _ hl hz hle hk ih =>
    refine IndexPCharacterChain.step _ _ (lam.comp (pr.subgroupComap B)) ih ?_ ?_ (Subgroup.comap_mono hle) ?_
    · exact hl.comp (pr.subgroupComap_surjective_of_surjective B hs)
    · exact fun y hy => hz _ hy
    · exact fun y => hk (pr.subgroupComap B y)

theorem tower_comap_of_surjective {G Φ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group Φ]
    [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] (pr : Φ →* G) (hc : Continuous pr)
    (hs : Function.Surjective pr) {N : Subgroup G} {U : ℕ → Subgroup G} (h : IsCofinalOpenNormalTower N U) :
    IsCofinalOpenNormalTower (N.comap pr) fun i : ℕ => (U i).comap pr := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.comap pr, h2.preimage hc, by simp [h3], fun i => ⟨(h4 i).1.comap pr, (h4 i).2.1.preimage hc,
    Subgroup.comap_mono (h4 i).2.2.1, Subgroup.comap_mono (h4 i).2.2.2⟩, fun O hO hle => ?_⟩
  have hk : pr.ker ≤ O := fun y hy => hle (by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hy]; exact N.one_mem)
  have e : (O.map pr).comap pr = O := Subgroup.comap_map_eq_self hk
  have hq := hc.isClosedMap.isQuotientMap hc hs
  have ho : IsOpen (O.map pr : Set G) := by
    rw [← hq.isOpen_preimage, ← Subgroup.coe_comap, e]; exact hO
  obtain ⟨i, hi⟩ := h5 _ ho (by
    intro n hn
    obtain ⟨y, rfl⟩ := hs n
    exact Subgroup.mem_map_of_mem _ (hle hn))
  exact ⟨i, e ▸ Subgroup.comap_mono hi⟩

theorem as_hom_rel {Φ : Type} [Group Φ] {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) {M : Type} [CommGroup M] (l : Φ →* M) :
    l (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 1 := by
  unfold ProPSurfaceGroupDuality.surfaceRelator₄
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp only [List.ofFn_zero, List.prod_nil, mul_one]
  apply List.prod_eq_one
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  simp

theorem as_ishom_rel {Φ : Type} [Group Φ] [TopologicalSpace Φ] {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (l : Φ → ℤ_[p])
    (hl : IsHom p ⊤ l) : l (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 0 := by
  let f : Φ →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => Multiplicative.ofAdd (l y)) fun a b => by
    rw [hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _), ofAdd_add]
  exact as_hom_rel x f

theorem as_grp (hCv : SurfaceGroupFreeCoverExists p) (hDL : CorestrictedCupProductUnitMulForm p) (hLam : Lam_Cut p) (hTF : FixedClassFamilyModPNonzero p) (hOne : One_Cut p)
    (hCl : Cl_Cut p) (hEnd : End_Cut p) : GroupProperty p := by
  intro hPDQ G _ _ _ _ _ _ g a b N U c hP hS hT hne hCh hBB hNZ
  let s : ProPSurfaceGroupDuality.Gen g 0 → G := Sum.elim (fun i => (a i : G)) (Sum.elim (fun i => (b i : G)) Fin.elim0)
  obtain ⟨Φ, _, _, _, _, _, _, x, pr, hC⟩ := hCv G g s hP hS.2
  obtain ⟨i, g', a', b', l, l', hS', hl, hl', hom⟩ := hNZ
  have hC' := hC
  obtain ⟨hPΦ, ⟨e, hF⟩, hc, hs, hx, hker⟩ := hC'
  have hTΦ := tower_comap_of_surjective pr hc hs hT
  have hxk : pr (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have hxR : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ N.comap pr := by rw [Subgroup.mem_comap, hxk]; exact N.one_mem
  obtain ⟨u, hu⟩ := hDL G Φ g s x pr (U i) g' a' b' hP hC (hT.2.2.2.1 i).2.1 hS'
  obtain ⟨⟨z, hz1, hz2⟩, hz3⟩ := hu l l' hl.1 hl'.1
  have hNU : N.comap pr ≤ (U i).comap pr := Subgroup.comap_mono (hT.2.2.2.1 i).2.2.2
  have hz0 : z 1 = 0 := by
    have := hz2 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one, map_one, hl.2 1 N.one_mem] at this
    linear_combination -this
  have hInv : Inv (N.comap pr) ((U i).comap pr) z := by
    refine ⟨⟨hz1.mono hNU, fun y hy y' hy' => ?_⟩, fun v hv r hr => ?_⟩
    · rw [hz2 y (hNU hy) y' (hNU hy'), hl.2 _ hy]; ring
    · have e1 := hz2 (v * r) (Subgroup.mul_mem _ hv (hNU hr)) v⁻¹ (Subgroup.inv_mem _ hv)
      have e2 := hz2 v hv r (hNU hr)
      have e3 := hz2 v hv v⁻¹ (Subgroup.inv_mem _ hv)
      have e4 := hl.1.2 (pr v) hv (pr r) (hNU hr)
      rw [mul_inv_cancel, hz0] at e3
      rw [hl'.2 _ hr] at e2
      rw [hl.2 _ hr] at e4
      rw [e1, e2, map_mul, e4]
      linear_combination -e3
  obtain ⟨lam, h1, h2, h3⟩ := hLam G Φ g s x pr N U c hP (le_trans (by norm_num) hS.1) hC hT hne hBB
    ⟨i, z, hInv, by rw [hz3 z hz1 hz2]; exact mul_ne_zero u.ne_zero hom⟩
  obtain ⟨bb, k1, k2, k3⟩ := hTF Φ _ _ (ProPSurfaceGroupDuality.surfaceRelator₄ x) lam hPΦ ⟨_, _, hF⟩ hTΦ hxR (as_ishom_rel p x) h1 h2 h3
  have hO := hCl as_h2 hOne Φ _ _ bb hPΦ ⟨_, _, hF⟩ hTΦ k1 k2
    (fun j => by simpa using chain_comap_of_surjective p pr hs (hCh j)) k3
  have hI0 : Inv (N.comap pr) ⊤ (lam 0) := by
    have := h1.1 0
    simpa [hT.2.2.1] using this
  exact hEnd as_h2 hCv hPDQ G Φ g s x pr N (bb 0) (lam 0) hP hC hT.1 hT.2.1 hO hI0 h3

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
