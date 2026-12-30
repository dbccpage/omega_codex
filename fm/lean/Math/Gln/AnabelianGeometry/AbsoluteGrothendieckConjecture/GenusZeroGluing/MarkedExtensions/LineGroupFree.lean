import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.InertiaOutside
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.Freeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (l : ℕ) [Fact l.Prime]
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

def co_j : (Ω ≃ₐ[RatFunc (AA K Ω)] Ω) ≃* Geo K Ω :=
  MulEquiv.ofBijective ((iota K Ω).codRestrict (Geo K Ω) ge_iota_geo)
    ⟨fun _ _ h => AlgEquiv.ext fun z => congrArg (fun g : Geo K Ω => (g : Ω ≃ₐ[RatFunc K] Ω) z) h,
      fun g => ⟨kap g.1 g.2, Subtype.ext (ge_iota_kap _ _)⟩⟩

theorem inL_iff_inG {n : ℕ} (y : Fin n → K) (σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) :
    InL l K y ((co_j σ : Geo K Ω) : Ω ≃ₐ[RatFunc K] Ω) ↔ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension l (geS K Ω y) σ := by
  classical
  have hgal := ge_gal (K := K) (Ω := Ω)
  have := isGalois_ratFunc_closure (K := K) (Ω := Ω)
  have hjc : Continuous (co_j (K := K) (Ω := Ω)) := ge_iota_cont.subtype_mk _
  have hjc' : Continuous (co_j (K := K) (Ω := Ω)).symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (co_j (K := K) (Ω := Ω)).toEquiv) hjc
  constructor
  · rintro ⟨h, hV⟩ N hN hNo ⟨a, ha⟩ hI
    have h1 := hV (N.comap (co_j (K := K) (Ω := Ω)).symm.toMonoidHom) (hN.comap _) (hNo.preimage hjc')
      ⟨a, (Subgroup.index_comap_of_surjective (f := (co_j (K := K) (Ω := Ω)).symm.toMonoidHom) N
        (co_j (K := K) (Ω := Ω)).symm.surjective).trans ha⟩ (by
        rintro δ ⟨O, b, h1, h2, h3⟩
        obtain ⟨σ', rfl⟩ := (co_j (K := K) (Ω := Ω)).surjective δ
        obtain ⟨a', rfl, hne, hpos, -⟩ := ge_at h1
        show (co_j (K := K) (Ω := Ω)).symm (co_j σ') ∈ N
        rw [MulEquiv.symm_apply_apply]
        refine hI (pl O h1.2.1 hne) O σ' (fun hS => ?_) ⟨rfl, h3.2⟩
        rcases Finset.mem_insert.1 hS with e | e
        · have h4 := ord_X_nonneg_of_ord_pos hpos
          have h5 := ge_Pi K Ω
          rw [← e] at h5
          omega
        · obtain ⟨c, -, e⟩ := Finset.mem_image.1 e
          have h5 := ge_Pt K Ω (algebraMap K (AA K Ω) (y c))
          rw [e] at h5
          exact h2 c (by rw [ge_uniq hpos h5, ← IsScalarTower.algebraMap_apply]))
    have h2 : (co_j (K := K) (Ω := Ω)).symm (co_j σ) ∈ N := h1
    rwa [MulEquiv.symm_apply_apply] at h2
  · intro hInG
    refine ⟨(co_j σ).2, fun V hN hVo ⟨a, ha⟩ hVO => ?_⟩
    exact hInG (V.comap (co_j (K := K) (Ω := Ω)).toMonoidHom) (hN.comap _) (hVo.preimage hjc)
      ⟨a, (Subgroup.index_comap_of_surjective (f := (co_j (K := K) (Ω := Ω)).toMonoidHom) V
        (co_j (K := K) (Ω := Ω)).surjective).trans ha⟩
      (fun V' O δ hV' hI => hVO (co_j δ) (ge_out y V' hV' O hI.1 δ hI.2))

theorem line_group_free_on_conj_canonical_generators {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    (hc : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) {m : ℕ} {y : Fin (m + 2) → K} (hy : Function.Injective y)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {π : Geo K Ω →* F} (hπ : Continuous π) (hs : Function.Surjective π)
    (hk : ∀ γ : Geo K Ω, π γ = 1 ↔ InL l K y (γ : Ω ≃ₐ[RatFunc K] Ω)) :
    ∃ z : Fin (m + 2) → F, Fre l z ∧ ∀ c : Fin (m + 2), ∃ ν : Geo K Ω,
      Can K ζ (algebraMap K Ω (y c)) (ν : Ω ≃ₐ[RatFunc K] Ω) ∧ IsConj (π ν) (z c) := by
  classical
  have hp : l.Prime := Fact.out
  have hgal := ge_gal (K := K) (Ω := Ω)
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  have hjc : Continuous (co_j (K := K) (Ω := Ω)) := ge_iota_cont.subtype_mk _
  have hG : CurveSurfaceGroup.Grp l (geS K Ω y) (π.comp (co_j (K := K) (Ω := Ω)).toMonoidHom) :=
    ⟨hπ.comp hjc, hs.comp (co_j (K := K) (Ω := Ω)).surjective, fun σ => (hk (co_j σ)).trans (inL_iff_inG l y σ)⟩
  let L : ℕ → ℕ+ := fun e => ⟨l ^ e, pow_pos hp.pos e⟩
  choose ε e1 e2 using fun e : ℕ => ge_root_A (K := K) (L e).pos (hζ (L e))
  have hε : CurveSurfaceGroup.Eps l ε := fun e => ⟨e2 e, (algebraMap (AA K Ω) Ω).injective (by
    rw [map_pow, e1, e1]
    have h1 : L (e + 1) = L e * ⟨l, hp.pos⟩ := Subtype.ext (pow_succ l e)
    rw [h1]; exact hc (L e) ⟨l, hp.pos⟩)⟩
  obtain ⟨hP, hnu⟩ := (CurveSurfaceGroup.curveGroupExists_holds l (AA K Ω) (RatFunc (AA K Ω)) Ω (geS K Ω y)).2.2 F _ hG
  obtain ⟨OI, hOI⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds l (AA K Ω) (RatFunc (AA K Ω)) Ω ε (gePi K Ω) hε).1
  obtain ⟨νI, hνI⟩ := hnu ε hε _ OI hOI
  have fin : ∀ c : Fin (m + 2), ∃ σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω,
      CurveSurfaceGroup.IsCanonicalGeneratorAt₂ l ε (gePt K Ω (algebraMap K (AA K Ω) (y c))) σ ∧
      Can K ζ (algebraMap K Ω (y c)) (co_j σ : Geo K Ω) := by
    intro c
    obtain ⟨ν, O, h1, h2, h3⟩ := (canonical_generators_exist_conj K Ω ζ (y c) hζ hc).1
    obtain ⟨a', ha', hne, hpos, hu⟩ := ge_at h1
    obtain rfl : a' = algebraMap K (AA K Ω) (y c) :=
      (algebraMap (AA K Ω) Ω).injective (by rw [ha', ← IsScalarTower.algebraMap_apply])
    have e : (co_j (kap ν h2.1) : Geo K Ω) = ⟨ν, h2.1⟩ := Subtype.ext (ge_iota_kap _ _)
    refine ⟨kap ν h2.1, ⟨O, ?_⟩, by rw [e]; exact ⟨O, h1, h2, h3⟩⟩
    rw [← place_eq_of_ord_xm_pos hpos (ge_Pt K Ω _)]
    refine CurveSurfaceGroup.canonicalGenerator_of_uniformiser l ⟨rfl, h2.2⟩ hu fun e r hr => ?_
    rw [e1]
    exact h3 (L e) r (by rw [← ha', ← algebraMap_xm_eq_X_sub]; exact hr)
  choose σ s1 s2 using fin
  let b : Fin (m + 2 + 1) → Place (AA K Ω) (RatFunc (AA K Ω)) :=
    Fin.snoc (fun c => gePt K Ω (algebraMap K (AA K Ω) (y c))) (gePi K Ω)
  let x : Fin (m + 2 + 1) → F := Fin.snoc (fun c => π (co_j (σ c))) (π (co_j νI))
  have hne : ∀ c : Fin (m + 2), gePt K Ω (algebraMap K (AA K Ω) (y c)) ≠ gePi K Ω := fun c e => by
    have h4 := ord_X_nonneg_of_ord_pos (ge_Pt K Ω (algebraMap K (AA K Ω) (y c)))
    have h5 := ge_Pi K Ω
    rw [← e] at h5
    omega
  have hC : CurveSurfaceGroup.IsCuspGeneratorFamily l ε (geS K Ω y) (π.comp (co_j (K := K) (Ω := Ω)).toMonoidHom) b x := by
    refine ⟨Fin.snoc_injective_of_injective (fun c c' e => hy ((algebraMap K (AA K Ω)).injective
      (ge_uniq (ge_Pt K Ω _) (by have e' : gePt K Ω _ = gePt K Ω _ := e; rw [e']; exact ge_Pt K Ω _))))
      (by rintro ⟨c, e⟩; exact hne c e), fun V => ?_, fun c => ?_⟩
    · rw [Fin.exists_fin_succ']
      simp only [b, geS, Fin.snoc_castSucc, Fin.snoc_last, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun h => h.symm.imp id Eq.symm, fun h => h.symm.imp Eq.symm id⟩
    · refine Fin.lastCases ?_ (fun i => ?_) c
      · simp only [b, x, Fin.snoc_last]
        exact ⟨νI, ⟨OI, hνI⟩, IsConj.refl _⟩
      · simp only [b, x, Fin.snoc_castSucc]
        exact ⟨σ i, s1 i, IsConj.refl _⟩
  obtain ⟨g, α, β, x', hg, hx', hPre⟩ := CurveSurfaceGroup.curveGroupTypeLe_holds l (AA K Ω) (RatFunc (AA K Ω)) Ω F _ (geS K Ω y) ε _ b x
    hG hε hC (by omega)
  rw [FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero] at hg
  obtain rfl : g = 0 := by omega
  refine ⟨_, pro_l_freeness l F (m + 2) α β x' hP ⟨by omega, by omega, hPre.1, hPre.2⟩, fun c => ⟨co_j (σ c), s2 c, ?_⟩⟩
  have h1 := hx' c.castSucc
  simp only [x, Fin.snoc_castSucc] at h1
  exact h1

end
end AbsoluteGrothendieck.GenusZeroProLGluing
