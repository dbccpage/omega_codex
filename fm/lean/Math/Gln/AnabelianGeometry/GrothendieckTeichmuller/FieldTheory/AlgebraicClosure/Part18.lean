import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem continuous_of_finite_quotients {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (φ : A →* H)
    (h : ∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
      (ρ : H →ₜ* Γ), ∀ᶠ a in nhds (1 : A), ρ (φ a) = 1) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun U hU => ?_
  rw [map_one] at hU
  obtain ⟨V, hVU, hV, h1⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  have := h (H ⧸ N.toSubgroup) ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  rw [Filter.mem_map]
  filter_upwards [this] with a ha
  exact hVU (hN ((QuotientGroup.eq_one_iff _).1 ha))

private theorem eventually_nhds_one_fixes (w : RatFuncClosure₂) : ∀ᶠ a in nhds (1 : GeometricGaloisGroup₂), a.1 w = w :=
  ((stabilizer_isOpen_of_isIntegral (K := RatFunc ℚ) w).preimage
    (continuous_subtype_val : Continuous fun a : GeometricGaloisGroup₂ => a.1)).mem_nhds (one_mem (MulAction.stabilizer RatFuncAbsoluteGaloisGroup w))

theorem galoisAlgebraStatement1_holds : galoisAlgebraStatement1 := by
  intro inv c1 c3 nl desc av a1 a2 a3 a4 a5 J S hS
  let j : Qb →+* ℂ := J.comp (algebraMap Qb RatFuncClosure₂)
  have hJ : IsRingMapOverConstants j J := ⟨fun _ => rfl, fun v _ w _ => ⟨map_add J v w, map_mul J v w⟩⟩
  obtain ⟨hk, hroot, -⟩ := av.2.2.2.2.2.2.2 J tt av.1
  refine ⟨?_, fun x π hπ => ⟨Set.Subset.antisymm ?_ fun g hg => ?_, fun S' x' π' i hπ' hi a => ?_⟩⟩
  · let x : Lf S := ⟨J tt, fun h => hk (hS.2 h)⟩
    have ex : ∀ a : GeometricGaloisGroup₂, ∃ g, Act J (fun w => J (a.1 w)) x x g := fun a =>
      a1 j J _ tt S x x hS.1 hJ ⟨fun c => congrArg J (a.2 c), fun v _ w _ =>
        ⟨by simp only [map_add], by simp only [map_mul]⟩⟩ av.1 rfl
        (congrArg J (a.1.commutes RatFunc.X).symm)
    choose φ hφ using ex
    have hm : ∀ a b, φ (a * b) = φ a * φ b := fun a b =>
      a2 J _ tt S x x _ _ hS av.1 rfl (hφ (a * b))
        (a3 _ _ _ S x x x _ _ (hφ b) ((inv _ _ S x x _ (hφ a)).1 b.1))
    refine ⟨x, ⟨MonoidHom.mk' φ hm, continuous_of_finite_quotients _ fun Γ _ _ _ _ ρ => ?_⟩, hS, rfl, hφ⟩
    obtain ⟨Y, _, p, e, hp, he, hv⟩ := c3 (Lf S) Γ ρ (nl S hS.1).1
    obtain ⟨f, hf, hinj⟩ := desc S Y p hS.1 hp hS.2 x
    have hr : p (e (x, 1)) = x := he _
    obtain ⟨w, hw, hJw⟩ : ∃ w ∈ IntegralOverRatPolynomial, J w = f (e (x, 1)) := by
      obtain ⟨q, hq, hc, h0⟩ := hf
      refine hroot q _ hq hc ?_
      have := h0 (e (x, 1))
      rwa [hr] at this
    filter_upwards [eventually_nhds_one_fixes w] with a ha
    obtain ⟨s, ⟨hs, ms⟩, -⟩ := c1 _ Y p hp (e (x, 1)) x (φ a) (by rw [hr]; exact (hφ a).1)
    have e1 : J (a.1 w) = f s := (hφ a).2 Y p hp f hf _ s hr hs ms w hw hJw
    rw [ha, hJw] at e1
    obtain rfl := hinj hr hs e1
    exact ((hv _ _ _ _ _ ms).trans (mul_one _)).symm
  · rintro _ ⟨a, rfl⟩
    exact (hπ.2.2 a).1
  · obtain ⟨a, ha⟩ := a5 j J S x hS.1 hJ hπ.2.1 g hg
    exact ⟨a, a2 J _ tt S x x _ _ hS av.1 hπ.2.1 (hπ.2.2 a) ha⟩
  · have hx : i x' = x := Subtype.ext ((hi x').trans (hπ'.2.1.trans hπ.2.1.symm))
    have h := a4 _ _ S' S x' x' _ X i (fun n => by
      rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _])
      (fun z => by rw [eval_X, hi]) (hπ'.2.2 a)
    rw [hx] at h
    exact a2 J _ tt S x x _ _ hS av.1 hπ.2.1 h (hπ.2.2 a)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
