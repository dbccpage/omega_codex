import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LargestTowerExistence

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField)

example : (∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (p : ℕ) [Fact p.Prime], p ≠ 2 → IsSubPadic p K → ∀ (L : IntermediateField K Ω) C, Cv L C →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (r : ℕ) (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : Q →* E), Continuous j → Function.Injective j →
    j.range.Normal → ∀ φ : (Ω ≃ₐ[L] Ω) →* E, Continuous φ → IsOpen (Set.range φ) → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L →
    MaxProPUnramifiedKernel L C p ≤ (φ.comp (Ge L).subtype).ker →
    ∀ (T : BranchedGaloisCover (algebraicClosure K Ω) (φ.range.comap j)) (e : T.KK →ₐ[algebraicClosure K Ω] Ω) (h : Ge L →* φ.range.comap j),
    Rep L h T e → (∀ s, j (h s) = φ s.1) →
    ((∃ (T1 : BranchedGaloisCover (algebraicClosure K Ω) (φ.range.comap j)) (θ : T1.KK →ₐ[algebraicClosure K Ω] T.KK),
      (∀ d z, θ (T1.af d z) = T.af d (θ z)) ∧ Max T1 ((φ.range.comap j).index * (r - 1) + 1)) ↔
    ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : (Ω ≃ₐ[M] Ω) →* E),
      D.Finite ∧ Function.Surjective i ∧ j.range.comap i = Ge M ∧ i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype ∧
      ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s)) ↔ FreeExtensionSubPadicProperty := by
  constructor
  · intro H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK _ _ h T e hh hR
    exact (H K Ω p h2 hK L C hc Q r a hF hP E j j1 j2 j3 φ f1 f2 e1 e2 f3 T e h hR hh).symm.trans
      ⟨fun ⟨T1, θ, a, b⟩ => ⟨_, T1, θ, b, a, rfl⟩, fun ⟨_, T1, θ, b, a, _⟩ => ⟨T1, θ, a, b⟩⟩
  · intro H K Ω _ _ _ _ _ _ _ p _ h2 hK L C hc Q _ _ _ _ _ r a hF hP E _ _ _ _ j j1 j2 j3 φ f1 f2 e1 e2 f3 T e h hR hh
    exact Iff.trans ⟨fun ⟨T1, θ, a, b⟩ => ⟨_, T1, θ, b, a, rfl⟩, fun ⟨_, T1, θ, b, a, _⟩ => ⟨T1, θ, a, b⟩⟩
      (H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK h T e hh hR).symm

theorem curveIffSolution_of_extensionTowerCorrespondence (sch : allFreeProPSchreier) (twistAux₂ : allTowerTwist) (xu : allEquivarianceExtension) (res : allTowerRestriction) (cfx : allFreeTowerIsLargest) (unq : allFreeTowerSolutionUnique) (gk : aGK) (xt : allActionExtension) (brq : ExtensionTowerCorrespondence) :
    FreeExtensionSubPadicProperty := by
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK _ _ h T e hh hR
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨hS, hD, -⟩ := brq p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  have hι := (emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨-, -, hN, l4, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C hc
  obtain ⟨h', hh', hq⟩ := exists_geometric_part_qt j1 j2 f1 e2 hN f3
  obtain rfl : h = h' := MonoidHom.ext fun s => Subtype.ext (j2 ((hh s).trans (hh' s).symm))
  have cur : ∀ M : IntermediateField K Ω, M ≤ L → Algebra.trdeg K M = 1 → ∀ (D : Set (ValuationSubring M)) (i : (Ω ≃ₐ[M] Ω) →* E),
      D.Finite → Function.Surjective i → j.range.comap i = Ge M → i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype →
      (∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s) →
      ∃ (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω), Max T r ∧
        (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ (fx _ T.af ⊤).map ε = GeometricFunctionField M := fun M hM m1 D i d1 i1 i2 i3 i4 => by
    obtain ⟨i0, hi⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 i2
    refine exists_largest_tower_of_curve gk hc hS hι ((φ.range.comap j).subtype.comp h) (continuous_subtype_val.comp hq.1) hM
      (cv_of_finite (Cv_of_le_of_trdeg_eq_one hc hM m1) d1) i0 (fun d => ?_) ?_ (i3 ▸ i.normal_ker) fun s t ht => j2 ((hi t).trans ((i4 _ _ ht).trans (hh s).symm))
    · obtain ⟨u, hu⟩ := i1 (j d)
      exact ⟨⟨u, i2.le ⟨d, hu.symm⟩⟩, j2 ((hi _).trans hu)⟩
    · ext x
      rw [← Subgroup.mem_map_iff_mem (Ge M).subtype_injective (K := MaxProPUnramifiedKernel M D p), ← i3, MonoidHom.mem_ker, MonoidHom.mem_ker,
        Subgroup.subtype_apply, ← hi, map_eq_one_iff j j2]
  refine ⟨fun ⟨M, ⟨m1, m2, D, i, d1, m3, m4, m5, m6⟩, _⟩ => ?_, fun ⟨K1, s2⟩ => existsUnique_of_exists_of_unique ?_ ?_⟩
  · obtain ⟨T0, ε, t1, t2, -⟩ := cur M m1 m2 D i d1 m3 m4 m5 m6
    exact (exists_solution_of_largestTower res hS hι hD hq.2.1 hR T0 ε t1 t2).imp fun _ h => h.1
  · obtain ⟨κ, k1, -, k3⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
    obtain ⟨T0, ε, t1, t2, t3⟩ := exists_galois_stable_largest_tower sch twistAux₂ xu cfx unq xt hc hS hK hι hD hq κ (MulEquiv.ext fun x => j2 (by simp [k1]))
      (fun s x y hy => j2 (by rw [k1, hh, hh, hy, map_mul, map_mul, map_inv])) k3 hR s2
    obtain ⟨M, hM, hC, i0, i1, ⟨D, d1, i2⟩, i3, i4⟩ := exists_curve_of_stable_largest_tower gk hc hS hι ((φ.range.comap j).subtype.comp h) κ T0 ε t1 t2 t3
    have ge : ∀ s, galoisInclusionHom₂ hM s ∈ Ge M ↔ s ∈ Ge L := fun s => (mem_geometricGroup_iff_fixes_isAlgebraic _).trans (mem_geometricGroup_iff_fixes_isAlgebraic _).symm
    obtain ⟨i, u1, u2⟩ := exists_monoidHom_glue_of_normal (Ge M) (restrictionToConstantsOpenSurjective_holds K Ω M ∅ hC).2.2.1 (galoisInclusionHom₂ hM) (j.comp i0) φ (exists_mul_inv_inclusion_mem_geometricGroup hM l4)
      (fun s x hx => (congrArg j (i3 ⟨s, (ge s).1 (hx ▸ x.2)⟩ x hx)).trans (hh _))
      (fun s x y hy => (congrArg j (i4 s x y hy)).trans (k1 s _))
    have u3 : j.range.comap i = Ge M := by
      refine le_antisymm (fun u hu => ?_) fun u hu => ⟨i0 ⟨u, hu⟩, (u1 ⟨u, hu⟩).symm⟩
      obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup hM l4 u
      have h1 : i (u * (galoisInclusionHom₂ hM s)⁻¹) ∈ j.range := ⟨_, (u1 ⟨_, hs⟩).symm⟩
      rw [map_mul, mul_mem_cancel_left (Subgroup.mem_comap.1 hu), map_inv, inv_mem_iff, u2] at h1
      exact (mul_mem_cancel_right (inv_mem ((ge s).2 (e2.le h1)))).1 hs
    refine ⟨M, hM, hC.2.1, D, i, d1, MonoidHom.range_eq_top.1 (eq_top_iff.2 (e1.ge.trans (sup_le ?_ ?_))), u3, ?_, fun s t ht => ?_⟩
    · rintro _ ⟨d, rfl⟩
      obtain ⟨x, rfl⟩ := i1 d
      exact ⟨x, u1 x⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, u2 s⟩
    · rw [← i2]
      refine le_antisymm (fun u hu => ?_) ?_
      · have h1 : u ∈ Ge M := u3.le ⟨1, (map_one j).trans hu.symm⟩
        exact ⟨⟨u, h1⟩, j2 ((u1 ⟨u, h1⟩).symm.trans (hu.trans (map_one j).symm)), rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (u1 x).trans ((congrArg j hx).trans (map_one j))
    · rw [← u2, show t = galoisInclusionHom₂ hM s from AlgEquiv.ext ht]
  · rintro M M' ⟨m1, m2, D, i, d1, m3, m4, m5, m6⟩ ⟨n1, n2, D', i', d2, n3, n4, n5, n6⟩
    obtain ⟨T0, ε, t1, t2, t3⟩ := cur M m1 m2 D i d1 m3 m4 m5 m6
    obtain ⟨T0', ε', s1, s2, s3⟩ := cur M' n1 n2 D' i' d2 n3 n4 n5 n6
    have c1 := fixedField_top_le_of_towers sch xu res cfx unq hS hι hD hq.2.1 hR T0 T0' ε ε' t1 s1 t2 s2
    have c2 := fixedField_top_le_of_towers sch xu res cfx unq hS hι hD hq.2.1 hR T0' T0 ε' ε s1 t1 s2 t2
    rw [t3, s3] at c1 c2
    have := (Cv_of_le_of_trdeg_eq_one hc m1 m2).2.2.2.1
    have := (Cv_of_le_of_trdeg_eq_one hc n1 n2).2.2.2.1
    exact le_antisymm (fun x hx => mem_of_mem_of_mem_constantExtension n1 l4 x (m1 hx) (c1 (subset_adjoin _ _ hx)))
      fun x hx => mem_of_mem_of_mem_constantExtension m1 l4 x (n1 hx) (c2 (subset_adjoin _ _ hx))
end ProPGrothendieck.FreeGroupTowers
