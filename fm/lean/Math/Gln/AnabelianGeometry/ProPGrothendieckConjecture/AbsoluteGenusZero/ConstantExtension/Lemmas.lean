import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {k k' K F : Type} [Field k] [Field k'] [IsAlgClosed k'] [Field K] [Field F] [Algebra k K] [Algebra k' F] {n : ℕ}
  {C : Fin n → IntermediateField k K} {D : Fin n → IntermediateField k' F} (J : K →+* F) (r : ∀ i, Ge (D i) →* Ge (C i))
  (Φ : CurveHomProduct p C ≃ₗ[ℂ_[p]] CurveHomProduct p D)

theorem exists_geometricGroup_eq_conj {s : Set F} {M : IntermediateField k' F} (hM : M = adjoin k' s) (A u : RingAut F) (h1 : ∀ z ∈ s, A (u (A.symm z)) = z) (h2 : ∀ c, A (u (A.symm (algebraMap k' F c))) = algebraMap k' F c) :
    ∃ v : Ge M, ∀ z, v.1 z = A (u (A.symm z)) :=
  ⟨geometricElementOfFixing _ (A * u * A⁻¹) (hM ▸ ringAut_eq_of_mem_adjoin _ 1 _ h1 h2), fun _ => rfl⟩

theorem conj_mem_correspondences (hD : ∀ i, D i = adjoin k' (J '' C i)) (rc : ∀ i, Continuous (r i)) (rs : ∀ i, Function.Surjective (r i)) (re : ∀ i u z, J ((r i u).1 z) = u.1 (J z))
    (hΦ : ∀ l i x, (Φ l i).1 x = (l i).1 (r i x))
    (ex : ∀ a : K ≃ₐ[k] K, ∃ A : RingAut F, (∀ z, A (J z) = J (a z)) ∧ ∀ c, A (algebraMap k' F c) = algebraMap k' F c)
    (B : Module.End ℂ_[p] (CurveHomProduct p C)) (hB : B ∈ CurveCorrespondenceOperators p C) : Φ.conj B ∈ CurveCorrespondenceOperators p D := by
  obtain ⟨i, j, a, N, f, hf, hB⟩ := hB
  obtain ⟨A, a1, a2⟩ := ex a
  have a3 : ∀ z, A.symm (J z) = J (a.symm z) := fun z => A.symm_apply_eq.2 (by rw [a1, a.apply_symm_apply])
  have a4 : ∀ c, A.symm (algebraMap k' F c) = algebraMap k' F c := fun c => A.symm_apply_eq.2 (a2 c).symm
  let N' : OpenNormalSubgroup (Ge (D j)) :=
    { toSubgroup := N.toSubgroup.comap (r j), isOpen' := N.isOpen'.preimage (rc j), isNormal' := inferInstance }
  have hf' : ∀ u z, (f u).1 z = a (u.1.1 (a.symm z)) := fun u z => by rw [← hf, a.apply_symm_apply]
  have key : ∀ (u : N') z, A (u.1.1 (A.symm (J z))) = J ((f ⟨r j u.1, u.2⟩).1 z) := fun u z => by rw [a3, ← re, a1, hf']
  choose f' hf1 using fun u : N' => exists_geometricGroup_eq_conj (hD i) A u.1.1.toRingEquiv
    (by rintro _ ⟨z, hz, rfl⟩; exact (key u z).trans (congrArg J ((f _).1.commutes ⟨z, hz⟩)))
    fun c => by
      rw [a4]
      exact (congrArg A (u.1.1.commutes ⟨_, IntermediateField.algebraMap_mem _ c⟩)).trans (a2 c)
  have rf : ∀ u, r i (f' u) = f ⟨r j u.1, u.2⟩ := fun u => Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [re, hf1]; exact key u z))
  have fm : ∀ x y, f (x * y) = f x * f y := fun x y => Subtype.ext (AlgEquiv.ext fun z => by
    show _ = (f x).1 ((f y).1 z)
    rw [hf', hf', hf', a.symm_apply_apply]; rfl)
  refine ⟨i, j, AlgEquiv.ofRingEquiv (f := A) a2, N', f', fun u z => ?_, fun l => ?_⟩
  · show _ = A _
    rw [hf1, show A.symm (AlgEquiv.ofRingEquiv (f := A) a2 z) = z from A.symm_apply_apply z]; rfl
  obtain ⟨l, rfl⟩ := Φ.surjective l
  have e : Φ.conj B (Φ l) = Φ (B l) := by rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
  refine ⟨fun m hm => Subtype.ext (funext fun x => ?_), fun u => ?_⟩
  · rw [e, hΦ, (hB l).1 m hm]; rfl
  · have s := finsum_quotient_comap_conjNormal (r j) (rs j) N.toSubgroup (fun x => (l i).1 (f x)) (fun x y => (congrArg (l i).1 (fm x y)).trans (span_padicComplexHoms_map_mul (l i) _ _)) ⟨r j u.1, u.2⟩
    rw [e]
    refine (hΦ _ _ _).trans (((hB l).2 ⟨r j u.1, u.2⟩).trans (s.symm.trans (finsum_congr fun t => ?_)))
    refine Eq.symm ((hΦ _ _ _).trans (congrArg (l i).1 ((rf _).trans (congrArg f (Subtype.ext ?_)))))
    show r j (t.out * u.1 * t.out⁻¹) = r j t.out * r j u.1 * (r j t.out)⁻¹
    rw [map_mul, map_mul, map_inv]

omit [IsAlgClosed k'] in
theorem symmetry_extends_constantExtension (hD : ∀ i, D i = adjoin k' (J '' C i)) (re : ∀ i u z, J ((r i u).1 z) = u.1 (J z)) (hΦ : ∀ l i x, (Φ l i).1 x = (l i).1 (r i x)) {g0 σ a ρ} (h : IsCurvePermutingAction C g0 σ a ρ) (g : RingAut k')
    (A : Fin n → RingAut F) (a1 : ∀ i z, A i (J z) = J (a i z)) (a2 : ∀ i c, A i (algebraMap k' F c) = algebraMap k' F (g c)) :
    IsCurvePermutingAction D g σ A (Φ.conj ρ) := by
  refine fun i => ⟨a2 i, by rw [hD, hD]; exact map_mem_adjoin_image_iff J _ _ g _ _ (a1 i) (a2 i) (h i).2.1, fun l u v e => ?_⟩
  obtain ⟨l, rfl⟩ := Φ.surjective l
  rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply, hΦ, hΦ]
  exact (h i).2.2 l _ _ fun z => J.injective (by rw [re, ← a1, e, ← a1, re])
end ProPGrothendieck.AbsoluteGenusZero
