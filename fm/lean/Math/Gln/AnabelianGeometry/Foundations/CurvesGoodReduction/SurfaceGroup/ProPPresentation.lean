import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.SurfaceGroup.DenseGenerators

namespace PadicSections
namespace V

open AbsoluteGrothendieck.CuspedSurfaceGroupWeights in
theorem ProPQuotientPresentation.univ {Γ P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [Group P] [TopologicalSpace P] [CompactSpace P] [T2Space P] {p g : ℕ}
    (hp : p.Prime) (α β : Fin g → Γ) (hPre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β (Fin.elim0 : Fin 0 → Γ))
    (q : Γ →* P) (hq : Continuous q) (hs : Function.Surjective q)
    (hker : ∀ γ : Γ, q γ = 1 ↔ ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) →
      (∃ a : ℕ, U.index = p ^ a) → γ ∈ U)
    (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) (f : Fin g × Bool → Q)
    (hf : ∀ r ∈ ({surfaceWord g} : Set (FreeGroup (Fin g × Bool))), FreeGroup.lift f r = 1) :
    ∃ φ : P →* Q, IsOpen (φ.ker : Set P) ∧ ∀ i, φ (SurfaceQuotientGenerators q α β i) = f i := by
  have hrel : rel (fun i => f (i, true)) (fun i => f (i, false)) (Fin.elim0 : Fin 0 → Q) = 1 := by
    rw [← SurfaceRelationLocallyConstant.lift_surface]; exact hf _ rfl
  obtain ⟨t, ⟨htc, htα, htβ, -⟩, -⟩ := hPre.2 Q _ _ _ hrel
  have hopen : IsOpen (t.ker : Set Γ) := htc.isOpen_fiber 1
  have hidx : ∃ a : ℕ, t.ker.index = p ^ a := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
    rw [Subgroup.index_ker t]
    have hd : Nat.card t.range ∣ p ^ n := hn ▸ Subgroup.card_subgroup_dvd_card t.range
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨m, hm⟩
  have hle : q.ker ≤ t.ker := fun γ hγ => (hker γ).mp hγ t.ker inferInstance hopen hidx
  let φ := q.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨t, hle⟩
  have hφ : ∀ γ, φ (q γ) = t γ := fun γ => q.liftOfRightInverse_comp_apply _ _ ⟨t, hle⟩ γ
  refine ⟨φ, ?_, ?_⟩
  · have hQm : Topology.IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous hs hq
    rw [← hQm.isCoinducing.isOpen_preimage]
    have hpre : q ⁻¹' (φ.ker : Set P) = t.ker := by
      ext γ
      simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, hφ]
    rw [hpre]
    exact hopen
  · rintro ⟨i, b⟩
    cases b
    · simp [SurfaceQuotientGenerators, hφ, htβ]
    · simp [SurfaceQuotientGenerators, hφ, htα]

theorem ProPQuotientPresentation.main : ProPSurfaceGroupPresentation₂ := by
  intro p hp g Γ _ _ _ _ _ _ α β hPre P _ _ q hP hq hs hker
  have := hP.grp
  have := hP.compact
  have := hP.t2
  have := hP.td
  refine ⟨hP, SurfaceGeneratorsDense.dense α β hPre q hq hs, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff.mp hr, SurfaceRelationLocallyConstant.gen_rel, hPre.1, map_one]
  · intro Q _ _ hQ f hf
    exact ProPQuotientPresentation.univ hp α β hPre q hq hs hker Q hQ f hf

end V
end PadicSections
