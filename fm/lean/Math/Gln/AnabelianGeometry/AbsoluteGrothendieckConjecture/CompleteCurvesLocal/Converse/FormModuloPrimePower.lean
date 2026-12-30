import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.InertiaTransport

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem map_eq_one_of_inertia_trivial (S : Finset (Place (Qb p) M)) {P : Type} [Group P] [Finite P] (φ : GaM M →* P)
    (hφ : IsLocallyConstant φ) (hP : IsPGroup p P)
    (h : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → Ine V O δ → φ δ = 1)
    (γ : GaM M) (hγ : FixesMaxProPUnramifiedExtension p S γ) : φ γ = 1 := by
  refine hγ φ.ker inferInstance (hφ {1}) ?_ h
  rw [Subgroup.index_ker]
  exact IsPGroup.iff_card.1 (hP.to_subgroup φ.range)

theorem heisenberg_value_at_ramified_point {E : Type} [Group E] [TopologicalSpace E] {π' : GaM M →* E} {S : Finset (Place (Qb p) M)}
    {ε : ℕ → Qb p} {g n : ℕ} {b : Fin n → Place (Qb p) M} {x : Fin n → E} {α β : Fin g → GaM M} (hπ : Grp p S π')
    (hc : IsCuspGeneratorFamily p ε S π' b x) (hr : rel (fun i => π' (α i)) (fun i => π' (β i)) x = 1) (c0 : Fin n) {k : ℕ}
    (φ : GaM M →* heisenbergZModPow₂ p k) (hφ : IsLocallyConstant φ)
    (h : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ≠ b c0 → Ine V O δ →
      φ δ = 1) (w : ZMod (p ^ k)) (hw : ∀ γ, IsCanonicalGeneratorAt₂ p ε (b c0) γ → φ γ = ⟨0, 0, w⟩) :
    ∑ i, ((φ (α i)).a * (φ (β i)).b - (φ (β i)).a * (φ (α i)).b) + w = 0 := by
  classical
  choose γ hγ hx using hc.2.2
  choose u hu using fun c => isConj_iff.1 (hx c)
  choose v hv using fun c => hπ.2.1 (u c)
  have h1 : π' (rel α β fun c => v c * γ c * (v c)⁻¹) = 1 := by
    rw [as_rel_map, ← hr]
    congr 1
    funext c
    rw [map_mul, map_mul, map_inv, hv, hu]
  have h2 := map_eq_one_of_inertia_trivial S φ hφ (Hs_pgroup p k) (fun V O δ hV => h V O δ fun e => hV ((hc.2.1 V).2 ⟨c0, e.symm⟩)) _
    ((hπ.2.2 _).1 h1)
  have h3 : ∀ c, φ (v c * γ c * (v c)⁻¹) = ⟨0, 0, if c = c0 then w else 0⟩ := fun c => by
    rw [map_mul, map_mul, map_inv]
    split_ifs with e
    · subst e
      rw [hw _ (hγ c), UniformWeights.CapQ.heisenberg_conj_central]
    · obtain ⟨O, hO⟩ := hγ c
      rw [h _ O _ (fun e' => e (hc.1 e')) hO.1, mul_one, mul_inv_cancel]
      rfl
  rw [as_rel_map] at h2
  simp only [h3, rel, heisenbergZModPow_commutator, heisenbergZModPow_prod_central] at h2
  simpa using congrArg heisenbergZModPow₂.c h2

theorem exists_heisenberg_map_ramified_at_point {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {π' : GaM M →* E} {S : Finset (Place (Qb p) M)}
    {ε : ℕ → Qb p} {g n : ℕ} {b : Fin n → Place (Qb p) M} {x : Fin n → E} {α β : Fin g → E} (hπ : Grp p S π')
    (hε : Eps p ε) (hc : IsCuspGeneratorFamily p ε S π' b x) (hr : CurveSurfaceGroup.Pre p α β x) (c1 : Fin n) (k : ℕ) {L L' : E → ℤ_[p]}
    (hL : IsHom p ⊤ L) (hL' : IsHom p ⊤ L') (hx : ∀ c, L (x c) = 0) (hx' : ∀ c, L' (x c) = 0) :
    ∃ φ : GaM M →* heisenbergZModPow₂ p k, IsLocallyConstant φ ∧ (∀ δ, (φ δ).a = PadicInt.toZModPow k (L (π' δ))) ∧
      (∀ δ, (φ δ).b = PadicInt.toZModPow k (L' (π' δ))) ∧
      (∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ≠ b c1 → Ine V O δ →
        φ δ = 1) ∧ ∃ ν, IsCanonicalGeneratorAt₂ p ε (b c1) ν ∧
        φ ν = ⟨0, 0, -PadicInt.toZModPow k (∑ i, (L (α i) * L' (β i) - L (β i) * L' (α i)))⟩ := by
  classical
  set ω := PadicInt.toZModPow k (∑ i, (L (α i) * L' (β i) - L (β i) * L' (α i))) with hω
  let A : E → heisenbergZModPow₂ p k := fun z => ⟨PadicInt.toZModPow k (L z), PadicInt.toZModPow k (L' z), 0⟩
  obtain ⟨t, ⟨ht, ha, hb, htx⟩, -⟩ := hr.2 _ (Hs_pgroup p k) (fun i => A (α i)) (fun i => A (β i))
    (fun c => ⟨0, 0, if c = c1 then -ω else 0⟩) (by
      simp only [rel, heisenbergZModPow_commutator, heisenbergZModPow_prod_central, A]
      ext
      · simp
      · simp
      · simp [hω])
  have k1 := coord_eq_toZModPow_of_generators hr t ht (·.a) (fun _ _ => rfl) L hL (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun c => by rw [htx, hx, map_zero])
  have k2 := coord_eq_toZModPow_of_generators hr t ht (·.b) (fun _ _ => rfl) L' hL' (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun c => by rw [htx, hx', map_zero])
  obtain ⟨E0, _, _, _, _, _, _, π0, hπ0⟩ := (curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) {b c1}).2.1
  obtain ⟨q, -, hq, -, hq2⟩ := capping_quotient_holds p (Qb p) M (AlgebraicClosure M) E0 E π0 π' {b c1} S ε n b x hπ0 hπ
    (Finset.singleton_subset_iff.2 ((hc.2.1 _).2 ⟨c1, rfl⟩)) hε hc
  obtain ⟨t0, -, ht0⟩ := hq2 _ t (Hs_pgroup p k) ht fun c h => by
    rw [htx, if_neg (fun e => h (by simp [e]))]
    rfl
  obtain ⟨ν, hν, hνx⟩ := hc.2.2 c1
  refine ⟨t.comp π', ht.comp_continuous hπ.1, fun δ => k1 _, fun δ => k2 _, fun V O δ hV hδ => ?_, ν, hν,
    eq_of_isConj_central ?_⟩
  · rw [MonoidHom.comp_apply, ← ht0, hq, (hπ0.2.2 δ).2 fun N _ _ _ h => h V O δ (by simpa using hV) hδ, map_one]
  · have := t.map_isConj hνx
    rwa [htx, if_pos rfl] at this

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
