import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData)
def ExtensionFibreAtPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ Q E : Type) [Group Γ] [TopologicalSpace Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] r (B : Subgroup Γ) In (g n : ℕ) (α β : Fin g → Q) (x : Fin n → Q) (j : Q →* E) (π : E →* Γ) (κ : E →* MulAut Q),
  p ≠ 2 → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → CuspedSurfaceGroupWeights.MarkSys p α β x → isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π →
  (∀ q, π (j q) = 1) → (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, MarkedLine.PreservesMarks p x (κ e) (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) → HasWeightsZeroOneOn₂ (π ⁻¹' B) (r ∘ π) (κ ·) →
  ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E') (_ : TotallyDisconnectedSpace E')
    (π' : E' →* k.fixingSubgroup) (ε : Q ≃* π'.ker) (m : B.comap π →* E'), FiniteDimensional ℚ_[p] k ∧ Continuous ε ∧ Continuous ε.symm ∧ Continuous m ∧ Function.Surjective m ∧
    (∀ e, (π' (m e)).1 = r (π e) ∧ ∀ q, ε (κ e q) = MulAut.conjNormal (m e) (ε q)) ∧ MarkedGraphOfGroups.Hyp p π' (ε ∘ α) (ε ∘ β) (ε ∘ x) ∧
    (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π' (ε ∘ x) → CrossedProductExtension.IsCurveE p (π'.ker.subtype.comp ε.toMonoidHom) π' x g)
theorem ZL2_of_LQ (lq : CentralInertiaQuotient) : ExtensionFibreAtPoint := by
  intro p _ Γ Q E _ _ _ _ _ _ _ _ _ _ _ _ _ r B In g n α β x j π κ hp ix mk P cj ij c s i3 i1 ine st w
  have : CompactSpace (B.comap π) := isCompact_iff_compactSpace.1 (P.cl.preimage c).isCompact
  obtain ⟨pw, -, pz, -⟩ := MarkedLine.padicPowers_holds₄ p Q ix
  obtain ⟨k, E', _, _, _, _, _, _, π', ε, m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lq p Q (B.comap π) g n α β x (j.codRestrict _ fun q => show π (j q) ∈ B from i3 q ▸ one_mem B)
    (r.comp (π.comp (Subgroup.subtype _))) (κ.comp (Subgroup.subtype _)) hp (fun U o _ => ix ⟨U, o⟩) mk (cj.subtype_mk _) (fun a b e => ij (congrArg Subtype.val e))
    (P.cr.comp (c.comp continuous_subtype_val)) (Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
      filter_upwards [P.nb _ univ_mem]
      rintro _ ⟨t, -, b, rfl⟩
      obtain ⟨e, rfl⟩ := s t
      exact ⟨⟨e, b⟩, rfl⟩)) (fun e q => ⟨Subtype.ext (i1 e q), show r (π (j q)) = 1 by rw [i3, map_one]⟩) (fun e h => ine e (P.bi _ e.2 h)) (fun i => by
      obtain ⟨u, u1, u2, -⟩ := (pz (x i) 1 _).2 rfl
      refine ⟨u, u1, u2, fun e => ?_⟩
      obtain ⟨t, h⟩ := (st e).2
      refine ⟨t i, ?_⟩
      have := ((pz _ _ _).1 ⟨u, u1, u2, rfl⟩).trans ((pz _ _ _).1 (h i)).symm
      erw [this]
      simp [mul_assoc]) fun O f cf => Submodule.span_mono (by
        rintro ψ ⟨b1, b2, l, b3, b4⟩
        exact ⟨b1, b2, l, b3, ((continuous_subtype_val.tendsto' (1 : B.comap π) 1 rfl).eventually b4).mono fun e h _ => h e.2⟩) (w O f cf)
  refine ⟨k, E', _, _, ‹_›, ‹_›, ‹_›, ‹_›, π', ε, m, a1, a2, a3, a4, a5, fun e => ⟨a6 e, fun q => Subtype.ext ?_⟩, a8, fun ns => ?_⟩
  · rw [MulAut.conjNormal_apply, a7, a7, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext (i1 e q))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := a8
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ζ, Φ, t⟩ := CrossedProductExtension.localTheoremOneCusp_holds₂ p hp _ E' π' g n _ _ _ h1 h2 h3 h4 h5 h6 h7 ns
  obtain ⟨σ, rfl⟩ : ∃ σ : _ →* Q, ε.toMonoidHom.comp σ = ρ := ⟨ε.symm.toMonoidHom.comp ρ, by ext; simp⟩
  have e : (ε.toMonoidHom.comp σ).ker = σ.ker := by ext; simp
  unfold CrossedProductExtension.Fx at Φ t
  revert Φ
  rw [e]
  rintro Φ ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩
  refine ⟨M, _, _, ‹_›, _, ‹_›, b, S, σ, a, ζ, Φ, t1, t2, t3, (a3.comp t4).congr fun _ => ε.symm_apply_apply _, fun y => (t5 (ε y)).imp fun _ h => ε.injective h, fun γ => by simpa using t6 γ,
    t7, t8, t9, t10, t11, t12, t13, fun i => ?_⟩
  obtain ⟨O, γ, o1, o2, o3, o4⟩ := t14 i
  exact ⟨O, γ, o1, o2, by simpa using ε.symm.toMonoidHom.map_isConj o3, o4⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
