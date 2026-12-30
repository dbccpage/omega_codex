import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.KernelTransport

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsQuotW PreservesCuspClasses₂ IsSemilinearTowerAction₂)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_map_of_continuous)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {pr : E →* Γ} {ι : D →* E}

theorem exists_continuous_mulEquiv_ker_of_exact (hι : Continuous ι) (hi : Function.Injective ι) (hk : ∀ e : E, pr e = 1 ↔ ∃ d : D, ι d = e) :
    ∃ κ : pr.ker ≃* D, Continuous κ ∧ Continuous κ.symm ∧ ∀ f : pr.ker, ι (κ f) = f := by
  let l : D →* pr.ker := ι.codRestrict pr.ker fun d => (hk _).2 ⟨d, rfl⟩
  have hb : Function.Bijective l := ⟨fun a b h => hi (congrArg Subtype.val h),
    fun f => ((hk f).1 f.2).imp fun d hd => Subtype.ext hd⟩
  have hc : Continuous (MulEquiv.ofBijective l hb).toEquiv := hι.subtype_mk _
  exact ⟨(MulEquiv.ofBijective l hb).symm, hc.continuous_symm_of_equiv_compact_to_t2, hc,
    fun f => congrArg Subtype.val ((MulEquiv.ofBijective l hb).apply_symm_apply f)⟩

theorem isQuotE_of_malnormal_of_conj_procyclic (hL : Lift_Cut) (hEnd : ProfiniteSurfaceGroupLocal.End_Cut p) (hFull : ProfiniteSurfaceGroupLocal.Full_Cut p) (hFr : ProfiniteSurfaceGroupLocal.Fr_Cut)
    (hPerf : ProfiniteSurfaceGroupLocal.PerfectnessStatement) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hpr : Continuous pr) (hs : Function.Surjective pr)
    (hι : Continuous ι) (hi : Function.Injective ι) (hk : ∀ e : E, pr e = 1 ↔ ∃ d : D, ι d = e)
    {g n : ℕ} {α β : Fin g → D} {z y y' : Fin n → D} (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hP : PreAll α β z)
    (hK : ∀ (e : E) (c : Fin n), ∃ f : D, ∀ w w' : D, ι w' = e * ι w * e⁻¹ →
      (w ∈ Cyc (z c) ↔ w' ∈ Cyc (f * z c * f⁻¹)))
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : E →* RingAut KK}
    (hS : ∀ e : E, ProPCurveIsomorphisms.Semi p (pr e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) (hO : ∀ w : KK, IsOpen {e : E | ac e w = w})
    (hT : IsGaloisTowerRamifiedAtCusps (Qb p) (ac.comp ι) ⊥ y g) (hM : Mal ⊥ y) (hy : ∀ c : Fin n, ConjCyc (y c) (z c))
    (hy' : Cyc y' = Cyc z) : IsQuotE p ι pr y' g True := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hpr
  obtain ⟨κ, k1, k2, k3⟩ := exists_continuous_mulEquiv_ker_of_exact hι hi hk
  have hb : Function.Bijective κ.toMonoidHom := κ.bijective
  have hC : lm_Cor κ.toMonoidHom ⊥ ⊥ (fun c : Fin n => κ.symm (z c)) y :=
    lm_cor_iso k1 hb (fun f => Subgroup.mem_bot) (Equiv.refl _) fun c => by simpa using hy c
  have hcy : ∀ w a : pr.ker, w ∈ Cyc a ↔ κ w ∈ Cyc (κ a) := fun w a => by
    rw [← Subgroup.mem_map_iff_mem hb.1, procyclic_map_of_continuous κ.toMonoidHom k1]
    rfl
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hq⟩ := hEnd Γ E pr g n _ _ _ KK ac hΓ hpr hs h1 h3 (preAll_map_symm κ k1 k2 hP)
    (fun e c => by
      obtain ⟨f, hf⟩ := hK e c
      refine ⟨κ.symm f, fun w => ?_⟩
      rw [hcy, hcy]
      simpa using hf (κ w) (κ (MulAut.conjNormal e w)) (by rw [k3, k3]; rfl))
    (malnormal_of_correspondence hC (isClosed_singleton (x := (1 : D))) hM)
    ⟨hS, hO, lm_gt (af' := ac.comp ι) hC (fun f => congrArg ac (k3 f).symm) hT⟩
  have c1 : Continuous (κ.toMonoidHom.comp ρ) := k1.comp hq.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hε, hγ⟩ := id hq
  obtain ⟨ε', e1, e2⟩ := exists_canonicalGenerators_of_generator_change hL h1 c1 hy' hε fun c => (hγ c).imp fun γ h =>
    ⟨h.1, by simpa using κ.toMonoidHom.map_isConj h.2⟩
  obtain ⟨Φ', hq'⟩ := exists_curveQuotient_transport_along_kernelIso (ι := pr.ker.subtype) (ι' := ι) κ.toMonoidHom k1 hb k3 hq e1 e2
  obtain ⟨e, he⟩ := hFr D g n α β z h1 hP
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := id hq'
  have hSe : S = Finset.univ.map ⟨b, q2⟩ := Finset.ext fun W => by simp [q3]
  have hc : S.card = n := by rw [hSe]; simp
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hnum : 2 * g + n - 1 + 1 = 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card := by rw [q1, hc]; omega
  exact ⟨M, _, _, _, _, _, b, S, _, a, ε', Φ', hq', hPerf (Qb p) M D S _ _ e hne q4 q5 q6 he (by omega) hnum,
    fun _ => hFull M D S _ _ e hne q4 q5 q6 he hnum⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
