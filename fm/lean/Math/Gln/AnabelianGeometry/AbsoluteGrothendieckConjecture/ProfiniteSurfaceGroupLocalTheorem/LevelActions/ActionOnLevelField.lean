import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.OpenNormalSubgroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.LevelActions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup π.ker} {q : U →* F1} {EU : Subgroup E}

theorem exists_semilinear_action_extending_level (hUp : ProfiniteSurfaceGroupLocal.Up_Cut) (hTr : Tr_Cut p) (hp : p ≠ 2) (hπ : Continuous π) {g1 : ℕ}
    {α1 β1 : Fin g1 → (⊤ : Subgroup F1)} (hN : IsOpenNormalInExtension p π U) (hE : IsOpen (EU : Set E))
    (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) (hq : Up p U q)
    (hM : SurfSys p ⊤ g1 α1 β1) (ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p))) {KK : Type} [Field KK]
    [Algebra (Qb p) KK] {af : F1 →* RingAut KK} (hG : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil F1) g1) (Φ : EU →* RingAut KK)
    (s1 : ∀ d : EU, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) (Φ d : KK ≃+* KK)) (s2 : ∀ z : KK, IsOpen {d : EU | Φ d z = z})
    (a1 : ∀ u : U, Φ ⟨_, (hm u).2 u.2⟩ = af (q u)) :
    ∃ ac : E →* RingAut KK, (∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧
      (∀ z : KK, IsOpen {e : E | ac e z = z}) ∧ ∀ u : U, ac ((u : π.ker) : E) = af (q u) := by
  have := as_cpt p hπ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨κ, hκ⟩ := ac_kap p hUp hπ hN hq
  have hAr := action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho s1 s2 a1
  have hcj := extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) a1
  have T := fun e : E => hTr hp F1 g1 α1 β1 _ af _ af EU (subgroupGaloisProjection p π EU) Φ
    Φ (κ.comp EU.subtype) (π e : padicAbsGaloisGroup p) (κ e) ((hUp p π.ker U hN.1).2 _ q hq).1 hM hG hG hAr hAr
    (fun d f => ⟨hcj d f, hcj d f⟩) (hκ e).1 (ac_germ p hπ hN hE hm ho κ e)
  choose θ hθ using fun e : E => (T e).exists
  let ac : E →* RingAut (KK) := MonoidHom.mk' θ fun e e' => (T (e * e')).unique (hθ _)
    ⟨fun s => by
      change θ e (θ e' _) = _
      rw [(hθ e').1 s, (hθ e).1, map_mul]
      rfl, fun f z => by
      change θ e (θ e' _) = af _ (θ e (θ e' z))
      rw [(hθ e').2, (hθ e).2, map_mul κ]
      rfl⟩
  have hE' : ∀ d : EU, ac d = Φ d := fun d => (T d).unique (hθ _) ⟨s1 d, fun f z => by
    have h := hcj d f
    rw [mul_inv_eq_iff_eq_mul] at h
    exact DFunLike.congr_fun h z⟩
  refine ⟨ac, fun e => (hθ e).1, fun z => ?_, fun u => (hE' ⟨_, (hm u).2 u.2⟩).trans (a1 u)⟩
  refine Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer (RingAut (KK)) z).comap ac) (g := 1)
    (Filter.mem_of_superset ((hE.isOpenEmbedding_subtypeVal.isOpenMap _ (hAr.2.2.2.1 z)).mem_nhds
      ⟨1, by simp, rfl⟩) ?_)
  rintro _ ⟨d, hd, rfl⟩
  change ac d z = z
  rw [hE']
  exact hd

theorem exists_action_on_level_field (hUp : ProfiniteSurfaceGroupLocal.Up_Cut) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hTr : Tr_Cut p) (hp : p ≠ 2) (hπ : Continuous π)
    {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
    [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {Q : EU →* E1} {q : U →* π1.ker}
    {g1 : ℕ} {α1 β1 : Fin g1 → (⊤ : Subgroup π1.ker)} (hN : IsOpenNormalInExtension p π U) (hQ : Quo p π U EU π1 Q q)
    (hM : SurfSys p ⊤ g1 α1 β1) (hC : cC p g1 Γ1 E1 π1) :
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : E →* RingAut KK) (af : π1.ker →* RingAut KK),
      (∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧ (∀ z : KK, IsOpen {e : E | ac e z = z}) ∧
      (∀ u : U, ac ((u : π.ker) : E) = af (q u)) ∧ IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil π1.ker) g1 := by
  obtain ⟨hE, hm, q3, q4, q5, q6, q7, q8, q9, hq⟩ := hQ
  have := as_cpt p hπ
  have := as_cpt p q4
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -, c13, -⟩ := hC
  let af : π1.ker →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ) := Φ.comp π1.ker.subtype
  obtain ⟨p1, -, p3, -, -, p6⟩ := (hPl M π1.ker 0 (nil _) b S ρ ε
    ⟨c4, c5, fun γ => (c6 γ).trans (ProfiniteSurfaceGroupLocal.Tr.curveGroupKernel_iff_fixesMaxProPUnramifiedOutside S γ).symm⟩ c13 ⟨c2, c3, fun c => c.elim0⟩).2 af c10
  have hlin : Lin (Qb p) af := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) M s, rfl⟩ f,
    fun z => (c9 z).preimage continuous_subtype_val⟩
  have hG : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil π1.ker) g1 := by
    refine ⟨hlin, fun f => (map_eq_one_iff af p1).trans Subgroup.mem_bot.symm,
      ⟨M, _, _, inferInstance, _, inferInstance, IsScalarTower.toAlgHom (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ ρ), p3, c1⟩, nil _,
      fun c => c.elim0, fun O' => ?_⟩
    obtain ⟨V, -, v2, -⟩ := p6 O'
    exact Or.inr fun f hf => Subgroup.mem_bot.2 (v2 (fun h => ((c3 V).1 h).elim fun c _ => c.elim0) f hf)
  have ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)) := by
    convert q3 using 2
    refine le_antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨e, rfl⟩
      change ((π e : Γ) : padicAbsGaloisGroup p) ∈ Γ1
      rw [← q8]
      exact (π1 (Q e)).2
    · obtain ⟨e, he⟩ := q5 ⟨σ, hσ⟩
      obtain ⟨d, rfl⟩ := q7 e
      exact ⟨d, (q8 d).symm.trans (congrArg Subtype.val he)⟩
  have a1 : ∀ u : U, (Φ.comp Q) ⟨_, (hm u).2 u.2⟩ = af (q u) := fun u => congrArg Φ (q9 u _ rfl)
  have s1 : ∀ d : EU, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) ((Φ.comp Q) d : ProPCurveIsomorphisms.KernelFixedField₃ ρ ≃+* ProPCurveIsomorphisms.KernelFixedField₃ ρ) := fun d s => by
    rw [← q8]
    exact (c11 (Q d) (algebraMap (Qb p) M s)).trans (congrArg (algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ)) ((c7 _).1 s))
  obtain ⟨ac, h⟩ := exists_semilinear_action_extending_level p hUp hTr hp hπ hN hE hm hq hM ho hG (Φ.comp Q) s1
    (fun z => (c9 z).preimage q6) a1
  exact ⟨ProPCurveIsomorphisms.KernelFixedField₃ ρ, inferInstance, inferInstance, ac, af, h.1, h.2.1, h.2.2, hG⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.LevelActions
