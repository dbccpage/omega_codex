import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.ConjugateTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.LevelPairs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.QuotientAction

namespace AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Tw AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N V N' V' : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]
  {KK' : Type} [Field KK'] [Algebra (Qb p) KK'] {LL : Type} [Field LL] [Algebra (Qb p) LL]

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem cE_nz_comm (e : E) (Y : Subgroup π.ker) : cE π e (nz Y) = nz (cE π e Y) := by
  ext a
  rw [mem_cE_iff, mem_normaliser_iff_conj_eq, mem_normaliser_iff_conj_eq, ← cE_eq_cE_iff π (e := e), cE_cj_eq_cj_conjNormal, ← MulAut.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, MulAut.one_apply]
omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem mem_levelVertexStabiliser_of_normalises {e : E} (hI : Im p N V' = V) (h1 : e ∈ MarkedGraphOfGroups.ExtensionNormaliser π N) (h2 : e ∈ MarkedGraphOfGroups.ExtensionNormaliser π V') : e ∈ Sv π N V := by
  refine ⟨h1, (mem_extNormaliser_iff_conj_eq π).2 ?_⟩
  rw [← hI, Im, cE_sup_distrib, cE_inf_distrib, cE_nz_comm, cE_Op_comm, (mem_extNormaliser_iff_conj_eq π).1 h1, (mem_extNormaliser_iff_conj_eq π).1 h2]

theorem tower_embedding_aux (hT : towerTransportTwoGroups p) (hp : p ≠ 2) (H : vertexMarkedQuotient x N V q g1 y X EU)
    (ho : IsOpen (((Sv π N V).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    (hc' : IsClosed (Sv π N' V' : Set E))
    (ho' : IsOpen (((Sv π N' V').map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    (hn : N ≤ nz N') (hI : Im p N V' = V) {ac : Sv π N V →* RingAut KK} (h : Tw π x N V ac)
    {ac' : Sv π N' V' →* RingAut KK'}
    (s1 : ∀ e : Sv π N' V', ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac' e : KK' ≃+* KK'))
    (s2 : ∀ w : KK', IsOpen {e : Sv π N' V' | ac' e w = w})
    (i : LL →ₐ[Qb p] KK') {bf : D →* RingAut LL} (hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) bf ⊥ y g1)
    (b1 : ∀ w' : KK', (∃ l : LL, i l = w') ↔
      ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w')
    (b2 : ∀ (u : V) (γ' : Sv π N' V'), (γ' : E) = (u : π.ker) → ∀ l : LL, i (bf (q u) l) = ac' γ' (i l)) :
    ∃ j : KK →ₐ[Qb p] KK',
      (∀ (γ : Sv π N V) (γ' : Sv π N' V'), (γ : E) = γ' → ∀ w : KK, j (ac γ w) = ac' γ' (j w)) ∧
      ∀ w' : KK', (∃ w : KK, j w = w') ↔
        ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w' := by
  have inj : Function.Injective i := (i : LL →+* KK').injective
  let s : (MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ Sv π N' V' : Subgroup E) →* Sv π N' V' := Subgroup.inclusion inf_le_right
  have mul : ∀ (a b : Sv π N' V') (w : KK'), ac' (a * b) w = ac' a (ac' b w) := fun a b w => by rw [map_mul]; rfl
  obtain ⟨Φ, hΦ⟩ := ProfiniteSurfaceGroupLocal.Tr.exists_ringAut_hom_restrict_of_stable (ac'.comp s) i fun e l => by
    refine ((b1 _).2 fun o γ ho hγ => ?_).imp fun _ h => h.symm
    have h3 : MulAut.conjNormal (e : E)⁻¹ o ∈ Op p N := by
      rw [← mem_cE_iff, cE_Op_comm, (mem_extNormaliser_iff_conj_eq π).1 e.2.1]; exact ho
    have h4 := (b1 (i l)).1 ⟨l, rfl⟩ _ ((s e)⁻¹ * γ * s e) h3 (by
      rw [MulAut.conjNormal_apply, inv_inv, ← hγ]; rfl)
    show ac' γ (ac' (s e) (i l)) = ac' (s e) (i l)
    conv_rhs => rw [← h4]
    rw [← mul, ← mul]
    congr 2
    group
  have hΦ' : ∀ (e : (MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ Sv π N' V' : Subgroup E)) (l : LL), i (Φ e l) = ac' (s e) (i l) :=
    fun e l => (hΦ e l).symm
  have ex : ∀ u : V, ∃ (a : V) (γ' : Sv π N' V'), q a = q u ∧ (γ' : E) = (a : π.ker) ∧
      (u : π.ker) * (a : π.ker)⁻¹ ∈ Op p N := fun u => by
    obtain ⟨o, h1, a, ha, e⟩ := id_mem_Im.1 (hI.symm ▸ u.2 : (u : π.ker) ∈ Im p N V')
    have hV : a ∈ V := hI ▸ Subgroup.mem_sup_left ha
    have h2 : (u : π.ker) * a⁻¹ ∈ Op p N := by rw [e, mul_inv_cancel_right]; exact h1
    refine ⟨⟨a, hV⟩, ⟨a, (coe_NE π).2 (hn ha.1), (coe_NE π).2 ha.2⟩, ?_, rfl, h2⟩
    rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, H.ker]; exact h2
  have semi : ∀ d : (MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ Sv π N' V' : Subgroup E), ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) (Φ d : LL ≃+* LL) :=
    fun d t => inj (by
      rw [i.commutes]
      refine (hΦ' d _).trans ?_
      rw [i.commutes]
      exact s1 (s d) t)
  have hle : EU ⊓ Sv π N' V' ≤ MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ Sv π N' V' := inf_le_inf_right _ H.en
  have b3 : tw_Sd N V q EU bf (EU ⊓ Sv π N' V') (Φ.comp (Subgroup.inclusion hle)) := by
    refine ⟨fun e he => ⟨he.1, mem_levelVertexStabiliser_of_normalises hI (H.en he.1) he.2.2⟩, (EU.isClosed_of_isOpen H.eo).inter hc',
      tw_open H.pc hc' H.eo ho', fun w => ?_, fun d => semi _, fun l => ?_, fun u d hd => RingEquiv.ext fun l => inj ?_⟩
    · obtain ⟨u, rfl⟩ := H.qs w
      obtain ⟨a, γ', e1, e2, -⟩ := ex u
      exact ⟨a, e1, (H.vS a).1, e2 ▸ γ'.2⟩
    · have : Continuous (s.comp (Subgroup.inclusion hle)) := continuous_subtype_val.subtype_mk _
      convert (s2 (i l)).preimage this using 1
      ext d
      show Φ _ l = l ↔ ac' (s _) (i l) = i l
      rw [← hΦ', inj.eq_iff]
    · exact (hΦ' _ l).trans (b2 u _ hd l).symm
  obtain ⟨af, a2, a1, a3⟩ := tw_ofTw H ho h
  obtain ⟨θ, ⟨t1, t2⟩, -⟩ := tw_T hT hp H H a2 hG a3 b3 (e := 1) (cE_one_left π N).symm (cE_one_left π V).symm
  have t2' : ∀ (u : V) (z : KK), θ (af (q u) z) = bf (q u) (θ z) := fun u z => by
    rw [t2]; exact congrArg (fun t : V => bf (q t) _) (Subtype.ext (by simp [vertexConjHom]))
  have t1' : ∀ c : Qb p, θ (algebraMap (Qb p) KK c) = algebraMap (Qb p) LL c := fun c => by
    rw [t1, map_one]; rfl
  refine ⟨i.comp (AlgEquiv.ofRingEquiv (f := θ) t1'), fun γ γ' hγ w => ?_, fun w' => ?_⟩
  · let d : (MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ Sv π N' V' : Subgroup E) := ⟨γ, γ.2.1, hγ ▸ γ'.2⟩
    have h3 := (tw_T hT hp H H a2 hG a3 b3 (level_eq_conj_of_mem_levelVertexStabiliser γ.2) (vertex_eq_conj_of_mem_levelVertexStabiliser γ.2)).unique (y₁ := (ac γ : KK ≃+* KK).trans θ)
      (y₂ := θ.trans (Φ d : LL ≃+* LL))
      ⟨fun c => by rw [RingEquiv.trans_apply, h.1 γ c, t1'], fun u z => by
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, stabiliser_action_vertexConjHom H a1, t2']⟩
      ⟨fun c => by rw [RingEquiv.trans_apply, t1', semi d], fun u z => by
        obtain ⟨a, δ, e1, e2, e3⟩ := ex u
        have e4 : q (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser γ.2) u) = q (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser γ.2) a) := by
          rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul, H.ker]
          conv_lhs => rw [level_eq_conj_of_mem_levelVertexStabiliser γ.2, ← cE_Op_comm]
          exact (conjNormal_mem_cE_iff π _).2 e3
        refine inj ?_
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, t2', e4, ← e1, hΦ', b2 a δ e2,
          b2 _ (s d * δ * (s d)⁻¹) (by simp [vertexConjHom, e2, s, d]), hΦ', ← mul, ← mul, inv_mul_cancel_right]⟩
    have h4 : s d = γ' := Subtype.ext hγ
    exact (congrArg i (DFunLike.congr_fun h3 w)).trans (h4 ▸ hΦ' d _)
  · rw [← b1]
    exact ⟨fun ⟨w, hw⟩ => ⟨θ w, hw⟩, fun ⟨l, hl⟩ => ⟨θ.symm l, by simpa using hl⟩⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
