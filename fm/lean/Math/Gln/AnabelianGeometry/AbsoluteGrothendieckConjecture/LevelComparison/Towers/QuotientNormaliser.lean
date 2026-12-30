import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.VertexProjection

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem surfaceType_comp_of_conjCyc (hPl : ProPCurveIsomorphisms.Plc_Cut p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {A J : Type} [Group A] [TopologicalSpace A]
    (C : MarkedGraphOfGroups.Cv p F A J) {ε : ℕ → Qb p} {ι : F →* A} {pr : A →* padicAbsGaloisGroup p} {y : J → F} {h : ℤ_[p]ˣ} {g m : ℕ}
    (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hε : CurveSurfaceGroup.Eps p ε) (hι : Continuous ι) {z : Fin m → F} (ev : Fin m ≃ J)
    (hz : ∀ c : Fin m, ConjCyc (z c) (y (ev c))) : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (C.Φ.comp ι) ⊥ z g := by
  obtain ⟨c1, c2, c3, c4, -, -, c9, c10, -, -, c14⟩ := hC
  choose γ w d1 d2 d3 using c14
  let af : F →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ C.π) := C.Φ.comp ι
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := (hPl C.M F m (fun c => w (ev c)) (fun c => C.b (ev c)) C.S C.π ε c4 hε
    ⟨c2.comp ev.injective, fun V => (c3 V).trans ev.surjective.exists, fun c => ⟨γ _, d1 _, d3 _⟩⟩).2 af c10
  have hlin : ProfiniteSurfaceGroupLocal.Lin (Qb p) af := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) C.M s, rfl⟩ f,
    fun z => (c9 z).preimage hι⟩
  have hO : ∀ c : Fin m, ∃ O : Place (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ C.π), O.1.comap (algebraMap C.M (ProPCurveIsomorphisms.KernelFixedField₃ C.π)) = (C.b (ev c)).1 ∧
      ∀ f : F, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O ↔ f ∈ Cyc (w (ev c)) ⊔ ⊥ := fun c => by
    obtain ⟨O, hO⟩ := p4 (C.b (ev c))
    obtain ⟨V, v1, -, v3⟩ := p6 O
    obtain ⟨t, ht⟩ := v3 c (Subtype.ext (v1.symm.trans hO))
    obtain ⟨O', hO'⟩ := ProfiniteSurfaceGroupLocal.FieldAction₂.ac_mv hlin O t
    refine ⟨O', ValuationSubring.ext _ _ fun m => ?_, ProfiniteSurfaceGroupLocal.FieldAction₂.ac_st hO' ht⟩
    rw [ValuationSubring.mem_comap, hO', (p3 _).2 ⟨m, rfl⟩ t, ← hO, ValuationSubring.mem_comap]
  choose O hO1 hO2 using hO
  have hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (fun c : Fin m => w (ev c)) g := by
    refine ⟨hlin, fun f => (map_eq_one_iff af p1).trans Subgroup.mem_bot.symm,
      ⟨C.M, _, _, inferInstance, _, inferInstance, IsScalarTower.toAlgHom (Qb p) C.M (ProPCurveIsomorphisms.KernelFixedField₃ C.π), p3, c1⟩, O, hO2,
      fun O' => ?_⟩
    obtain ⟨V, v1, v2, -⟩ := p6 O'
    by_cases hV : V ∈ C.S
    · obtain ⟨c, rfl⟩ := (c3 V).1 hV
      obtain ⟨c, rfl⟩ := ev.surjective c
      exact Or.inl ⟨c, p5 _ _ ((hO1 c).trans v1.symm)⟩
    · exact Or.inr fun f hf => Subgroup.mem_bot.2 (v2 hV f hf)
  refine tw_GT_re hG id Function.surjective_id fun c => ?_
  obtain ⟨t, ht⟩ := hz c
  exact ⟨t, (MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (d2 _)).trans ht⟩

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [CompactSpace E1] [T2Space E1]
  [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {N EU' : Subgroup π.ker} {EU : Subgroup E} {Q : EU →* E1}
  {q : N →* π1.ker}

theorem map_mem_normaliser_iff_comap (hQ : ProfiniteSurfaceGroupLocal.Quo p π N EU π1 Q q) (D : Subgroup π1.ker) (e : EU) :
    Q e ∈ MarkedGraphOfGroups.ExtensionNormaliser π1 D ↔ (e : E) ∈ MarkedGraphOfGroups.ExtensionNormaliser π ((D.comap q).map N.subtype) := by
  obtain ⟨-, hm, -, -, -, -, -, -, q9, hq⟩ := hQ
  have hc : ∀ (e : EU) (u : N), ∃ u' : N, (u' : π.ker) = MulAut.conjNormal (e : E) (u : π.ker) ∧
      q u' = MulAut.conjNormal (Q e) (q u) := fun e u => by
    have h1 : e.1 * u * e.1⁻¹ ∈ EU := EU.mul_mem (EU.mul_mem e.2 ((hm u).2 u.2)) (EU.inv_mem e.2)
    refine ⟨⟨MulAut.conjNormal (e : E) (u : π.ker), (hm _).1 h1⟩, rfl, Subtype.ext ?_⟩
    rw [← q9 _ (e * ⟨_, (hm u).2 u.2⟩ * e⁻¹) rfl, map_mul, map_mul, map_inv, q9 u ⟨_, (hm u).2 u.2⟩ rfl]; rfl
  have hmem : ∀ u : N, (u : π.ker) ∈ (D.comap q).map N.subtype ↔ q u ∈ D := fun u =>
    Subgroup.mem_map_iff_mem N.subtype_injective
  rw [mem_extNormaliser_iff_conj_eq, mem_extNormaliser_iff_conj_eq]
  refine ⟨fun h => Subgroup.ext fun a => ?_, fun h => Subgroup.ext fun w => ?_⟩
  · rw [mem_cE_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, h1⟩
      obtain ⟨u', h2, h3⟩ := hc e u
      refine ⟨u', ?_, by rw [Subgroup.subtype_apply] at h1 ⊢; rw [h2, h1, map_inv]; simp⟩
      change q u' ∈ D
      rw [h3, ← h, conjNormal_mem_cE_iff]; exact hu
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', h2, h3⟩ := hc e⁻¹ u
      refine ⟨u', ?_, h2⟩
      change q u' ∈ D
      rw [h3, map_inv, ← mem_cE_iff, h]; exact hu
  · obtain ⟨u, rfl⟩ := hq.2.1 w
    obtain ⟨u', h2, h3⟩ := hc e⁻¹ u
    rw [mem_cE_iff, ← map_inv, ← h3, ← hmem, ← hmem, h2, Subgroup.coe_inv, ← mem_cE_iff, h]

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
