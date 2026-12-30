import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.VertexStabiliserOpenImage

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ}

theorem arithmetic_action_stabiliser_image_field (hπ : Continuous π) {EU : Subgroup E} {N N' V' : Subgroup π.ker} (hNN : N ≤ nz N')
    (h1 : EU ≤ ExtensionNormaliser π N) (h2 : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ N)
    (ho : IsOpen ((prj π (EU ⊓ Sv π N' V')).range : Set (padicAbsGaloisGroup p)))
    {F1 : Type} [Group F1] {q : N →* F1} {D : Subgroup F1} (hD : D = ((N ⊓ nz V').subgroupOf N).map q)
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : Sv π N' V' →* RingAut KK}
    (a1 : ∀ e : Sv π N' V', ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK))
    (a2 : ∀ w : KK, IsOpen {e : Sv π N' V' | ac e w = w})
    {L : Type} [Field L] [Algebra (Qb p) L] (i : L →ₐ[Qb p] KK) (af : D →* RingAut L) (hi : Function.Injective af)
    (b1 : ∀ w' : KK, (∃ l : L, i l = w') ↔
      ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac γ' w' = w')
    (b2 : ∀ (u : N) (d : D) (γ' : Sv π N' V'), (d : F1) = q u → (γ' : E) = (u : π.ker) →
      ∀ l : L, i (af d l) = ac γ' (i l)) :
    ∃ (Φ : (EU ⊓ Sv π N' V' : Subgroup E) →* RingAut L) (κ : (EU ⊓ Sv π N' V' : Subgroup E) →* MulAut D),
      ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af (prj π (EU ⊓ Sv π N' V')) Φ ∧
      (∀ (d : (EU ⊓ Sv π N' V' : Subgroup E)) (f : D), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) ∧
      ∀ (d : (EU ⊓ Sv π N' V' : Subgroup E)) (f : D), ∃ u u' : N, q u = f ∧
        (u' : π.ker) = MulAut.conjNormal (d : E) (u : π.ker) ∧ q u' = κ d f := by
  have inj : Function.Injective i := (i : L →+* KK).injective
  let s : (EU ⊓ Sv π N' V' : Subgroup E) →* Sv π N' V' := Subgroup.inclusion inf_le_right
  have mul : ∀ (a b : Sv π N' V') (w : KK), ac (a * b) w = ac a (ac b w) := fun a b w => by rw [map_mul]; rfl
  obtain ⟨Φ, hΦ⟩ := ProfiniteSurfaceGroupLocal.Tr.exists_ringAut_hom_restrict_of_stable (ac.comp s) i fun e l => by
    refine ((b1 _).2 fun o γ ho hγ => ?_).imp fun _ h => h.symm
    have h3 : MulAut.conjNormal (e : E)⁻¹ o ∈ Op p N := by
      rw [← mem_cE_iff, cE_Op_comm, (mem_extNormaliser_iff_conj_eq π).1 (h1 e.2.1)]; exact ho
    have h4 := (b1 (i l)).1 ⟨l, rfl⟩ _ ((s e)⁻¹ * γ * s e) h3 (by
      rw [MulAut.conjNormal_apply, inv_inv, ← hγ]; rfl)
    show ac γ (ac (s e) (i l)) = ac (s e) (i l)
    conv_rhs => rw [← h4]
    rw [← mul, ← mul]
    congr 2
    group
  have hΦ' : ∀ (e : (EU ⊓ Sv π N' V' : Subgroup E)) (l : L), i (Φ e l) = ac (s e) (i l) := fun e l => (hΦ e l).symm
  have mem : ∀ u : N, (u : π.ker) ∈ nz V' → ((u : π.ker) : E) ∈ EU ⊓ Sv π N' V' := fun u hu =>
    ⟨(h2 _).2 u.2, (coe_NE π).2 (hNN u.2), (coe_NE π).2 hu⟩
  have hq : ∀ u : N, (u : π.ker) ∈ nz V' → q u ∈ D := fun u hu => hD ▸ ⟨u, ⟨u.2, hu⟩, rfl⟩
  have ex : ∀ f : D, ∃ u : N, (u : π.ker) ∈ nz V' ∧ q u = f := fun f => by
    obtain ⟨u, hu, e⟩ : (f : F1) ∈ ((N ⊓ nz V').subgroupOf N).map q := hD ▸ f.2
    exact ⟨u, hu.2, e⟩
  have eqv : ∀ (u : N) (hu : (u : π.ker) ∈ nz V'), Φ ⟨_, mem u hu⟩ = af ⟨q u, hq u hu⟩ := fun u hu =>
    RingEquiv.ext fun l => inj (by rw [hΦ', b2 u ⟨q u, hq u hu⟩ (s ⟨_, mem u hu⟩) rfl rfl])
  have back : ∀ d : (EU ⊓ Sv π N' V' : Subgroup E), π d = 1 →
      ∃ (u : N) (hu : (u : π.ker) ∈ nz V'), d = ⟨_, mem u hu⟩ := fun d hd =>
    ⟨⟨⟨d, hd⟩, (h2 _).1 d.2.1⟩, (coe_NE π).1 d.2.2.2, rfl⟩
  have key : ∀ (d : (EU ⊓ Sv π N' V' : Subgroup E)) (f : D), ∃ (u u' : N) (f' : D), q u = f ∧
      (u' : π.ker) = MulAut.conjNormal (d : E) (u : π.ker) ∧ q u' = f' ∧ Φ d * af f * (Φ d)⁻¹ = af f' := by
    intro d f
    obtain ⟨u, hu, e⟩ := ex f
    obtain ⟨u', hu', e'⟩ := back (d * ⟨_, mem u hu⟩ * d⁻¹) (MulAut.conjNormal (d : E) (u : π.ker)).2
    refine ⟨u, u', ⟨q u', hq u' hu'⟩, e, Subtype.ext (congrArg Subtype.val e').symm, rfl, ?_⟩
    rw [← eqv u' hu', ← e', map_mul, map_mul, map_inv, eqv u hu]
    congr 3
    exact Subtype.ext e.symm
  obtain ⟨κ, hκ⟩ := exists_induced_mulAut_action af hi Φ fun d f => by
    obtain ⟨-, -, f', -, -, -, h⟩ := key d f
    exact ⟨f', h⟩
  refine ⟨Φ, κ, ⟨continuous_subtype_val.comp (hπ.comp continuous_subtype_val), ho, fun d t => inj ?_, fun l => ?_,
    fun f => ?_, fun d hd => ?_⟩, hκ, fun d f => ?_⟩
  · rw [i.commutes]
    refine (hΦ' d _).trans ?_
    rw [i.commutes]
    exact a1 (s d) t
  · have : Continuous s := continuous_subtype_val.subtype_mk _
    convert (a2 (i l)).preimage this using 1
    ext d
    show Φ d l = l ↔ ac (s d) (i l) = i l
    rw [← hΦ', inj.eq_iff]
  · obtain ⟨u, hu, e⟩ := ex f
    refine ⟨⟨_, mem u hu⟩, congrArg Subtype.val (u : π.ker).2, ?_⟩
    rw [eqv u hu]
    exact congrArg af (Subtype.ext e)
  · obtain ⟨u, hu, rfl⟩ := back d (Subtype.ext hd)
    exact ⟨_, eqv u hu⟩
  · obtain ⟨u, u', f', e1, e2, e3, e4⟩ := key d f
    exact ⟨u, u', e1, e2, by rw [e3, hi (e4.symm.trans (hκ d f))]⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
