import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.CofinalLevels.AdditiveFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def restrictToSubgroupOf {F F1 : Type} [Group F] [Group F1] {U : Subgroup F} (V : Subgroup F) (q : U →* F1) (a : U.subgroupOf V) :
    (⊤ : Subgroup F1) := ⟨q ⟨a.1.1, a.2⟩, trivial⟩

theorem restrictToSubgroupOf_mul {F F1 : Type} [Group F] [Group F1] {U : Subgroup F} (V : Subgroup F) (q : U →* F1)
    (a b : U.subgroupOf V) : restrictToSubgroupOf V q (a * b) = restrictToSubgroupOf V q a * restrictToSubgroupOf V q b :=
  Subtype.ext (map_mul q (⟨a.1.1, a.2⟩ : U) (⟨b.1.1, b.2⟩ : U) :)

theorem exists_open_subgroup_conj_mem_eigen {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* Γ) [CompactSpace π.ker] (U V : Subgroup π.ker) (hUV : U ≤ V) (hU : IsOpenNormalInExtension p π U) (EU : Subgroup E)
    {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker) (hQ : Quo p π U EU π1 Q q) [Fintype (V ⧸ U.subgroupOf V)]
    (x : (⊤ : Subgroup π1.ker) → ℂ_[p]) (ha : ∀ a b : (⊤ : Subgroup π1.ker), x (a * b) = x a + x b) (k : ℤ)
    (U1 : Subgroup E1) (hU1 : IsOpen (U1 : Set E1))
    (he : ∀ e ∈ U1, ∀ (u : (⊤ : Subgroup π1.ker)) (y : π1.ker), (y : E1) = e * ((u : π1.ker) : E1) * e⁻¹ →
      ∃ hy : y ∈ (⊤ : Subgroup π1.ker), x ⟨y, hy⟩ = chi p (π1 e) ^ k * (π1 e : padicAbsGaloisGroup p) • x u) :
    ∃ U' : Subgroup E, IsOpen (U' : Set E) ∧ ∀ e ∈ U', ∀ (u : V) (y : π.ker),
      (y : E) = e * ((u : π.ker) : E) * e⁻¹ → ∃ hy : y ∈ V,
        additiveTransfer (U.subgroupOf V) (fun a => x (restrictToSubgroupOf V q a)) ⟨y, hy⟩ =
          chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • additiveTransfer (U.subgroupOf V) (fun a => x (restrictToSubgroupOf V q a)) u := by
  obtain ⟨hEU, hm, -, -, -, hQc, -, hpr, hQq, -⟩ := hQ
  have : (U.subgroupOf V).Normal := ⟨fun a h g => by
    have := hU.2 ((g : π.ker) : E) _ h
    rw [Subgroup.mem_subgroupOf]
    convert this using 1
    exact Subtype.ext rfl⟩
  obtain ⟨K, hK, hKe⟩ := exists_open_subgroup_acting_trivially_mod (MulAut.conjNormal : E →* MulAut π.ker)
    (fun f => Continuous.subtype_mk ((continuous_id.mul continuous_const).mul continuous_inv) _) U hU.1 hU.2
  refine ⟨K ⊓ (U1.comap Q).map EU.subtype, hK.inter ?_, ?_⟩
  · exact hEU.isOpenMap_subtype_val _ (hU1.preimage hQc)
  rintro _ ⟨h1, e, h2, rfl⟩ u y hy
  have hV : ∀ v : V, ((MulAut.conjNormal (e : E)).toMonoidHom.comp V.subtype) v ∈ V := fun v => by
    have := V.mul_mem v.2 (hUV (hKe _ h1 v))
    rwa [mul_inv_cancel_left] at this
  obtain rfl : y = MulAut.conjNormal (e : E) (u : π.ker) := Subtype.ext hy
  refine ⟨hV u, ?_⟩
  let κ : V →* V := ((MulAut.conjNormal (e : E)).toMonoidHom.comp V.subtype).codRestrict V hV
  have hκ : ∀ g : V, g⁻¹ * κ g ∈ U.subgroupOf V := fun g => Subgroup.mem_subgroupOf.2 (hKe _ h1 g)
  let l : ℂ_[p] →+ ℂ_[p] := AddMonoidHom.mk' (fun z : ℂ_[p] => chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • z)
    fun a b => (congrArg (fun z : ℂ_[p] => chi p (π e) ^ k * z) (_root_.smul_add (π e : padicAbsGaloisGroup p) a b)).trans
      (mul_add _ _ _)
  refine additiveTransfer_equivariant (U.subgroupOf V) (fun a => x (restrictToSubgroupOf V q a)) (fun a b => by rw [restrictToSubgroupOf_mul, ha]) κ hκ l
    (fun a b hab => ?_) u
  have h3 : (⟨_, (hm _).2 b.2⟩ : EU) = e * ⟨_, (hm _).2 a.2⟩ * e⁻¹ :=
    Subtype.ext (congrArg (fun v : V => ((v : π.ker) : E)) hab)
  obtain ⟨_, h4⟩ := he (Q e) h2 (restrictToSubgroupOf V q a) (q ⟨b.1.1, b.2⟩) (by
    rw [← hQq ⟨b.1.1, b.2⟩ ⟨_, (hm _).2 b.2⟩ rfl, h3, map_mul, map_mul, map_inv,
      hQq ⟨a.1.1, a.2⟩ ⟨_, (hm _).2 a.2⟩ rfl]
    rfl)
  rw [hpr] at h4
  exact h4

theorem levelChainCofinal_holds₄ : CofinalityStatement p := by
  intro Γ E _ _ _ _ _ _ π hπ h V hV φ ⟨hc, ha⟩
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact
  obtain ⟨U, hUV, hU, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, hW⟩ := h V hV
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU.1).isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hN : IsOpen (U.subgroupOf V : Set V) := hU.1.preimage continuous_subtype_val
  have : Finite (V ⧸ U.subgroupOf V) := Subgroup.quotient_finite_of_isOpen _ hN
  let _ : Fintype (V ⧸ U.subgroupOf V) := Fintype.ofFinite _
  obtain ⟨hqc, hqs, hqk⟩ := hQ.2.2.2.2.2.2.2.2.2
  have hc' : Continuous fun u : U => φ ⟨u.1, hUV u.2⟩ := hc.comp (continuous_subtype_val.subtype_mk _)
  have ha' : ∀ u v : U, φ ⟨(u * v).1, hUV (u * v).2⟩ = φ ⟨u.1, hUV u.2⟩ + φ ⟨v.1, hUV v.2⟩ :=
    fun u v => ha ⟨u.1, hUV u.2⟩ ⟨v.1, hUV v.2⟩
  obtain ⟨φ1, c1, a1, e1⟩ := exists_continuous_additive_factor q hqc hqs _ hc' ha' fun u hu => additive_eq_zero_of_mem_pPower_index p _ hc' ha' u ((hqk u).1 hu)
  have h1 := hW ⊤ isOpen_univ (fun u => φ1 u.1) ⟨c1.comp continuous_subtype_val, fun u v => a1 u.1 v.1⟩
  let L : ((⊤ : Subgroup π1.ker) → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) :=
    { toFun := fun x => additiveTransfer (U.subgroupOf V) fun a => x (restrictToSubgroupOf V q a)
      map_add' := fun x y => funext fun v => Finset.sum_add_distrib
      map_smul' := fun c x => funext fun v => (Finset.mul_sum _ _ c).symm }
  have h2 := Submodule.mem_map_of_mem (f := L) h1
  rw [Submodule.map_span] at h2
  have h3 : φ = (Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹ • L fun u => φ1 u.1 := by
    funext v
    have h4 : (L fun u => φ1 u.1) v = additiveTransfer (U.subgroupOf V) (fun a => φ a) v :=
      Finset.sum_congr rfl fun c _ => e1 _
    rw [Pi.smul_apply, h4, additiveTransfer_restrict _ φ ha, nsmul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rw [h3]
  refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ h2)
  rintro _ ⟨x, ⟨⟨xc, xa⟩, k, U1, hk, hU1, he⟩, rfl⟩
  obtain ⟨U', hU', he'⟩ := exists_open_subgroup_conj_mem_eigen p π U V hUV hU EU π1 Q q hQ x xa k U1 hU1 he
  refine ⟨⟨continuous_additiveTransfer _ hN _ (xc.comp ?_),
    additiveTransfer_mul (U.subgroupOf V) (fun a => x (restrictToSubgroupOf V q a)) fun a b => by rw [restrictToSubgroupOf_mul, xa]⟩, k, U', hk, hU', he'⟩
  exact (hqc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

theorem existsCompleteCurveInstance_of_levelChainCofinal (hI : CurveGroupType.ExistsMarkedExtensionInstance p) (hC : CofinalityStatement p) : ExistsCompleteCurveInstance p := by
  intro hp g n hn hg
  obtain ⟨Γ, E, _, _, _, _, _, _, π, α, β, x, hΓ, hπ, hs, hP, hM, hW⟩ := hI hp g n hn hg
  refine ⟨Γ, E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, x, hΓ, hπ, hs, hn, hg,
    hP, hM, hC Γ E π hπ fun N hN => ?_⟩
  obtain ⟨U, hU, hm, EU, Γ1, E1, i1, i2, i3, i4, i5, i6, π1, Q, q, _, _, _, _, hQ, -, -, hE, -⟩ := hW N hN
  exact ⟨U, hU, hm, EU, Γ1, E1, i1, i2, i3, i4, i5, i6, π1, Q, q, hQ, hE⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
