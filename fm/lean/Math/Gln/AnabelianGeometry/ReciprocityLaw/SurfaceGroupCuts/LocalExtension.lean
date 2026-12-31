import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalPower
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NodalGraph.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology Weights NumberField
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {X : Extension K}
  {ι : AlgebraicClosure K →+* PadicAlgCl p}

def HasLoops (X : Extension K) {n : ℕ} (c : Fin n → X.Δ) : Prop :=
  X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ), I = procyclicClosure ((d * c i * d⁻¹ : X.Δ) : X.E)}

omit [NumberField K] in
theorem HasLoops.mem_cuspidal {n : ℕ} {c : Fin n → X.Δ} (h : HasLoops X c) {x : X.Δ} :
    (x : X.E) ∈ X.cuspidal ↔ ∃ i d, x ∈ procyclicClosure (d * c i * d⁻¹) := by
  refine ⟨fun ⟨I, hI, hx⟩ => ?_, fun ⟨i, d, hx⟩ => ⟨_, h.ge ⟨i, d, rfl⟩, coe_mem_procyclicClosure.2 hx⟩⟩
  obtain ⟨i, d, rfl⟩ := h.le hI
  exact ⟨i, d, coe_mem_procyclicClosure.1 hx⟩

namespace LocalExtension

variable (X ι) in
def whole : LocalExtension X ι where
  Γ := decomposition ι
  isOpen := isOpen_decomposition ι
  E := localGroup X ι
  π := localProj X ι
  continuous := continuous_localProj X ι
  surjective := localProj_surjective X ι
  map := localInclusion X ι
  continuous_map := continuous_localInclusion X ι
  injective := localInclusion_injective X ι
  proj_apply z := z.2
  ker := (localKerEquiv X ι).symm
  map_ker _ := rfl

theorem exists_forall {T : localGroup X ι → Prop} (h : ∀ᶠ z in 𝓝 1, T z) :
    ∃ P : LocalExtension X ι, ∀ e, ∃ z, T z ∧ z.1.2 = (P.π e).1 ∧ ∃ d : X.Δ, z.1.1 = d * P.map e := by
  obtain ⟨U, hU⟩ := exists_openNormal h
  let Γ := (U.toSubgroup.map (localProj X ι)).map (decomposition ι).subtype
  have hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)) :=
    (isOpen_decomposition ι).isOpenMap_subtype_val _ (isOpenMap_localProj X ι _ U.isOpen)
  let π := AbsoluteGrothendieck.NodalSurfaceGroup.res (localProj X ι) Γ
  have : CompactSpace (AbsoluteGrothendieck.NodalSurfaceGroup.Over (localProj X ι) Γ) := isCompact_iff_compactSpace.1
    ((Γ.isClosed_of_isOpen hΓ).preimage (continuous_localProj X ι).subtype_val).isCompact
  have mem (z : π.ker) : z.1.1 ∈ (localProj X ι).ker :=
    Subtype.ext (congrArg Subtype.val (MonoidHom.mem_ker.1 z.2) :)
  let ker : X.Δ ≃ₜ* π.ker :=
    { toFun x := ⟨⟨(localKerEquiv X ι).symm x, Γ.one_mem⟩, rfl⟩
      invFun z := localKerEquiv X ι ⟨_, mem z⟩
      left_inv _ := rfl
      right_inv z := by simp
      map_mul' _ _ := rfl
      continuous_toFun := (((localKerEquiv X ι).symm.continuous.subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (localKerEquiv X ι).continuous.comp (continuous_subtype_val.subtype_val.subtype_mk _) }
  refine ⟨⟨Γ, hΓ, _, π, (continuous_subtype_val.subtype_val.snd).subtype_mk _, ?_,
    (localInclusion X ι).comp (Subgroup.subtype _), continuous_subtype_val.subtype_val.fst,
    (localInclusion_injective X ι).comp Subtype.val_injective, fun z => z.1.2, ker, fun _ => rfl⟩, ?_⟩
  · rintro ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨z, _, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨e, _, ⟨z, hz, rfl⟩, he⟩
    refine ⟨z, hU z hz, he, ⟨_, (mem_ker_localProj X ι (z * e⁻¹)).1 ?_⟩, (inv_mul_cancel_right _ _).symm⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact Subtype.ext he

omit [NumberField K]
variable (P : LocalExtension X ι)

instance instCompactSpaceSubtypeEMemSubgroupThetaTranslatesAtPlace7gl_G0Γπ : CompactSpace P.π.ker := P.ker.toHomeomorph.compactSpace

theorem conjNormal_ker (e : P.E) (x : X.Δ) :
    MulAut.conjNormal e (P.ker x) = P.ker (MulAut.conjNormal (P.map e) x) :=
  Subtype.ext (P.injective (by simp [P.map_ker]))

theorem ker_mem_procyclicClosure {x y : X.Δ} : P.ker x ∈ procyclicClosure (P.ker y) ↔ x ∈ procyclicClosure y :=
  map_mem_procyclicClosure_iff (P.ker : X.Δ →* P.π.ker) P.ker.toHomeomorph.isInducing

def inclusion : P.E →* localGroup X ι :=
  (P.map.prod (P.Γ.subtype.comp P.π)).codRestrict _ P.proj_apply

theorem continuous_inclusion : Continuous P.inclusion :=
  (P.continuous_map.prodMk P.continuous.subtype_val).subtype_mk _

theorem eventually_exists {U : Subgroup P.E} (hU : IsOpen (U : Set P.E)) :
    ∀ᶠ z : localGroup X ι in 𝓝 1, ∃ e ∈ U, (P.π e).1 = z.1.2 ∧ ∃ d : X.Δ, P.map e = d * z.1.1 := by
  have := P.isOpen.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (P.continuous.isClosedMap.isQuotientMap P.continuous P.surjective)).isOpenMap _ hU)
  filter_upwards [continuous_subtype_val.snd.tendsto (1 : localGroup X ι)
    (this.mem_nhds ⟨1, ⟨1, U.one_mem, map_one _⟩, rfl⟩)]
  rintro z ⟨_, ⟨e, he, rfl⟩, hz⟩
  refine ⟨e, he, hz, ⟨P.map e * z.1.1⁻¹, ?_⟩, by simp⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact AlgEquiv.ext fun y => ι.injective (by rw [P.proj_apply, z.2, hz])

theorem weights (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X ι)) : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p P.π := by
  let φ := (localKerEquiv X ι).trans P.ker
  refine ProPGrothendieck.SurfaceGroupOuterActions.K.crossedProduct_WE_of_Wg P.π φ.toMulEquiv (.id _) (fun e => MulAut.conjNormal (P.inclusion e))
    (fun e => P.π e) φ.continuous φ.symm.continuous .id (fun _ => rfl)
    (fun e x => congrArg Subtype.val (P.conjNormal_ker e (localKerEquiv X ι x)).symm) fun O f hf => ?_
  refine Submodule.span_mono ?_
    (h O.toSubgroup O.isOpen _ ⟨hf, fun u v => congrArg Multiplicative.toAdd (map_mul f u v)⟩)
  rintro ψ ⟨hψ, k, U, hk, hU, eigen⟩
  lift k to ℕ using by omega
  refine ⟨hψ.1, hψ.2, k, by omega, ?_⟩
  filter_upwards [P.continuous_inclusion.tendsto' 1 1 (map_one _) (hU.mem_nhds U.one_mem)]
    with e he _ u v huv
  obtain ⟨_, e⟩ := eigen _ he u v (congrArg Subtype.val huv)
  rwa [zpow_natCast] at e

variable [NumberField K] {g n : ℕ} {a b : Fin g → X.Δ} {c : Fin n → X.Δ}

theorem exists_marked (h : HasCyclotomicCusps X ι) (hc : HasLoops X c) :
    ∃ P : LocalExtension X ι, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.MkAll p P.π (P.ker ∘ c) := by
  refine (exists_forall (eventually_all.2 fun i => h (c i)
    (hc.mem_cuspidal.2 ⟨i, 1, by simpa using mem_procyclicClosure_self _⟩))).imp fun P hP e i => ?_
  obtain ⟨z, hz, hσ, δ, hδ⟩ := hP e
  obtain ⟨d, hd⟩ := hz i
  refine ⟨P.ker (d * δ), fun N _ hN k hk => (QuotientGroup.eq_one_iff _).1 ?_⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  have := N.quotient_finite_of_isOpen hN
  refine .trans (congrArg (QuotientGroup.mk' N) (Subtype.ext (P.injective ?_)))
    ((hd.map (P.ker : X.Δ →* P.π.ker) P.ker.continuous).apply_eq (φ := QuotientGroup.mk' N)
      (isLocallyConstant_mk ⟨⟨N, hN⟩, ‹_›⟩) Nat.card_pos pow_card_eq_one' (hσ ▸ hk))
  simp [P.map_ker, hδ, mul_assoc]

theorem exists_weights {v : Place K} (hv : Induces ι v) (hT : X.HodgeTateAt p) (hW : X.WeightsAt v)
    (h : HasCyclotomicCusps X ι) (hg : 2 < 2 * g + n) (habc : IsSurfacePresentation a b c)
    (hc : HasLoops X c) : ∃ P : LocalExtension X ι, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.MkAll p P.π (P.ker ∘ c) ∧
      AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p P.π ∧ (n = 0 → AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p P.π) := by
  obtain rfl | hn := eq_or_ne n 0
  · have := localOfWeights K X p ι v ⟨g, by omega, a, b, c, habc, hc⟩ hv hW
    exact ⟨whole X ι, fun _ i => i.elim0, this.1, fun _ => this.2⟩
  obtain ⟨P, hP⟩ := exists_marked h hc
  exact ⟨P, hP, P.weights ((Strong.conversion.hodgeTateAt_iff K X ⟨g, n, hg, a, b, c, habc, hc⟩ p).1 hT ι),
    (absurd · hn)⟩

end LocalExtension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
