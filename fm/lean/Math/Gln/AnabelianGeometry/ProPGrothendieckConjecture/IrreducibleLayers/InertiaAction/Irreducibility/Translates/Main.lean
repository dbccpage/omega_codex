import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Translates.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.SurfaceGroupFibre.Main

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open ProPGrothendieck.IR.J2
open ProPGrothendieck.CuspidalExtension (KernelConj)
theorem s0_of (ta : TA) : S0 := by
  rintro p _ g n X D O hp - ⟨-, dc, dj, d1⟩ - rfl cr ir
  have eq : kernelConjSet X D = cs (D.map (KernelConj X.M)) := by rw [cs, Subgroup.coe_map, Set.image_image]
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p X.F := fun N o _ => X.M.S.pro ⟨N, o⟩
  have sf := MarkedExtensions₂.fibre_isProPSurfaceGroup X
  have inn : MulAut.conj.range ≤ D.map (KernelConj X.M) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, dj q, CuspidalExtension.kernelConj_j_eq_conj _ q⟩
  have hG : ∀ k ∈ D.map (KernelConj X.M), Continuous k ∧ ∀ l m : X.F →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ X.M.S.a) (k ∘ X.M.S.b) l m = om p X.M.S.a X.M.S.b l m := by
    rintro _ ⟨e, o, rfl⟩
    exact ⟨CuspidalExtension.continuous_kernelConj_apply X.M continuous_const continuous_id, fun l m a b => by rw [MarkedExtensions₂.den_h2 X e l m a b, d1 e o, Units.val_one, one_mul]⟩
  obtain ⟨h, x, χ, u⟩ := IR.universalStatement_holds p _ g _ _ _ hp pp sf inn hG O cr.1
  rw [eq] at ir ⊢
  refine ⟨fun E _ _ _ _ κ e τ Y cτ cκ eG hY => ?_, fun nt m U τ I _ ψ c k M cτ eM inj hψ c0 => ?_⟩
  · replace eG : D.map (KernelConj X.M) = κ.range := SetLike.coe_injective (DFunLike.coe_injective.image_injective eG)
    obtain ⟨ψ, ψ', a, b, c, d⟩ := stable_eq_twistedCoboundaries_or_cocycles p _ g _ _ _ hp pp sf inn hG _ ((Subgroup.map_le_range κ _).trans eG.ge) O h x χ Y cr u
      (s0_r1 p _ g _ _ _ hp pp sf inn hG E κ e τ O h x χ cτ cκ eG cr u ir).1 hY
    exact ⟨ψ, ψ', a, b, c, d _ (.inl rfl), d _ (.inr rfl)⟩
  obtain ⟨e, σ, cσ, le⟩ := ta p X.E U m τ cτ
  have : CompactSpace D := isCompact_iff_compactSpace.1 dc.isCompact
  have eG : D.map (KernelConj X.M) = ((KernelConj X.M).comp D.subtype).range := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have r := (s0_r1 p _ g _ _ _ hp pp sf inn hG D _ e (σ.comp D.subtype) O h x χ (cσ.comp continuous_subtype_val)
    (CuspidalExtension.continuous_kernelConj_apply X.M (continuous_subtype_val.comp continuous_fst) continuous_snd) eG cr u ir).2
  rw [← Subgroup.map_commutator] at r
  obtain ⟨v, ⟨⟨_, ⟨_, ⟨w, w1, rfl⟩, rfl⟩, v1⟩, -⟩, φ, l, A, v2, v3⟩ := exists_finite_order_twist_trace_sum_ne_zero p _ g _ _ _ hp pp sf inn hG _ ((Subgroup.map_le_range _ _).trans eG.ge) (by
    rintro _ ⟨d, o, rfl⟩ _ ⟨w, w1, rfl⟩
    exact ⟨_, Subgroup.Normal.conj_mem inferInstance w w1 ⟨d, o⟩, by simp⟩) O h x χ cr u r nt I ψ c k inj hψ c0
  have lm : (σ.comp D.subtype).ker.map D.subtype ≤ M := by
    rintro _ ⟨y, o, rfl⟩
    exact eM.ge ⟨y.2, le o⟩
  exact ⟨w, Subgroup.commutator_mono lm lm (Subgroup.map_commutator _ _ D.subtype ▸ Subgroup.mem_map_of_mem D.subtype w1), v, φ, l, A, fun y => ⟨v1 y, v2 y⟩, v3⟩
end ProPGrothendieck.IR.LogKillsPowerClasses
