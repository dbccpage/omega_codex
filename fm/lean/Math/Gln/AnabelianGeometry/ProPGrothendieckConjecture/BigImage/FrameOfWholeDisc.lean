import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D

theorem existsFrameOfWholeDisc_of_characters_trivial (ch : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p Y.Q, ∀ y ∈ KernelOfAllForms p Y.Q, ψ y = 1) : ExistsFrameOfWholeDisc := by
  intro p _ Y G _ _ _ α ck kw g7
  obtain ⟨W, hW⟩ := MonodromyTensorLemmas.M.exists_weight_grading_eq_germs ck kw
  obtain ⟨g', x, sy⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  have hg := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y ⊤).2 g' x sy).1
  obtain ⟨-, z, -, s⟩ := sy
  rw [Subgroup.index_top, one_mul] at hg
  have e1 : g' = Y.g := by omega
  subst e1
  obtain ⟨-, -, -, hA⟩ := MonodromyTensorLemmas.P.auxiliary_claim_of_inputs MonodromyTensorLemmas.P.saturatedLatticeQuotients_holds p Y ⊤ Y.g z isOpen_univ s
  obtain ⟨h, τ0, c0, s0, k0, -, e0⟩ := hA (IR.ContinuousTwistedCocycles (1 : (⊤ : Subgroup Y.Q) →* ℂ_[p]) : Set _) subset_rfl
  obtain rfl := e0 rfl
  let τ : Y.Q →* Multiplicative (Fin (2 * Y.g) → ℤ_[p]) := τ0.comp (Subgroup.topEquiv (G := Y.Q)).symm.toMonoidHom
  have tv : ∀ y, τ y = τ0 ⟨y, trivial⟩ := fun y => rfl
  have cτ : Continuous τ := c0.comp (continuous_id.subtype_mk _)
  have sτ : Function.Surjective τ := fun v => let ⟨y, e⟩ := s0 v; ⟨y.1, e⟩
  have iz := AddMonoidHomClass.isometry_of_norm (zC p) SenTheoryCharts.norm_zC₂
  have fac : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∃ ξ : Fin (2 * Y.g) → ℤ_[p], ∀ y, (l y).toAdd = ξ ⬝ᵥ (τ y).toAdd := by
    intro l cl
    have cl' : Continuous fun y => zC p (l y).toAdd := iz.continuous.comp (continuous_toAdd.comp cl)
    have tg : MonodromyTensorLemmas.P.IsTangentFormToDisc τ (fun y => zC p (l y).toAdd) := by
      refine ⟨Submodule.subset_span ⟨cl', fun u v => by simp⟩, fun y hy => ?_⟩
      have := (k0 ⟨y, trivial⟩).1 hy _ (Submodule.subset_span ⟨cl'.comp continuous_subtype_val, fun u v => by simp⟩)
      simpa using this
    obtain ⟨ξ, hξ⟩ := (MonodromyTensorLemmas.P.formsOnDisc_holds p (2 * Y.g) Y.Q τ _ cτ sτ).2 tg (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩)
    exact ⟨ξ, fun y => iz.injective (hξ y)⟩
  have kf : ∀ y, τ y = 1 ↔ y ∈ KernelOfAllForms p Y.Q := fun y => by
    constructor
    · intro hy l cl
      obtain ⟨ξ, hξ⟩ := fac l cl
      apply Multiplicative.toAdd.injective
      simp [hξ, hy]
    · intro hy
      have c : ∀ i, (τ y).toAdd i = 0 := fun i => by
        have := hy ((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin (2 * Y.g) => ℤ_[p]) i)).comp τ)
          (continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp cτ)))
        simpa using this
      exact Multiplicative.toAdd.injective (funext fun i => by simpa using c i)
  have st : ∀ e y, τ y = 1 → τ (α e y) = 1 := fun e y hy =>
    (kf _).2 fun l cl => (kf y).1 hy (l.comp (α e).toMonoidHom) (cl.comp (ck.comp (continuous_const.prodMk continuous_id)))
  have wt : ∀ (O : OpenSubgroup Y.Q) (l : Y.Q → ℂ_[p]) y, SurfaceGroupOuterActions.C.IsZeroExtendedHom O.toSubgroup l → (fun e => l (α e y)) ∈ W.C 1 ∧ (fun e => l (α e⁻¹ y)) ∈ W.C (-1) :=
    fun O l y i => hW ▸ ⟨MonodromyTensorLemmas.M.mem_weight_germs_of_additiveOn O i y 1 (by simp), MonodromyTensorLemmas.M.mem_weight_germs_of_additiveOn O i y (-1) (by simp)⟩
  obtain ⟨χ, g, σ, x', ρ, d, J, u, ok, -⟩ := MonodromyTensorLemmas.D.framesExist_holds p (2 * Y.g) G W Y α τ (by omega) ck cτ sτ st wt
  have gk : ∀ e y, (τ (α e y)).toAdd = g e (τ y).toAdd := fun e y => (ok.2.2.2.1 y).2 e
  have tf : ∀ N : Subgroup G, ActsByTorelliElements p α N ↔ N ≤ g.ker := fun N => by
    constructor
    · intro hN e he
      rw [MonoidHom.mem_ker]
      refine LinearEquiv.ext fun v => ?_
      obtain ⟨y, hy⟩ := sτ (ofAdd v)
      have e1 := (kf _).2 (hN e he y)
      rw [map_mul, map_inv, inv_mul_eq_one] at e1
      have e2 := gk e y
      rw [← e1, hy, toAdd_ofAdd] at e2
      simpa using e2.symm
    · intro hN e he y
      apply (kf _).1
      rw [map_mul, map_inv, inv_mul_eq_one]
      apply Multiplicative.toAdd.injective
      simp [gk, MonoidHom.mem_ker.1 (hN he)]
  exact ⟨W, τ, χ, g, σ, x', ρ, d, J, u, ok, _, rfl, Set.ext fun y => MonoidHom.mem_ker.trans (kf y),
    fun ψ hψ y hy => ch p Y ψ hψ y ((kf y).1 hy), tf, fac⟩

theorem character_eq_one_on_kernel_of_forms (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p Y.Q, ∀ y ∈ KernelOfAllForms p Y.Q, ψ y = 1 := by
  intro ψ hψ y hy
  have hψ' : IsLocallyConstant ψ := hψ
  have oK : IsOpen (ψ.ker : Set Y.Q) := hψ'.isOpen_fiber 1
  obtain ⟨e, he⟩ := Y.pro ⟨ψ.ker, oK⟩
  have he' : ψ.ker.index = p ^ e := he
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have pw : ∀ u, ψ u ^ p ^ e = 1 := fun u => by
    have := Subgroup.pow_index_mem ψ.ker u
    rw [he'] at this
    exact (map_pow ψ u _).symm.trans this
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity (p ^ e) ℂ_[p])
  set ζ : ℂ_[p] := ((g : ℂ_[p]ˣ) : ℂ_[p]) with hζd
  have hζ : ζ ^ p ^ e = 1 := by
    have := (mem_rootsOfUnity _ _).1 g.2
    simpa [hζd] using congrArg Units.val this
  have ex : ∀ u, ∃ k : ℕ, ψ u = ζ ^ k := fun u => by
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (rootsOfUnity.mkOfPowEq (ψ u) (pw u))))
    refine ⟨k, ?_⟩
    have := congrArg (fun t : rootsOfUnity (p ^ e) ℂ_[p] => ((t : ℂ_[p]ˣ) : ℂ_[p])) hk
    simpa [hζd] using this.symm
  choose k hk using fun i => ex (Sum.elim Y.a Y.b i)
  obtain ⟨c, cz, cx⟩ := MonodromyTensorLemmas.D.exists_trivial_cocycle_eq_on_generators (U := Y) (x := Sum.elim Y.a Y.b) rfl (fun i => (k i : ℤ_[p]))
  have cc := (IR.continuous_and_cocycle_of_mem_Zc₂ cz).1
  have cr := (IR.continuous_and_cocycle_of_mem_Zc₂ cz).2
  have c1 : c 1 = 0 := IR.twistedCocycle_one cr
  let l : Y.Q →* Multiplicative ℤ_[p] := { toFun := fun u => ofAdd (c u), map_one' := (by simp [c1]), map_mul' := fun u v => by simp [cr] }
  have c0 : c y = 0 := by simpa [l] using hy l (continuous_ofAdd.comp cc)
  let f : Y.Q → ℂ_[p] := fun u => ζ ^ (PadicInt.toZModPow e (c u)).val
  have f1 : f 1 = 1 := by simp [f, c1]
  have fm : ∀ u v, f (u * v) = f u * f v := fun u v => by
    simp only [f]
    rw [cr, MonoidHom.one_apply, one_mul, map_add, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hζ).symm
  let φ : Y.Q →* ℂ_[p] := ⟨⟨f, f1⟩, fm⟩
  have hz0 : {z : ℤ_[p] | PadicInt.toZModPow e z = 0} ∈ nhds (0 : ℤ_[p]) := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p) (-(e : ℤ)))) fun z hz => ?_
    have m : z ∈ Ideal.span {(p : ℤ_[p]) ^ e} := (PadicInt.norm_le_pow_iff_mem_span_pow z e).1 (by simpa using hz)
    rw [← PadicInt.ker_toZModPow] at m
    exact m
  let S := MonoidHom.eqLocus ψ φ
  have nS : (S : Set Y.Q) ∈ nhds (1 : Y.Q) := by
    refine Filter.mem_of_superset (Filter.inter_mem (oK.mem_nhds (one_mem _)) (cc.continuousAt.preimage_mem_nhds (by rw [c1]; exact hz0))) ?_
    rintro u ⟨h1, h2⟩
    show ψ u = f u
    have h2' : PadicInt.toZModPow e (c u) = 0 := h2
    rw [MonoidHom.mem_ker.1 h1]
    simp [f, h2']
  have cS : IsClosed (S : Set Y.Q) := Subgroup.isClosed_of_isOpen S (Subgroup.isOpen_of_mem_nhds S nS)
  have mS : ∀ i, Sum.elim Y.a Y.b i ∈ S := fun i => by
    show ψ _ = f _
    have ci : c (Sum.elim Y.a Y.b i) = (k i : ℤ_[p]) := congrFun cx i
    simp only [f, ci, map_natCast, ZMod.val_natCast]
    rw [hk i, ← pow_eq_pow_mod _ hζ]
  have yS : ψ y = f y := MonodromyTensorLemmas.D.mem_of_isClosed_of_generators_mem₂ (U := Y) rfl S cS mS y
  rw [yS]
  simp [f, c0]

theorem existsFrameOfWholeDisc_holds : ExistsFrameOfWholeDisc := existsFrameOfWholeDisc_of_characters_trivial character_eq_one_on_kernel_of_forms
end ProPGrothendieck.BigImage₂
