import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig ixE)
open AutomorphicComparison (Rp GLv invariantSubrepresentation)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryLiftFromAscent
section gen
variable {H : Type} [Group H] [TopologicalSpace H] {𝒲 : Submodule ℂ (H → ℂ)}
theorem sub_val (h : SymplecticTransfer.IsRightInvariantSpace 𝒲) (g) (y : (invariantSubrepresentation 𝒲 h).Y) : ((invariantSubrepresentation 𝒲 h).π g y).1 = SymplecticTransfer.rt g y.1 := rfl
theorem sub_adm (h : SymplecticTransfer.IrrAdmFn 𝒲) : SymplecticTransfer.Smooth (invariantSubrepresentation 𝒲 h.1).π → SymplecticTransfer.Admis (invariantSubrepresentation 𝒲 h.1).π := fun s => ⟨s, fun J hJ => by
  obtain ⟨W, hW, e⟩ := h.2.2.2.2 J hJ
  refine ⟨W.comap 𝒲.subtype, ?_, fun ξ hξ => e _ ξ.2 fun j hj => congrArg Subtype.val (hξ j hj)⟩
  exact FiniteDimensional.of_injective (𝒲.subtype.restrict (q := W) fun x hx => hx) fun a b e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))⟩
theorem subquotient_span_invariantSubrepresentation {X : Type} [AddCommGroup X] [Module ℂ X] (h : SymplecticTransfer.IsRightInvariantSpace 𝒲) {P : Set (H → X)} (s : AutomorphicRepresentationsGL.Sp.SubFn P 𝒲) :
    AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ P) (invariantSubrepresentation 𝒲 h) := by
  obtain ⟨A, T, a, b, c, d⟩ := s
  obtain ⟨p, hp⟩ := 𝒲.subtype.exists_leftInverse_of_injective 𝒲.ker_subtype
  have hp' : ∀ x : 𝒲, p x.1 = x := fun x => congrArg (fun f => f x) hp
  have m : ∀ f ∈ A, T f ∈ 𝒲 := fun f hf => c ▸ ⟨f, hf, rfl⟩
  refine ⟨A, fun x hx => Submodule.subset_span (a hx), b, p ∘ₗ T, eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ : y.1 ∈ A.map T := c ▸ y.2
    exact ⟨f, hf, by show p (T f) = y; rw [e]; exact hp' y⟩
  · show p (T _) = (invariantSubrepresentation 𝒲 h).π g (p (T f))
    rw [d g f hf, hp' ⟨T f, m f hf⟩]; exact hp' ⟨_, h g _ (m f hf)⟩
theorem jac (h : SymplecticTransfer.IsRightInvariantSpace 𝒲) {U : Subgroup H} {t lam} (j : SymplecticTransfer.JacEig 𝒲 U t lam) : UnitaryLift.IsJacquetModuleEigenvalue (invariantSubrepresentation 𝒲 h) U t lam := by
  obtain ⟨ξ, hξ, a, b⟩ := j
  let j : (invariantSubrepresentation 𝒲 h).Y →ₗ[ℂ] (H → ℂ) := 𝒲.subtype
  have e : (Submodule.span ℂ {x | ∃ u ∈ U, ∃ y, x = (invariantSubrepresentation 𝒲 h).π u y - y}).map j =
      Submodule.span ℂ {x | ∃ u ∈ U, ∃ ξ ∈ 𝒲, x = SymplecticTransfer.rt u ξ - ξ} := by
    rw [Submodule.map_span]; congr 1; ext x; constructor
    · rintro ⟨_, ⟨u, hu, y, rfl⟩, rfl⟩; exact ⟨u, hu, y.1, y.2, rfl⟩
    · rintro ⟨u, hu, y, hy, rfl⟩; exact ⟨_, ⟨u, hu, ⟨y, hy⟩, rfl⟩, rfl⟩
  refine ⟨⟨ξ, hξ⟩, fun c => a (e ▸ ⟨_, c, rfl⟩), ?_⟩
  rw [← e] at b
  obtain ⟨y, hy, e'⟩ := b
  let x : (invariantSubrepresentation 𝒲 h).Y := ⟨ξ, hξ⟩
  have : y = (invariantSubrepresentation 𝒲 h).π t x - lam • x := Subtype.ext e'
  exact this ▸ hy
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem isoW_iso {v : V E} {w : Ov v} (hs : Function.Surjective (UnitaryLift.toGL (n := n) w)) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ρ ρ'}
    (a : UnitaryLift.IsIsomorphicViaPlace w 𝒲 ρ) (b : UnitaryLift.IsIsomorphicViaPlace w 𝒲 ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨T, i, r, e⟩ := a
  obtain ⟨T', i', r', e'⟩ := b
  let u := (LinearEquiv.ofInjective T i).trans ((LinearEquiv.ofEq _ _ (r.trans r'.symm)).trans (LinearEquiv.ofInjective T' i').symm)
  have hu : ∀ y, T' (u y) = T y := fun y =>
    congrArg Subtype.val ((LinearEquiv.ofInjective T' i').apply_symm_apply _)
  refine ⟨u, fun g y => i' ?_⟩
  obtain ⟨g, rfl⟩ := hs g
  rw [hu, e, e', hu]
theorem isoW_congr {v : V E} {w : Ov v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ρ ρ'} (a : UnitaryLift.IsIsomorphicViaPlace w 𝒲 ρ) (b : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    UnitaryLift.IsIsomorphicViaPlace w 𝒲 ρ' := by
  obtain ⟨T, i, r, e⟩ := a
  obtain ⟨u, hu⟩ := b
  refine ⟨T ∘ₗ u.symm.toLinearMap, i.comp u.symm.injective, by rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, r],
    fun g y => ?_⟩
  obtain ⟨y, rfl⟩ := u.surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hu, LinearEquiv.symm_apply_apply, e]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
theorem gl_surj {w : Pl E} (hw : w ∉ Z.SB) : Function.Surjective (Z.gl hw) := fun g =>
  ⟨Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom g, Units.ext ((Z.ψ w hw).apply_symm_apply _)⟩
theorem pull_iso {w : Pl E} (hw : w ∉ Z.SB) {ρ ρ'} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw ρ) (Z.pull hw ρ')) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  let ⟨e, he⟩ := h; ⟨e, fun g y => by obtain ⟨g, rfl⟩ := gl_surj Z hw g; exact he g y⟩
theorem eq_chosenPlaceAbove_of_not_split {v : V E} (hv : ¬ Split v) (w : Ov v) : w = chosenPlaceAbove₂ v := by
  have key : ∀ a b : Ov v, cP a.1 = a.1 → a = b := fun a b e => by
    obtain ⟨y, hy⟩ := v.2
    have h1 := a.2; have h2 := b.2
    simp only [hy, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have e' : cP y = y := by
      rcases h1 with h | h
      · rwa [h] at e
      · rw [h] at e; exact e.symm.trans (AutomorphyLiftingStatement.cPl_cPl y)
    have f : ∀ x, (x = y ∨ x = AutomorphyLiftingStatement.conjPlace E y) → x = y := fun x h => h.elim id fun h => h.trans e'
    exact Subtype.ext ((f _ h1).trans (f _ h2).symm)
  obtain ⟨u, hu⟩ := not_forall.1 hv
  rw [← key u w (not_not.1 hu), key u (chosenPlaceAbove₂ v) (not_not.1 hu)]
end UnitaryBaseChange.UnitaryLiftFromAscent
namespace UnitaryBaseChange
open UnitaryLiftFromAscent
theorem uliftK (hU : AbstractAscent) (inp : LocalGlobalInputs₂) (hp : UnitsCuspidalMultiplicityBound) (gu : UnitaryGroupSideStatement) (ida : TwistedTraceIdentity) (cnt : Count) (lm : LandherrMatrixAlgebra) (loc : LocalComponentProperty) :
    ULiftK := by
  intro n hn
  obtain ⟨k0, g⟩ := gu n hn
  refine ⟨k0, fun E _ _ hE κ ψ m σ0 a k hk hinf σ 𝒲 z hT => ?_⟩
  obtain ⟨𝔅, _, _, _, _, _, A, Z, q, l, M, ε, hε, hl, hG, hN⟩ := g E hE m a k hk
  obtain ⟨N, iN, sN, nN⟩ := hN κ ψ σ0 hinf σ 𝒲 z hT
  obtain ⟨MH, I, r, s, pk, -, tH⟩ := hp E n 𝔅 A Z l hE hn
  obtain ⟨w₁, h₁⟩ := σ0.ne
  have nS : ∀ w, w ∉ Z.SB := fun w => by simp [q.SB]
  have ne₁ : cP w₁ ≠ w₁ := fun e => σ0.sp w₁ h₁ (e.symm ▸ h₁)
  have spl : ∀ w : Pl E, cP w ≠ w → Split (UnitaryLift.orb w) := fun w h u e => h (by
    have := eq_chosenPlaceAbove_of_not_split (v := UnitaryLift.orb w) (fun f => f u e)
    have e2 : UnitaryLift.atO w = u := (this _).trans (this u).symm
    exact e2 ▸ e : cP (UnitaryLift.atO w).1 = (UnitaryLift.atO w).1)
  have id := ida cnt inp.2.1 inp.2.2.1 inp.1 E n 𝔅 A Z l hE hn (lm E 𝔅 _ A (Nat.succ_pos _) hE ⟨q.α⟩) {w₁} M MH I ε hε
    (fun w hw => by obtain rfl := Finset.mem_singleton.1 hw; exact ⟨ne₁, by simpa using ne₁, nS _⟩) (hG _ (by simp)) (tH _ (.inl ⟨⟨q⟩, by simp⟩))
  have hM := (hG {w₁} (by simp)).1
  have L := (loc inp.1 E n 𝔅 A Z hE hn).1 M N hM iN
  obtain ⟨τ, R⟩ := hU inp E n 𝔅 A Z {w₁} l.a M MH I _ r s hE hn id pk N iN (fun w hw => by
    obtain rfl := Finset.mem_singleton.1 hw
    obtain ⟨ρ, a, b⟩ := sN _ (spl w ne₁) (UnitaryLift.atO w) (nS _)
    exact ⟨nS _, ρ, AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV E w) (AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw (x := WeilDeligneTheory.ptV E w) (σ0.sc w h₁) (z w))
      (isoW_iso (UnitaryLift.toGL_surj (spl w ne₁) _) (hT.2.2.2.2 w h₁) a), b⟩) (.inl q.SB)
  have wm := hT.2.2.1.1
  refine ⟨τ, R.coh.1, R.coh.2.1, fun w => ⟨(R.coh.2.2 _).2.trans (hl w), ?_⟩, fun v hv w => ?_, ?_, fun v hv θ _ e w i lam a b j => ?_⟩
  · rw [(R.coh.2.2 _).2]
    have := congrArg (Multiset.map Neg.neg) (hl w)
    simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map] at this ⊢
    refine Eq.trans ?_ this
    conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, Equiv.coe_toEmbedding, Fin.revPerm_apply, l.cj, Fin.rev_rev, AutomorphicRepresentationsGL.rhoB, Fin.val_rev]
    have := i.2
    push_cast [show 2 * n + 1 - (i + 1) = 2 * n - i by omega, Nat.cast_sub (show (i : ℕ) ≤ 2 * n by omega)]
    ring
  · obtain ⟨ρ, a, b⟩ := sN v hv w (nS _)
    exact isoW_congr a (pull_iso Z _ ((L.1 _ (hv w)).2 _ _ b (R.split _ (nS _) (hv w))))
  · filter_upwards [hT.2.2.1.2.1] with v ⟨W, hW, sW⟩ hv z' hz
    have li := nN v hv (wm v).1.1
    have fx : AutomorphicRepresentationsGL.Fixes (invariantSubrepresentation (𝒲 v) (wm v).1.1) (UnitaryLift.OddUnitaryIntegralPoints n v) :=
      ⟨⟨W, hW⟩, fun e => one_ne_zero (sW.1.symm.trans (congrFun (congrArg Subtype.val e) 1)),
        fun k hk => Subtype.ext (sW.2 k hk)⟩
    obtain ⟨z₀, q₀, hz₀⟩ := R.unr v hv _ li fx
    obtain ⟨-, z₁, -, -, -, u⟩ := (inp.2.2.2.2.1 E n v hE hv hn _ li.1 li.2.1 (sub_adm (wm v).1 li.1)).1 fx
    exact hz₀ _ ((u _ (subquotient_span_invariantSubrepresentation _ hz)).trans (u _ q₀).symm)
  · obtain rfl := eq_chosenPlaceAbove_of_not_split hv w
    exact R.exp v hv _ (nN v hv (wm v).1.1) θ e i lam a b (jac _ j)
end UnitaryBaseChange
