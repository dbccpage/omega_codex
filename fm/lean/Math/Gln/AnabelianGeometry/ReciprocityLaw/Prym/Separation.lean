import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SeparationPart
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SeparationTorus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part56
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part59
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part07

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Filter Topology
open ProPGrothendieck.IR (ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
open ProPGrothendieck.MotivicMarkedExtensions.T1 (pcS pPower_index_of_forall_pow_prime_pow_mem exists_pow_prime_pow_mem_of_pPower_index)

namespace Separate
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] {X : Extension K} {S : Subgroup X.E}

theorem exists_characteristic (Z : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup ℓ) : ∃ O : Subgroup Z.Q, ProPGrothendieck.MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O ∧ 5 ≤ O.index := by
  classical
  have hdense : Dense (Subgroup.closure (Finset.univ.image (Sum.elim Z.a Z.b) : Set Z.Q) : Set Z.Q) :=
    ProPGrothendieck.SurfaceGroupOuterActions.M.mk_dense (fun N hN _ => Z.pro ⟨N, hN⟩) Z.sf _ (Subgroup.isClosed_topologicalClosure _)
      fun i => Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have : ProPGrothendieck.MeasureValuedCocycles.Pf Z.Q := {}
  obtain ⟨l, hl, ha, -⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex Z.sf 1 0
  obtain ⟨O, hO, hle⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.C.lm_cof hdense
    (((ProPGrothendieck.FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp hl) 5).eventually_eq 1)
  have := ProPGrothendieck.MotivicMarkedExtensions.T1.C.normal_of_cr hO
  have := O.quotient_finite_of_isOpen hO.1
  have hdvd : ℓ ^ 5 ∣ O.index := (ZMod.natCast_eq_zero_iff _ _).1 (by
    simpa [ha] using hle (O.pow_index_mem (Z.a ⟨0, Nat.zero_lt_of_lt Z.sf.1⟩)))
  exact ⟨O, hO, (Nat.lt_pow_self (Fact.out : ℓ.Prime).one_lt).le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdvd)⟩

theorem exists_proQuotient (Y : LocalCurve X ℓ) (hS : X.IsCover S) [hN : S.Normal] :
    ∃ (L : IrreducibleLayer ℓ X.E) (r : S →* L.Y.Q), IsProQuotient ℓ r ∧
      ∀ e x, r (MulAut.conjNormal e x) = L.κ e (r x) := by
  have : CompactSpace X.Δ := isCompact_iff_compactSpace.1 X.isCover_Δ.isCompact
  let U : OpenSubgroup X.Δ := ⟨S.subgroupOf X.Δ, (Extension.isCover_iff.1 hS).2⟩
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  let ε : U.toSubgroup ≃* S := Subgroup.subgroupOfEquivOfLe hS.le_Δ
  have hε : Continuous ε := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hε' : Continuous ε.symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  obtain ⟨a, b, hsurface⟩ :=
    (ProPGrothendieck.MotivicMarkedExtensions.T1.t1e_sq_holds ℓ _ _ _ _ _ Y.ne_two Y.genus Y.group).2 U ℓ Fact.out
  obtain ⟨Z, r, -, hcont, hsurj, hker, -, descend⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.proPQuotientCocyclesPass_holds ℓ _ _ a b Y.ne_two hsurface
  obtain ⟨κ, hκ, hκr⟩ := descend X.E ((MulAut.congr ε.symm).toMonoidHom.comp MulAut.conjNormal)
    (((show Continuous fun z : X.E × U.toSubgroup => z.1 * z.2.1.1 * z.1⁻¹ by fun_prop).subtype_mk
      _).subtype_mk _)
  replace hκr (e : X.E) (y z : U.toSubgroup) (h : z.1.1 = e * y.1.1 * e⁻¹) : κ e (r y) = r z :=
    (hκr e y).symm.trans (congrArg r (Subtype.ext (Subtype.ext h.symm)))
  have hinner : MulAut.conj.range ≤ κ.range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q, rfl⟩ := hsurj q
    exact ⟨q.1.1, MulEquiv.ext (hsurj.forall.2 fun y => by simp [hκr _ y (q * y * q⁻¹) rfl])⟩
  obtain ⟨M, -, -, hle, hM, -⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.C.exists_curve_of_layer_genus Y.ne_two Y.genus Y.group U
  obtain ⟨j, f, hj, -, hf, hcurve⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.C.layer_field_carries_proP_group Y.group U hle hM r hcont hsurj hker
  obtain ⟨T, hT⟩ := Y.action
  have hlocal : ProPGrothendieck.CurveTowers.LocalGroupMaps (r.comp f) T ⊆ cs κ.range := by
    rintro k ⟨γ, q, hγ, hconst, hk⟩
    obtain ⟨e, -, he⟩ := hT γ hγ hconst
    refine ⟨MulAut.conj q * κ e, mul_mem (hinner ⟨q, rfl⟩) ⟨e, rfl⟩,
      funext (hcurve.2.2.1.forall.2 fun u => ?_)⟩
    obtain ⟨v, hv, hkv⟩ := hk u
    obtain ⟨w, hw, hew⟩ := he (j u)
    obtain rfl : w = j v :=
      Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => by rw [hw, hj, hj, hv]))
    exact (congrArg (MulAut.conj q) (hκr e (f u) (f v) (by rwa [hf, hf]))).trans hkv.symm
  obtain ⟨O, hO, hindex⟩ := exists_characteristic Z
  have generic := ProPGrothendieck.CurveTowers.UI_of_UG2 ProPGrothendieck.HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  obtain ⟨hirr, htransl⟩ := ProPGrothendieck.CurveTowers.e1_mono hlocal (ProPGrothendieck.CurveTowers.layerAuxiliaryLemma_of_layerIndependenceLemma generic (ProPGrothendieck.CurveTowers.group_statement_of_layer_independence ProPGrothendieck.HyperbolicCurves.nonhyperellipticGenusSixCondition_holds
    ProPGrothendieck.HyperbolicCurves.t9_holds ProPGrothendieck.HyperbolicCurves.twistedCanonical_holds ProPGrothendieck.IR.normalSubgroupsSpanEqually_holds generic) ProPGrothendieck.CurveTowers.group_auxiliary_statement_holds ℓ _ Z _ _ hcurve ⟨O, hO.1⟩
    hindex T)
  refine ⟨⟨Z, κ, hκ, hinner, O, hO, hirr, htransl⟩, r.comp ε.symm.toMonoidHom,
    ⟨hcont.comp hε', hsurj.comp ε.symm.surjective, le_antisymm (le_sInf fun W hW x hx => ?_)
      (ProPGrothendieck.MotivicMarkedExtensions.T1.sInf_open_normal_pPower_index_le_ker Z _ (hcont.comp hε'))⟩, fun e x => (hκr e _ _ rfl).symm⟩
  exact Subgroup.mem_sInf.1 (hker.le hx) (W.comap ε.toMonoidHom)
    (pPower_index_of_forall_pow_prime_pow_mem (hW.1.comap _) (hW.2.1.preimage hε) fun y => exists_pow_prime_pow_mem_of_pPower_index hW (ε y))

theorem isCover_map (hS : X.IsCover S) {W : Subgroup S} (hW : IsOpen (W : Set S)) :
    X.IsCover (W.map S.subtype) := by
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).1 (hW.mem_nhds W.one_mem)
  refine Extension.isCover_of_eventually ((Subgroup.map_subtype_le W).trans hS.le_Δ) ?_
  filter_upwards [hU, hS.eventually_mem] with x hxU hxS hx
  exact ⟨⟨x, hxS hx⟩, hUW hxU, rfl⟩

theorem exists_irreducibleLayer (Y : LocalCurve X ℓ) {S₀ : Subgroup X.E} (hS₀ : X.IsCover S₀) :
    ∃ S ≤ S₀, X.IsCover S ∧ ∃ (_ : S.Normal) (L : IrreducibleLayer ℓ X.E) (r : S →* L.O),
      IsProQuotient ℓ r ∧ ∀ e x, r (MulAut.conjNormal e x) = L.act e (r x) := by
  obtain ⟨S₁, hle₁, hS₁, _⟩ := hS₀.exists_normal
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 hS₁.isCompact
  obtain ⟨L, q, hq, hκ⟩ := exists_proQuotient Y hS₁
  obtain ⟨S, hle, hS, hmem⟩ : ∃ S ≤ S₁, X.IsCover S ∧ ∀ x : S₁, x.1 ∈ S ↔ q x ∈ L.O :=
    ⟨_, Subgroup.map_subtype_le (L.O.comap q), isCover_map hS₁
      (L.characteristic.1.preimage hq.continuous), fun _ => Subgroup.mem_map_iff_mem S₁.subtype_injective⟩
  have hN : S.Normal := ⟨fun x hx e => (hmem (MulAut.conjNormal e ⟨x, hle hx⟩)).2
    (hκ e _ ▸ L.apply_mem e ((hmem _).1 hx))⟩
  have hcont : Continuous (q.comp (Subgroup.inclusion hle)) :=
    hq.continuous.comp (continuous_inclusion hle)
  refine ⟨S, hle.trans hle₁, hS, hN, L,
    (q.comp (Subgroup.inclusion hle)).codRestrict L.O fun x => (hmem _).1 x.2,
    ⟨hcont.subtype_mk _, fun y => ?_, ?_⟩, fun e x => Subtype.ext (hκ e ⟨x, hle x.2⟩)⟩
  · obtain ⟨x, hx⟩ := hq.surjective y
    exact ⟨⟨x, (hmem x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  rw [MonoidHom.ker_codRestrict]
  refine le_antisymm (le_sInf ?_) (ProPGrothendieck.MotivicMarkedExtensions.T1.sInf_open_normal_pPower_index_le_ker L.Y _ hcont)
  rintro W ⟨_, hW, b, hb⟩ x hx
  refine (Subgroup.mem_map_iff_mem S.subtype_injective).1 (Subgroup.normalCore_le _
    (Subgroup.mem_sInf.1 (hq.ker.le hx) ((W.map S.subtype).normalCore.subgroupOf S₁)
      (pPower_index_of_forall_pow_prime_pow_mem inferInstance ?_ fun y => ?_)))
  · obtain ⟨W', hle', hW', _⟩ := (isCover_map hS hW).exists_normal
    exact Subgroup.isOpen_of_mem_nhds _ (((continuous_subtype_val.tendsto (1 : S₁)).eventually
      hW'.eventually_mem).mono fun y hy => Subgroup.normal_le_normalCore.2 hle' (hy (hS₁.le_Δ y.2)))
  · have := ProPGrothendieck.MotivicMarkedExtensions.T1.C.normal_of_cr L.characteristic
    obtain ⟨a, ha⟩ := L.Y.pro ⟨L.O, L.characteristic.1⟩
    have hy : (y ^ ℓ ^ a).1 ∈ S := by
      rw [hmem, map_pow, ← ha]
      exact L.O.pow_index_mem _
    exact ⟨a + b, fun e => ⟨_, W.pow_index_mem (MulAut.conjNormal e ⟨_, hy⟩), by
      simp [hb, pow_add, pow_mul]⟩⟩

section classes
variable {V : Type} [Group V] [TopologicalSpace V] {r : S →* V} (hr : IsProQuotient ℓ r)
include hr

theorem IsProQuotient.exists_hom [CompactSpace S] [T2Space V] {μ : X.E → ℤ_[ℓ]}
    (hμ : IsAdditiveOn S μ) : ∃ l : V →* Multiplicative ℤ_[ℓ], Continuous l ∧
      ∀ x, (l (r x)).toAdd = μ x := by
  have hcont : Continuous fun x : S => μ x :=
    hμ.continuousOn.comp_continuous continuous_subtype_val Subtype.prop
  exact ProPGrothendieck.MotivicMarkedExtensions.T1.exists_continuous_monoidHom_lift_of_ker_le r hr.continuous hr.surjective
    (.mk' (fun x => Multiplicative.ofAdd (μ x)) fun x y => hμ.map_mul x x.2 y y.2) hcont fun x hx =>
    (map_eq_zero_iff _ ProPGrothendieck.IR.padicInt_to_padicComplex_injective).1 (ProPGrothendieck.MotivicMarkedExtensions.T1.cocycle_eq_zero_on_sInf_pcS (θ := 1) (.const _) (fun _ _ => rfl)
      (ProPGrothendieck.IR.continuous_padicInt_to_padicComplex₂.comp hcont) (fun x y => by simp [hμ.map_mul x x.2 y y.2]) x (hr.ker.le hx))

theorem IsProQuotient.exists_isAdditiveOn {l : V →* Multiplicative ℤ_[ℓ]} (hl : Continuous l) :
    ∃ μ : X.E → ℤ_[ℓ], IsAdditiveOn S μ ∧ ∀ x, (l (r x)).toAdd = μ x := by
  obtain ⟨μ, hμ⟩ : ∃ μ : X.E → ℤ_[ℓ], ∀ x, (l (r x)).toAdd = μ x :=
    ⟨_, fun x => (Subtype.val_injective.extend_apply (fun x => (l (r x)).toAdd) 0 x).symm⟩
  refine ⟨μ, ⟨continuousOn_iff_continuous_domRestrict.2
    ((continuous_toAdd.comp (hl.comp hr.continuous)).congr hμ), fun x hx y hy => ?_⟩, hμ⟩
  lift x to S using hx
  lift y to S using hy
  simp only [← S.coe_mul, ← hμ, map_mul, toAdd_mul]

end classes
end Separate

open Separate in
theorem separation : Separation := by
  intro K _ _ X ℓ _ Y S₀ hS₀
  obtain ⟨S, hle, hS, hN, L, r, hr, hact⟩ := exists_irreducibleLayer Y hS₀
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  refine ⟨S, hle, hS, fun μ₀ k hμ₀ => ?_⟩
  filter_upwards [(continuous_inv.tendsto' 1 1 inv_one).eventually L.eventually_mem_torelli]
    with τ hτ H
  suffices τ ∈ torelli ℓ L.act by
    intro μ hμ x hx
    obtain ⟨l, hl, hlμ⟩ := hr.exists_hom hμ
    rw [← hlμ ⟨x, hx⟩, ← this l hl, ← hact, hlμ, MulAut.conjNormal_apply]
  obtain ⟨l₀, hl₀, hlμ₀⟩ := hr.exists_hom hμ₀
  refine inv_mem_iff.1 (hτ ⟨l₀, k, hl₀, fun l hl hball => ?_⟩)
  obtain ⟨μ, hμ, hlμ⟩ := hr.exists_isAdditiveOn hl
  filter_upwards [H μ hμ fun x hx => by simpa only [hlμ, hlμ₀] using hball (r ⟨x, hx⟩)] with a ha
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[ℓ] (ℓ ^ a)
  have hθ := hμ.isCharacter_power hζ.pow_eq_one
  have hθ' := hθ.conj (e := τ) (S := S) fun x => by rw [hN.mem_comm_iff, inv_mul_cancel_left]
  let ψ : L.O →* ℂ_[ℓ] :=
    { toFun y := ζ ^ (l y).toAdd.appr a
      map_one' := by simp [hζ.pow_eq_one_iff_dvd, pow_dvd_appr_iff]
      map_mul' y z := by simp [pow_appr_add hζ.pow_eq_one] }
  have hψ (x : S) : ψ (r x) = power S μ a ζ x := by simp [ψ, hlμ, power_of_mem x.2]
  refine ⟨ζ, ψ, hζ, fun _ => rfl, fun d hd => ?_⟩
  filter_upwards [ha ζ hζ, hθ.eventually_conj_eq hS, hθ'.eventually_conj_eq hS] with e h he he' A B hA hB
  rw [← hr.trace_eq_trace hθ hψ hd he (hact _) hA, ← h]
  refine hr.trace_eq_trace hθ' (fun x => ?_) (d := L.act τ d) (by simpa using hd) he' (hact _) hB
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hact, hψ]
  simp

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
