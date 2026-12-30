import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SeparationJordan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.SurjectiveRationalPart

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
open Filter Topology MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology

variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E]

def torelli {V : Type} [Group V] [TopologicalSpace V] (κ : E →* MulAut V) : Subgroup E where
  carrier := {e | ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ e y) = l y}
  one_mem' _ _ _ := by simp
  mul_mem' ha hb l hl y := by rw [map_mul, MulAut.mul_apply, ha l hl, hb l hl]
  inv_mem' ha l hl y := by rw [← ha l hl]; simp

variable [TopologicalSpace E]

theorem isClosed_torelli {V : Type} [Group V] [TopologicalSpace V] {κ : E →* MulAut V}
    (hκ : Continuous fun z : E × V => κ z.1 z.2) : IsClosed (torelli p κ : Set E) :=
  isClosed_of_closure_subset fun _ he l hl y =>
    closure_minimal (s := torelli p κ) (t := {e | l (κ e y) = l y}) (fun _ h => h l hl y)
      (isClosed_eq (hl.comp (hκ.comp (.prodMk_left y))) continuous_const) he

variable (E) in
structure IrreducibleLayer where
  Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p
  κ : E →* MulAut Y.Q
  continuous : Continuous fun z : E × Y.Q => κ z.1 z.2
  inner : MulAut.conj.range ≤ κ.range
  O : Subgroup Y.Q
  characteristic : ProPGrothendieck.MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O
  irreducible : ActsIrreduciblyOnLayer p (cs κ.range) O
  noTranslation : DetectsOrderPTranslations p (cs κ.range) O

namespace IrreducibleLayer
variable {p} (L : IrreducibleLayer p E)

theorem apply_mem (e : E) {y : L.Y.Q} (hy : y ∈ L.O) : L.κ e y ∈ L.O :=
  L.characteristic.2 _ (L.continuous.comp (.prodMk_right e)) y hy

def act : E →* MulAut L.O :=
  .mk' (fun e =>
    { toFun y := ⟨L.κ e y, L.apply_mem e y.2⟩
      invFun y := ⟨L.κ e⁻¹ y, L.apply_mem e⁻¹ y.2⟩
      left_inv y := by simp
      right_inv y := by simp
      map_mul' y z := by simp }) fun a b => by ext y; simp

theorem continuous_act : Continuous fun z : E × L.O => L.act z.1 z.2 :=
  (L.continuous.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _

theorem continuous_act_apply (e : E) : Continuous (L.act e) :=
  L.continuous_act.comp (f := fun y => (e, y)) (.prodMk_right e)

theorem torelli_le : torelli p L.act ≤ torelli p L.κ := fun e he l hl y => by
  have := L.O.quotient_finite_of_isOpen L.characteristic.1
  obtain ⟨n, hn, -, hy⟩ := L.O.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite y
  have : l (L.κ e (y ^ n)) = l (y ^ n) :=
    he (l.comp L.O.subtype) (hl.comp continuous_subtype_val) ⟨_, hy⟩
  simpa [hn.ne'] using congrArg Multiplicative.toAdd this

abbrev G : Subgroup (MulAut L.Y.Q) := (L.κ.comp (torelli p L.κ).subtype).range

theorem cite {T} (H : ForallSurfaceGroupAutomorphisms T) : T p L.Y.Q L.G := by
  refine H p _ _ _ _ _ L.Y.odd (fun N hN _ => L.Y.pro ⟨N, hN⟩) L.Y.sf ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨e, he⟩ := L.inner ⟨q, rfl⟩
    exact ⟨⟨e, fun l _ y => by simp [he]⟩, he⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨L.continuous.comp (.prodMk_right e.1), fun l m hl hm => by simp [ProPGrothendieck.om, e.2 l hl, e.2 m hm]⟩

theorem act_mem (n : torelli p L.act) : ⇑(L.act n) ∈ HomologyTrivialStabilizer₂ p (cs L.G) L.O :=
  ⟨⟨_, ⟨_, ⟨⟨n, L.torelli_le n.2⟩, rfl⟩, rfl⟩, fun _ => rfl⟩, n.2⟩

theorem exists_eq_act {k : L.O → L.O} (hk : k ∈ HomologyTrivialStabilizer₂ p (cs L.κ.range) L.O) :
    ∃ n : torelli p L.act, k = L.act n := by
  obtain ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, he⟩, hk⟩ := hk
  obtain rfl : k = L.act e := funext fun y => Subtype.ext (he y)
  exact ⟨⟨e, hk⟩, rfl⟩

theorem torelliPart_eq : HomologyTrivialStabilizer₂ p (cs L.G) L.O = HomologyTrivialStabilizer₂ p (cs L.κ.range) L.O := by
  refine Set.Subset.antisymm ?_ fun k hk => (L.exists_eq_act hk).elim fun n hn => hn ▸ L.act_mem n
  rintro k ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, he⟩, hk⟩
  exact ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, he⟩, hk⟩

theorem irreducible_G : ActsIrreduciblyOnLayer p (cs L.G) L.O := by
  rw [ActsIrreduciblyOnLayer, L.torelliPart_eq]
  exact L.irreducible

section universal
variable {h : ℕ} {x : Fin h ⊕ Fin h → L.O} {χ : L.O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ)
include u

theorem citeAt {T} (H : ForallSurfaceLayer T) : T p L.Y.Q (cs L.G) L.O h x χ :=
  L.cite H L.O h x χ L.characteristic u

theorem universal_act (n : torelli p L.act) (y : L.O) : χ (L.act n y) = χ y := by
  rw [← inv_mul_cancel_right (L.act n y) y, map_mul,
    ((L.citeAt u (surfaceFoxMatrixProducts_of foxVectorStatement_holds)).2.1 _).2.1.2 fun l hl => by simp [n.2 l hl], one_mul]

theorem exists_representation {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (hev : Continuous ev) {ψ : L.O →* ℂ_[p]}
    (hψ : ψ = ev.toMonoidHom.comp χ) {y : L.O} (hy : ψ y ≠ 1) :
    ∃ ρ : torelli p L.act →* Module.End ℂ_[p] (TwistedFirstCohomology ψ), FiniteDimensional ℂ_[p] (TwistedFirstCohomology ψ) ∧
      Module.finrank ℂ_[p] (TwistedFirstCohomology ψ) = 2 * h - 2 ∧ (∀ n c, (ρ n).HasEigenvalue c → ‖c - 1‖ < 1) ∧
      (∀ n, IsActionOnCohomology ψ (L.act n.1⁻¹) (ρ n)) ∧
      ∀ n J t δ, IsSurfaceCohomologyMatrix x χ (L.act n.1⁻¹) J t δ → LinearMap.trace _ _ (ρ n) = ev t := by
  have hact (n : torelli p L.act) (y) : ψ (L.act n y) = ψ y := by simp [hψ, L.universal_act u]
  have values := L.citeAt u ProPGrothendieck.CurveTowers.cocycle_ext_generators_and_eigenvalue_near_one ψ (hψ ▸ hev.comp u.2.2.1)
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := .of_injective (LinearMap.funLeft _ _ x ∘ₗ (ContinuousTwistedCocycles ψ).subtype)
    ((injective_iff_map_eq_zero _).2 fun c hc => Subtype.ext ((values c c.2).1 hc))
  let σ := ProPGrothendieck.CurveTowers.cocycleRepresentation (L.act.comp (torelli p L.act).subtype) ψ (L.continuous_act_apply ·) hact
  let ρ := σ.quotient ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)) fun n c hc =>
    ProPGrothendieck.CurveTowers.comp_mem_Bc (fun y => (hact n⁻¹ y).symm) hc
  have hon (n) : IsActionOnCohomology ψ (L.act n.1⁻¹) (ρ n) := fun c => ⟨σ n c, rfl, rfl⟩
  have hunit : ∃ i, IsUnit (ev (X i)) := by
    by_contra! hX
    exact hy (hψ ▸ kl_one (L.citeAt u foxVectorStatement_holds).1 ev (fun i => by simpa using hX i) y)
  have jacobian (n) := L.citeAt u (foxMatrixStatement_of_foxVector foxVectorStatement_holds) _ (L.act_mem n)
  refine ⟨ρ, inferInstance, ?_, fun n c hc => ?_, hon, fun n J t δ hJ => ?_⟩
  · obtain ⟨J, t, δ, hJ⟩ := (jacobian 1).1
    obtain ⟨⟨b⟩, -⟩ := (jacobian 1).2 J t δ hJ _ ev ψ hev hψ hunit
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  · obtain ⟨v, hv⟩ := (ProPGrothendieck.CurveTowers.hasEigenvalue_of_hasEigenvalue_quotient (σ n) (ρ n) _ (Submodule.mkQ_surjective _) (fun _ => rfl)
      hc).exists_hasEigenvector
    exact (values v v.2).2 (fun i => L.act n.1⁻¹ (x i)) c (fun l hl i => n⁻¹.2 l hl _)
      (fun i => congrArg (·.1 (x i)) hv.apply_eq_smul) fun h => hv.2 (Subtype.ext h)
  · obtain ⟨-, A, hA, htrace, -⟩ := (jacobian n⁻¹).2 J t δ hJ _ ev ψ hev hψ hunit
    rwa [ProPGrothendieck.CurveTowers.l0_on hy (hon n) hA fun _ _ _ _ => rfl]

variable [IsTopologicalGroup E] [CompactSpace E]

theorem eq_zero_of_forall_derivative_eq_zero {l : L.O → ℤ_[p]} (hl : Continuous l)
    (hadd : ∀ y z, l (y * z) = l y + l z)
    (H : ∀ (n : torelli p L.act) J t δ γ, IsSurfaceCohomologyMatrix x χ (L.act n) J t δ → γ * δ = t ^ (2 * h - 2) →
      ∑ j, C (l (x j)) * onePlusXMulPderiv j γ = 0) (y : L.O) : l y = 0 := by
  classical
  have : CompactSpace (torelli p L.κ) :=
    isCompact_iff_compactSpace.1 (isClosed_torelli p L.continuous).isCompact
  have : CompactSpace L.O :=
    isCompact_iff_compactSpace.1 (L.O.isClosed_of_isOpen L.characteristic.1).isCompact
  let M : Subgroup (MulAut L.Y.Q) :=
    { carrier := {k | ∀ f : L.Y.Q → ℂ_[p], ProPGrothendieck.SurfaceGroupOuterActions.C.IsZeroExtendedHom L.O f → f ∘ k = f}
      mul_mem' := fun {_ k} ha hb f hf => (congrArg (· ∘ k) (ha f hf)).trans (hb f hf)
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {k} ha f hf => funext fun y =>
        (congrFun (ha f hf) _).symm.trans (congrArg f (k.apply_symm_apply y)) }
  have noDirection := L.cite t3_holds _ (L.κ.comp (torelli p L.κ).subtype) (L.G ⊓ M) L.O L.O h x χ
    (L.continuous.comp (continuous_subtype_val.prodMap continuous_id)) rfl L.characteristic
    L.characteristic le_rfl u (fun _ => .rfl) L.irreducible_G (by
      unfold DetectsOrderPTranslations CommutatorTracesDetectTranslation
      rw [L.torelliPart_eq]
      exact L.noTranslation)
  let f : L.Y.Q → ℂ_[p] := Subtype.val.extend (ProPGrothendieck.zC p ∘ l) 0
  have hf (y : L.O) : f y = ProPGrothendieck.zC p (l y) := Subtype.val_injective.extend_apply _ _ y
  have hclass : ProPGrothendieck.SurfaceGroupOuterActions.C.IsZeroExtendedHom L.O f := by
    refine ⟨HasCompactSupport.continuous_extend_zero L.characteristic.1 (continuous_padicInt_to_padicComplex₂.comp hl)
      (.of_compactSpace (α := L.O) _), fun y hy => Function.extend_val_apply' hy, fun y hy z hz => ?_⟩
    rw [hf ⟨y, hy⟩, hf ⟨z, hz⟩, ← map_add, ← hadd]
    exact hf (⟨y, hy⟩ * ⟨z, hz⟩)
  let i : Fin h ⊕ Fin h := .inl ⟨0, Nat.zero_lt_of_lt u.2.1.1⟩
  have hX : (X i : SurfacePowerSeriesRing p h) ≠ 0 := fun h => by simpa using congrArg (coeff (.single i 1)) h
  have directions := L.citeAt u (kl_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds) (x i) f
    (by simpa [u.2.2.2] using hX)
    (by rwa [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 hclass.2.1)])
  rw [← map_eq_zero_iff _ padicInt_to_padicComplex_injective, ← hf]
  refine congrFun (noDirection f hclass (directions.2.1.2 fun k hk J t δ γ d hJ hγ => ?_)) y
  obtain ⟨n, rfl⟩ := L.exists_eq_act (L.torelliPart_eq ▸ hk)
  simpa only [map_sum, coeff_C_mul, map_mul (ProPGrothendieck.zC p), map_zero, kl_co, hf] using
    congrArg (fun f => ProPGrothendieck.zC p (coeff d f)) (H n J t δ γ hJ hγ)

theorem eq_zero_of_derivative_eq_zero {m : ℕ} (hm : m ≠ 0) {l : L.O → ℤ_[p]} (hl : Continuous l)
    (hadd : ∀ y z, l (y * z) = l y + l z)
    (H : ∀ n ∈ ⁅powers (torelli p L.act) m, powers (torelli p L.act) m⁆, ∀ J t δ,
      IsSurfaceCohomologyMatrix x χ (L.act n.1) J t δ → ∑ j, C (l (x j)) * onePlusXMulPderiv j (t ^ (2 * h - 2)) = 0) (y : L.O) :
    l y = 0 := by
  classical
  have h₂ : 2 ≤ h := u.2.1.1
  have hrank : 2 * h - 2 ≠ 0 := by omega
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  have : CharZero R := algebraRat.charZero R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  have hφ : Continuous φ := continuous_pi fun d =>
    continuous_subtype_val.comp (WithPiTopology.continuous_coeff ℤ_[p] d)
  let ev := (algebraMap R K).comp φ
  have hinj : Function.Injective ev := (IsFractionRing.injective R K).comp fun _ _ h =>
    MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) h)
  let g : torelli p L.act →* Monoid.End L.O :=
    ⟨⟨fun n => (L.act n).toMonoidHom, congrArg MulEquiv.toMonoidHom L.act.map_one⟩,
      fun a b => congrArg MulEquiv.toMonoidHom (L.act.map_mul a b)⟩
  have jacobian (n) := (L.citeAt u (foxMatrixStatement_of_foxVector foxVectorStatement_holds) _ (L.act_mem n)).1
  obtain ⟨ρ, d, a, hd, ha, hcont, hρ⟩ := r1_rep K u (.inl ⟨0, by omega⟩) hφ rfl
    ((L.citeAt u foxVectorStatement_holds).2.1 R φ hφ) g
    (L.continuous_act.comp (continuous_subtype_val.prodMap continuous_id)) (L.universal_act u) jacobian
  replace hρ {n : torelli p L.act} {J t δ} (hJ : IsSurfaceCohomologyMatrix x χ (L.act n) J t δ) :
    (ρ n).trace = ev t ∧ (ρ n).det = ev δ := hρ n J t δ hJ
  have hspan : Submodule.span K (Set.range ρ) = ⊤ := by
    obtain ⟨k, T, hk, hT, hdet⟩ :=
      (L.citeAt u (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds)).1 L.irreducible_G
    choose n hn using fun i => L.exists_eq_act (L.torelliPart_eq ▸ hk i)
    refine span_eq_top_of_trace_gram_det_ne_zero ρ n (ne_of_eq_of_ne ?_ ((map_ne_zero_iff _ hinj).2 hdet))
    rw [RingHom.map_det]
    congr 1
    ext i j
    obtain ⟨J, δ, hJ⟩ := hT i j
    rw [hn, hn, ← MulAut.coe_mul, ← map_mul] at hJ
    rw [Matrix.of_apply, ← map_mul]
    exact (hρ hJ).1
  set P := powers (torelli p L.act) m
  replace hspan := ProPGrothendieck.CurveTowers.span_image_eq_top_of_pow_mem ρ a hd ha hcont hspan P hm (pow_mem_powers m)
  replace hspan : Submodule.span K (ρ '' (⁅P, P⁆ : Subgroup _)) = ⊤ := by
    rw [← normalSubgroupsSpanEqually_holds p _ K P _ (ρ.comp P.subtype) d (fun n => a n) _ L.Y.odd hd (fun n => ha n)
      (by rw [← hspan, Set.image_eq_range]; rfl) (.inl rfl), ← Subgroup.map_subtype_commutator,
      Subgroup.coe_map, Set.image_image]
    rfl
  obtain ⟨D, hD⟩ := ProPGrothendieck.CurveTowers.l0_D fun j => φ (C (l (x j)) * (1 + X j))
  obtain ⟨Φ, hfst, hsnd⟩ := r1_lift K D
  replace hsnd (f) : (Φ (ev f)).snd = ev (∑ j, C (l (x j)) * onePlusXMulPderiv j f) := by
    have hderiv (i f) : pderiv (R := ℚ_[p]) i (φ f) = φ (pderiv (R := ℤ_[p]) i f) :=
        MvPowerSeries.ext fun d => by
      rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]
    have := hsnd (φ f)
    simp only [hD, hderiv, ← map_mul φ, ← map_sum φ, mul_assoc] at this
    exact this
  refine L.eq_zero_of_forall_derivative_eq_zero u hl hadd (fun n J t δ γ hJ hγ => ?_) y
  rw [← map_eq_zero_iff _ hinj, ← hsnd]
  refine r1_der hfst b1_holds hrank ρ _ hspan (fun n hn => ?_) n _
    (by rw [(hρ hJ).1, (hρ hJ).2, ← map_mul, hγ, map_pow])
  obtain ⟨J, t, δ, hJ⟩ := jacobian n
  have hconst : constantCoeff t = (2 * h - 2 : ℕ) := by
    obtain ⟨-, hJ, w, hw, -, rfl, -⟩ := hJ
    rw [map_sub, map_sub, AddMonoidHom.map_trace, hJ, hw, Nat.cast_sub (by omega)]
    simp
    ring
  have hdet : (ρ n).det = 1 := congrArg Units.val (Abelianization.commutator_subset_ker
    (Matrix.detMonoidHom.comp ρ).toHomUnits (Subgroup.commutator_mono le_top le_top hn))
  rw [(hρ hJ).1, hdet, map_ne_zero_iff _ hinj]
  exact ⟨fun ht => hrank (by simpa [ht] using hconst.symm), ev (t ^ (2 * h - 2)),
    by rw [mul_one, map_pow], by rw [hsnd, H n hn J t δ hJ, map_zero]⟩

end universal

def KeepsTraces (τ : E) (ψ : L.O →* ℂ_[p]) : Prop :=
  ∀ᶠ e in 𝓝 1, ∀ A B, IsActionOnCohomology ψ (L.act e⁻¹) A → IsActionOnCohomology (ψ.comp (L.act τ).toMonoidHom) (L.act e⁻¹) B →
    LinearMap.trace _ _ A = LinearMap.trace _ _ B

theorem eventually_mem_torelli [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] :
    ∀ᶠ τ in 𝓝 1, ProPGrothendieck.CurveTowers.ContainsCharacterBall p (fun ψ => ∀ y, ψ y ≠ 1 → L.KeepsTraces τ ψ) → τ ∈ torelli p L.act := by
  classical
  obtain ⟨h, x, χ, u⟩ := L.cite universalStatement_holds L.O L.characteristic.1
  obtain ⟨fox, -, -, substitution⟩ := L.citeAt u foxVectorStatement_holds
  obtain ⟨m, hm, jordan⟩ := exists_exponent_trace p (torelli p L.act) (2 * h - 2)
  have near (j i) : ∀ᶠ τ in 𝓝 1,
      (p : ℤ_[p]) ^ 2 ∣ ProPGrothendieck.CurveTowers.homologyClassCoord χ (L.act τ (x j)) i - ProPGrothendieck.CurveTowers.homologyClassCoord χ (x j) i := by
    filter_upwards [((ProPGrothendieck.FinitelyGeneratedFields.et_cont_iff _).1 ((ProPGrothendieck.CurveTowers.l0_mc u i).comp
      (L.continuous_act.comp (.prodMk_left (x j)))) 2).eventually_eq 1] with τ hτ
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    simpa using hτ
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (near j)] with τ near ball
  obtain ⟨σ, hσ, hσχ⟩ := (substitution _ (χ.comp (L.act τ).toMonoidHom)
    (u.2.2.1.comp (L.continuous_act_apply τ)) fun _ => r1_c1 fox _).exists
  replace hσχ : ∀ y, σ (χ y) = χ (L.act τ y) := DFunLike.congr_fun hσχ
  have fixed (n) (hn : n ∈ ⁅powers (torelli p L.act) m, powers (torelli p L.act) m⁆) (J t δ)
      (hJ : IsSurfaceCohomologyMatrix x χ (L.act n.1) J t δ) : σ t = t := by
    let i : Fin h ⊕ Fin h := .inl ⟨0, Nat.zero_lt_of_lt u.2.1.1⟩
    have hX : (X i : SurfacePowerSeriesRing p h) ≠ 0 := fun h => by simpa using congrArg (coeff (.single i 1)) h
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left hX]
    refine L.citeAt u ProPGrothendieck.CurveTowers.dn_holds _ _ ball fun ev hev keeps _ => ?_
    rw [map_mul, mul_eq_zero, or_iff_not_imp_left, map_sub, sub_eq_zero]
    intro hne
    replace hne : ev.toMonoidHom.comp χ (x i) ≠ 1 := by simpa [u.2.2.2] using hne
    obtain ⟨ρ, _, hrank, heigen, hon, htrace⟩ := L.exists_representation u hev rfl hne
    obtain ⟨ρ', _, hrank', heigen', hon', htrace'⟩ := L.exists_representation u (ev := ev.comp σ)
      (ψ := (ev.toMonoidHom.comp χ).comp (L.act τ).toMonoidHom) (y := (L.act τ).symm (x i))
      (hev.comp hσ) (by ext y; simp [hσχ]) (by simpa using hne)
    obtain ⟨W, hW, hopen, hone⟩ := eventually_nhds_iff.1 (keeps _ hne)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
    have := U.toSubgroup.finiteIndex_of_finite_quotient
    rw [← inv_inv n] at hJ
    rw [← htrace n⁻¹ J t δ hJ, jordan _ _ ρ ρ' (U.toSubgroup.subgroupOf _) hrank hrank' heigen heigen'
      (fun e he => hW e (hU he) _ _ (hon e) (hon' e)) n⁻¹ (inv_mem hn)]
    exact (htrace' n⁻¹ J t δ hJ).symm
  have coordinates (i y) : ProPGrothendieck.CurveTowers.homologyClassCoord χ (L.act τ y) i = ProPGrothendieck.CurveTowers.homologyClassCoord χ y i := by
    refine sub_eq_zero.1 (L.eq_zero_of_derivative_eq_zero u hm
      (l := fun y => ProPGrothendieck.CurveTowers.homologyClassCoord χ (L.act τ y) i - ProPGrothendieck.CurveTowers.homologyClassCoord χ y i)
      (((ProPGrothendieck.CurveTowers.l0_mc u i).comp (L.continuous_act_apply τ)).sub (ProPGrothendieck.CurveTowers.l0_mc u i))
      (fun y z => by simp only [map_mul, ProPGrothendieck.CurveTowers.homologyClassCoord_mul fox, add_sub_add_comm]) (fun n hn J t δ hJ => ?_) y)
    exact ProPGrothendieck.CurveTowers.l0_dir u fox (substitution _) _ (L.continuous_act_apply τ) near hσ hσχ
      (by rw [map_pow, fixed n hn J t δ hJ]) i
  intro l hl y
  have expand := r1_add fox (.id _) continuous_id (l := fun y => (l y).toAdd)
    (continuous_toAdd.comp hl) (by simp)
  exact Multiplicative.toAdd.injective ((expand _).trans
    ((Finset.sum_congr rfl fun i _ => congrArg (· * _) (coordinates i y)).trans (expand y).symm))

end IrreducibleLayer
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
