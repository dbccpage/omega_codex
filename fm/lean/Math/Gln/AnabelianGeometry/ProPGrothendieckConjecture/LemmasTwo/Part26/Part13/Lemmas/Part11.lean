import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
theorem continuous_and_additive_of_mem_hm {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]} (h : E ∈ GoodReductionTowerFrames.HomClassModule p) : Continuous E ∧ ∀ a b, E (a * b) = E a + E b :=
  Submodule.span_induction (p := fun E _ => Continuous E ∧ ∀ a b, E (a * b) = E a + E b) (fun _ h => h) ⟨continuous_zero, fun _ _ => (add_zero _).symm⟩
    (fun x y _ _ hx hy => ⟨hx.1.add hy.1, fun a b => by simp only [Pi.add_apply, hx.2, hy.2]; ring⟩) (fun c x _ hx => ⟨hx.1.const_smul c, fun a b => by simp only [Pi.smul_apply, hx.2, smul_add]⟩) h
theorem additive_eq_zero_of_mem_kn {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {U : Subgroup P} {E : U → ℤ_[p]} (c : Continuous E) (ad : ∀ a b, E (a * b) = E a + E b) {d : U} (h : d.1 ∈ ProPQuotientKernel p U) : E d = 0 := by
  obtain ⟨x, m, hx⟩ := h
  obtain rfl : x = d := Subtype.ext hx
  refine PadicInt.ext_of_toZModPow.1 fun j => ?_
  rw [map_zero]
  let φ : U →* Multiplicative (ZMod (p ^ j)) := .mk' (fun u => ofAdd (PadicInt.toZModPow j (E u))) fun a b => by rw [ad, map_add, ofAdd_add]
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ofAdd_eq_one.1 (MonoidHom.mem_ker.1 (Subgroup.mem_sInf.1 m φ.ker ⟨?_, inferInstance, ?_⟩))
  · convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-j : ℤ) (NeZero.ne (p : ℝ)))).preimage c
    exact Set.ext fun u => (mem_closedBall_zero_iff.trans ((PadicInt.norm_le_pow_iff_mem_span_pow _ j).trans (by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]; exact ofAdd_eq_one.symm))).symm
  · rw [Subgroup.index_ker]
    exact ((Nat.dvd_prime_pow hp.out).1 (by simpa using Subgroup.card_subgroup_dvd_card φ.range)).imp fun _ h => h.2
theorem exists_isHom_quotient_of_vanishing_on_ker {p : ℕ} [Fact p.Prime] {U Q : Type} [Group U] [TopologicalSpace U] [CompactSpace U] [Group Q] [TopologicalSpace Q] [T2Space Q] {r : U →* Q} (r1 : Continuous r) (r2 : Function.Surjective r)
    {E : U → ℤ_[p]} (c : Continuous E) (ad : ∀ a b, E (a * b) = E a + E b) (k : ∀ d, r d = 1 → E d = 0) : ∃ l : Q → ℤ_[p], IsHom p ⊤ l ∧ ∀ d, l (r d) = E d := by
  have e1 : E 1 = 0 := by simpa using ad 1 1
  have ei : ∀ a, E a⁻¹ = -E a := fun a => eq_neg_of_add_eq_zero_left (by rw [← ad, inv_mul_cancel, e1])
  have w : ∀ a b, r a = r b → E a = E b := fun a b h => by
    have := k (a * b⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    rw [ad, ei] at this
    exact add_neg_eq_zero.1 this
  have s := Function.surjInv_eq r2
  have f : ∀ d, E (Function.surjInv r2 (r d)) = E d := fun d => w _ _ (s _)
  refine ⟨fun q => E (Function.surjInv r2 q), ⟨Continuous.continuousOn ((r1.isClosedMap.isQuotientMap r1 r2).continuous_iff.2 (c.congr fun d => (f d).symm)), fun x _ y _ => ?_⟩, f⟩
  show E _ = E _ + E _
  rw [← ad]
  exact w _ _ (by rw [map_mul, s, s, s])
theorem layerPairingIndexMultiple_of (st : B.ST) : LayerPairingIndexMultiple := by
  intro p _ X O O' le h a b lq sf E hE G hG i hi
  subst hi
  obtain ⟨Y, T, r, ι, r1, r2, r3, -, -, -, -, a₀, b₀, SF⟩ := (st p X O).1
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have kr : ∀ d, r d = 1 → d.1 ∈ ProPQuotientKernel p O.toSubgroup := fun d m => r3.le ⟨d, m, rfl⟩
  have kE : ∀ {E : O.toSubgroup → ℤ_[p]}, E ∈ GoodReductionTowerFrames.HomClassModule p → ∃ l : Y.Q → ℤ_[p], IsHom p ⊤ l ∧ ∀ d, l (r d) = E d := fun {E} hE => by
    obtain ⟨c, ad⟩ := continuous_and_additive_of_mem_hm hE
    exact exists_isHom_quotient_of_vanishing_on_ker r1 r2 c ad fun d m => additive_eq_zero_of_mem_kn c ad (kr d m)
  obtain ⟨l, hl, el⟩ := kE hE
  obtain ⟨m, hm, em⟩ := kE hG
  have kl : r.ker ≤ O'.toSubgroup.subgroupOf O := fun d m => (kr d m).elim fun x v => (show x = d from Subtype.ext v.2) ▸ Subgroup.mem_sInf.1 v.1 _ lq
  generalize hV : (O'.toSubgroup.subgroupOf O).map r = V
  have iV : V.index = O'.toSubgroup.relIndex O := hV ▸ Subgroup.index_map_eq _ r2 kl
  have : V.FiniteIndex := ⟨by
    obtain ⟨e, he⟩ := lq.2.2
    rw [iV, Subgroup.relIndex, he]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have oV : IsOpen (V : Set Y.Q) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (by
    rw [← hV, Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen _ lq.1).isCompact.image r1).isClosed)
  obtain ⟨g', a', b', S', e⟩ := IR.exists_system_form_eq_index_mul (fun N o _ => Y.pro ⟨N, o⟩) (isProPSurfaceGroup_surfaceSystem_top SF) V oV
  let ρ : O'.toSubgroup →* V := (r.comp (Subgroup.inclusion le)).codRestrict V fun d => hV ▸ ⟨_, Subgroup.mem_subgroupOf.2 d.2, rfl⟩
  obtain ⟨y, hy⟩ := surfaceForm_proportional p Y.Q V _ _ a' b' (ρ ∘ a) (ρ ∘ b) S' (by
    have := congrArg ρ sf.2.1
    rw [rel, map_list_prod, List.map_ofFn, map_one] at this
    simpa only [Function.comp_def, map_mul, map_inv] using this)
  have k := hy l m (h2_hom_restrict p hl) (h2_hom_restrict p hm)
  rw [e l m hl hm, iV] at k
  refine ⟨y * SecondMomentModules.om p (tp a₀) (tp b₀) l m, Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (k.trans (by ring))⟩
  rw [← el, ← el, ← em, ← em]
  rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
