import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Homomorphisms
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.R.Cube
open Topology

variable {p : ℕ} {E E' : Type} [Group E] [Group E'] {B H : Subgroup (𝔾 p)}

theorem HomOn.exists_openNormalSubgroup_mul_invariant₂ {f : 𝔾 p → E} (hf : HomOn H f) :
    ∃ N : OpenNormalSubgroup (𝔾 p), ∀ a ∈ H, ∀ u ∈ H, u ∈ N → f (a * u) = f a := by
  obtain ⟨U, h1, h2, h3⟩ := eventually_nhds_iff.1 hf.cont
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  exact ⟨N, fun a ha u hu h => by rw [hf.mul a ha u hu, h1 u (hN h) hu, mul_one]⟩

theorem HomOn.of_hom [TopologicalSpace E] [DiscreteTopology E] (F : H →* E) (hF : Continuous F) :
    ∃ f : 𝔾 p → E, HomOn H f ∧ ∀ g h, f g = F ⟨g, h⟩ := by
  classical
  obtain ⟨f, ef⟩ : ∃ f : 𝔾 p → E, ∀ g h, f g = F ⟨g, h⟩ :=
    ⟨fun g => if h : g ∈ H then F ⟨g, h⟩ else 1, fun g h => dif_pos h⟩
  refine ⟨f, ⟨fun a ha b hb => by rw [ef a ha, ef b hb, ef _ (mul_mem ha hb), ← map_mul]; rfl, ?_⟩, ef⟩
  have := hF.tendsto 1
  rw [nhds_discrete E, Filter.tendsto_pure, nhds_subtype_eq_comap, Filter.eventually_comap] at this
  exact this.mono fun g h hg => by rw [ef g hg, h _ rfl, map_one]

theorem HomOn.to_hom [TopologicalSpace E'] [DiscreteTopology E'] {f : 𝔾 p → E} (hf : HomOn H f) (ι : E' →* E)
    (hι : Function.Injective ι) (h : ∀ g ∈ H, f g ∈ ι.range) : ∃ F : H →ₜ* E', ∀ g, ι (F g) = f g := by
  choose F hF using fun g : H => h g g.2
  let F' : H →* E' := .mk' F fun a b => hι (by rw [map_mul, hF, hF, hF]; exact hf.mul a a.2 b b.2)
  refine ⟨⟨F', continuous_of_continuousAt_one F' ?_⟩, hF⟩
  rw [ContinuousAt, nhds_discrete E', Filter.tendsto_pure, map_one]
  exact ((continuous_subtype_val.tendsto (1 : H)).eventually hf.cont).mono fun g hg =>
    hι ((hF g).trans ((hg g.2).trans ι.map_one.symm))

variable [hp : Fact p.Prime]

theorem exists_param (A : Subgroup E) (hA : Nat.card A = p) {n : ℕ} (hn : n = p) :
    ∃ ι : Multiplicative (ZMod n) →* E, Function.Injective ι ∧ ι.range = A := by
  subst hn
  let e : Multiplicative (ZMod n) ≃* A := mulEquivOfPrimeCardEq (p := n) (by simp) hA
  exact ⟨A.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective,
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact (e x).2) fun x hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

theorem exists_cocycle (π : E →* E') (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E)
    (hA : Nat.card π.ker = p) : ∃ (κ : E → ZMod p) (γ : E' → E' → ZMod p), (∀ x y, π x = π y → κ x = κ y → x = y) ∧
      (∀ a t, ∃ x, π x = a ∧ κ x = t) ∧ ∀ x y, γ (π x) (π y) = κ y - κ (x * y) + κ x := by
  obtain ⟨ι, hι, hr⟩ := exists_param π.ker hA rfl
  choose σ hσ using hπ
  have hk : ∀ t, ι t ∈ π.ker := fun t => hr ▸ ⟨t, rfl⟩
  have : ∀ x, ∃ t, x * ι t = σ (π x) := fun x => by
    obtain ⟨t, ht⟩ : x⁻¹ * σ (π x) ∈ ι.range := by simp [hr, hσ]
    exact ⟨t, by simp [ht]⟩
  choose κ hκ using this
  have sh : ∀ x t, κ (x * ι t) = t⁻¹ * κ x := fun x t => hι (mul_left_cancel (a := x * ι t) (by
    rw [hκ, map_mul, hk t, mul_one, ← hκ]; simp [mul_assoc]))
  refine ⟨fun x => (κ x).toAdd, fun a b => -(κ (σ a * σ b)).toAdd, fun x y h1 h2 => ?_, fun a t => ?_, fun x y => ?_⟩
  · apply mul_right_cancel (b := ι (κ x))
    rw [hκ, show κ x = κ y from h2, hκ, h1]
  · exact ⟨σ a * ι (κ (σ a) / .ofAdd t), by rw [map_mul, hk _, hσ, mul_one], by dsimp only; rw [sh]; simp⟩
  · dsimp only
    rw [← hκ, ← hκ, Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 (hc (hk (κ x))) y).symm, ← map_mul, sh]
    simp only [toAdd_mul, toAdd_inv]; ring

theorem lift_of_local (K : LimitField p) (hK : TotallyComplex K.toSubgroup)
    (hμ : ∀ g ∈ K, PadicInt.toZMod (eps p g : ℤ_[p]) = 1) (π : E →* E') (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center E) (hA : Nat.card π.ker = p) (f : 𝔾 p → E') (hf : HomOn K.toSubgroup f)
    (hl : ∀ w : Place p, ∃ l : 𝔾 p → E, HomOn (w.D ⊓ K) l ∧ ∀ g ∈ w.D ⊓ K, π (l g) = f g) :
    ∃ l : 𝔾 p → E, HomOn K.toSubgroup l ∧ ∀ g ∈ K.toSubgroup, π (l g) = f g := by
  obtain ⟨κ, γ, inj, sur, hγ⟩ := exists_cocycle π hπ hc hA
  obtain ⟨N, hN⟩ := hf.exists_openNormalSubgroup_mul_invariant₂
  have tors : ∀ a : ZMod p, p ^ 1 • a = 0 := by simp
  have tw : Dual.IsTwist (Representation.trivial ℤ K.toSubgroup (ZMod p)) := ⟨⟨1, tors⟩, fun g a => by
    rw [pmul_eq_of_cast (k := 1) tors]; · simp
    have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      simp [hμ g g.2]
    simpa [sub_eq_zero] using this⟩
  obtain ⟨u, ⟨N', hN'⟩, hu⟩ := Dual.hasse hK tw (c := fun a b => γ (f a) (f b))
    ⟨⟨N, fun a b u v _ _ _ _ hu hv => congrArg₂ γ (hN a a.2 u u.2 hu) (hN b b.2 v v.2 hv)⟩, fun a b c _ _ _ => by
      obtain ⟨x, hx⟩ := hπ (f a)
      obtain ⟨y, hy⟩ := hπ (f b)
      obtain ⟨z, hz⟩ := hπ (f c)
      simp only [Subgroup.coe_mul, hf.mul a a.2 b b.2, hf.mul b b.2 c c.2, ← hx, ← hy, ← hz, ← map_mul, hγ, mul_assoc,
        Representation.trivial_apply]
      ring⟩
    (fun w => by
      obtain ⟨l, h1, h2⟩ := hl w
      obtain ⟨N, hN⟩ := h1.exists_openNormalSubgroup_mul_invariant₂
      refine ⟨fun g => κ (l g), ⟨N, fun a u ha hu h => congrArg κ (hN a ⟨ha, a.2⟩ u ⟨hu, u.2⟩ h)⟩, fun a b ha hb => ?_⟩
      simp only [← h2 a ⟨ha, a.2⟩, ← h2 b ⟨hb, b.2⟩, hγ, Subgroup.coe_mul,
        h1.mul a ⟨ha, a.2⟩ b ⟨hb, b.2⟩, Representation.trivial_apply])
  choose l l1 l2 using fun g : K.toSubgroup => sur (f g) (u g)
  let L : K.toSubgroup →* E := .mk' l fun a b => by
    refine inj _ _ (by simp only [map_mul, l1, Subgroup.coe_mul, hf.mul a a.2 b b.2]) ?_
    have e1 := hγ (l a) (l b)
    have e2 := hu a b trivial trivial
    simp only [l1, l2, Representation.trivial_apply] at e1 e2 ⊢
    linear_combination e2 - e1
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  obtain ⟨F, hF, eF⟩ := HomOn.of_hom L (continuous_of_continuousAt_one L (by
    rw [ContinuousAt, nhds_discrete E, Filter.tendsto_pure]
    filter_upwards [continuous_subtype_val.tendsto (1 : K.toSubgroup) N.toOpenSubgroup.mem_nhds_one,
      continuous_subtype_val.tendsto (1 : K.toSubgroup) N'.toOpenSubgroup.mem_nhds_one] with g a b
    exact inj (l g) (l 1) (by simpa [l1] using hN 1 (one_mem _) g g.2 a) (by simpa [l2] using hN' 1 g trivial trivial b)))
  exact ⟨F, hF, fun g hg => by rw [eF g hg]; exact l1 _⟩

theorem continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  apply continuous_of_continuousAt_zero (PadicInt.toZModPow (p := p) n)
  rw [ContinuousAt, nhds_discrete (ZMod _), Filter.tendsto_pure, map_zero]
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-n : ℤ))] with x hx
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa using hx

theorem lift_unram (K : LimitField p) (w : Place p) [Finite E] (hE : IsPGroup p E) (π : E →* E') (f : 𝔾 p → E')
    (hf : HomOn (w.D ⊓ K) f) (hu : ∀ g ∈ w.I ⊓ K, f g = 1) (hr : ∀ g ∈ w.D ⊓ K, f g ∈ π.range) :
    ∃ l : 𝔾 p → E, HomOn (w.D ⊓ K) l ∧ (∀ g ∈ w.I ⊓ K, l g = 1) ∧ ∀ g ∈ w.D ⊓ K, π (l g) = f g := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  have mφ : φ ∈ w.D ⊓ K := ⟨hφ.mem_D, hφ.mem⟩
  obtain ⟨x, hx⟩ := hr φ mφ
  obtain ⟨n, hn⟩ := hE x
  obtain ⟨χ, χ1, χ2⟩ := w.exists_unramChar K
  obtain ⟨ι, hι⟩ : ∃ ι : Multiplicative (ZMod (p ^ n)) →* E, ι (.ofAdd 1) = x := by
    refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift _ ⟨zmultiplesHom _ (Additive.ofMul x), ?_⟩), ?_⟩
    · exact (zpow_natCast x _).trans hn
    · rw [← Int.cast_one (R := ZMod _), AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ZMod.lift_coe]; simp
  obtain ⟨l, hl, el⟩ := HomOn.of_hom ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp χ.toMonoidHom)
    (continuous_ofAdd.comp ((continuous_toZModPow n).comp (continuous_toAdd.comp χ.continuous)))
  have un : ∀ g ∈ w.I ⊓ K, ι (l g) = 1 := fun g hg => by
    simp [el g ⟨w.I_le_D hg.1, hg.2⟩, χ1 ⟨g, w.I_le_D hg.1, hg.2⟩ hg.1]
  refine ⟨_, hl.comp ι, un, fun g hg => ?_⟩
  let _ : TopologicalSpace E' := ⊥
  have : DiscreteTopology E' := ⟨rfl⟩
  obtain ⟨F, hF⟩ := hf.to_hom (.id _) Function.injective_id fun g _ => ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := ((hl.comp ι).comp π).to_hom (.id _) Function.injective_id fun g _ => ⟨_, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hφ.D_le (H := (L.toMonoidHom.eqLocus F.toMonoidHom).map (Subgroup.subtype _))
    ((w.isClosed_D.inter K.isClosed).isClosedMap_subtype_val _ (isClosed_eq L.continuous F.continuous))
    (fun g hg => ⟨⟨g, w.I_le_D hg.1, hg.2⟩, (hL _).trans (.trans (by simp [un g hg, hu g hg]) (hF _).symm), rfl⟩)
    ⟨⟨φ, mφ⟩, (hL _).trans (.trans (by simp [el φ mφ, χ2 ⟨φ, mφ⟩ hφ, hι, hx]) (hF _).symm), rfl⟩ hg
  exact (hL y).symm.trans (Eq.trans hy (hF y))

def Plenty (B : Subgroup (𝔾 p)) (Al : Set (Place p)) : Prop :=
  ∃ 𝒜 : Set (𝔾 p), IsOpen 𝒜 ∧ (B : Set (𝔾 p)) ⊆ closure 𝒜 ∧
    ∀ (w : Place p) φ, w.IsMoving → w.D ≤ B → w.IsFrob B φ → φ ∈ 𝒜 → w ∈ Al

theorem arith (h2 : p ≠ 2) (hB : TotallyComplex B) (hμ : ∀ g ∈ B, PadicInt.toZMod (eps p g : ℤ_[p]) = 1)
    {Al : Set (Place p)} (sA : IsStable B Al) (hAl : Plenty B Al) : Arith p Place.D Place.I (IsPrimeSet B) B Al where
  I_le := Place.I_le_D
  conj_D _ _ _ := Place.conj_mem_D_smul.2
  conj_I _ _ _ := Place.conj_mem_I_smul.2
  stab _ hg _ := sA.smul_mem_iff hg
  bdd_empty := isPrimeSet_empty B
  bdd_union := IsPrimeSet.union
  ram H hH := let ⟨S, a, b⟩ := LimitField.exists_level ⟨H, hH⟩; ⟨S, a.toIsPrimeSet.mono le_top, b⟩
  unr H hH w _ _ _ _ _ := lift_unram ⟨H, hH⟩ w
  hasse H hle hH _ _ _ _ := lift_of_local ⟨H, hH⟩ (hB.mono hle) fun g hg => hμ g (hle hg)
  gw H hle hH T hT E _ A hA l hl lA := by
    obtain ⟨𝒜, ho, hd, hAl⟩ := hAl
    obtain ⟨ι, hι, rfl⟩ := exists_param A hA (pow_one p)
    have hT' : IsPrimeSet H T := hT.mono hle
    obtain ⟨n, v, hv⟩ := hT'.exists_reps (K := ⟨H, hH⟩)
    have hε : H ⊓ (Aux.epsMod p 1).ker = H := inf_eq_left.2 fun g hg => by
      have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
        rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        simp [hμ g (hle hg)]
      simpa [sub_eq_zero, Aux.epsMod] using this
    obtain ⟨Q, hQ, onto⟩ := Aux.grunwald_wang (K := ⟨H, hH⟩) (𝒜 := 𝒜) h2 (hB.mono hle) ((isLevel_pPlaces H).union hT') 1
      (hε.symm ▸ .of_dense fun g hg => hH.closure_inter ⟨hd (hle hg), hg⟩ : Aux.Generates (H ⊓ (Aux.epsMod p 1).ker) 𝒜)
    choose f hf using fun i => (hl (v i)).to_hom ι hι (lA _ (hv.mem i))
    obtain ⟨F, F1, F2, F3⟩ := onto v (fun i => .inr (hv.mem i)) hv.inj f
    obtain ⟨ν, hν, eν⟩ := HomOn.of_hom (H := H) F.toMonoidHom F.continuous
    refine ⟨_, hν.comp ι, fun g _ => ⟨_, rfl⟩, fun w hw => ?_, fun w hw ha g hg => ?_⟩
    · obtain ⟨i, h, hh, rfl⟩ := hv.surj w hw
      refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
      rw [inv_smul_smul]
      exact fun g hg => (congrArg ι ((eν g hg.2).trans (F1 i ⟨g, hg.2⟩ hg.1))).trans (hf i _)
    · refine (congrArg ι ((eν g hg.2).trans ?_)).trans ι.map_one
      by_cases hp : w ∈ pPlaces p
      · exact F2 w (.inl hp) (fun i ⟨h, hh, e⟩ => hw (e ▸ hT'.stable h hh _ (hv.mem i))) _ (w.I_le_D hg.1)
      refine F3 w (fun h => h.elim (fun h => h.elim hp hw) fun h => ha ?_) _ hg.1
      obtain ⟨q, -, ⟨k, hh, rfl⟩, hq, hD, -, h𝒜⟩ := hQ.frob w h
      exact sA k (hle hh) _ (hAl _ _ hq.moving (hD.trans hle)
        ((Place.Split.isFrob_iff (inf_le_left.trans hD) hle).1 hq.isFrob) (h𝒜 ho))

end ArtinSoluble.R.Cube
