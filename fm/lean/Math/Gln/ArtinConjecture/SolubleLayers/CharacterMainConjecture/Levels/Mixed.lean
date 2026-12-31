import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
noncomputable section
namespace ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T X N : Set (Place p)}

open Aux.AuxiliaryPrimeExistence₃ DiscreteCohomology Dual in
theorem Aux.exists_onto_class (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (a : K.toSubgroup) (he : eps p a = 1) :
    ∃ Q, IsAux K T {g | cl K.toSubgroup T g = toCl _ T a} Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ Onto K ℚ_[p] T Q := by
  obtain ⟨s, hs, hA, hdet⟩ := uniform_detect (𝒜 := .univ) hT (.of_mul fun g hg => ⟨g, hg, trivial, trivial⟩)
  obtain ⟨z, hz⟩ := AuxiliaryPrimeExistence₃.exists_eps_ne_one K
  have hB : ∀ b ∈ insert a ((fun x => a * (z * x) * (x * z)⁻¹) '' s), cl K.toSubgroup T b = toCl _ T a ∧ eps p b = 1 := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    exacts [⟨cl_coe _, he⟩, ⟨by rw [cl_coe]; simp [mul_assoc], by simp [he, (hA x hx).2]⟩]
  obtain ⟨Q, hQ, hd, h0⟩ := exists_primes (𝒜 := {g | cl K.toSubgroup T g = toCl _ T a}) hT ((hs.image _).insert a) fun b hb => (hB b hb).1
  replace hd := hd fun b hb => (hB b hb).2
  obtain ⟨c, hc, u, hu⟩ : ∃ c : ℕ, c ≠ 0 ∧ (eps p z : ℤ_[p]) - 1 ∣ c :=
    ⟨p ^ ((eps p z : ℤ_[p]) - 1).valuation, NeZero.ne _, (PadicInt.unitCoeff_spec hz).dvd.trans (by simp)⟩
  have hk : Kills K T Q c := fun n h hh hQ => hdet n (c • h) (nsmul_mem hh c) fun x hx => by
    have e {b : K.toSubgroup} (k : eps p b = 1) : epsMod p n b = 1 := by simp [epsMod_apply, k]
    have h1 (b) (hb : b ∈ insert a ((fun x => a * (z * x) * (x * z)⁻¹) '' s)) (y) : h (b * y) = h y := by
      rw [mu_cocycle hh.1, h0 n h hh hQ b hb (e (hB b hb).2), e (hB b hb).2]; simp
    have := h1 _ (.inr ⟨x, hx, rfl⟩) (x * z)
    rw [inv_mul_cancel_right, h1 a (.inl rfl), mu_cocycle hh.1, mu_cocycle hh.1, e (hA x hx).2, epsMod_apply] at this
    rw [Pi.smul_apply, nsmul_eq_mul, ← map_natCast (PadicInt.toZModPow n), hu, map_mul, map_sub, map_one]
    linear_combination PadicInt.toZModPow n u * this
  refine ⟨Q, hQ, hd, .of_reps hT.toIsPrimeSet fun ι _ v hv f => ?_⟩
  have _ (i) : CompactSpace ↥((v i).D ⊓ K) :=
    isCompact_iff_compactSpace.1 ((v i).isClosed_D.inter K.isClosed).isCompact
  have cf (i) : Continuous fun x => (f i x).toAdd := (f i).continuous
  obtain ⟨r, hr, hb⟩ := (isCompact_iUnion fun i => isCompact_range (cf i)).isBounded.exists_pos_norm_le
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] r
  have d0 : d ≠ 0 := norm_pos_iff.1 (hr.trans hd)
  let g (i x) : ℤ_[p] := ⟨(f i x).toAdd / d, by
    rw [norm_div, div_le_one (hr.trans hd)]; exact (hb _ (Set.mem_iUnion.2 ⟨i, x, rfl⟩)).trans hd.le⟩
  have hg (i x) : (g i x : ℚ_[p]) = (f i x).toAdd / d := rfl
  have cg (i) : Continuous (g i) := ((cf i).div_const d).subtype_mk _
  have ag (i x y) : g i (x * y) = g i x + g i y := PadicInt.ext (by simp [hg, add_div])
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK hT hQ.primeSet hQ.disjoint hv (fun _ => .univ) c
    (fun n h hh hB _ => hk n h hh hB) fun i => ⟨MonoidHom.mk' (fun x => .ofAdd (g i x)) (ag i), cg i⟩
  refine ⟨(mulHom ((AddMonoidHom.mulLeft (d / c)).comp (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom)
    (by exact continuous_const.mul continuous_subtype_val)).comp F, fun i x hx => ?_, fun w hw x hx => ?_⟩
  · rw [ContinuousMonoidHom.comp_toFun, h1 i x hx trivial]
    change d / c * ((c • g i _ : ℤ_[p]) : ℚ_[p]) = (f i _).toAdd
    rw [nsmul_eq_mul, PadicInt.coe_mul, hg, PadicInt.coe_natCast]
    have : (c : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp
  · rw [ContinuousMonoidHom.comp_toFun, h2 w hw x hx, map_one]

namespace C.Lev
open Lines Module Filter
open PadicHodge (Qp)

variable {ι : Type} {h : K.toSubgroup → Qp p} {l : K.toSubgroup → ℚ_[p]} {q : Marked p} {Q : ι → Marked p} {B : Z.Base p}
  {t : Typ B} {μ : ι → ℚ_[p] × ℚ_[p]}

theorem exists_tame (hN : IsStable K N) (hQ : IsNew K (pPlaces p) Q) (ho : Aux.Onto K ℚ_[p] (pPlaces p ∪ primes K Q) X)
    (μ : ι → ℚ_[p] × ℚ_[p]) : ∃ k : K.toSubgroup → ℚ_[p], IsHom (primes K Q ∪ X) k ∧
      (∀ w ∈ pPlaces p, Zero k w.D ↔ w ∈ N) ∧ ∀ i, k (inK K (Q i).τ) = (μ i).1 ∧ k (inK K (Q i).φ) = (μ i).2 := by
  have hp := isLevel_pPlaces K.toSubgroup
  obtain ⟨n, v, hv⟩ := hp.toIsPrimeSet.exists_reps
  have ex (j) : ∃ u : ↥((v j).D ⊓ K) →ₜ* Multiplicative ℤ_[p], (∀ x, x.1 ∈ (v j).I → u x = 1) ∧ ((∀ x, u x = 1) ↔ v j ∈ N) := by
    by_cases h : v j ∈ N
    · exact ⟨1, by simp [h]⟩
    obtain ⟨u, a, b⟩ := (v j).exists_unramChar K
    obtain ⟨φ, hφ⟩ := (v j).exists_isFrob K
    exact ⟨u, a, iff_of_false (fun e => one_ne_zero (α := ℤ_[p]) ((b ⟨φ, hφ.mem_D, hφ.mem⟩ hφ).symm.trans (e _))) h⟩
  choose u hu hu' using ex
  choose f hf hf' _ using fun i => (hQ.deep i).exists_coords
  have cc : Continuous fun x : ℤ_[p] => (x : ℚ_[p]) := continuous_subtype_val
  let L (i) : ℤ_[p] × ℤ_[p] →+ ℚ_[p] := .mk' (fun x => x.1 * (μ i).1 + x.2 * (μ i).2) fun a b => by simp; ring
  have cL (i) : Continuous (L i) := (cc.fst'.mul continuous_const).add (cc.snd'.mul continuous_const)
  obtain ⟨F, h1, -, h2⟩ := ho (Sum.elim v fun i => (Q i).w)
    (Sum.rec (fun j => .inl (hv.mem j)) fun i => .inr (Bundle.mem_primes _ Q i)) (Bundle.inj_sum hQ hp.stable hv.mem hv.inj)
    (Sum.rec (fun j => (Aux.mulHom (.mk' _ PadicInt.coe_add) cc).comp (u j)) fun i => (Aux.mulHom (L i) (cL i)).comp (f i))
  have a : IsHom _ fun g => (F g).toAdd := ⟨by simp, F.continuous, h2⟩
  have e1 (j) (x : ↥((v j).D ⊓ K)) : (F ⟨x, x.2.2⟩).toAdd = ((u j x).toAdd : ℤ_[p]) := h1 (.inl j) ⟨x, x.2.2⟩ x.2.1
  have e2 (i) (x : ↥((Q i).w.D ⊓ K)) : (F ⟨x, x.2.2⟩).toAdd = L i (f i x).toAdd := h1 (.inr i) ⟨x, x.2.2⟩ x.2.1
  have mem {D : Subgroup (𝔾 p)} (g : K.toSubgroup) (hg : ↑g ∈ D) : ↑g ∈ D ⊓ K := ⟨hg, g.2⟩
  refine ⟨_, a.shrink fun w x y => ?_, fun w hw => ?_, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hv.surj w (by simp only [Set.mem_union] at x y; tauto)
    exact a.prime_I hj fun g hg => (e1 j ⟨g, mem g ((v j).I_le_D hg)⟩).trans (by rw [hu j _ hg]; rfl)
  · obtain ⟨j, g, hg, rfl⟩ := hv.surj w hw
    rw [hN.smul_mem_iff hg, ← hu']
    exact ⟨fun e x => PadicInt.coe_eq_zero.1 ((e1 j x).symm.trans (a.prime_D ⟨g, hg, rfl⟩ e _ x.2.1)),
      fun e => a.prime_D ⟨g⁻¹, inv_mem hg, inv_smul_smul ..⟩ fun x hx => (e1 j ⟨x, mem x hx⟩).trans (by rw [e]; rfl)⟩
  · refine (e2 i ⟨_, mem _ (Bundle.τ_smul (hQ.deep i))⟩).trans ?_
    rw [hf i _ (Bundle.coe_τ (hQ.deep i))]; simp [L]
  · refine (e2 i ⟨_, mem _ (Bundle.φ_smul (hQ.deep i))⟩).trans ?_
    rw [hf' i _ (Bundle.coe_φ (hQ.deep i))]; simp [L]

variable (K) in
def eqn (q : Marked p) (μ : ℚ_[p] × ℚ_[p]) : (K.toSubgroup → Qp p) →ₗ[Qp p] Qp p :=
  algebraMap _ (Qp p) μ.1 • LinearMap.proj (inK K q.φ) - algebraMap _ (Qp p) μ.2 • LinearMap.proj (inK K q.τ)

theorem eqn_apply (μ) : eqn K q μ h = algebraMap _ _ μ.1 * h (inK K q.φ) - algebraMap _ _ μ.2 * h (inK K q.τ) := rfl

variable (K S t Q μ) in
abbrev mix : Submodule (Qp p) (K.toSubgroup → Qp p) := bar K S ⊓ flat K t ⊓ LinearMap.ker (.pi fun i => eqn K (Q i) (μ i))

theorem IsHom.flat (a : IsHom X l) (hX : ∀ w ∈ X, w.IsDeep K) : rat l ∈ Lev.bar K (pPlaces p ∪ X) ⊓ flat K t :=
  ⟨bar_mono Set.subset_union_right a.bar, fun g _ => a.hasWt (fun w hw => (hX w hw).1.not_mem_pPlaces) g⟩

variable [Fintype ι] (hp : p ≠ 2) (hK : K ≤ E.E)
include hp hK

theorem exists_class (hS : IsLevel K S) (a : K.toSubgroup) (ha : eps p a = 1) : ∃ (n : ℕ) (Y : Fin n → Marked p), IsNew K S Y ∧
    (∀ h ∈ bar K S, ∀ j, h (inK K (Y j).φ) = h a) ∧ Aux.Onto K ℚ_[p] S (primes K Y) := by
  obtain ⟨X, hX, hd, ho⟩ := Aux.exists_onto_class hp (E.complex.mono hK) hS a ha
  obtain ⟨n, Y, hY, rfl⟩ := exists_marked hX.primeSet hd (Set.disjoint_right.1 hX.disjoint)
  refine ⟨n, Y, hY, fun h hh j => eval_apply_injective ℚ_[p] (LinearMap.ext fun φ => ?_), ho⟩
  obtain ⟨b, hb, -, e⟩ := hX.cl_frob (Bundle.mem_primes _ Y j) (hY.deep j).isFrob
  obtain ⟨d, -, l, hl⟩ := (hh φ).scale
  change φ _ = φ _
  rw [hl, hl, ← cl_coe, Bundle.coe_φ (hY.deep j), e _ le_rfl, hb]

theorem mix_cut (hQ : IsNew K (pPlaces p) Q) (hμ : ∀ i, μ i ≠ 0)
    (hb : finrank (Qp p) ↥(bar K (pPlaces p ∪ primes K Q) ⊓ flat K t) ≤ Fintype.card ι + 1)
    (h2 : 1 < finrank (Qp p) (mix K (pPlaces p ∪ primes K Q) Q t μ)) (a : K.toSubgroup) (ha : eps p a = 1) :
    ∃ q : Marked p, q.IsDeep K ∧ q.w ∉ pPlaces p ∪ primes K Q ∧ ∀ h,
      h ∈ mix K (pPlaces p ∪ primes K (Option.elim' q Q)) (Option.elim' q Q) t (Option.elim' (1, 0) μ) ↔
        h ∈ mix K (pPlaces p ∪ primes K Q) Q t μ ∧ h a = 0 := by
  classical
  have hS := Bundle.level (isLevel_pPlaces K.toSubgroup) Q
  have := (bar_finite hK hS.toIsPrimeSet).1
  let F := LinearMap.pi fun i => eqn K (Q i) (μ i)
  obtain ⟨c, c0, hc⟩ := ((bar K (pPlaces p ∪ primes K Q) ⊓ flat K t).map F).exists_le_ker_of_lt_top (Ne.lt_top fun e => by
    have := (F.domRestrict (bar K (pPlaces p ∪ primes K Q) ⊓ flat K t)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, e, finrank_top, finrank_fintype_fun_eq_card] at this
    rw [mix, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq] at h2
    exact h2.not_ge (Nat.le_of_add_le_add_left (this.trans_le hb)))
  obtain ⟨n, Y, hY, hφ, ho⟩ := exists_class hp hK hS a ha
  obtain ⟨j, hj⟩ : ∃ j, ∀ k ∈ bar K (pPlaces p ∪ primes K Q ∪ (Y j).w.prime K) ⊓ flat K t, c (F k) = 0 → k (inK K (Y j).τ) = 0 := by
    by_contra! H
    choose k hk ck tk using H
    suffices ∀ y : ι → ℚ_[p], c (fun i => algebraMap _ _ (y i)) = 0 from c0 ((Pi.basisFun _ ι).ext fun i =>
      (congrArg c (by ext j; simp [Pi.single_apply])).trans (this (Pi.single i 1)))
    intro y
    have sol (i) : ∃ ν : ℚ_[p] × ℚ_[p], (μ i).1 * ν.2 - (μ i).2 * ν.1 = y i := by
      by_cases e : (μ i).1 = 0
      · have : (μ i).2 ≠ 0 := fun e' => hμ i (Prod.ext e e')
        exact ⟨(-y i / (μ i).2, 0), by simp; field_simp⟩
      · exact ⟨(0, y i / (μ i).1), by simp; field_simp⟩
    choose ν hν using sol
    obtain ⟨m, hm, -, e⟩ := exists_tame hS.stable hQ ho ν
    replace hm := hm.flat (t := t) fun w => Or.rec (deep_of_mem hQ) (deep_of_mem hY)
    rw [← Set.union_assoc] at hm
    have m1 := Submodule.sub_mem (y := ∑ j, (rat m (inK K (Y j).τ) / k j (inK K (Y j).τ)) • k j) _ hm
      (sum_mem fun j _ => Submodule.smul_mem _ _ ⟨bar_mono (Set.union_subset_union_right _ fun w hw => Set.mem_iUnion.2 ⟨j, hw⟩) (hk j).1, (hk j).2⟩)
    have m2 := hc ⟨_, ⟨bar_drop m1.1 hY.deep fun j => by
      rw [Pi.sub_apply, Finset.sum_apply, Fintype.sum_eq_single j fun i hi => ?_]
      · simp [tk]
      rw [Pi.smul_apply, bar_tau (hk i).1 (hY.deep j), smul_zero]
      rintro (e | ⟨g, hg, e⟩)
      exacts [hY.not_mem j e, hi (hY.inj i j g hg e)], m1.2⟩, rfl⟩
    have m3 : F (rat m) = fun i => algebraMap _ _ (y i) := funext fun i => by simp [F, eqn_apply, rat, e, ← hν]
    simpa [ck, m3] using m2
  refine ⟨Y j, hY.deep j, hY.not_mem j, fun k => ?_⟩
  rw [show primes K (Option.elim' (Y j) Q) = primes K Q ∪ (Y j).w.prime K from (Set.iUnion_option _).trans (Set.union_comm ..),
    ← Set.union_assoc]
  have v (hk : k ∈ bar K (pPlaces p ∪ primes K Q)) : eqn K (Y j) (1, 0) k = k a := by simp [eqn_apply, hφ k hk]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨⟨a, d⟩, b⟩ => ⟨⟨bar_mono Set.subset_union_left a.1, a.2⟩, funext (Option.rec ((v a.1).trans b) (congrFun d))⟩⟩
  have d : F k = 0 := funext fun i => congrFun b (some i)
  have m : k ∈ bar K (pPlaces p ∪ primes K Q) := fun φ => (a.1 φ).shrink fun w x y =>
    (a.1 φ).tau (hY.deep j) (by rw [hj k a (by simp [d])]; simp) (x.resolve_left y)
  exact ⟨⟨⟨m, a.2⟩, d⟩, (v m).symm.trans (congrFun b none)⟩

variable (t X N l) in
structure RigidMix : Prop where
  set : IsPrimeSet K X
  deep : ∀ w ∈ X, w.IsDeep K
  hom : IsHom X l
  zero : ∀ w ∈ pPlaces p, w ∈ N → Zero l w.D
  ne : ∀ w ∈ pPlaces p ∪ X, w ∉ N → ¬ Zero l w.D
  span : ∀ h ∈ bar K (pPlaces p ∪ X) ⊓ flat K t, (∀ w ∈ X, ∃ a, ∀ g : K.toSubgroup, ↑g ∈ w.D → h g = a * rat l g) →
    ∃ a : Qp p, h = a • rat l

theorem mix_line (ht : t.Good) (hQ : IsNew K (pPlaces p) Q) (hμ : ∀ i, μ i ≠ 0) {h} (hh : IsHom (primes K Q) h) (h0 : rat h ≠ 0)
    (hN : IsStable K N) (hz : ∀ w ∈ pPlaces p, w ∈ N → Zero h w.D)
    (h1 : (Qp p ∙ rat h) = mix K (pPlaces p ∪ primes K Q) Q t μ) : ∃ X l, primes K Q ⊆ X ∧ RigidMix (K := K) X N l t := by
  have hS := Bundle.level (isLevel_pPlaces K.toSubgroup) Q
  have hm := h1.le (Submodule.mem_span_singleton_self _)
  obtain ⟨g₀, he, hg₀⟩ := not_forall₂.1 (mt (flat_eq_zero hp ht hS hm.1) h0)
  obtain ⟨n, Y, hY, hφ, ho⟩ := exists_class hp hK hS g₀ he
  replace hφ (j) : h (inK K (Y j).φ) ≠ 0 := (map_ne_zero _).1 ((hφ _ hm.1.1 j).trans_ne hg₀)
  obtain ⟨k, hk, kp, kQ⟩ := exists_tame hN hQ ho μ
  have hT := Bundle.level hS Y
  obtain ⟨m, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  have := (bar_finite hK hT.toIsPrimeSet).1
  let V := mix K (pPlaces p ∪ primes K Q ∪ primes K Y) Q t μ
  let F (l : K.toSubgroup → ℚ_[p]) := (LinearMap.pi fun j => eqn K (Y j) (l (inK K (Y j).τ), l (inK K (Y j).φ))).domRestrict
    (V ⊓ LinearMap.ker (LinearMap.proj g₀))
  have e1 := (algebraMap ℚ_[p] (Qp p)).injective.tendsto_cofinite.eventually <| eventually_injective (F h) (F k) fun u e => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h1.ge ⟨⟨bar_drop u.2.1.1.1 hY.deep fun j => by
      simpa [F, eqn_apply, hφ, hh.tau_eq (hY.deep j) fun e => hY.not_mem j (.inr e)] using congrFun e j, u.2.1.1.2⟩, u.2.1.2⟩)
    rw [(mul_eq_zero_iff_right hg₀).1 ((congrFun hc g₀).trans u.2.2), zero_smul] at hc
    exact Subtype.ext hc.symm
  have e2 (g) (e : ¬ (h g = 0 ∧ k g = 0)) : ∀ᶠ x : ℚ_[p] in cofinite, (k - x • h) g ≠ 0 := by
    filter_upwards [eventually_cofinite_ne (k g / h g)] with x hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; grind
  have e3 (w) (hw : w ∈ pPlaces p ∪ primes K Q ∪ primes K Y) : ∀ᶠ x : ℚ_[p] in cofinite, w ∉ N → ¬ Zero (k - x • h) w.D := by
    refine eventually_imp_distrib_left.2 fun wN => ?_
    by_contra H
    have z (g : K.toSubgroup) (hg : ↑g ∈ w.D) : h g = 0 ∧ k g = 0 :=
      by_contra fun e => H ((e2 g e).mono fun x a b => a (b g hg))
    rcases hw with (hw | hw) | hw
    · exact wN ((kp w hw).1 fun g hg => (z g hg).2)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      have := hk.prime_D hi fun g hg => (z g hg).2
      exact hμ i (Prod.ext ((kQ i).1.symm.trans (this _ (Bundle.τ_smul (hQ.deep i))))
        ((kQ i).2.symm.trans (this _ (Bundle.φ_smul (hQ.deep i)))))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
      exact hφ j (IsHom.prime_D hh hj (fun g hg => (z g hg).1) _ (Bundle.φ_smul (hY.deep j)))
  obtain ⟨x, x1, x2, x3⟩ := (e1.and ((e2 g₀ fun e => hg₀ ((map_eq_zero _).2 e.1)).and (eventually_all.2 fun i => e3 _ (hv.mem i)))).exists
  have hl : IsHom (primes K Q ∪ primes K Y) (k - x • h) :=
    (homs K ℚ_[p] (primes K Q ∪ primes K Y)).sub_mem hk (Submodule.smul_mem _ x (hh.mono Set.subset_union_left))
  have lQ (i) : eqn K (Q i) (μ i) (rat (k - x • h)) = 0 := by
    have : eqn K (Q i) (μ i) (rat h) = 0 := congrFun hm.2 i
    simp only [eqn_apply, rat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, kQ] at this ⊢
    linear_combination -algebraMap _ (Qp p) x * this
  have ek (g) : k g = (k - x • h) g + x * h g := by simp
  have lz (w) (a : w ∈ pPlaces p) (b : w ∈ N) : Zero (k - x • h) w.D := fun g hg => by simp [hz w a b g hg, (kp w a).2 b g hg]
  generalize k - x • h = l at *
  have deep (w) : w ∈ primes K Q ∪ primes K Y → w.IsDeep K := Or.rec (deep_of_mem hQ) (deep_of_mem hY)
  refine ⟨_, l, Set.subset_union_left, (primeSet K Q).union (primeSet K Y), deep, hl, lz,
    fun w hw wN e => (hv.surj w (or_assoc.2 hw)).elim fun i hi => x3 i (fun a => hi.elim fun g b => wN (b.2 ▸ hN g b.1 _ a))
      (hl.prime_D hi e), fun u hu H => ⟨u g₀ / rat l g₀, ?_⟩⟩
  have lf := hl.flat (t := t) deep
  rw [← Set.union_assoc] at hu lf
  have loc {q : Marked p} (hq : q.IsDeep K) (hw : q.w ∈ primes K Q ∪ primes K Y) : ∃ a, ∀ μ, eqn K q μ u = a * eqn K q μ (rat l) :=
    (H _ hw).imp fun a e μ => by rw [eqn_apply, eqn_apply, e _ (Bundle.τ_smul hq), e _ (Bundle.φ_smul hq)]; ring
  have uV : u ∈ V := ⟨hu, funext fun i => (loc (hQ.deep i) (.inl (Bundle.mem_primes _ Q i))).elim fun a e => by simp [e, lQ]⟩
  have := x1 ⟨u - (u g₀ / rat l g₀) • rat l, V.sub_mem uV (V.smul_mem _ ⟨lf, funext lQ⟩), by simp [rat, x2]⟩ (funext fun j => by
    obtain ⟨a, e⟩ := loc (hY.deep j) (.inr (Bundle.mem_primes _ Y j))
    change eqn K _ _ (u - _) = algebraMap _ _ x * eqn K _ _ (u - _)
    rw [map_sub, map_sub, e, e]
    simp only [eqn_apply, Pi.smul_apply, smul_eq_mul, ek, map_add, map_mul, rat]; ring)
  exact sub_eq_zero.1 congr(($this).1)

theorem exists_rigidMix (ht : t.Good) (hk : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) (hS : IsPrimeSet K S) (dS : ∀ w ∈ S, w.IsDeep K)
    (S0 : S.Nonempty) (hN : IsStable K N) :
    ∃ X l, S ⊆ X ∧ RigidMix (K := K) X N l t := by
  have hP := isLevel_pPlaces K.toSubgroup
  obtain ⟨X, hX, hd, hb⟩ := exists_bound_tame hK
  have mark {X : Set (Place p)} (hX : IsPrimeSet K X) (d : ∀ w ∈ X, w.IsDeep K) := exists_marked hX d fun w hw => (d w hw).1.not_mem_pPlaces
  obtain ⟨l, lz, l0, ι, _, Q, μ, hQ, sub, hl, hμ, lQ⟩ : ∃ l : K.toSubgroup → ℚ_[p], (∀ w ∈ pPlaces p, w ∈ N → Zero l w.D) ∧
      rat l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Marked p) (μ : ι → _),
      IsNew K (pPlaces p) Q ∧ S ∪ X ⊆ primes K Q ∧ IsHom (primes K Q) l ∧ (∀ i, μ i ≠ 0) ∧ rat l ∈ mix K (pPlaces p ∪ primes K Q) Q t μ := by
    obtain ⟨n, Q, hQ, e⟩ := mark (hS.union hX) fun w => Or.rec (dS w) (hd w)
    obtain ⟨n, Y, hY, -, ho⟩ := exists_class hp hK (Bundle.level hP Q) 1 (map_one _)
    obtain ⟨k, hk, k0, k1⟩ := exists_tame hN hQ ho 1
    obtain ⟨o, -⟩ := Set.mem_iUnion.1 (e.ge (.inl S0.some_mem))
    obtain ⟨m, Q', hQ', e'⟩ := mark ((primeSet K Q).union (primeSet K Y)) fun w => Or.rec (deep_of_mem hQ) (deep_of_mem hY)
    have ex (i) : ∃ μ ≠ 0, eqn K (Q' i) μ (rat k) = 0 := by
      by_cases e : k (inK K (Q' i).τ) = 0
      · exact ⟨(0, 1), by simp, by simp [eqn_apply, e]⟩
      · exact ⟨(k (inK K (Q' i).τ), k (inK K (Q' i).φ)), by simp [e], by simp [eqn_apply, rat, mul_comm]⟩
    choose μ hμ hμk using ex
    rw [← e'] at hk
    exact ⟨k, fun w a => (k0 w a).2, fun e => one_ne_zero ((k1 o).1.symm.trans ((map_eq_zero _).1 (congrFun e _))), _, inferInstance, Q', μ, hQ',
      by rw [e', e]; exact Set.subset_union_left, hk, hμ, hk.flat fun _ => deep_of_mem hQ', funext hμk⟩
  induction hr : finrank (Qp p) (mix K (pPlaces p ∪ primes K Q) Q t μ) using Nat.strong_induction_on generalizing ι with | _ r ih
  subst hr
  have hT := Bundle.level hP Q
  have := (bar_finite hK hT.toIsPrimeSet).1
  rcases ((Submodule.span_singleton_le_iff_mem _ _).2 lQ).eq_or_lt with e | lt
  · exact Exists₂.imp (fun _ _ => And.imp_left (Set.subset_union_left.trans sub).trans) (mix_line hp hK ht hQ hμ hl l0 hN lz e)
  obtain ⟨h, hh, hn⟩ := SetLike.exists_of_lt lt
  obtain ⟨a, ha, la, ne⟩ : ∃ a : K.toSubgroup, eps p a = 1 ∧ l a = 0 ∧ h a ≠ 0 := by
    by_contra! H
    have cl := isClosed_eq (Aux.AuxiliaryPrimeExistence₃.continuous_eps (K := K)) (continuous_const (y := 1))
    obtain ⟨b, hb, mx⟩ := cl.isCompact.exists_isMaxOn ⟨1, by simp⟩ hl.cont.norm.continuousOn
    replace hb : eps p b = 1 := Units.ext hb
    replace mx (x : K.toSubgroup) (hx : eps p x = 1) : ‖l x‖ ≤ ‖l b‖ := mx (congrArg Units.val hx)
    have b0 : l b ≠ 0 := fun e => l0 (flat_eq_zero hp ht hT lQ.1 fun x hx => by simpa [e] using mx x hx)
    have m := Submodule.sub_mem _ (Submodule.smul_mem _ (h b / rat l b) lQ) hh
    have k : IsHom _ _ := (bar_finite hK hT.toIsPrimeSet).2.2 m.1.1
    refine hn (Submodule.mem_span_singleton.2 ⟨_, sub_eq_zero.1 (flat_eq_zero hp ht hT m.1 fun x hx => ?_)⟩)
    obtain ⟨y, ⟨y1, y2⟩, y3 : l y = l x / l b * l b⟩ := closure_minimal (Set.range_subset_iff.2 fun n : ℕ => by
        exact ⟨b ^ n, ⟨by simp [hb], (k.pow b n).trans (by simp [b0])⟩, by simp [hl.pow]⟩)
      (((cl.inter (isClosed_eq k.cont (continuous_const (y := 0)))).isCompact.image hl.cont).isClosed.preimage
        (f := fun c : ℤ_[p] => c * l b) (continuous_subtype_val.mul continuous_const))
      (PadicInt.denseRange_natCast ⟨l x / l b, by rw [norm_div]; exact div_le_one_of_le₀ (mx x hx) (norm_nonneg _)⟩)
    have z : l (y⁻¹ * x) = 0 := by simp [hl.mul, hl.inv, y3, b0]
    rw [← mul_inv_cancel_left y x, k.mul, y2.out]
    simp [z, H _ (by simp [mem_epsKer.1 hx, show eps p y = 1 from Units.ext y1]) z]
  obtain ⟨q, hq, hw, e⟩ := mix_cut hp hK hQ hμ ((finrank_flat_le hK ht hk).trans (hb ι Q hQ fun w a => sub (.inr a)))
    ((finrank_span_singleton l0).ge.trans_lt (Submodule.finrank_lt_finrank_of_lt lt)) a ha
  have le : primes K Q ⊆ primes K (Option.elim' q Q) := Set.iUnion_mono' fun i => ⟨some i, le_rfl⟩
  refine ih _ (Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨fun k a => ((e k).1 a).1, h, hh, fun a => ne ((e h).1 a).2⟩))
    _ inferInstance (Option.elim' q Q) (Option.elim' (1, 0) μ) ⟨Option.rec hq hQ.deep, Option.rec (fun e => hw (.inl e)) hQ.not_mem, ?_⟩
    (sub.trans le) (hl.mono le) (Option.rec (by simp) hμ) ((e _).2 ⟨lQ, by simp [la]⟩) rfl
  rintro (_ | i) (_ | j) g hg e
  · rfl
  · exact (hw (.inr (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩))).elim
  · exact (hw (.inr (Set.mem_iUnion.2 ⟨i, g, hg, e⟩))).elim
  · rw [hQ.inj i j g hg e]

omit hp hK in
theorem exists_dir_of_pres (hT : IsPrimeSet K T) {r : ℕ} {w : Fin (r + 1) → Place p} (R : t.Pres K T w) (l : Dir p (Cl K.toSubgroup T))
    (b : R.α → ℤ_[p]) (a : Fin (r + 1) → ℤ_[p])
    (e : ∀ j, ∑ x, R.c j x * b x + ∑ i, (l (toCl _ T ⟨(R.x j i).1, (R.x j i).2.2⟩)).toAdd * a i = 0) :
    ∃ m : Dir p (Cl K.toSubgroup T), (∀ x, (m (toCl _ T (R.γ x))).toAdd = b x) ∧
      ∀ i (g : K.toSubgroup), ↑g ∈ (w i).D → (m (toCl _ T g)).toAdd = (l (toCl _ T g)).toAdd * a i := by
  choose f f1 f2 f3 using fun n => (R.rel n (fun x => (b x).toZModPow n) fun i => (Aux.red p n).comp
    ((Aux.mulHom (.mulRight (a i)) (continuous_mul_const _)).comp ((isHom_dir l).hom.comp
      ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩))).2 fun j => by
    have := congrArg (PadicInt.toZModPow n) (e j)
    simp only [map_add, map_sum, map_mul _ (R.c _ _), _root_.map_zero] at this; exact this
  have u (n w) (hw : w ∉ T) (g : K.toSubgroup) (hg : ↑g ∈ w.I) : (f n g).toAdd = 0 := by simpa using f1 n w hw g hg
  obtain ⟨F, hF⟩ := Aux.AuxiliaryPrimeExistence₃.exists_limit hT (fun n g => (f n g).toAdd) fun n =>
    ⟨by convert Aux.AuxiliaryPrimeExistence₃.coc_mem_Z1_triv (H := ⊤) ((f n).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩) using 1
        exact funext fun g => by rw [Aux.AuxiliaryPrimeExistence₃.coc_apply_eq_toAdd _ (Subgroup.mem_top _)]; rfl, u n⟩
  obtain ⟨m, hm⟩ := IsHom.exists_dir (S := T) (h := fun g => (F g).toAdd)
    ⟨by simp, F.continuous, fun w hw g hg => hF g 0 fun n => by rw [u n w hw g hg, _root_.map_zero]⟩
  exact ⟨m, fun x => (hm _).trans (hF _ _ (f2 · x)), fun i g hg => (hm _).trans (hF _ _ fun n => (f3 n i ⟨g, hg, g.2⟩).symm)⟩

theorem _root_.ArtinSoluble.C.exists_det_ne_zero (ht : t.Good) (hk : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) (hS : IsPrimeSet K S) (dS : ∀ w ∈ S, w.IsDeep K)
    (S0 : S.Nonempty) (hN : IsStable K N) (Nc : N ⊆ above p t.conn) :
    ∃ (T : Set (Place p)) (l : Dir p (Cl K.toSubgroup T)), S ⊆ T ∧ IsLevel K T ∧ (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧
      (∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, ↑g ∈ w.I → l (toCl _ T g) = 1) ∧
      (∀ w ∈ pPlaces p, w ∈ N → ∀ g : K.toSubgroup, ↑g ∈ w.D → l (toCl _ T g) = 1) ∧
      (∀ w ∈ T, w ∉ N → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ l (toCl _ T g) ≠ 1) ∧
      ∀ (r : ℕ) (w : Fin (r + 1) → Place p), t.IsEtale K T w → ∀ R : t.Pres K T w, R.det l ≠ 0 := by
  obtain ⟨X, k, sub, H⟩ := exists_rigidMix hp hK ht hk hS dS S0 hN
  have hT := (isLevel_pPlaces K.toSubgroup).union H.set
  obtain ⟨d, d0, l, hl⟩ := (H.hom.mono (Set.subset_union_right (s := pPlaces p))).scale
  refine ⟨_, l, fun w h => .inr (sub h), hT, fun w h => H.deep w (h.1.resolve_left h.2), fun w hw g hg => ?_,
    by simpa [Zero, hl, d0] using H.zero, fun w hw => by simpa [Zero, hl, d0] using H.ne w hw, fun r w hw R e => ?_⟩
  · simpa [hl, d0] using H.hom.unr w (fun a => (H.deep w a).1.not_mem_pPlaces hw) g hg
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  replace hv (j) := congrFun hv (R.rows.symm j)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply, Fintype.sum_sum_type, id, Sum.forall,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    smul_one_mul, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hv
  obtain ⟨M, _, v, rfl⟩ : ∃ (M : Submodule ℤ_[p] (Qp p)), Module.Finite ℤ_[p] M ∧ ∃ u : _ → M, v = fun i => (u i).1 :=
    ⟨_, .span_of_finite _ (Set.finite_range v), fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have : IsTorsionFree ℤ_[p] (Qp p) := .trans_faithfulSMul _ ℚ_[p] _
  have b := finBasis ℤ_[p] M
  let a : Fin (r + 1) → M := Fin.cons 0 (v ∘ .inr)
  choose m m1 m2 using fun n => exists_dir_of_pres hT.toIsPrimeSet R l (fun x => b.coord n (v (.inl x))) (fun i => b.coord n (a i)) fun j => by
    simp only [← smul_eq_mul, ← _root_.map_smul, ← map_sum, ← map_add]
    exact (congrArg _ (Subtype.ext (by simpa [Fin.sum_univ_succ, a] using hv.1 j))).trans (_root_.map_zero _)
  have sm (c : ℤ_[p]) (x : Qp p) : c • x = x * algebraMap ℚ_[p] _ c := (Algebra.smul_def c x).trans (mul_comm ..)
  have sum (x : M) : ∑ n, (b n).1 * algebraMap ℚ_[p] _ (b.coord n x) = x.1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, sm, Basis.coord_apply] using congr($(b.sum_repr x).1)
  obtain ⟨h, hb, hh⟩ : ∃ h ∈ bar K (pPlaces p ∪ X), ∀ g, h g = ∑ n, (b n).1 * algebraMap ℚ_[p] _ ((m n (toCl _ _ g)).toAdd : ℤ_[p]) :=
    ⟨_, sum_mem fun n _ => Submodule.smul_mem _ (b n).1 (isHom_dir (m n)).coe.bar, fun g => Finset.sum_apply ..⟩
  have hom : IsHom _ h := (bar_finite hK hT.toIsPrimeSet).2.2 hb
  have at' (i) (g : K.toSubgroup) (hg : ↑g ∈ (w i).D) : h g = (a i).1 / algebraMap _ _ d * rat k g := by
    have := (map_ne_zero (algebraMap _ (Qp p))).2 d0
    rw [hh, ← sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by simp only [m2 n i g hg, rat, hl, PadicInt.coe_mul, map_mul]; field_simp
  have loc (u) (hu : u ∈ (pPlaces p ∪ X) \ above p t.conn) : ∃ c, ∀ g : K.toSubgroup, ↑g ∈ u.D → h g = c * rat k g := by
    obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := hw.bij u hu
    lift x to K.toSubgroup using hx
    exact ⟨(a i).1 / algebraMap _ _ d, fun g hg => by
      simpa [hom.mul, hom.inv, rat, H.hom.mul, H.hom.inv] using at' i (x⁻¹ * g * x) (Place.mem_D_smul.1 hg)⟩
  obtain ⟨c, hc⟩ := H.span h ⟨hb, fun g hg => hom.hasWt_out (by
    rw [← out_mem ht hk] at hg
    generalize (g : 𝔾 p ⧸ K.toSubgroup) = σ at hg
    by_cases hσ : B.inducedPlace (toAbsoluteGalois p σ.out) ∈ t.conn
    · have W (n) := R.wt ⟨σ, hg, hσ⟩ (m n)
      simp only [sm, one_mul, m1] at W
      have := P.HasWt.sum .univ fun n => ((congrArg _ (W n)).mp (((isHom_dir (m n)).coe.atEmb σ.out).isHom_algebraMap_comp.hasWt (decHom_open K B _) 1)).const_mul (b n).1
      simp only [Finset.mul_sum, mul_left_comm (b _).1] at this
      rw [Finset.sum_comm] at this
      simp only [← Finset.mul_sum, sum] at this
      exact ((congrArg _ (hv.2 ⟨σ, hg, hσ⟩)).mp this).congr (.of_forall fun _ => (hh _).symm)
    obtain ⟨c, hc⟩ := loc (σ.out⁻¹ • B.place 1) ⟨.inl (Place.smul_mem_pPlaces.2 (B.place_mem 1)), fun ⟨u, hu, x, hx, e⟩ => hσ (by
      rw [← inv_smul_eq_iff, ← mul_smul] at e
      simpa [← Place.toGQ_smul_eq_of_smul_ofQ_eq e, hx, ← B.inducedPlace_mul] using hu)⟩
    refine ((flat K t).smul_mem c (H.hom.flat H.deep).2 _ hg).congr ?_
    filter_upwards [(decHom_open K B σ.out).mem_nhds (one_mem _)] with s (hs : decHom B _ s ∈ K.toSubgroup)
    rw [atEmb_eq _ ⟨_, hs⟩ rfl, atEmb_eq _ ⟨_, hs⟩ rfl]
    exact (hc _ (Place.mem_D_smul.2 (by simpa [decHom_apply, mul_assoc] using B.dec_mem_D 1 s))).symm)⟩
    fun u hu => loc u ⟨.inr hu, fun ⟨y, hy, x, _, e⟩ => (H.deep u hu).1.not_mem_pPlaces (by
      obtain ⟨g, -, rfl⟩ := (B.placesOf_eq _).le hy
      exact e ▸ Place.smul_mem_pPlaces.2 (B.place_mem g))⟩
  have ac (i) : (a i).1 / algebraMap _ _ d = c := by
    obtain ⟨g, hg, ne⟩ := not_forall₂.1 (H.ne _ (hw.mem i).1 fun a => (hw.mem i).2 (Nc a))
    exact mul_right_cancel₀ ((map_ne_zero _).2 ne) ((at' i g hg).symm.trans (congrFun hc g))
  obtain rfl : 0 = c := by simpa [a] using ac 0
  refine v0 (funext (Sum.rec (fun x => ?_) fun i => by simpa [a, d0] using ac i.succ))
  simpa only [hh, m1, sum, zero_smul, Pi.zero_apply] using congrFun hc (R.γ x)

end C.Lev
end ArtinSoluble
