import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.CommonDenominators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.CharacterTranslation

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o)
def ttP (N : Subgroup E) (χ χ' : L.O →* o) : Set (FractionRing (MvPowerSeries (Fin L.d) o)) :=
  {w | ∃ m s b g h, IsContinuousCocycle₃ χ m ∧ TTw (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N) s ∧ IsContinuousCocycle₃ (cs χ' * Φ.θ) b ∧
    w = s (ge _ o ∘ b) g * (ge _ o (Φ.θ h) - 1) - s (ge _ o ∘ b) h * (ge _ o (Φ.θ g) - 1)}
theorem tt_stab {N : Subgroup E} {χ χ' : L.O →* o} {e : E} (n : e ∈ Subgroup.normalizer (N : Set E)) (k : ∀ y, χ (L.κ e y) = χ y) (k' : ∀ y, χ' (L.κ e y) = χ' y) {f : MvPowerSeries (Fin L.d) o}
    (h : ∀ w ∈ ttP Φ N χ χ', ge _ o f * w ∈ (ge _ o).range) : ∀ w ∈ ttP Φ N χ χ', ge _ o (Φ.γ e f) * w ∈ (ge _ o).range := by
  rintro _ ⟨m, s, b, g, g', hm, hs, hb, rfl⟩
  let τ := (Φ.γ e⁻¹).toRingEquiv
  let σ := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (MvPowerSeries (Fin L.d) o)) (L := FractionRing (MvPowerSeries (Fin L.d) o)) τ
  have f1 : ∀ r, σ (ge _ o r) = ge _ o (τ r) := IsFractionRing.ringEquivOfRingEquiv_algebraMap τ
  have cγ : ∀ e, Continuous (Φ.γ e) := fun e => Φ.ct.2.comp (Continuous.prodMk_right e)
  have cκ : ∀ e, Continuous (L.κ e) := fun e => (continuous_action_prod L).comp (Continuous.prodMk_right e)
  have tc : ∀ x, τ (C x) = C x := (Φ.γ e⁻¹).commutes
  have tθ : ∀ x, τ (Φ.θ (L.κ e x)) = Φ.θ x := fun x => (Φ.eqv _ _).trans (by simp)
  have e1 : ∀ x, (cs χ' * Φ.θ) x = τ ((cs χ' * Φ.θ) (L.κ e x)) := fun x => by simp [tc, tθ, k']
  have hs' : TTw (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ (m ∘ L.κ e)) (L.k N) (transportEnd σ (L.κ e) s) :=
    tt_w (cγ _) (cκ _) (by convert cγ e using 1; funext x; rw [RingEquiv.symm_apply_eq]; simp [τ]) (by convert cκ e⁻¹ using 1; funext x; simp) f1 e1
      (fun x => by simp [tc, k]) (fun x => by simp [tc]) (fun u => ⟨⟨e * u * e⁻¹, (Subgroup.mem_normalizer_iff.1 n u).1 u.2⟩, fun x => by simp [ProfiniteLayer.k]⟩) hs
  obtain ⟨t, ht⟩ := h _ ⟨_, _, _, (L.κ e).symm g, (L.κ e).symm g', isContinuousCocycle_comp_comp (τ := RingHom.id o) (α := (L.κ e).toMonoidHom) continuous_id (cκ e) (fun x => (k x).symm) hm, hs',
    isContinuousCocycle_comp_comp (τ := τ.toRingHom) (α := (L.κ e).toMonoidHom) (cγ _) (cκ e) e1 hb, rfl⟩
  have q : (ttT σ (L.κ e)).symm (ge _ o ∘ τ.toRingHom ∘ b ∘ (L.κ e).toMonoidHom) = ge _ o ∘ b := by
    rw [AddEquiv.symm_apply_eq]; funext x; exact (f1 _).symm
  refine ⟨τ.symm t, σ.injective ?_⟩
  have r : ∀ x, σ (ge _ o (Φ.θ x)) = ge _ o (Φ.θ ((L.κ e).symm x)) := fun x => by rw [f1, ← tθ ((L.κ e).symm x)]; simp
  have v : ∀ x, transportEnd σ (L.κ e) s (ge _ o ∘ τ.toRingHom ∘ b ∘ (L.κ e).toMonoidHom) ((L.κ e).symm x) = σ (s (ge _ o ∘ b) x) := fun x => by
    change ttT σ (L.κ e) (s _) _ = _
    rw [q]; simp [ttT]
  rw [v, v] at ht
  rw [f1, τ.apply_symm_apply, ht]
  simp only [map_mul, map_sub, map_one, r]
  rw [f1]; simp [τ]
theorem tt_nz (r0 : R0) (zv : CocyclesFromValues) (hp : p ≠ 2) (hW : W.Ax) {N : Subgroup E} {χ χ' : L.O →* o} (c : L.IsFiniteOrderMovingCharacter χ) (c' : L.IsFiniteOrderMovingCharacter χ') (i : cs χ * (cs χ' * Φ.θ) = Φ.θ)
    (nh : HasNoEquivariantMap (cs χ' * Φ.θ) (ge _ o) Φ.θ (L.k N)) : ∃ f ≠ 0, ∀ w ∈ ttP Φ N χ χ', ge _ o f * w ∈ (ge _ o).range := by
  classical
  have := (r0.2 p o 0 Φ.oi).1
  have : IsDomain (MvPowerSeries (Fin L.d) o) := NoZeroDivisors.to_isDomain _
  have cc : Continuous (cs χ) := WithPiTopology.continuous_C.comp (continuous_of_layer_character L c)
  have cc' : Continuous (cs χ' * Φ.θ) := (WithPiTopology.continuous_C.comp (continuous_of_layer_character L c')).mul Φ.ct.1
  obtain ⟨J, hJ, -⟩ := (zv p E W hp hW L o _ _ _ Φ.oi cc' cc').2.1
  obtain ⟨J', -, hJ'⟩ := (zv p E W hp hW L o _ _ _ Φ.oi cc cc).2.1
  have inj : ∀ b ∈ CocycleSpan (cs χ' * Φ.θ) (ge _ o), b ∘ L.z = 0 → b = 0 := fun b hb e => by
    have : ∀ x, b x = ∑ i, ge _ o (J x i) * b (L.z i) := by
      clear e
      induction hb using Submodule.span_induction with
      | mem x m => obtain ⟨z, hz, rfl⟩ := m; intro x; simp only [Function.comp, ← map_mul, ← map_sum, ← hJ z hz]
      | zero => simp
      | add x y _ _ a b => intro z; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← a, ← b]
      | smul c x _ a => intro z; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ← a]
    funext x
    rw [this, Finset.sum_eq_zero fun i _ => by rw [show b (L.z i) = 0 from congrFun e i, mul_zero]]; rfl
  let P (f : MvPowerSeries (Fin L.d) o) : Set (L.O → o) := {m | ∃ s, TTw (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N) s ∧
    ∀ b, IsContinuousCocycle₃ (cs χ' * Φ.θ) b → ∀ x, ge _ o f * s (ge _ o ∘ b) x ∈ (ge _ o).range}
  have lin : ∀ f, ∀ x ∈ P f, ∀ y ∈ P f, ∀ a b : o, a • x + b • y ∈ P f := by
    rintro f x ⟨s, h, d⟩ y ⟨s', h', d'⟩ a b
    have e : C ∘ (a • x + b • y) = (C a : MvPowerSeries (Fin L.d) o) • (C (σ := Fin L.d) ∘ x) + (C b : MvPowerSeries (Fin L.d) o) • (C (σ := Fin L.d) ∘ y) := by funext z; simp
    refine ⟨ge _ o (C a) • s + ge _ o (C b) • s', e ▸ TTw_smul_add_smul (C a) (C b) h h', fun z hz x => ?_⟩
    convert add_mem (mul_mem (RingHom.mem_range_self _ (C a)) (d z hz x)) (mul_mem (RingHom.mem_range_self _ (C b)) (d' z hz x)) using 1
    simp [-algebraMap_smul]; ring
  have fg : (Submodule.span o {m | IsContinuousCocycle₃ χ m ∧ m ∈ P 0}).FG := by
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun i x => constantCoeff (J' x i))) (Submodule.span_le.2 fun m h => ?_)
    have : m = ∑ i, m (L.z i) • fun x => constantCoeff (J' x i) := by
      funext x
      rw [hJ' m (by convert h.1; ext; simp) x]; simp [mul_comm]
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  choose s hs _ using fun m : t => (ht m.2).2
  choose f n hf using fun m => exists_common_denominator_of_TTw L.z inj (hs m)
  refine ⟨∏ m, f m, Finset.prod_ne_zero_iff.2 fun i _ => n i, ?_⟩
  rintro _ ⟨m, s', b, g, g', hm, hs', hb, rfl⟩
  have z : (0 : L.O → o) ∈ P (∏ m, f m) := by
    have e : C ∘ (0 : L.O → o) = (0 : MvPowerSeries (Fin L.d) o) • (C (σ := Fin L.d) ∘ m) + (0 : MvPowerSeries (Fin L.d) o) • (C (σ := Fin L.d) ∘ m) := by funext z; simp
    exact ⟨ge _ o 0 • s' + ge _ o 0 • s', e ▸ TTw_smul_add_smul 0 0 hs' hs', fun z hz x => by simp⟩
  obtain ⟨s₀, h₀, d⟩ : m ∈ Submodule.ofLinearComb (P (∏ m, f m)) ⟨0, z⟩ (lin _) := by
    refine (Submodule.span_le (s := t).2 fun y hy => ?_) (e.le (Submodule.subset_span ⟨hm, s', hs', by simp⟩))
    refine (⟨s ⟨y, hy⟩, hs ⟨y, hy⟩, fun z hz x => ?_⟩ : y ∈ P _)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨y, hy⟩), map_mul, mul_assoc]
    exact mul_mem (RingHom.mem_range_self _ _) (hf _ z hz x)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 (sub_mem_Bs_of_TTw (by rwa [i]) hs' h₀ (Submodule.subset_span ⟨b, hb, rfl⟩))
  rw [i] at hk
  have a1 := congrFun hk g
  have a2 := congrFun hk g'
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at a1 a2
  have w : ∀ x, ge _ o (Φ.θ x) - 1 ∈ (ge _ o).range := fun x => sub_mem (RingHom.mem_range_self _ _) (one_mem _)
  convert sub_mem (mul_mem (d b hb g) (w g')) (mul_mem (d b hb g') (w g)) using 1
  linear_combination ge _ o (∏ m, f m) * ((ge _ o (Φ.θ g) - 1) * a2 - (ge _ o (Φ.θ g') - 1) * a1)
theorem tt_one (r0 : R0) (uf : PowerSeriesUniqueFactorization) (ev : SubstitutionsAndPoints) (zv : CocyclesFromValues) (nd : StableDivisorMissesTorsionPoints) (nf : CohomologyNotFreeAtOrigin) (n3 : N3) (cu : CupProductPerfect) (hp : p ≠ 2) (hW : W.Ax) {N : Subgroup E} {χ χ₀ : L.O →* o} (ok : L.StandingHypotheses₄ N)
    (c : L.IsFiniteOrderMovingCharacter χ) (c₀ : L.IsFiniteOrderMovingCharacter χ₀) (ne : χ ≠ 1) {m : L.O → o} (hm : IsContinuousCocycle₃ χ m) (sl : CocycleExtensionSplits (cs χ₀ * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N)) : (↑) ∘ m ∈ CoboundarySpan (up χ) (RingHom.id _) := by
  by_contra nb
  have iv : ∀ ψ : L.O →* o, L.IsFiniteOrderMovingCharacter ψ → ∃ ψ', L.IsFiniteOrderMovingCharacter ψ' ∧ ψ * ψ' = 1 := fun ψ ⟨n, h⟩ =>
    ⟨⟨⟨fun x => ψ x⁻¹, by simp⟩, fun x y => by simp [mul_comm]⟩, ⟨n, fun x k => h _ (by simpa using k)⟩, MonoidHom.ext fun x => by simp [← map_mul]⟩
  have ml : ∀ ψ ψ' : L.O →* o, L.IsFiniteOrderMovingCharacter ψ → L.IsFiniteOrderMovingCharacter ψ' → L.IsFiniteOrderMovingCharacter (ψ * ψ') := fun ψ ψ' ⟨n, h⟩ ⟨n', h'⟩ => ⟨n + n', fun x k => by
    rw [MonoidHom.mul_apply, h x fun i => (pow_dvd_pow _ (by omega)).trans (k i), h' x fun i => (pow_dvd_pow _ (by omega)).trans (k i), one_mul]⟩
  obtain ⟨χ', c', i⟩ := iv χ c
  obtain ⟨ψ, cψ, iψ⟩ := iv _ (ml _ _ c c₀)
  obtain ⟨τ, t1, t2, t3, t4⟩ := tt_tr Φ ev cψ (ml _ _ c c₀) (by rwa [mul_comm])
  have e : χ₀ * ψ = χ' := by rw [← mul_one χ', ← iψ, ← mul_assoc, ← mul_assoc, mul_comm χ', i, one_mul]
  obtain ⟨s₀, h₀⟩ := sl
  obtain ⟨s, hs⟩ : ∃ s, TTw (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N) s := ⟨_,
    tt_w (α := .refl _) (θ := cs χ₀ * Φ.θ) (χ := cs χ) (m := C ∘ m) (κ := L.k N) t1 continuous_id t2 continuous_id (IsFractionRing.ringEquivOfRingEquiv_algebraMap τ) (fun x => by simp [t3, t4, ← e, mul_assoc])
      (fun x => by simp [t3]) (fun x => by simp [t3]) (fun u => ⟨u, fun _ => rfl⟩) h₀⟩
  have i' : cs χ * (cs χ' * Φ.θ) = Φ.θ := MonoidHom.ext fun x => by
    have := congrArg (C (σ := Fin L.d)) (DFunLike.congr_fun i x)
    simp at this ⊢
    rw [← mul_assoc, this, one_mul]
  have := uf p o L.d Φ.oi
  have : IsDomain (MvPowerSeries (Fin L.d) o) := NoZeroDivisors.to_isDomain _
  obtain ⟨f, n, hf, dv⟩ := exists_generator_common_denominators _ (tt_nz Φ r0 zv hp hW c c' i' (by
    convert n3 p E W hp hW L o Φ N χ' 1 ok c' ⟨0, fun _ _ => rfl⟩ (by rintro rfl; exact ne (by simpa using i))
    ext1; simp))
  have st : ∀ᶠ x in nhds 1, f ∣ Φ.γ x f := by
    filter_upwards [ok.2.1.2.2.mem_nhds (one_mem _), tt_fix L c, tt_fix L c'] with x a b d using dv _ (tt_stab Φ a b d hf)
  have f0 := nd p E W hp hW L o Φ f ok.1 n (by
    filter_upwards [st, (continuous_inv.tendsto' 1 1 inv_one).eventually st] with x a b
    exact associated_of_dvd_dvd a (by simpa using map_dvd (Φ.γ x) b)) (o.subtype.comp constantCoeff)
    ⟨continuous_subtype_val.comp (WithPiTopology.continuous_constantCoeff _), by simp, 0, by simp⟩
  obtain ⟨b, u, hb, hu, h⟩ := cu p E W hp hW L o Φ χ χ' m c ne i hm nb
  have h := h _ (hs.1 _ (Submodule.subset_span ⟨b, hb, rfl⟩)).1
  choose w hw using fun i k => hf _ ⟨m, s, b, L.z i, L.z k, hm, hs, hb, rfl⟩
  have := (nf p E W hp hW L o Φ _ rfl).1 (ge _ o f • s (ge _ o ∘ b) ∘ L.z) w (f * u) (fun i k => by rw [hw]; simp [-algebraMap_smul]; ring) (by
    rw [map_mul, ← h, mu, mu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [map_mul, mul_eq_zero] at this
  exact this.elim (fun z => f0 (by simp [z])) hu
end
theorem tt_of (r0 : R0) (uf : PowerSeriesUniqueFactorization) (ev : SubstitutionsAndPoints) (zv : CocyclesFromValues) (_bc : UniversalCharacterBaseChange) (nd : StableDivisorMissesTorsionPoints) (nf : CohomologyNotFreeAtOrigin) (n3 : N3) (cu : CupProductPerfect) : TT :=
  fun _ _ _ _ _ _ _ hp hW _ _ Φ _ _ _ _ ok _ c c' ne _ h m hm => tt_one Φ r0 uf ev zv nd nf n3 cu hp hW ok c c' ne (h m hm).1 (h m hm).2
end ProPGrothendieck.MarkedExtensions₂.B
