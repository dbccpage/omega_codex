import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
section
variable {G : Type} [Group G] [TopologicalSpace G] {l : G → ℂ_[p]}
theorem o1_h1 (h : IsZeroExtendedHom ⊤ l) : l 1 = 0 := by simpa using h.2.2 1 trivial 1 trivial
theorem o1_hc (h : IsZeroExtendedHom ⊤ l) (x y : G) : l (x * y * x⁻¹) = l y := by
  have := h.2.2 x trivial x⁻¹ trivial
  rw [mul_inv_cancel, o1_h1 h] at this
  rw [h.2.2 _ trivial _ trivial, h.2.2 _ trivial _ trivial]
  linear_combination -this
theorem kills_cusp_of_kills_multiple (h : IsZeroExtendedHom ⊤ l) (c : Multiplicative ℤ_[p] →ₜ* G) : (∀ t, l (c (ofAdd t)) = zC p t * l (c (ofAdd 1))) ∧ ∀ t₀ : ℤ_[p], t₀ ≠ 0 → l (c (ofAdd t₀)) = 0 → ∀ t, l (c t) = 0 := by
  have lin := o1_lin (l := fun t => l (c (ofAdd t))) (h.1.comp (c.continuous.comp continuous_ofAdd)) fun x y => by rw [ofAdd_add, map_mul]; exact h.2.2 _ trivial _ trivial
  refine ⟨lin, fun t₀ n0 z t => ?_⟩
  have l1 : l (c (ofAdd 1)) = 0 := (mul_eq_zero.1 ((lin t₀).symm.trans z)).resolve_left fun o => n0 (norm_eq_zero.1 ((norm_zC₂ t₀).symm.trans (by rw [o, norm_zero])))
  exact (lin t.toAdd).trans (by rw [l1, mul_zero])
end
variable {P E Q E' : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group Q] [TopologicalSpace Q] [T2Space Q] [Group E'] [TopologicalSpace E']
  {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p} {j' : Q →* E'} {κ' : E' →* MulAut Q} {r' : E' →* padicAbsGaloisGroup p} {f : E →* E'} {V : Subgroup P} {h k : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p h k V) {ρ : V →* Q}
theorem exists_additive_hom_descent_of_surjective [CompactSpace V] (cρ : Continuous ρ) (sρ : Surjective ρ) {F : V → ℂ_[p]} (hF : IsZeroExtendedHom ⊤ F) (kF : ∀ v, ρ v = 1 → F v = 0) : ∃ F' : Q → ℂ_[p], IsZeroExtendedHom ⊤ F' ∧ ∀ v, F v = F' (ρ v) := by
  let m := ρ.liftOfSurjective sρ ⟨.mk' (fun x => ofAdd (F x)) fun x y => hF.2.2 x trivial y trivial, fun x o => kF x o⟩
  have e : (fun x => (m x).toAdd) ∘ ρ = F := funext fun x => congrArg toAdd (ρ.liftOfRightInverse_comp_apply _ _ _ x)
  exact ⟨fun x => (m x).toAdd, ⟨(cρ.isClosedMap.isQuotientMap cρ sρ).continuous_iff.2 (e ▸ hF.1), fun x n => (n trivial).elim, fun x _ y _ => map_mul m x y⟩, fun v => (congrFun e v).symm⟩
theorem o1_kl {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n P) {a : Fin n → ℤ_[p]} {i : Fin k → Fin n} {q w : Fin k → P} {s t₀ : Fin k → ℤ_[p]} (hw : ∀ b t, (T.c b (ofAdd t) : P) = w b * S.c (i b) (ofAdd (s b * t)) * (w b)⁻¹)
    (st : ∀ b, s b * t₀ b = a (i b)) (qw : ∀ b, q b * (w b)⁻¹ ∈ V)
    (sh3 : ∀ x ∈ Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c))), x ∈ (Subgroup.normalClosure {v : V | ∃ b, v.1 = q b * S.c (i b) (ofAdd (a (i b))) * (q b)⁻¹}).map V.subtype)
    {F : V → ℂ_[p]} (hF : IsZeroExtendedHom ⊤ F) (kF : ∀ x ∈ ⋃₀ CuspGroups₄ T, F x = 0) (v : V) (hv : (v : P) ∈ closure (Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c))) : Set P)) : F v = 0 := by
  let K : Subgroup V := (MonoidHom.mk' (fun x => ofAdd (F x)) fun x y => hF.2.2 x trivial y trivial).ker
  have le : Subgroup.normalClosure {v : V | ∃ b, v.1 = q b * S.c (i b) (ofAdd (a (i b))) * (q b)⁻¹} ≤ K := Subgroup.normalClosure_le_normal (by
    rintro x ⟨b, hx⟩
    refine kF x ⟨_, .inr ⟨b, ⟨q b * (w b)⁻¹, qw b⟩, rfl⟩, ofAdd (t₀ b), Subtype.ext ?_⟩
    rw [hx, ← st]
    show q b * (w b)⁻¹ * (T.c b (ofAdd (t₀ b)) : P) * (q b * (w b)⁻¹)⁻¹ = _
    rw [hw]
    group)
  have z : ∀ x ∈ {x : V | (x : P) ∈ Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c)))}, F x = 0 := fun x hx => by
    obtain ⟨y, hy, e⟩ := sh3 _ hx
    rw [← (Subtype.ext e : y = x)]
    exact le hy
  have m : v ∈ closure {x : V | (x : P) ∈ Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c)))} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono (fun x hx => ?_) hv
    obtain ⟨y, -, e⟩ := sh3 _ hx
    exact ⟨y, show (y : P) ∈ _ from (show (y : P) = x from e) ▸ hx, e⟩
  exact (isClosed_singleton.preimage hF.1).closure_subset_iff.2 z m
variable {T}
theorem o1_eq (kj : ∀ e q, j (κ e q) = e * j q * e⁻¹) (kj' : ∀ e q, j' (κ' e q) = e * j' q * e⁻¹) (ij' : Injective j') (hρ : ∀ v : V, j' (ρ v) = f (j v)) (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) (e : E) (v : V) :
    ρ (o1_k hV e v) = κ' (f e) (ρ v) := ij' (by rw [hρ, kj', hρ, restricted_action_coe_apply, kj, map_mul, map_mul, map_inv])
theorem hasWeightsZeroOneKilling_cuspGroups [CompactSpace V] {hV : ∀ e q, κ e q ∈ V ↔ q ∈ V} (cρ : Continuous ρ) (sρ : Surjective ρ) (eq : ∀ e v, ρ (o1_k hV e v) = κ' (f e) (ρ v)) (cf : Continuous f) (rf : ∀ e, r' (f e) = r e)
    (tz : ∀ b, ∃ t₀ : ℤ_[p], t₀ ≠ 0 ∧ ρ (T.c b (ofAdd t₀)) = 1) (kl : ∀ F : V → ℂ_[p], IsZeroExtendedHom ⊤ F → (∀ x ∈ ⋃₀ CuspGroups₄ T, F x = 0) → ∀ v, ρ v = 1 → F v = 0) (h2 : HasWeightsZeroOneKilling κ' r' ⊤ ∅) : HasWeightsZeroOneKilling (o1_k hV) r ⊤ (⋃₀ CuspGroups₄ T) := by
  intro F hF kF
  obtain ⟨F', hF', e⟩ := exists_additive_hom_descent_of_surjective cρ sρ hF (kl F hF kF)
  rw [show F = LinearMap.funLeft ℂ_[p] ℂ_[p] ρ F' from funext e]
  refine (Submodule.span_le (p := (Submodule.span ℂ_[p] _).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] ρ))).2 ?_ (h2 F' hF' fun _ o => o.elim)
  rintro ψ ⟨-, m, hm, hψ, w⟩
  have hp : IsZeroExtendedHom ⊤ (ψ ∘ ρ) := ⟨hψ.1.comp cρ, fun x n => (n trivial).elim, fun x _ y _ => by
    show ψ (ρ (x * y)) = _
    rw [map_mul]
    exact hψ.2.2 _ trivial _ trivial⟩
  refine Submodule.subset_span ⟨?_, m, hm, hp, ((cf.tendsto' 1 1 (map_one f)).eventually w).mono fun e he y => ?_⟩
  · rintro x ⟨H, (rfl | ⟨b, q, rfl⟩), hx⟩
    · obtain rfl : x = 1 := hx
      exact o1_h1 hp
    · obtain ⟨t, rfl⟩ := hx
      obtain ⟨t₀, n0, z⟩ := tz b
      exact (o1_hc hp _ _).trans ((kills_cusp_of_kills_multiple hp (T.c b)).2 t₀ n0 (by show ψ (ρ _) = 0; rw [z, o1_h1 hψ]) t)
  · show ψ (ρ (o1_k hV e y)) = _ * r e • ψ (ρ y)
    rw [eq, he, rf]
theorem o1_w0 {hV : ∀ e q, κ e q ∈ V ↔ q ∈ V} (ax : IsFiniteIndexLocalAction j κ r) (mnT : ∀ᶠ e in 𝓝 1, ∀ b, IsConj (T.c b (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ))) (o1_k hV e (T.c b (ofAdd 1)))) {ψ : V → ℂ_[p]} (w : SubgroupFunctionCondition (o1_k hV) r ⊤ 0 ψ) :
    ∀ x ∈ ⋃₀ CuspGroups₄ T, ψ x = 0 := by
  rintro x ⟨H, (rfl | ⟨b, q, rfl⟩), hx⟩
  · obtain rfl : x = 1 := hx
    exact o1_h1 w.1
  · obtain ⟨t, rfl⟩ := hx
    have c0 := MarkedSurfaceGroups.tate_eq_zero_of_smul_eq_cyclotomic_mul₂ ax.1 r ax.2.2.2.2.1 ax.2.2.2.2.2.1 (ψ (T.c b (ofAdd 1))) (by
      filter_upwards [mnT, w.2] with e h1 h2
      obtain ⟨y, hy⟩ := isConj_iff.1 (h1 b)
      have := h2 (T.c b (ofAdd 1))
      rw [← hy, o1_hc w.1, pow_zero, one_mul, (kills_cusp_of_kills_multiple w.1 (T.c b)).1] at this
      exact this.symm)
    exact (o1_hc w.1 _ _).trans ((kills_cusp_of_kills_multiple w.1 (T.c b)).2 1 one_ne_zero c0 t)
end ProPGrothendieck.MotivicMarkedExtensions.W
