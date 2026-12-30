import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.RepresentationLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix MvPowerSeries ProPGrothendieck.IR MvPowerSeries.WithPiTopology Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem tr_lin {R U : Type} [CommRing R] (k : U → U) (n : ℕ) (c : U → R) : (fun d => d ∘ k - d)^[n] c = ((LinearMap.funLeft R R k - 1 : Module.End R _) ^ n) c := by rw [Module.End.pow_apply]; rfl
theorem comp_iterate_comp_sub {A R U : Type} [CommRing A] [CommRing R] (e : A →+* R) (k : U → U) (n : ℕ) (c : U → A) : e ∘ (fun d => d ∘ k - d)^[n] c = (fun d => d ∘ k - d)^[n] (e ∘ c) :=
  Function.Semiconj.iterate_right (f := fun c : U → A => e ∘ c) (fun _ => funext fun _ => map_sub e _ _) n c
theorem tr_bd {C U J : Type} [Field C] [Fintype J] {Z : Submodule C (U → C)} (x : J → U) (inj : ∀ c ∈ Z, c ∘ x = 0 → c = 0) {k : U → U} (zk : ∀ c ∈ Z, c ∘ k ∈ Z) {c} (m : c ∈ Z) {n : ℕ}
    (h : (fun d => d ∘ k - d)^[n] c = 0) : (fun d => d ∘ k - d)^[Fintype.card J] c = 0 := by
  have i : Function.Injective (LinearMap.funLeft C C x ∘ₗ Z.subtype) := (injective_iff_map_eq_zero _).2 fun c o => Subtype.ext (inj _ c.2 o)
  have := Module.Finite.of_injective _ i
  have st : ∀ c ∈ Z, (LinearMap.funLeft C C k - 1 : Module.End C _) c ∈ Z := fun c m => sub_mem (zk c m) m
  have e : ∀ n, ((LinearMap.restrict _ st ^ n) ⟨c, m⟩).1 = (fun d => d ∘ k - d)^[n] c := fun n => by rw [Module.End.pow_restrict, tr_lin]; rfl
  exact (e _).symm.trans (congrArg Subtype.val ((Module.End.ker_pow_eq_ker_pow_finrank_of_le (by simpa using LinearMap.finrank_le_finrank_of_injective i)).ge
    (Module.End.ker_pow_le_ker_pow_finrank _ n (Subtype.ext ((e n).trans h)))))
variable {p : ℕ} [Fact p.Prime]
theorem exists_factor_through_padic_line {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] {B : Set V} (sa : IsCutOutByPadicHoms p B) {ψ : Pt p V} (m : ψ ∈ FiniteOrderCharacters₂ p V) (h : ∀ b ∈ B, ψ b = 1) :
    ∃ (l : V →* Multiplicative ℤ_[p]) (E : Pt p (Multiplicative ℤ_[p])) (k : ℕ), (Continuous l ∧ ∀ b ∈ B, l b = 1) ∧ Continuous E ∧ E (ofAdd 1) ^ p ^ k = 1 ∧ E.comp l = ψ := by
  choose E e1 e2 e3 using exists_padicInt_character_isPrimitiveRoot (p := p)
  obtain ⟨k, f⟩ := (m.isClopen_fiber 1).compl.isClosed.isCompact.elim_directed_cover (fun k => ⋃ l : {l : V →* Multiplicative ℤ_[p] // Continuous l ∧ ∀ b ∈ B, l b = 1}, {y | E k (l.1 y) = 1}ᶜ)
    (fun k => isOpen_iUnion fun l => (((e1 k).comp_continuous l.2.1).isClopen_fiber 1).compl.isOpen) (fun y o => by
      obtain ⟨l, l1, l2, l3⟩ := sa y fun n => o (h y n)
      by_contra n
      refine l2 (show (l y).toAdd = 0 from PadicInt.ext_of_toZModPow.1 fun k => ?_)
      rw [map_zero]
      exact (PadicInt.ker_toZModPow k).ge (Ideal.mem_span_singleton.2 ((e3 k _).1 (by_contra fun w => n (Set.mem_iUnion₂.2 ⟨k, ⟨l, l1, l3⟩, w⟩)))))
    (Monotone.directed_le fun a b o => Set.iUnion_mono fun l y n w => n ((e3 a _).2 ((pow_dvd_pow _ o).trans ((e3 b _).1 w))))
  obtain ⟨l, a, b⟩ := mem_submonoid_of_forall_eq_one ⟨⟨{s | ∃ l : V →* Multiplicative ℤ_[p], (Continuous l ∧ ∀ b ∈ B, l b = 1) ∧ (E k).comp l = s}, by
    rintro _ _ ⟨l, a, rfl⟩ ⟨l', a', rfl⟩
    exact ⟨l * l', ⟨a.1.mul a'.1, fun b n => by simp [a.2 b n, a'.2 b n]⟩, MonoidHom.ext fun y => map_mul (E k) (l y) (l' y)⟩⟩, 1, ⟨continuous_const, fun _ _ => rfl⟩, MonoidHom.ext fun y => map_one (E k)⟩
    (by rintro _ ⟨l, a, rfl⟩; exact (e1 k).comp_continuous a.1) m fun y o => by_contra fun n => (Set.mem_iUnion.1 (f n)).elim fun l w => w (o _ ⟨l, l.2, rfl⟩)
  exact ⟨l, E k, k, a, (e1 k).continuous, (e2 k).pow_eq_one, b⟩
theorem tr_of (_ : BoundedFunctionRingProperties) (rm : NormalSubgroupsSpanOnConstituents) : CommutatorsUnipotentOfSubtorus := by
  intro p _ Q _ _ _ _ _ _ g₀ a₀ b₀ G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ cκ _ U₀ _ _ U _ oU B O sa _ _ ⟨O', j, cr, ev⟩ ψ hψ hB k₀ hk k' hk'
  classical
  replace ev := ev O' le_rfl j le_rfl cr
  have uv := universalStatement_holds p Q g₀ a₀ b₀ G₀ p2 hQ h3 h4 h5
  obtain ⟨h, x, χ, u⟩ := uv U oU
  obtain ⟨h', x', χ', u'⟩ := uv O' cr.1
  have ub := ub_of_uv hQ u
  have := ub.1
  have sg : ∀ {J : Type} (θ : U →* MvPowerSeries J ℤ_[p]), Continuous θ → (∀ y, constantCoeff (θ y) = 1) → ∃ v : SurfacePowerSeriesRing p h →+* MvPowerSeries J ℤ_[p], Continuous v ∧ v.toMonoidHom.comp χ = θ := fun θ d o =>
    (exists_continuous_eval_mvPowerSeries (fun i => θ (x i) - 1) fun i => by simp [o]).imp fun v w => ⟨w.1, MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub ((v.toMonoidHom.comp χ).eqLocus θ) (isClosed_eq (w.1.comp u.2.2.1) d) fun i => show v (χ _) = _ by simp [u.2.2.2, w.2])⟩
  let N := (HomologyTrivialStabilizer p κ.range U).comap κ
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [show (N : Set E) = (⋂ y, {e | κ e y ∈ U ↔ y ∈ U}) ∩ ⋂ l : Q → ℂ_[p], ⋂ _ : IsZeroExtendedHom U l, ⋂ y, {e | l (κ e y) = l y} from Set.ext fun e => mem_nn_iff.trans (by simp [funext_iff])]
    refine (isClosed_iInter fun y => ?_).inter (isClosed_iInter fun l => isClosed_iInter fun o => isClosed_iInter fun y => isClosed_eq (o.1.comp (cκ.comp (.prodMk_left y))) continuous_const)
    by_cases m : y ∈ U
    · simp only [m, iff_true]; exact (U.isClosed_of_isOpen oU).preimage (cκ.comp (.prodMk_left y))
    · simp only [m, iff_false]; exact oU.isClosed_compl.preimage (cκ.comp (.prodMk_left y))))
  obtain ⟨g, cg, eg⟩ : ∃ g : N →* Monoid.End U, (Continuous fun z : N × U => g z.1 z.2) ∧ ∀ e y, (g e y : Q) = κ e y :=
    ⟨⟨⟨fun e => ((κ e).toMonoidHom.comp U.subtype).codRestrict U fun y => ((mem_nn_iff.1 e.2).2.1 y).2 y.2, MonoidHom.ext fun y => Subtype.ext (show κ 1 y = y by simp)⟩,
      fun e f => MonoidHom.ext fun y => Subtype.ext (show κ (e.1 * f.1) y = κ e (κ f y) by simp)⟩, (cκ.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
  have gl : ∀ n (l : U → ℂ_[p]), Continuous l → (∀ s t, l (s * t) = l s + l t) → ∀ y, l (g n y) = l y := fun n l c a y => by
    obtain ⟨l', o, f⟩ := exists_extension_of_additive_on_open oU l c a
    rw [← f, ← f, eg]
    exact congrFun ((mem_nn_iff.1 n.2).2.2 l' o) y
  have gχ : ∀ n y, χ (g n y) = χ y := fun n y => universal_character_eq_of_padicInt_homs_eq u sg fun t d => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (gl n (fun y => zC p (t y).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp d) (fun _ _ => by simp) y))
  obtain ⟨n, hn, rfl⟩ : k₀ ∈ (commutator N).map (κ.comp N.subtype) := by
    have le : HomologyTrivialStabilizer p κ.range O ⊓ HomologyTrivialStabilizer p κ.range U ≤ (⊤ : Subgroup N).map (κ.comp N.subtype) := by
      rintro _ ⟨⟨⟨e, rfl⟩, -⟩, m⟩
      exact ⟨⟨e, m⟩, trivial, rfl⟩
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le le hk
  obtain rfl : k' = g n := funext fun y => Subtype.ext ((hk' y).trans (eg n y).symm)
  by_cases o : ψ = 1
  · exact fun c m => ⟨1, funext fun y => sub_eq_zero.2 (gl n c (mem_Zc_iff_continuous_cocycle.1 m).1 (by simpa [o] using (mem_Zc_iff_continuous_cocycle.1 m).2) y)⟩
  obtain ⟨l, F, s, l1, cF, F1, rfl⟩ := exists_factor_through_padic_line sa hψ hB
  obtain ⟨ϑ, cϑ, ϑ1⟩ := exists_padic_power_one_add_X (p := p) ()
  have c0 : constantCoeff.toMonoidHom.comp ϑ = 1 := MeasureValuedCocycles.continuous_hom_padicInt_ext_one _ _ ((continuous_constantCoeff _).comp cϑ) continuous_const (by simp [ϑ1])
  obtain ⟨σ, cσ, eσ⟩ := sg (ϑ.comp l) (cϑ.comp l1.1) fun y => DFunLike.congr_fun c0 (l y)
  choose α f1 f2 using exists_foxVector p2 hQ u
  have cc : constantCoeff.comp σ = constantCoeff := ringHom_ext_of_character ub ((continuous_constantCoeff _).comp cσ) (continuous_constantCoeff _) fun y =>
    ((congrArg constantCoeff (DFunLike.congr_fun eσ y)).trans (DFunLike.congr_fun c0 (l y))).trans (r1_c1 (exists_foxVector p2 hQ u) y).symm
  have pt : ∀ (e : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p]) (F : Pt p (Multiplicative ℤ_[p])), Continuous e → Continuous F → F (ofAdd 1) = 1 + e (X ()) → (e.comp σ).toMonoidHom.comp χ = F.comp l := fun e F a b c =>
    MonoidHom.ext fun y => (congrArg e (DFunLike.congr_fun eσ y)).trans (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (e.toMonoidHom.comp ϑ) F (a.comp cϑ) b (by simp [ϑ1, c])) (l y))
  have zk : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (e : SurfacePowerSeriesRing p h →+* R) n, ∀ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), c ∘ g n ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ) := fun e n c =>
    tt_ac (σ := .id _) (cg.comp (.prodMk_right n)) (map_mul (g n)) continuous_id fun y => congrArg e (gχ n y)
  have : IsDomain (MvPowerSeries Unit ℚ_[p]) := NoZeroDivisors.to_isDomain _
  obtain ⟨r, ρ, d, a, d0, ha, ca, nl⟩ := tr_rep (FractionRing (MvPowerSeries Unit ℚ_[p])) x (ContinuousTwistedCocycles (σ.toMonoidHom.comp χ)) (fun c m => (mem_Zc_iff_continuous_cocycle.1 m).1) g cg (zk σ) (fun y i => σ (α y i)) (fun c m y => f1 y _ σ cσ c m) fun n i j => by
    have := congrArg (coeff (.single j 1)) (f2 (g n (x i)))
    rw [gχ, u.2.2.2, add_sub_cancel_left, map_sum] at this
    refine (DFunLike.congr_fun cc _).trans ?_
    simpa [mvPowerSeries_coeff_single_one_mul, coeff_X, Finsupp.single_left_inj, eq_comm, -Fintype.sum_sum_type] using this
  obtain ⟨g', cg', eg'⟩ := r1_res κ cκ cr
  obtain ⟨τ, cτ, hτ⟩ := r1_tau (exists_foxVector p2 hQ u') u' g' cg'
  have kO : ∀ e y, κ e y ∈ O' ↔ y ∈ O' := fun e y => ⟨fun m => by simpa [eg'] using (g' e⁻¹ ⟨_, m⟩).2, fun m => eg' e ⟨y, m⟩ ▸ (g' e ⟨y, m⟩).2⟩
  replace hτ e (o : τ e = 1) : κ e ∈ HomologyTrivialStabilizer p κ.range O' := mem_nn_iff.2 ⟨⟨e, rfl⟩, kO e, fun l ho => funext fun y => by
    by_cases m : y ∈ O'
    · exact (congrArg l (eg' e ⟨y, m⟩).symm).trans (hτ e o (fun v => l v) (ho.1.comp continuous_subtype_val) (fun v w => ho.2.2 _ v.2 _ w.2) ⟨y, m⟩)
    · rw [Function.comp_apply, ho.2.1 y m, ho.2.1 _ (mt (kO e y).1 m)]⟩
  obtain ⟨t, ht⟩ := tr_alg _ rm p2 d0 ha ca (τ := τ.comp N.subtype) (cτ.comp continuous_subtype_val) j (by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨_, (nl _ (Fintype.card (Fin h ⊕ Fin h))).2 fun c z => funext fun y => MvPowerSeries.ext fun i => norm_eq_zero.1 ((SenTheoryCharts.norm_zC₂ _).symm.trans (norm_eq_zero.2 ?_))⟩
    refine .trans (by simp) (seriesVanishingAtTorsionPoints_holds p Unit Unit (fun _ => (fun d => d ∘ g w - d)^[Fintype.card (Fin h ⊕ Fin h)] c y) 1 (fun e ce ⟨q, hq⟩ => ?_) i)
    obtain ⟨F, a1, a2, -⟩ := exists_padicInt_character_apply_one_eq (hq ())
    have z' : e ∘ c ∈ ContinuousTwistedCocycles ((e.comp σ).toMonoidHom.comp χ) := mem_Zc_iff_continuous_cocycle.2 ⟨ce.comp (mem_Zc_iff_continuous_cocycle.1 z).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 z).2]⟩
    obtain ⟨q, hq⟩ := ev (F.comp l) (a1.comp_continuous l1.1) (fun b n => by simp [l1.2 b n]) (g w) ⟨_, ⟨_, map_derivedSeries_le_derivedSeries
      (((κ.comp N.subtype).comp (τ.comp N.subtype).ker.subtype).codRestrict _ fun v => hτ _ v.2) j ⟨w, m, rfl⟩, rfl⟩, eg w⟩ _ (pt e F ce a1.continuous a2 ▸ z')
    have := tr_bd x (fun b n o => funext fun y => by rw [f1 y _ _ (ce.comp cσ) b n]; simp [show ∀ i, b (x i) = 0 from congrFun o]) (zk _ w) z' hq
    rw [← comp_iterate_comp_sub] at this
    simpa using congrFun this y) n hn
  obtain ⟨e, ce, e1, -⟩ := exists_continuous_eval_hasSum (fun _ : Unit => F (ofAdd 1) - 1) fun _ => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ F1
  have e2 := pt e F ce cF (by simp [e1])
  rw [← e2, (cocycles_eq_g3Z_and_finrank p2 hQ u (ce.comp cσ) (e2 ▸ o)).1]
  refine fun c m => ⟨t, (tr_lin _ _ _).trans ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ m)⟩
  rintro _ ⟨c, m, rfl⟩
  refine (tr_lin _ _ _).symm.trans ((comp_iterate_comp_sub e _ t (σ ∘ c)).symm.trans ?_)
  rw [(nl n t).1 ht _ (mem_Zc_iff_continuous_cocycle.2 ⟨cσ.comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩)]
  exact funext fun _ => map_zero e
end ProPGrothendieck.VirtuallySolubleAction
