import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Dichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U O : Subgroup Q}
omit [TopologicalSpace Q] in
theorem restrictions_eq_range {ι : Type} {K : Subgroup (MulAut Q)} {σ : ι → U → U} (f : ι → MulAut Q) (h : ∀ k, k ∈ K ↔ ∃ i, f i = k) (e : ∀ i y, (σ i y).1 = f i y) : rs K U = Set.range σ :=
  Set.ext fun s => ⟨fun ⟨k, m, o⟩ => ((h k).1 m).imp fun i w => funext fun y => Subtype.ext (by rw [e, o, w]), by rintro ⟨i, rfl⟩; exact ⟨_, (h _).2 ⟨i, rfl⟩, e i⟩⟩
omit [TopologicalSpace Q] in
theorem derived_le_derived_of_le₂ {K K' : Subgroup (MulAut Q)} (h : K ≤ K') {d d' : ℕ} (l : d' ≤ d) : dr K d ≤ dr K' d' := by
  have a : ∀ d, dr K d ≤ dr K' d := fun d => by
    induction d with
    | zero => rwa [dr_zero, dr_zero]
    | succ d i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
  exact (a d).trans (Subgroup.map_mono (derivedSeries_antitone _ l))
theorem exists_open_subgroup_torsion_characters_iff_le_ker [IsTopologicalGroup Q] (m : ℕ) [NeZero m] (oU : IsOpen (U : Set Q)) (oO : IsOpen (O : Set Q)) (mem : ∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod m, IsZeroExtendedHom U f → f y = 0) :
    (∀ y : U, y ^ m ∈ O.subgroupOf U) ∧ (∀ a b : U, a * b * a⁻¹ * b⁻¹ ∈ O.subgroupOf U) ∧ ∀ ζ : Pt p U, ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ m = 1 ↔ O.subgroupOf U ≤ ζ.ker := by
  have k : ∀ y : U, (∀ t : U →* Multiplicative (ZMod m), t y = 1) → y.1 ∈ O := fun y t => (mem _).2 ⟨y.2, fun f s => t (.mk' (fun x => .ofAdd (f x)) fun u v => congrArg Multiplicative.ofAdd (s.2.2 _ u.2 _ v.2))⟩
  have pw : ∀ y : U, y ^ m ∈ O.subgroupOf U := fun y => k (y ^ m) fun t => by
    rw [map_pow, ← ofAdd_toAdd (t y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  refine ⟨pw, fun a b => k (a * b * a⁻¹ * b⁻¹) fun t => by simp, fun ζ => ⟨fun ⟨c, z⟩ y o => ?_, fun s => ⟨(IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, (oO.preimage continuous_subtype_val).preimage (continuous_const_mul y⁻¹), by simp, fun w n => by
    rw [← mul_inv_cancel_left y w, map_mul, show ζ (y⁻¹ * w) = 1 from s n, mul_one]⟩, MonoidHom.ext fun y => (map_pow ζ y m).symm.trans (s (pw y))⟩⟩⟩
  have : NeZero (m : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne m)⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
  let χ : ZMod m → ℂ_[p] := fun a => w ^ a.val
  have e : ∀ y, χ (Function.invFun χ (ζ y)) = ζ y := fun y => Function.invFun_eq ((hw.eq_pow_of_pow_eq_one (DFunLike.congr_fun z y)).elim fun i a => ⟨i, by simp only [χ, ZMod.val_natCast, Nat.mod_eq_of_lt a.1, a.2]⟩)
  obtain ⟨f, f1, f2⟩ := exists_extension_of_additive_on_open oU (fun y => Function.invFun χ (ζ y)) (IsLocallyConstant.comp c (Function.invFun χ)).continuous fun a b => ZMod.val_injective _ (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hw.pow_eq_one, pow_add]; exact (e _).trans ((map_mul ..).trans (congrArg₂ _ (e a).symm (e b).symm))))
  rw [MonoidHom.mem_ker, ← e, ← f2, ((mem y.1).1 o).2 f f1]
  simp [χ]
end
set_option maxHeartbeats 400000 in
theorem g8_holds (un : SpansStabiliseUniformly) (x8 : X8) (j8 : J8) : G8 := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 O hO mem a2 c
  have ke := deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9
  replace j8 := j8 p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7
  obtain ⟨O₁, d₁, c1, H⟩ := ev_and₂ (un p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1) (ev_and₂ a2 (trivialStepCharacterConstant_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1))
  obtain ⟨h, x, χu, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h9.1
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U h9.1 h9.1
  obtain ⟨J, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ h3 h4 h5 U _ x χu (U × U) u f2 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  generalize κ.range = G at *
  have ub := ub_of_uv hQ u
  have ex : ∀ ψ ω : Pt p U, Continuous ψ → Continuous ω → ψ * ω ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s := fun ψ ω cψ cω n v s c t => by
    replace k := (k ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).1 v s c t
    obtain ⟨i, hi⟩ : ∃ i, ψ (x i) * ω (x i) - 1 ≠ 0 := not_forall.1 fun q => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub (ψ * ω).ker (isClosed_eq (cψ.mul cω) continuous_const) fun i => sub_eq_zero.1 (q i)))
    obtain ⟨β, k⟩ : ∃ β, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ ω v c b ∧ b ∘ x = w) ↔ SurfaceGroupOuterActions.mu ((ψ * ω) ∘ x - 1) w = β := ⟨_, k⟩
    obtain i | i := i
    · exact ((k (Pi.single (.inr i) (β / (ψ (x (.inl i)) * ω (x (.inl i)) - 1)))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
    · exact ((k (Pi.single (.inl i) (-(β / (ψ (x (.inr i)) * ω (x (.inr i)) - 1))))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
  have cO : IsOpenCharacteristicSubgroup O := by
    have := exists_frattini_sublayer (p := p) x h9 (mem_closed_subgroup_of_generators_mem₄ ub) le_rfl
    rw [pow_one] at this
    obtain ⟨O', m, c, -⟩ := this
    rwa [show O = O' from Subgroup.ext fun y => (mem y).trans (m y).symm]
  obtain ⟨O₂, l2, d₂, e2, n, n0, c2, T, v, A, r, hr, hT, ct⟩ := c (O₁ ⊓ O) d₁ (cr_inf₂ c1 cO)
  obtain rfl : r = fun ψ => ψ.comp (Subgroup.inclusion hO) := funext hr
  obtain ⟨⟨O₃, d₃, c3, le⟩, t1, t2⟩ := H O₂ (l2.trans inf_le_left) d₂ e2 c2
  obtain ⟨P, mP, cP, -⟩ := exists_frattini_sublayer (p := p) x h9 (mem_closed_subgroup_of_generators_mem₄ ub) (Nat.one_le_iff_ne_zero.2 n0)
  have hP : P ≤ U := fun y m => ((mP y).1 m).1
  have l3 : O₂ ≤ O := l2.trans inf_le_right
  have c4 := cr_inf₂ (cr_inf₂ c3 c2) cP
  replace le := le (O₃ ⊓ O₂ ⊓ P) (inf_le_left.trans inf_le_left) (max d₃ d₂) (le_max_left ..) c4
  have kM := ((ke P hP cP.1).2 _ inf_le_right c4).1
  have lM : dr _ (max d₃ d₂) ≤ dr (HomologyTrivialStabilizer p G O₂) d₂ := derived_le_derived_of_le₂ ((ke O₂ (l3.trans hO) c2.1).2 (O₃ ⊓ O₂ ⊓ P) (inf_le_left.trans inf_le_right) c4).1 (le_max_right ..)
  have nM := (((ke P hP cP.1).2 _ inf_le_right c4).2.1 (max d₃ d₂)).1
  replace kM := (dr_le_self (max d₃ d₂)).trans kM
  obtain ⟨rU, -, rU'⟩ := ((ke U le_rfl h9.1).2 U le_rfl h9).2.2 _ ((dr_le_self d₂).trans ((ke U le_rfl h9.1).2 O₂ (l3.trans hO) c2).1)
  obtain ⟨rO, -, rO'⟩ := ((ke O hO cO.1).2 O le_rfl cO).2.2 _ ((dr_le_self d₂).trans ((ke O hO cO.1).2 O₂ l3 c2).1)
  obtain ⟨rP, -, rP'⟩ := ((ke P hP cP.1).2 P le_rfl cP).2.2 _ kM
  have kG : dr (HomologyTrivialStabilizer p G O₂) d₂ ≤ G := (dr_le_self _).trans inf_le_left
  generalize dr (HomologyTrivialStabilizer p G O₂) d₂ = K at *
  generalize dr (HomologyTrivialStabilizer p G (O₃ ⊓ O₂ ⊓ P)) (max d₃ d₂) = M at *
  have : (M.subgroupOf K).Normal := ⟨fun m o k => (Subgroup.mem_set_normalizer_iff.1 (nM (kG k.2)) _).1 o⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨o1, -, o3⟩ := exists_open_subgroup_torsion_characters_iff_le_ker (p := p) p h9.1 cO.1 mem
  obtain ⟨q1, q2, q3⟩ := exists_open_subgroup_torsion_characters_iff_le_ker (p := p) (p ^ n) h9.1 cP.1 mP
  have := f1.1
  have nm : ∀ {X : Subgroup Q} (l : X ≤ U), IsOpenCharacteristicSubgroup X → (X.subgroupOf U).Normal ∧ (X.subgroupOf U).FiniteIndex := fun {X} l c =>
    have : X.Normal := ⟨fun y m g => c.2 (MulAut.conj g) (show Continuous fun y => g * y * g⁻¹ by fun_prop) y m⟩
    have := (X.subgroupOf U).quotient_finite_of_isOpen (c.1.preimage continuous_subtype_val)
    ⟨inferInstance, Subgroup.finiteIndex_of_finite_quotient⟩
  obtain ⟨_, _⟩ := nm hP cP
  obtain ⟨I, _, _, e, ei, e1, e2⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) (P.subgroupOf U) q2
  have ec := fun η => (q3 (e η)).2 ((e1 _).1 ⟨η, rfl⟩)
  choose τ hτ using fun ψ : T => (e1 ψ).2 ((q3 _).1 ⟨(hT _ ψ.2).1, (hT _ ψ.2).2.1⟩)
  have cm : ∀ {X : Subgroup Q} (l : X ≤ U) (ζ : Pt p U), X.subgroupOf U ≤ ζ.ker ↔ ζ.comp (Subgroup.inclusion l) = 1 := fun {X} l ζ => ⟨fun o => MonoidHom.ext fun y => o y.2, fun o y m => by exact DFunLike.congr_fun o (⟨y.1, m⟩ : X)⟩
  have p1 : ∀ η, η ^ p = 1 ↔ (e η).comp (Subgroup.inclusion hO) = 1 := fun η => by rw [← cm, ← o3, and_iff_right (ec η).1, ← map_pow, map_eq_one_iff _ ei]
  have pw : ∀ η η', η ^ p = η' ^ p ↔ (e η).comp (Subgroup.inclusion hO) = (e η').comp (Subgroup.inclusion hO) := fun η η' => by
    obtain ⟨ζ, rfl⟩ : ∃ ζ, η = η' * ζ := ⟨η'⁻¹ * η, by simp⟩
    rw [mul_pow, mul_eq_left, p1, map_mul]
    exact ⟨fun o => by rw [MonoidHom.mul_comp, o, mul_one], fun o => MonoidHom.ext fun y => ((Group.isUnit _).map (e η')).mul_left_cancel ((DFunLike.congr_fun o y).trans (mul_one _).symm)⟩
  obtain ⟨-, ⟨_, -⟩, -, -, -, pb⟩ := boundedRingNoetherianFactorial_holds p _ f1
  have tr : ∀ {R : Pt p U → Prop} η, HoldsOffThinSet R → HoldsOffThinSet fun χ => R (χ * e η) := fun η ⟨φ, m, ⟨ψ, _, c, w⟩, s⟩ => ⟨_, pb U id (· * e η) _ (ec η).1 continuous_id (fun _ _ => rfl) φ m,
    ⟨ψ * e η⁻¹, trivial, c.mul (IsLocallyConstant.continuous (ec _).1), by rwa [Function.comp, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]⟩, fun χ _ c w => s _ trivial (c.mul (IsLocallyConstant.continuous (ec _).1)) w⟩
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩
  have t3 : HoldsOffThinSet fun χ : Pt p U => χ (x i0 ^ p ^ n) - χ 1 ≠ 0 := by
    obtain ⟨ev, c, w, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => p) fun _ => by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    refine ⟨_, sub_mem (character_apply_mem_boundedFunctions _) (character_apply_mem_boundedFunctions 1), ⟨ev.toMonoidHom.comp χu, trivial, c.comp u.2.2.1, ?_⟩, fun _ _ _ => id⟩
    have : (1 + p) ^ p ^ n ≠ 1 := (one_lt_pow₀ (by have := hp.out.pos; omega) (NeZero.ne _)).ne'
    simpa [u.2.2.2, w, sub_eq_zero] using (Nat.cast_injective (R := ℂ_[p])).ne this
  have t4 : HoldsOffThinSet (g8n (p := p) (rs K U)) := holdsOffThinSubset_mono (Th_and_of_isDomain t1 t2) fun ψ _ _ w S' S s y => not_r2_of_kw U (w.2 S' S s y) (w.1 S' S s.2.1.2.1 s)
  have t5 : HoldsOffThinSet fun χ : Pt p U => ∀ η ∈ Set.univ, g8n (rs K U) (χ * e η) := holdsOffThinSet_forall_finite (R := fun η χ => g8n (rs K U) (χ * e η)) Set.finite_univ fun η _ => tr (R := g8n (rs K U)) η t4
  have t6 : ∀ z : T × I × I, HoldsOffThinSet fun χ : Pt p U => z.2.2 ^ p = 1 → OnlyTrivialCommonConstituent (rs K U) (χ * e z.2.1) (χ * e z.2.1 * z.1 * e z.2.2) := fun z => by
    by_cases o : z.2.2 ^ p = 1
    · have := tr (R := fun χ => OnlyTrivialCommonConstituent (rs K U) χ (χ * z.1 * e z.2.2)) z.2.1 ((hT _ z.1.2).2.2.2.2.2 _ ((p1 _).1 o))
      exact holdsOffThinSubset_mono this fun _ _ _ w _ => w
    · exact Th_of_forall_continuous fun _ _ w => (o w).elim
  replace t6 := holdsOffThinSet_forall_finite (R := fun (z : T × I × I) (χ : Pt p U) => z.2.2 ^ p = 1 → OnlyTrivialCommonConstituent (rs K U) (χ * e z.2.1) (χ * e z.2.1 * z.1 * e z.2.2)) Set.finite_univ fun z _ => t6 z
  replace le := le I e fun η => (ec η).1
  have t7 := Th_and_of_isDomain ct t3
  replace t7 := Th_and_of_isDomain t7 le
  replace t5 := Th_and_of_isDomain t5 t6
  replace t7 := Th_and_of_isDomain t7 t5
  obtain ⟨χ, -, cχ, ⟨⟨s1, s2⟩, s3⟩, s4, s5⟩ := exists_point_of_holdsOffThinSubset t7
  rw [map_one, sub_ne_zero] at s2
  have y1 := q1 (x i0)
  have y2 : x i0 ^ p ^ n ∈ O.subgroupOf U := by rw [← Nat.succ_pred_eq_of_ne_zero n0, pow_succ, pow_mul]; exact o1 _
  have iv : ∀ k, k ∈ K ↔ ∃ i : K, (i⁻¹).1 = k := fun k => ⟨fun m => ⟨⟨k, m⟩⁻¹, by simp⟩, by rintro ⟨i, rfl⟩; exact (i⁻¹).2⟩
  have iw : ∀ k, k ∈ M ↔ ∃ i : M.subgroupOf K, (i⁻¹).1.1 = k := fun k => ⟨fun m => ⟨⟨⟨k, lM m⟩, m⟩⁻¹, by simp⟩, by rintro ⟨i, rfl⟩; exact (i⁻¹).2⟩
  let σ : K → U →* U := fun k => (rU k⁻¹).toMonoidHom
  let σP : M.subgroupOf K → P → P := fun k => rP ⟨(k⁻¹).1.1, (k⁻¹).2⟩
  have ci : ∀ {X : Subgroup Q} (l : X ≤ U), Continuous (Subgroup.inclusion l) := fun _ => continuous_subtype_val.subtype_mk _
  have : (Subgroup.inclusion hO).range.FiniteIndex := by rw [Subgroup.inclusion_range]; exact (nm hO cO).2
  have : (Subgroup.inclusion hP).range.FiniteIndex := by rw [Subgroup.inclusion_range]; exact (nm hP cP).2
  have ω1 : χ.comp (Subgroup.inclusion hP) ≠ 1 := fun o => s2 ((cm hP _).2 o y1)
  have r1 : rs K O = Set.range fun k : K => ⇑(rO k⁻¹) := restrictions_eq_range _ iv fun k => (rO' k⁻¹).2.1
  have r2 : rs M U = Set.range fun k : M.subgroupOf K => ⇑(σ k) := restrictions_eq_range _ iw fun k => (rU' k.1⁻¹).2.1
  have r3 : rs K U = Set.range fun k => ⇑(σ k) := restrictions_eq_range _ iv fun k => (rU' k⁻¹).2.1
  have r4 : rs M P = Set.range σP := restrictions_eq_range _ iw fun k => (rP' ⟨(k⁻¹).1.1, (k⁻¹).2⟩).2.1
  have nO : (Subgroup.inclusion hO).range.Normal := by rw [Subgroup.inclusion_range]; exact (nm hO cO).1
  have eO : ∀ k y, Subgroup.inclusion hO (rO k⁻¹ y) = σ k (Subgroup.inclusion hO y) := fun k y => Subtype.ext (((rO' k⁻¹).2.1 y).trans ((rU' k⁻¹).2.1 (Subgroup.inclusion hO y)).symm)
  have eP : ∀ k y, Subgroup.inclusion hP (σP k y) = σ k (Subgroup.inclusion hP y) := fun k y => Subtype.ext (((rP' ⟨(k⁻¹).1.1, (k⁻¹).2⟩).2.1 y).trans ((rU' k.1⁻¹).2.1 (Subgroup.inclusion hP y)).symm)
  have fP : ∀ k, ∀ u ∈ ContinuousTwistedCocycles (1 : Pt p P), u ∘ σP k = u := fun k u m => funext fun y => cocycle_one_apply_eq_of_mem_nn cP.1 (k := (k⁻¹).1.1) (kM (k⁻¹).2) m y (σP k y) ((rP' ⟨(k⁻¹).1.1, (k⁻¹).2⟩).2.1 y)
  have σ1 : ∀ y, σ 1 y = y := fun y => by simp [σ]
  have σm : ∀ k k' y, σ (k * k') y = σ k' (σ k y) := fun k k' y => by simp [σ]
  have cσ : ∀ k, Continuous (σ k) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (σ k y) = ψ y := fun k => ⟨(rU' k⁻¹).1, (rU' k⁻¹).2.2⟩
  clear_value σ σP
  have oO : ∀ η, (χ * e η).comp (Subgroup.inclusion hO) ≠ 1 := fun η o => s2 (by
    have := (cm hO _).2 o y2
    rwa [MonoidHom.mem_ker, MonoidHom.mul_apply, show e η (x i0 ^ p ^ n) = 1 from (q3 _).1 (ec η) y1, mul_one] at this)
  have fd : ∀ ψ : Pt p U, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := i1_fd (x ∘ finSumFinEquiv.symm) (by rw [finSumFinEquiv.symm.surjective.range_comp]; exact ub.2.2.2.2.2)
  have sh : ∀ c ∈ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion hP)), ∃ b : I → U → ℂ_[p], (∀ η, b η ∈ ContinuousTwistedCocycles (χ * e η)) ∧ ∃ a, ∀ y, c y = ∑ η, b η (Subgroup.inclusion hP y) + a * (χ.comp (Subgroup.inclusion hP) y - 1) := fun c m => by
    obtain ⟨f, s, r, t⟩ := sh_holds U ℂ_[p] (P.subgroupOf U) I χ e (Units.mk0 _ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)) (cP.1.preimage continuous_subtype_val) cχ rfl Subgroup.FiniteIndex.index_ne_zero
      (fun η => (e1 _).1 ⟨η, rfl⟩) e2 (fun y => c ⟨y, y.2⟩) (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun v w => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨v, v.2⟩ ⟨w, w.2⟩⟩)
    exact ⟨f, s, r, fun y => t ⟨Subgroup.inclusion hP y, y.2⟩⟩
  rw [r1] at s1
  rw [r2] at s3
  refine (g8_core x8 (ci hO) (ci hP) nO (M.subgroupOf K) (σO := fun k => rO k⁻¹) σ1 σm cσ eO eP fP ei (fun η => ⟨IsLocallyConstant.continuous (ec η).1, (cm hP _).1 ((q3 _).1 (ec η))⟩)
    (fun η => ⟨n, ei (by rw [map_pow, (ec η).2, map_one])⟩) cχ (θ := fun η => χ * e η) (fun _ => rfl) pw oO fd ex rfl ω1 sh (τ := τ) (v := fun i => v i) (A := fun i => A i) r3
    (fun i => ?_) (fun i => ?_) (fun i j o => ?_) (fun η => s4 η trivial) (fun i η η' o => ?_) s3 fun L o => ?_).elim fun z1 z2 => ?_
  · rw [hτ]; exact (hT _ i.2).2.2.1
  · rw [hτ]; exact (hT _ i.2).2.2.2.1
  · rw [hτ, hτ]; exact (hT _ i.2).2.2.2.2.1 _ j.2 fun w => o (Subtype.ext w)
  · have := s5 (i, η, η' / (τ i * η)) trivial (by rw [div_pow, o, div_self'])
    rwa [← hτ, mul_assoc, mul_assoc, ← map_mul, ← map_mul, show η * (τ i * (η' / (τ i * η))) = η' by rw [← mul_assoc, mul_comm η, mul_div_cancel]] at this
  · refine (s1 L fun ζ m w => ?_).imp (fun s η => s _ (ec η).1 (ec η).2) fun s η => s _ (ec η).1 (ec η).2
    obtain ⟨η, rfl⟩ := (e1 ζ).2 ((q3 _).1 ⟨m, w⟩)
    refine ⟨(o η).1, fun ψ s => ?_⟩
    have := (o η).2 ⟨ψ, s⟩
    rwa [hτ, ← MonoidHom.mul_comp] at this
  · rw [← r4] at z2
    exact ⟨P, hP, cP, j8 P h8 cP M kM _ _ (cχ.comp (ci hP)) ω1 z1 z2⟩
theorem g8_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : X8 → J8 → G8 := g8_holds h.2.1
end ProPGrothendieck.VirtuallySolubleAction
