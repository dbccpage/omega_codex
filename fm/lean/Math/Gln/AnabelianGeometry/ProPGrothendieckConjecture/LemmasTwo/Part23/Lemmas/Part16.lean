import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.EigenvaluesFromCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem j5_of (og : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (a b : ℂ_[p]), IsPrimitiveRoot a (p ^ (k + 1)) → IsPrimitiveRoot b (p ^ (k + 1)) → ∃ σ : padicAbsGaloisGroup p, σ • a = b) 
    (tq : Z.A0 fun p _ _ n _ _ P _ _ _ _ _ _ _ _ _ _ => n = 0 → ∀ (O : OpenSubgroup P) (ψ : O.toSubgroup →* ℂ_[p]) x y, IsLocallyConstant ψ → (∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l → l x = l y) → ψ x = ψ y) (mq : CutOutDescentToPadics) : J5 := by
  classical
  rintro p hp g₀ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hy rfl mw ι α O ψ m N d Γ _ _ _ f π g δ hα lc hN pd pn iq fc po pe fs hg fδ πδ
  have hJ y : y ∈ ⋃₀ CuspGroups₄ X.S ↔ y = 1 := by simp [CuspGroups₄]
  have qj {e x y} : G.ActionSendsTo X e x y ↔ y = α e x := ⟨fun h => X.inj (h.trans (hα e x).symm), fun h => h ▸ hα e x⟩
  have qd e : Continuous (α e) ∧ ∀ y, α e y ∈ ⋃₀ CuspGroups₄ X.S ↔ y ∈ ⋃₀ CuspGroups₄ X.S :=
    ⟨(X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 (((X.j.continuous.const_mul e).mul_const e⁻¹).congr fun x => (hα e x).symm), fun y => by rw [hJ, hJ, map_eq_one_iff _ (α e).injective]⟩
  have im : ∀ {θ : ℂ_[p]}, IsPrimitiveRoot θ (p ^ (m + 1)) → ∀ y, ∃ i : ℕ, ψ y = θ ^ i := fun h y => (h.eq_pow_of_pow_eq_one (DFunLike.congr_fun pn y)).imp fun _ o => o.2.symm
  have S : j2S O.toSubgroup N ψ d (ψ d) (p ^ (m + 1)) := ⟨hN ▸ Subgroup.map_subtype_le _, hN ▸ O.isOpen.isOpenMap_subtype_val _ (lc.isOpen_fiber 1), pd, Nat.one_lt_pow m.succ_ne_zero hp.1.one_lt, rfl, fun y => hN ▸ Subgroup.mem_map_iff_mem Subtype.val_injective, im pd⟩
  obtain ⟨Θ, c, hΘ, hc, cψ⟩ := CurveTowers.A.exists_action_openSubgroup_preserving_character (⋃₀ CuspGroups₄ X.S) O ψ
  have cc a : Continuous (c a) := continuous_induced_rng.2 ((((hΘ _).1 a.2).1.1.comp continuous_subtype_val).congr fun y => (hc a y).symm)
  obtain ⟨H, η, -, -, hH, hη, -⟩ := character_part_of_additive_maps_on_ker ψ {x | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} c cc cψ (fun a x m => show (c a x.1).1 ∈ ⋃₀ CuspGroups₄ X.S from hc a x.1 ▸ (((hΘ _).1 a.2).1.2 _).2 m) (.refl _ _) _ d (inv_mul_cancel₀ S.t0) (im pd.inv)
  replace hΘ : ∀ e, e ∈ Θ.comap α ↔ ∀ x : O, ∃ y : O, G.ActionSendsTo X e x y ∧ ψ y = ψ x := fun e => (hΘ _).trans (by simp only [qj]; exact and_iff_right (qd e))
  replace hη : ∀ (e : Θ.comap α) (l : H) (x y : ψ.ker), G.ActionSendsTo X e x.1 y.1 → (η.comp (α.subgroupComap Θ) e l).1 y = l.1 x := fun e l x y j => hη _ l x y (Subtype.ext ((qj.1 j).trans (hc (α.subgroupComap Θ e) _).symm))
  replace mw := mw O ψ _ H _ lc hΘ hH hη
  generalize η.comp (α.subgroupComap Θ) = η at hη mw
  generalize Θ.comap α = Θ at *
  have kp : ∀ e ∈ Θ, ∀ y : O.toSubgroup, ∃ h, ψ ⟨α e y, h⟩ = ψ y := fun e a y => let ⟨z, u, v⟩ := (hΘ e).1 a y; ⟨qj.1 u ▸ z.2, (congrArg ψ (Subtype.ext (qj.1 u).symm)).trans v⟩
  have kN : ∀ e ∈ Θ, ∀ x, α e x ∈ N ↔ x ∈ N := fun e a x => have t := fun e a x (o : x ∈ N) => (S.ke ⟨_, _⟩).2 ((kp e a ⟨x, S.le o⟩).2.trans ((S.ke _).1 o)); ⟨fun o => by simpa using t _ (inv_mem a) _ o, t e a x⟩
  have cj : ∀ v : P → ℂ_[p], IsZeroExtendedHom N v → ∀ u ∈ N, ∀ x, v (u * x * u⁻¹) = v x := fun v h u a x => (em (x ∈ N)).elim (fun o => by
    have := h.2.2 _ (mul_mem (mul_mem a o) (inv_mem a)) _ a
    rw [inv_mul_cancel_right, h.2.2 u a x o] at this; linear_combination -this) fun o => (h.2.1 _ (mt (S.nm' (S.le a)).1 o)).trans (h.2.1 x o).symm
  have cw : ∀ v : P → ℂ_[p], IsZeroExtendedHom N v → ∀ y z : O.toSubgroup, ψ y = ψ z → ∀ x, v (y * x * y.1⁻¹) = v (z * x * z.1⁻¹) := fun v h y z e x => by
    simpa [mul_assoc] using cj v h _ ((S.ke (y * z⁻¹)).2 (by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one])) (z * x * z.1⁻¹)
  obtain ⟨A, hA⟩ : ∃ A : Submodule ℂ_[p] (P → ℂ_[p]), ∀ v, v ∈ A ↔ IsZeroExtendedHom N v ∧ ∀ x, ∑ i ∈ Finset.range p, v ((d.1 ^ p ^ m) ^ i * x * ((d.1 ^ p ^ m) ^ i)⁻¹) = 0 :=
    ⟨formEigenspace N 1 1 ⊓ LinearMap.ker (∑ i ∈ Finset.range p, LinearMap.funLeft _ _ fun x => (d.1 ^ p ^ m) ^ i * x * ((d.1 ^ p ^ m) ^ i)⁻¹), fun v => and_congr (and_iff_left (by simp)) (by simp [funext_iff])⟩
  obtain ⟨ω, hω⟩ : ∃ ω : Θ →* End ℂ_[p] A, ∀ e v, (ω e v).1 = v.1 ∘ α e⁻¹ := ⟨⟨⟨fun e => (LinearMap.funLeft _ _ (α e⁻¹)).restrict fun v a => have b := (hA v).1 a; (hA _).2 ⟨SO.C.isForm_comp_of_isOpenInvariant b.1 (qd _).1 ⟨S.op, kN _ (inv_mem e.2)⟩, fun x =>
    .trans (Finset.sum_congr rfl fun i _ => (congrArg v (by simp)).trans (cw v b.1 _ _ (kp _ (inv_mem e.2) ((d ^ p ^ m) ^ i)).2 _)) (b.2 (α e⁻¹ x))⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  let φ : Γ →* Θ := f.codRestrict Θ fun γ => (hΘ _).2 fun x => ⟨⟨_, (fs γ x).1⟩, qj.2 rfl, (fs γ x).2⟩
  have dp : ∀ (i : ℕ) (v : A) x, ((ω (φ δ⁻¹) ^ i) v).1 x = v.1 (d ^ i * x * (d.1 ^ i)⁻¹) := fun i v x => by rw [← map_pow, hω]; exact congrArg v.1 (X.inj (by rw [hα]; simp [φ, fδ]))
  have eg : ∀ v : A, v ∈ (ω (φ δ⁻¹)).eigenspace (ψ d) ↔ v.1 ∈ formEigenspace N d.1 (ψ d) := fun v => End.mem_eigenspace_iff.trans (Subtype.ext_iff.trans (funext_iff.trans (.trans (forall_congr' fun x => by
    rw [← pow_one (ω _), dp, pow_one]; rfl) (and_iff_right ((hA _).1 v.2).1).symm)))
  have pp : IsPrimitiveRoot (ψ d ^ p ^ m) p := pd.pow (NeZero.pos _) (pow_succ ..)
  obtain ⟨e, he⟩ : ∃ e : (ω (φ δ⁻¹)).eigenspace (ψ d) ≃ₗ[ℂ_[p]] H, ∀ v y, (e v).1 y = v.1.1 y.1.1 := ⟨.ofBijective (((LinearMap.funLeft _ _ fun y : ψ.ker => y.1.1) ∘ₗ A.subtype ∘ₗ Submodule.subtype _).codRestrict H fun v => have b := (eg _).1 v.2
    (hH _).2 ⟨⟨b.1.1.comp (continuous_subtype_val.comp continuous_subtype_val), fun x y => b.1.2.2 _ ((S.ke _).2 x.2) _ ((S.ke _).2 y.2), fun x m => by simpa [(hJ _).1 m] using b.1.2.2 1 (one_mem _) 1 (one_mem _)⟩,
      fun y x => (S.im y).elim fun i o => (cw _ b.1 y (d ^ i) (o.trans (map_pow ..).symm) _).trans (o ▸ formEigenspace_apply_conj_pow b i _)⟩) ⟨(injective_iff_map_eq_zero _).2 fun v o => Subtype.ext (Subtype.ext (funext fun x => (em (x ∈ N)).elim
      (fun m => congrFun (congrArg Subtype.val o) ⟨⟨x, S.le m⟩, (S.ke _).1 m⟩) (((hA _).1 v.1.2).1.2.1 x))), fun l => by
    have b := (hH _).1 l.2
    obtain ⟨v, v1, v2⟩ := IR.exists_extension_of_additive_on_open S.op (fun x : N => l.1 ⟨⟨x, S.le x.2⟩, (S.ke _).1 x.2⟩) (b.1.1.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)) fun x y => b.1.2.1 ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩
    have w : v ∈ formEigenspace N d.1 (ψ d) := ⟨v1, fun x => (em (x ∈ N)).elim (fun o => (v2 ⟨_, S.nm d.2 o⟩).trans ((b.2 d ⟨⟨x, S.le o⟩, (S.ke _).1 o⟩).trans (congrArg _ (v2 ⟨x, o⟩).symm))) fun o => by rw [v1.2.1 x o, v1.2.1 _ (mt (S.nm' d.2).1 o), mul_zero]⟩
    exact ⟨⟨⟨v, (hA v).2 ⟨v1, fun x => by simp only [← pow_mul, formEigenspace_apply_conj_pow w]; simp only [pow_mul, ← Finset.sum_mul, pp.geom_sum_eq_zero hp.1.one_lt, zero_mul]⟩⟩, (eg _).2 w⟩, Subtype.ext (funext fun y => v2 ⟨_, (S.ke _).2 y.2⟩)⟩⟩, fun _ _ => rfl⟩
  have ee : ∀ (t : Θ) x, ((e.symm.conjAlgEquiv ℂ_[p]) (η t) x).1 = ω t x := fun t x => Subtype.ext (funext fun y => (em (y ∈ N)).elim (fun o => (he _ ⟨⟨y, S.le o⟩, (S.ke _).1 o⟩).symm.trans (by
    have u := (kN _ (inv_mem t.2) y).2 o
    rw [hω]; exact .trans (congrArg (fun l : H => l.1 _) (e.apply_symm_apply _)) ((hη t (e x) ⟨⟨_, S.le u⟩, (S.ke _).1 u⟩ _ (qj.2 (by simp))).trans (he x _)))) fun o => (((hA _).1 (Subtype.prop _)).1.2.1 y o).trans (((hA _).1 (ω t x).2).1.2.1 y o).symm)
  have z0 : ∑ i ∈ Finset.range p, (ω (φ δ⁻¹) ^ p ^ m) ^ i = 0 := LinearMap.ext fun v => Subtype.ext (funext fun x => show _ = (0 : ℂ_[p]) by
    simpa only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, ← pow_mul, dp] using ((hA _).1 v.2).2 x)
  have sp : ⨆ μ : {μ : ℂ_[p] // IsPrimitiveRoot μ (p ^ (m + 1))}, (ω (φ δ⁻¹)).eigenspace μ = ⊤ := top_unique (le_trans (fun v _ => by
    rw [← cyclotomic_eq_prod_X_sub_primitiveRoots pd, cyclotomic_prime_pow_eq_geom_sum hp.1]; simpa using LinearMap.congr_fun z0 v) ((ker_aeval_prod_le_iSup_eigenspace _ (primitiveRoots (p ^ (m + 1)) _)).trans (iSup₂_le fun μ o => le_iSup_of_le ⟨μ, isPrimitiveRoot_of_mem_primitiveRoots o⟩ le_rfl)))
  have hR : ∀ μ, IsPrimitiveRoot μ (p ^ (m + 1)) → ∃ (τ : ℂ_[p] ≃+* ℂ_[p]) (R : A ≃+ A), Continuous τ ∧ Continuous τ.symm ∧ τ (ψ d) = μ ∧ (∀ a x, R (a • x) = τ a • R x) ∧ ∀ γ x, R (ω γ x) = ω γ (R x) := fun μ o => by
    obtain ⟨σ, s⟩ := og p m _ μ pd o
    let F := fun (σ : padicAbsGaloisGroup p) (v : A) => show A from have b := (hA _).1 v.2; ⟨galoisExtendCompletion σ ∘ v.1, (hA _).2 ⟨⟨(galoisExtendCompletion_continuous σ).comp b.1.1, fun y u => by simp [b.1.2.1 y u], fun y u z w => by simp [b.1.2.2 y u z w]⟩, fun x => (map_sum ..).symm.trans (by rw [b.2, map_zero])⟩⟩
    exact ⟨⟨MulAction.toPerm σ, map_mul (galoisExtendCompletion σ), map_add (galoisExtendCompletion σ)⟩, ⟨⟨F σ, F σ⁻¹, fun v => Subtype.ext (funext fun x => inv_smul_smul σ _), fun v => Subtype.ext (funext fun x => smul_inv_smul σ _)⟩, fun _ _ => Subtype.ext (funext fun x => map_add (galoisExtendCompletion σ) ..)⟩,
      galoisExtendCompletion_continuous σ, galoisExtendCompletion_continuous σ⁻¹, s, fun _ _ => Subtype.ext (funext fun x => map_mul (galoisExtendCompletion σ) ..), fun γ x => Subtype.ext ((congrArg (_ ∘ ·) (hω γ x)).trans (hω γ (F σ x)).symm)⟩
  obtain ⟨R, hP⟩ : ∃ R : NewForms₂ p N (d.1 ^ p ^ m) →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] A, ∀ v y, (R v).1 y = algebraMap _ _ (v.1 y) := ⟨⟨⟨fun v => have a := mem_newForms_iff.1 v.2; ⟨fun y => algebraMap _ _ (v.1 y), (hA _).2 ⟨⟨(continuous_algebraMap _ _).comp (a.ho S.op).1,
    fun y u => by simp [a.2.1 y u], fun y u z w => by simp [a.2.2.1 y u z w]⟩, fun x => (map_sum ..).symm.trans (by rw [a.2.2.2, map_zero])⟩⟩, fun _ _ => Subtype.ext (funext fun _ => map_add ..)⟩, fun _ _ => Subtype.ext (funext fun _ => map_mul ..)⟩, fun _ _ => rfl⟩
  by_cases h0 : H = ⊥
  · have : Subsingleton (NewForms₂ p N (d.1 ^ p ^ m)) := subsingleton_of_forall_eq 0 fun v => Subtype.ext (funext fun y => by
      have : R v = 0 := (sp.ge.trans (iSup_le fun μ x o => let ⟨τ, T, _, _, a, b, c⟩ := hR _ μ.2; T.symm.map_eq_zero_iff.1 (congrArg Subtype.val (e.map_eq_zero_iff.1 (Subtype.ext (h0.le (e ⟨T.symm x, End.mem_eigenspace_iff.2 (T.injective (by
        rw [c, b, a, T.apply_symm_apply, End.mem_eigenspace_iff.1 o]))⟩).2))))) : _ ≤ ⊥) trivial
      simpa [this] using (hP v y).symm)
    exact isCutOutOfCurves_of_subsingleton π g
  obtain ⟨T₀, gn⟩ := G.k1_fg X.S S.op
  have ds : ∀ (v : P → ℂ_[p]) (W : AddSubgroup ℂ_[p]), IsZeroExtendedHom N v → IsClosed (W : Set ℂ_[p]) → (∀ t ∈ T₀, v t ∈ W) → ∀ y, v y ∈ W := fun v W a b c y => (em (y ∈ N)).elim (fun o => gn (W.toSubgroup.comap (.mk' (fun x : N => Multiplicative.ofAdd (v x)) fun x y => a.2.2 _ x.2 _ y.2))
    (by exact b.preimage (a.1.comp continuous_subtype_val)) c ⟨y, o⟩) fun o => a.2.1 y o ▸ W.zero_mem
  have : FiniteDimensional ℂ_[p] A := .of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] fun t : T₀ => t.1.1) ∘ₗ A.subtype) ((injective_iff_map_eq_zero _).2 fun v o => Subtype.ext (funext (ds _ ⊥ ((hA _).1 v.2).1 isClosed_singleton fun t a => (congrFun o ⟨t, a⟩ :))))
  have := e.finiteDimensional
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  have fd : valuesSpanFinite p N := fun v a => have := FiniteDimensional.span_of_finite ℚ_[p] (T₀.finite_toSet.image fun t : N => v t); ⟨_, this, ds v (Submodule.span ℚ_[p] ((fun t : N => v t) '' T₀)).toAddSubgroup a (Submodule.closed_of_finiteDimensional _) fun t b => Submodule.subset_span ⟨t, b, rfl⟩⟩
  have si : ∀ W : Submodule ℂ_[p] H, (∀ t, ∀ x ∈ W, η t x ∈ W) → W = ⊥ ∨ W = ⊤ := fun W w => by
    have up : ∀ l : H, ∃ c ∈ IR.ContinuousTwistedCocycles ψ, ∀ y : ψ.ker, c y = l.1 y := e.surjective.forall.2 fun v => ⟨_, cocycleOfForm_mem_cocycles S ((eg _).1 v.2), fun y => (restrictExtendByZero_of_mem S.le _ ((S.ke _).2 y.2)).symm.trans ((congrFun (restrictExtendByZero_cocycleOfForm S ((eg _).1 v.2)) _).trans (he v y).symm)⟩
    have b0 : ∀ c ∈ IR.TwistedCoboundaries ψ, ∀ y : ψ.ker, c y = 0 := fun c a y => (restrictExtendByZero_of_mem S.le _ ((S.ke _).2 y.2)).symm.trans (congrFun ((j2_ker S (IR.twistedCoboundaries_le_cocycles lc.continuous a)).2 a) _)
    refine (iq (IR.ContinuousTwistedCocycles ψ ⊓ (W.map H.subtype).comap (LinearMap.funLeft _ _ Subtype.val)) (fun c a => ⟨IR.twistedCoboundaries_le_cocycles lc.continuous a, 0, W.zero_mem, funext fun y => (b0 c a y).symm⟩) inf_le_left ?_).imp
      (fun o => eq_bot_iff.2 fun l a => let ⟨c, u, v⟩ := up l; Subtype.ext (funext fun y => (v y).symm.trans (b0 c (o.le ⟨u, l, a, funext fun y => (v y).symm⟩) y)))
      fun o => eq_top_iff.2 fun l _ => let ⟨c, u, v⟩ := up l; let ⟨_, _, a, b⟩ := o.ge u; Set.mem_of_eq_of_mem (Subtype.ext (funext fun y => (v y).symm.trans (congrFun b y).symm)) a
    rintro k ⟨⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, a⟩, b⟩ c ⟨u, l, v, q⟩
    have kψ := fun x => tq p _ _ K Ω P E X p2 hy rfl O ψ _ x lc fun l o => b l o x
    have s : t ∈ Θ := (hΘ t).2 fun x => ⟨k x, qj.2 (a x), kψ x⟩
    exact ⟨mem_cocycles_iff_continuous_and_map_mul.2 ⟨(mem_cocycles_iff_continuous_and_map_mul.1 u).1.comp (continuous_induced_rng.2 (((qd t).1.comp continuous_subtype_val).congr fun y => (a y).symm)), fun x y => by
      rw [comp_apply, show k (x * y) = k x * k y from Subtype.ext (by simp [a]), (mem_cocycles_iff_continuous_and_map_mul.1 u).2, kψ]; rfl⟩, _, w (⟨t, s⟩ : Θ)⁻¹ l v, funext fun y => (hη (⟨t, s⟩ : Θ)⁻¹ l ⟨k y, (kψ y).trans y.2⟩ y (qj.2 (by simp [a]))).trans (congrFun q ⟨k y, (kψ y).trans y.2⟩)⟩
  obtain ⟨Δ, _, _, _, _, F, f1, f2, mt⟩ := mw h0 (top_unique fun u _ => VirtuallySolubleAction.burnside_mem_subalgebra_of_irreducible (Algebra.adjoin ℂ_[p] (Set.range η)) (fun W w => si W fun t => w _ (Algebra.subset_adjoin ⟨t, rfl⟩)) u)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  refine j5_b mq ι (ϖ := fun t => ⇑(X.π t.1)) (φ := φ) (F := F) (ω := ω) (η := η) (δ := δ) (m := m) e R (fc.subtype_mk _) f1 f2 po pe πδ pd sp hR ee z0 si (Subfield.closure_le.2 (by rintro _ ⟨y, rfl⟩; exact (S.im y).elim fun i o => o ▸ pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i)) mt
    (fun n v li => Fintype.linearIndependent_iff.2 fun a e i => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun u => Fintype.linearIndependent_iff.1 li (fun i => u (a i)) (Subtype.ext (funext fun y => ?_)) i) (fun γ v => Subtype.ext (funext fun y => ?_)) fun v => ?_
  · have := congrArg (fun l : A => u (l.1 y)) e
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hP, smul_eq_mul, map_sum, mul_comm (a _), ← Algebra.smul_def, map_smul] at this ⊢
    simpa [mul_comm] using this
  · refine (hP _ y).trans (.trans ?_ ((congrFun (hω _ _) y).trans (hP v _)).symm)
    rw [← hg γ v]; simp [φ]
  · have b := (hA _).1 v.2
    obtain ⟨n, c, w, q⟩ := exists_eq_sum_linearForm_smul fd b.1
    refine Set.mem_of_eq_of_mem (Subtype.ext (funext fun y => (q y).trans ?_)) (sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨⟨fun x => w i (v.1 x), have t := additive_form_comp_linearForm fd (w i) b.1
      mem_newForms_iff.2 ⟨t.1.continuousOn, t.2.1, t.2.2, fun x => (map_sum ..).symm.trans (by rw [b.2, map_zero])⟩⟩, rfl⟩))
    simp [hP, Algebra.smul_def, mul_comm]
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
