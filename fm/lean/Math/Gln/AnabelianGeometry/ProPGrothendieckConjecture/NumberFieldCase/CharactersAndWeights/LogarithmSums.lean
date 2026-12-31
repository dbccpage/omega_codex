import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.UnitLogarithmRelations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part14

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.KummerCharacters₂.E Module
open scoped Pointwise
theorem exists_galois_extension_restriction_ker_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] (V : Subgroup (Ω ≃ₐ[K] Ω)) [V.Normal] (o : IsOpen (V : Set (Ω ≃ₐ[K] Ω))) : ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
    (_ : FiniteDimensional K F) (_ : IsGalois K F) (e : F →+* Ω) (ϱ : (Ω ≃ₐ[K] Ω) →* (F ≃ₐ[K] F)), (∀ g x, e (ϱ g x) = g (e x)) ∧ Function.Surjective ϱ ∧ ϱ.ker = V := by
  let F := IntermediateField.fixedField V
  have h : F.fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen o⟩
  have : IsGalois K F := (InfiniteGalois.normal_iff_isGalois F).1 (by rw [h]; infer_instance)
  exact ⟨F, _, _, (InfiniteGalois.isOpen_iff_finite F).1 (by rw [h]; exact o), this, algebraMap F Ω, AlgEquiv.restrictNormalHom F, fun g x => AlgEquiv.restrictNormal_commutes g F x,
    AlgEquiv.restrictNormalHom_surjective Ω, (IntermediateField.restrictNormalHom_ker F).trans h⟩
section
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι] [Fintype X]
def weightedSumLinearMap (w : ι → X → ℂ_[p]) : (ι → X → ℂ_[p]) →ₗ[ℂ_[p]] X → ℂ_[p] where
  toFun c y := ∑ i, c i y * w i y
  map_add' _ _ := funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by simp [mul_assoc, Finset.mul_sum]
theorem mem_baseChange_top (v : X → ℂ_[p]) : v ∈ bc ⊤ := by
  classical
  rw [pi_eq_sum_univ v]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => if y = j then 1 else 0, trivial, funext fun j => by simp [apply_ite (Rat.cast : ℚ → ℂ_[p])]⟩)
omit [Fintype X] in
theorem baseChange_le_comap_of_stable {G : Type} [Group G] {ρ : G →* Equiv.Perm X} {S : Set G} {A} (h : IsStableUnderSet ρ S A) {g} (m : g ∈ S) : bc A ≤ (bc A).comap (ac ℂ_[p] ρ g) :=
  Submodule.span_le.2 (by rintro _ ⟨a, n, rfl⟩; exact Submodule.subset_span ⟨_, h g m ⟨a, n, rfl⟩, rfl⟩)
theorem finrank_sub_fx_le_finrank_map {G : Type} [Group G] (ρ : G →* Equiv.Perm X) (c : G) (T : Submodule ℚ (X → ℚ)) : finrank ℚ T - fx ρ {c} T ≤ finrank ℚ (T.map (1 - ac ℚ ρ c)) := by
  have := ((1 - ac ℚ ρ c).domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← T.finrank_map_subtype_eq] at this
  have h : finrank ℚ (((1 - ac ℚ ρ c).domRestrict T).ker.map T.subtype) ≤ fx ρ {c} T := Submodule.finrank_mono (by
    rintro _ ⟨v, m, rfl⟩
    exact ⟨v.2, by simpa using (sub_eq_zero.1 m).symm⟩)
  omega
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
theorem cr_eq_neg_one_of_Cj {c : RatGaloisGroup Ω} (h : IsComplexConjugationMap c) (r : ℕ) : cr p r c = -1 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨z, hz⟩ := (hasEnoughRootsOfUnity_prime_pow p ℚ Ω (r + 1)).prim
  have hp : p ^ (r + 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖e z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz.pow_eq_one, map_one]) hp
  have h2 : c z * z = 1 := e.injective (by rw [map_mul, he, map_one, Complex.conj_mul', h1]; simp)
  rw [galois_rootOfUnity_eq_pow_cyclotomicChar p ℚ Ω c _ z hz.pow_eq_one, ← pow_succ, hz.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff] at h2
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  exact Units.ext (eq_neg_of_add_eq_zero_left h2)
omit [IsAlgClosure ℚ Ω] in
theorem isOpen_ker_cyclotomic_reduction (r : ℕ) : IsOpen ((cr p (Ω := Ω) r).ker : Set (RatGaloisGroup Ω)) := by
  convert (isOpen_discrete {1}).preimage ((continuous_toZModPow₃ (r + 1)).comp (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Ω)))
  exact Set.ext fun g => Units.ext_iff
variable (p2 : p ≠ 2) {κ : Ω → RatGaloisGroup Ω → ℤ_[p]} (k : Km κ) (Φ : Fr p Ω) {ρ : RatGaloisGroup Ω →* Equiv.Perm X} (ε : ι → X → (𝓞 Ω)ˣ) (c : ι → X → ℂ_[p]) (s : RatGaloisGroup Ω → ℂ_[p])
  (h : ∀ g, ∃ π : ι ≃ ι, ∀ i y, ((ε (π i) (ρ g y) : 𝓞 Ω) : Ω) = g (ε i y : 𝓞 Ω) ∧ c i y = s g * c (π i) (ρ g y))
include p2 k h
theorem weightedSumLinearMap_kummer_mem_baseChange {A} (a : IsStableUnderSet ρ Φ.D A) (m : weightedSumLinearMap (fun i y => Φ.lg (Φ.τ (ε i y : 𝓞 Ω))) c ∈ bc A) (g : RatGaloisGroup Ω) (n : g ∈ Φ.D) (x : cy p ℚ Ω g = 1)
    (e : ∀ i y, g ((ε i y : 𝓞 Ω) : Ω) = (ε i y : 𝓞 Ω)) : weightedSumLinearMap (fun i y => algebraMap ℚ_[p] ℂ_[p] (κ (ε i y : 𝓞 Ω) g)) c ∈ bc A := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ o => ?_
  have := kummer_sum_eq_zero_on_decomposition p2 k Φ (fun j : X × ι => ε j.2 j.1) (fun j => c j.2 j.1 * φ fun z => if j.1 = z then 1 else 0) (fun d l => by
    obtain ⟨π, u⟩ := h d
    have := congrArg (s d * ·) ((Submodule.mem_dualAnnihilator φ).1 o _ (baseChange_le_comap_of_stable a (inv_mem l) m))
    rw [LinearMap.pi_apply_eq_sum_univ, mul_zero] at this
    refine .trans ?_ this
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    show _ = s d * ((∑ i, c i (ρ d⁻¹⁻¹ y) * Φ.lg (Φ.τ (ε i (ρ d⁻¹⁻¹ y) : 𝓞 Ω))) * _)
    rw [← π.sum_comp (fun i => c i _ * _), inv_inv, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(u i y).1, (u i y).2]; ring) g n x fun _ => e _ _
  refine .trans ?_ this
  rw [LinearMap.pi_apply_eq_sum_univ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _)
omit [Fintype X] in
theorem kummer_sum_mem_of_mem_baseChange {U : Subgroup (RatGaloisGroup Ω)} {T A} {θ : ℤ_[p]ˣ →* ℂ_[p]} (t : ∀ g, θ (cy p ℚ Ω g) * s g = algebraMap ℚ_[p] ℂ_[p] (cy p ℚ Ω g : ℤ_[p]))
    (e : ∀ g ∈ U ⊓ (cy p ℚ Ω).ker, ∀ i y, g ((ε i y : 𝓞 Ω) : Ω) = (ε i y : 𝓞 Ω)) (f : ↥(U ⊓ (cy p ℚ Ω).ker) → X → ℂ_[p])
    (hf : ∀ x y, f x y = ∑ i, c i y * algebraMap ℚ_[p] ℂ_[p] (κ (ε i y : 𝓞 Ω) x)) (m : ∀ x, f x ∈ bc T ∧ (x.1 ∈ Φ.D → f x ∈ bc A)) : f ∈ Φ.I ρ U T A θ := by
  have y i z := KY_holds p Ω p2 κ k _ (ringOfIntegers_unit_coe_ne_zero (ε i z))
  have w (x : ↥(U ⊓ (cy p ℚ Ω).ker)) i z := (y i z).2 x x.2.2 (e _ x.2 i z)
  refine Submodule.subset_span ⟨fun z => ⟨isOpen_univ, Continuous.continuousOn ?_, fun a _ b _ => ?_, Submodule.span _ (Set.range (c · z)), .span_of_finite _ (Set.finite_range _), fun a _ => ?_⟩,
    fun g x x' z u => ?_, fun x => ⟨(m x).1, (m x).2, fun q a b d => funext fun z => ?_⟩⟩ <;> simp only [hf]
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp
      ((y i z).1.comp_continuous continuous_subtype_val fun x => ⟨x.2.2, e _ x.2 i z⟩)))
  · simp [(w a _ z).1 b b.2.2 (e _ b.2 _ z), mul_add, Finset.sum_add_distrib]
  · exact Submodule.sum_mem _ fun i _ => by rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨π, v⟩ := h g
    rw [← π.sum_comp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(v i z).1, (v i z).2, u, (w x i z).2.2.2.1, PadicInt.coe_mul, map_mul, ← t]; ring
  · simp [(w x _ z).2.2.2.2 _ q rfl a b d]
end
theorem kummerCharacterStatement_holds : KummerCharacterStatement := by
  intro p _ Ω _ _ _ p2 Φ X _ ρ _ U T A hU hT hA r ψ θ hθ
  classical
  obtain ⟨κ, k⟩ := KX_holds p Ω p2
  let V : OpenSubgroup (RatGaloisGroup Ω) := ⟨U.toSubgroup ⊓ (cr p r).ker, U.isOpen.inter (isOpen_ker_cyclotomic_reduction r)⟩
  have NV : ∀ g ∈ U.toSubgroup ⊓ (cy p ℚ Ω).ker, g ∈ V := fun g m => ⟨m.1, show ru p r (cy p ℚ Ω g) = 1 by rw [m.2, map_one]⟩
  have ρV : ∀ g ∈ V, ρ g = 1 ∧ cr p r g = 1 := fun g m => ⟨(hU m.1).1, m.2⟩
  let K {ι : Type} [Fintype ι] (ε : ι → X → (𝓞 Ω)ˣ) : (ι → X → ℂ_[p]) →ₗ[ℂ_[p]] ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) → X → ℂ_[p] :=
    .pi fun x => weightedSumLinearMap fun i y => algebraMap ℚ_[p] ℂ_[p] (κ (ε i y : 𝓞 Ω) x)
  refine ⟨?_, fun h1 ⟨d, dU, h2⟩ => ?_⟩
  · let L (u : {u : X × UnitsModPrimePow p r → (𝓞 Ω)ˣ // ∀ g x, ((u (tw p ρ r g x) : 𝓞 Ω) : Ω) = g (u x : 𝓞 Ω)}) (x) := Φ.lg (Φ.τ (u.1 x : 𝓞 Ω))
    obtain ⟨J, a, -, sp, li⟩ := exists_linearIndependent' ℂ_[p] L
    have := li.finite
    have := Fintype.ofFinite J
    let ε (i : J × UnitsModPrimePow p r) (y) := (a i.1).1 (y, i.2)
    have e : ∀ g ∈ V, ∀ i y, g ((ε i y : 𝓞 Ω) : Ω) = (ε i y : 𝓞 Ω) := fun g m i y => by
      rw [← (a i.1).2]
      show (((a i.1).1 (ρ g y, cr p r g * i.2) : 𝓞 Ω) : Ω) = _
      simp [ρV g m, ε]
    let co : (J → ℂ_[p]) →ₗ[ℂ_[p]] J × UnitsModPrimePow p r → X → ℂ_[p] := .pi fun i => .pi fun _ => (ψ i.2⁻¹ : ℂ_[p]) • .proj i.1
    have h z (g : RatGaloisGroup Ω) : ∃ π : J × UnitsModPrimePow p r ≃ J × UnitsModPrimePow p r, ∀ i y, ((ε (π i) (ρ g y) : 𝓞 Ω) : Ω) = g (ε i y : 𝓞 Ω) ∧ co z i y = ψ (cr p r g) * co z (π i) (ρ g y) :=
      ⟨(Equiv.refl _).prodCongr (.mulLeft (cr p r g)), fun i y => ⟨(a i.1).2 g (y, i.2), by simp [co]; field_simp⟩⟩
    let l := (weightedSumLinearMap fun i y => Φ.lg (Φ.τ (ε i y : 𝓞 Ω))).comp co
    rw [finrank_eq_rank]
    refine rank_le_rank_of_ker_le_of_le_map ((K ε).comp co) l ((bc A).comap l) _ _ (fun z o => funext fun y => sum_mul_eq_zero_of_kummer_sum_eq_zero p2 k Φ V (ε · y) (fun g m i => e g m i y) _
      (fun g m n => congrFun (congrFun o ⟨g, m.1, n⟩) y) _ fun a => (isOfFinOrder_prod_iff_sum_log_eq_zero Φ.hl _ _ a).1) (fun v ⟨m, n⟩ => ?_) fun z m =>
      kummer_sum_mem_of_mem_baseChange p2 k Φ ε _ _ (h z) (fun g => hθ _) (fun g m => e g (NV g m)) _ (fun _ _ => rfl) fun x => ⟨mem_baseChange_top _, fun n => weightedSumLinearMap_kummer_mem_baseChange p2 k Φ ε _ _ (h z) hA m x n x.2.2 (e _ (NV _ x.2))⟩
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (sp.ge (Submodule.span_mono (by rintro _ ⟨u, b, rfl⟩; exact ⟨⟨u, b⟩, rfl⟩) m))
    have : l ((Fintype.card (UnitsModPrimePow p r) : ℂ_[p])⁻¹ • z) = v := by
      rw [map_smul, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
      funext y
      have (b : UnitsModPrimePow p r) : ∑ j, z j * L (a j) (y, b) = ψ b * v y := by simpa [tc] using congrFun hz (y, b)
      show ∑ i : J × UnitsModPrimePow p r, ψ i.2⁻¹ * z i.1 * L (a i.1) (y, i.2) = _
      simp [Fintype.sum_prod_type_right, mul_assoc, ← Finset.mul_sum, this]
    exact ⟨_, show l _ ∈ _ from this ▸ n, this⟩
  · have : V.toSubgroup.Normal := Subgroup.normal_inf_normal _ _
    obtain ⟨F, _, i, a, b, e, ϱ, he, sj, hk⟩ := exists_galois_extension_restriction_ker_eq V.toSubgroup V.isOpen
    have : CharZero F := charZero_of_injective_algebraMap (@algebraMap ℚ F _ _ i).injective
    obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have : NumberField F := { to_finiteDimensional := a }
    obtain ⟨η, hη⟩ := minkowskiUnitExists_holds F (ϱ Φ.c) (Φ.hc.elim fun φ h => ⟨φ.comp e, fun z => (congrArg φ (he _ z)).trans (h _)⟩)
    choose s hs using sj
    have q g : ρ (s (ϱ g)) = ρ g ∧ cr p r (s (ϱ g)) = cr p r g := by
      simpa [mul_inv_eq_one] using ρV (s (ϱ g) * g⁻¹) (hk.le (by simp [hs]))
    let ε (γ : F ≃ₐ[ℚ] F) (_ : X) : (𝓞 Ω)ˣ := Units.map (RingOfIntegers.mapRingHom (e.comp γ)).toMonoidHom η
    have ε1 γ y : ((ε γ y : 𝓞 Ω) : Ω) = e (γ (η : 𝓞 F)) := rfl
    have f : ∀ g ∈ V, ∀ i y, g ((ε i y : 𝓞 Ω) : Ω) = (ε i y : 𝓞 Ω) := fun g m i y => by rw [ε1 i y, ← he, show ϱ g = 1 from hk.ge m]; rfl
    let co : (X → ℂ_[p]) →ₗ[ℂ_[p]] (F ≃ₐ[ℚ] F) → X → ℂ_[p] := .pi fun γ => (ψ (cr p r (s γ))⁻¹ : ℂ_[p]) • ac _ ρ (s γ)
    have c1 t g y : co t (ϱ g) y = (ψ (cr p r g) : ℂ_[p])⁻¹ * t ((ρ g)⁻¹ y) := by simp [co, ac, q]
    have h t (g : RatGaloisGroup Ω) : ∃ π : (F ≃ₐ[ℚ] F) ≃ (F ≃ₐ[ℚ] F), ∀ i y, ((ε (π i) (ρ g y) : 𝓞 Ω) : Ω) = g (ε i y : 𝓞 Ω) ∧ co t i y = ψ (cr p r g) * co t (π i) (ρ g y) :=
      ⟨.mulLeft (ϱ g), fun i y => ⟨he g _, by rw [← hs i, show Equiv.mulLeft (ϱ g) (ϱ (s i)) = _ from (map_mul ϱ _ _).symm, c1, c1]; simp; field_simp⟩⟩
    refine ((Nat.cast_le.2 (finrank_sub_fx_le_finrank_map ρ Φ.c T)).trans (finrank_le_rank_bc (p := p) _)).trans (rank_le_rank_of_ker_le_of_le_map ((K ε).comp co) (1 - ac _ ρ Φ.c) (bc T) _ _ (fun t o => funext fun y => ?_)
      (Submodule.span_le.2 ?_) fun t m => ?_)
    · have := sum_mul_eq_zero_of_kummer_sum_eq_zero p2 k Φ V (ε · y) (fun g m i => f g m i y) _ (fun g m n => congrFun (congrFun o ⟨g, m.1, n⟩) y)
        (Pi.single (ϱ 1) 1 + Pi.single (ϱ (1 * Φ.c)) 1 - (Pi.single (ϱ d) 1 + Pi.single (ϱ (d * Φ.c)) 1)) fun a o => by
          obtain ⟨n, hn⟩ := (hη a).1 ((e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).1 (by
            convert ((Units.coeHom Ω).comp (Units.map (algebraMap (𝓞 Ω) Ω).toMonoidHom)).isOfFinOrder o
            simp [← ε1 _ y]))
          simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, map_mul, ← Int.cast_add, hn, sub_self]
      simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, c1] at this
      simp only [map_mul, map_one, cr_eq_neg_one_of_Cj Φ.hc, h1, show ρ d = 1 from (hU dU).1] at this
      have n : 1 - (ψ (cr p r d) : ℂ_[p])⁻¹ ≠ 0 := fun z => h2 (by simpa using (sub_eq_zero.1 z).symm)
      refine mul_left_cancel₀ n ?_
      simp [ac, -mul_eq_zero] at this ⊢
      linear_combination this
    · rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨t, m, rfl⟩, funext fun y => by simp [ac]⟩
    · have w x : K ε (co t) x ∈ bc T := by
        have : K ε (co t) x = ∑ γ, algebraMap ℚ_[p] ℂ_[p] (κ (e (γ (η : 𝓞 F))) x) • co t γ := funext fun y => by
          rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        exact this ▸ Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (baseChange_le_comap_of_stable hT trivial m))
      exact kummer_sum_mem_of_mem_baseChange p2 k Φ ε _ _ (h t) (fun g => hθ _) (fun g m => f g (NV g m)) _ (fun _ _ => rfl) fun x => ⟨w x, fun _ => w x⟩
end ProPGrothendieck.NumberFieldCase₂
