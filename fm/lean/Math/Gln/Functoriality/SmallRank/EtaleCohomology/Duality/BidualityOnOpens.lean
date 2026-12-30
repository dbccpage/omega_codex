import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ComparisonArrowLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
theorem stBidO {Λ : Type} [Field Λ] (h1 : ∀ T : DerivedTensorData Λ, DualityFormalProperties T) (h2 : ∀ T : DerivedTensorData Λ, DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) : DualizingOpenBiduality Λ := by
  intro T X U _ _ z j _ ω w hw
  have hb : Bdd z.ω := by obtain ⟨a, -, ha, -⟩ := z.cons.1; exact ⟨a, ha⟩
  exact stBidOpen T (h1 T) (h2 T) hCD j w hw hb z.auxiliaryComponent₄
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace CohomologyPullbackPowers
variable {Λ : Type} [Field Λ] {l : ℕ} {R : Type} [CommRing R] {r : ℕ} {f : Fin r → R} {h : Fin 1 → R} {φ : R →+* R}
def pullR {V : SmallScheme₂} (c : V ⟶ Sp R) : R →+* Γ(V, ⊤) := c.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
theorem pullR_apply {V : SmallScheme₂} (c : V ⟶ Sp R) (u : R) : pullR c u = fn c (gf u) := rfl
theorem fn_comp' {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]
  rfl
theorem pullback_globalSection_specMap {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (a : A) :
    fn (specMapOfRingHom₂ ψ) (gf a) = gf (ψ a) :=
  (congrArg (fun t => t.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))).symm
theorem specMap_pow_succ (φ : R →+* R) (m : ℕ) : specMapOfRingHom₂ (φ ^ (m + 1)) = specMapOfRingHom₂ (φ ^ m) ≫ specMapOfRingHom₂ φ := by
  rw [pow_succ]
  exact Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom (φ ^ m))
theorem specMap_pow_zero (φ : R →+* R) : specMapOfRingHom₂ (φ ^ 0) = 𝟙 _ := by
  rw [pow_zero]
  exact Spec.map_id _
theorem int_all (hT : StInt) (hc : IsContractingEndomorphism l f h φ) : ∀ a ∈ Ideal.span (Set.range f),
    IsIntegralOverIdealPow (Ideal.span (Set.range f)) 2 (φ a) := by
  intro a ha
  have h1 : φ a ∈ Ideal.span (φ '' Set.range f) := Ideal.map_span φ (Set.range f) ▸ Ideal.mem_map_of_mem φ ha
  refine hT.span _ 2 _ ?_ _ h1
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact hc.int k
theorem associated_pow_of_contracting (hc : IsContractingEndomorphism l f h φ) (m : ℕ) : Associated ((φ ^ m) (h 0)) (h 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact (hc.ass.map (φ ^ m)).trans ih
theorem integral_over_ideal_of_iterate_mem (hT : StInt) (hc : IsContractingEndomorphism l f h φ) {B : Type} [CommRing B] (ρ : R →+* B) {M m : ℕ} (hM : M ≤ 2 ^ m)
    (hm : ρ ((φ ^ m) (h 0)) ∈ Ideal.span (Set.range fun k => ρ ((φ ^ m) (f k)))) :
    IsIntegralOverIdealPow (Ideal.span (Set.range fun k => ρ (f k))) M (ρ (h 0)) := by
  have hJ : (Ideal.span (Set.range f)).map ρ ≤ Ideal.span (Set.range fun k => ρ (f k)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have h2 : IsIntegralOverIdealPow (Ideal.span (Set.range fun k => ρ (f k))) (2 ^ m) (ρ ((φ ^ m) (h 0))) := by
    refine hT.span _ _ _ ?_ _ hm
    rintro _ ⟨k, rfl⟩
    exact hT.map ρ _ _ _ _ hJ (hT.iter _ φ (int_all hT hc) m _ (Ideal.subset_span ⟨k, rfl⟩))
  have h3 := hT.anti _ _ M _ hM h2
  exact hT.span _ M {ρ ((φ ^ m) (h 0))} (by rintro _ rfl; exact h3) _
    (Ideal.mem_span_singleton.2 ((associated_pow_of_contracting hc m).map ρ).dvd)
theorem iterate_integral_over_ideal (hT : StInt) (hc : IsContractingEndomorphism l f h φ) {B : Type} [CommRing B] (ρ : R →+* B) {M m : ℕ} (hM : M ≤ 2 ^ m)
    (hm : ∀ e, ρ (f e) ∈ Ideal.span (Set.range fun i : Fin 1 => ρ (h i))) (e : Fin r) :
    IsIntegralOverIdealPow (Ideal.span (Set.range fun i : Fin 1 => ρ ((φ ^ m) (h i)))) M (ρ ((φ ^ m) (f e))) := by
  have h0 : Ideal.span (Set.range fun i : Fin 1 => ρ (h i)) ≤
      Ideal.span (Set.range fun i : Fin 1 => ρ ((φ ^ m) (h i))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : ρ ((φ ^ m) (h 0)) ∈ Ideal.span (Set.range fun i : Fin 1 => ρ ((φ ^ m) (h i))) :=
      Ideal.subset_span ⟨0, rfl⟩
    obtain ⟨c, hc'⟩ := ((associated_pow_of_contracting hc m).map ρ).dvd
    show ρ (h 0) ∈ _
    rw [hc']
    exact Ideal.mul_mem_right _ _ h1
  have hJ : (Ideal.span (Set.range f)).map ρ ≤ Ideal.span (Set.range fun i : Fin 1 => ρ ((φ ^ m) (h i))) := by
    rw [Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact h0 (hm k)
  exact hT.anti _ _ M _ hM (hT.map ρ _ _ _ _ hJ (hT.iter _ φ (int_all hT hc) m _ (Ideal.subset_span ⟨e, rfl⟩)))
theorem pre_f (hA : MixedExtensionArrowCalculus Λ) (hT : StInt) (hc : IsContractingEndomorphism l f h φ) : specMapOfRingHom₂ φ ⁻¹' Zer (globalSectionFamily f) = Zer (globalSectionFamily f) := by
  rw [hA.commonZeros_spec]
  ext q
  have hq : (show PrimeSpectrum R from q).asIdeal.IsPrime := (show PrimeSpectrum R from q).2
  constructor
  · rintro H _ ⟨k, rfl⟩
    have H' : ∀ j, φ (f j) ∈ (show PrimeSpectrum R from q).asIdeal := fun j => H ⟨j, rfl⟩
    refine (Ideal.IsPrime.radical_le_iff hq).2 ?_ (hc.rad k)
    rw [Ideal.map_le_iff_le_comap]
    exact Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact H' j)
  · rintro H _ ⟨k, rfl⟩
    have H' : ∀ j, f j ∈ (show PrimeSpectrum R from q).asIdeal := fun j => H ⟨j, rfl⟩
    refine (Ideal.IsPrime.radical_le_iff hq).2 ?_ (hT.rad _ 2 _ (by norm_num) (hc.int k))
    exact Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact H' j)
theorem pre_h (hA : MixedExtensionArrowCalculus Λ) (hc : IsContractingEndomorphism l f h φ) : specMapOfRingHom₂ φ ⁻¹' Zer (globalSectionFamily h) = Zer (globalSectionFamily h) := by
  rw [hA.commonZeros_spec]
  ext q
  obtain ⟨u, hu⟩ := hc.ass
  have e : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  constructor
  · rintro H _ ⟨i, rfl⟩
    have H' : φ (h 0) ∈ (show PrimeSpectrum R from q).asIdeal := H ⟨0, rfl⟩
    show h i ∈ (show PrimeSpectrum R from q).asIdeal
    rw [e i, ← hu]
    exact Ideal.mul_mem_right _ _ H'
  · rintro H _ ⟨i, rfl⟩
    have H' : h 0 ∈ (show PrimeSpectrum R from q).asIdeal := H ⟨0, rfl⟩
    show φ (h i) ∈ (show PrimeSpectrum R from q).asIdeal
    have h1 : φ (h 0) = h 0 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).2 hu
    rw [e i, h1]
    exact Ideal.mul_mem_right _ _ H'
theorem pre_pow {Z : Set (Sp R)} (hZ : specMapOfRingHom₂ φ ⁻¹' Z = Z) (m : ℕ) : specMapOfRingHom₂ (φ ^ m) ⁻¹' Z = Z := by
  induction m with
  | zero => rw [specMap_pow_zero]; ext t; rfl
  | succ m ih =>
    rw [specMap_pow_succ]
    ext t
    have e : (specMapOfRingHom₂ (φ ^ m) ≫ specMapOfRingHom₂ φ) t = specMapOfRingHom₂ φ (specMapOfRingHom₂ (φ ^ m) t) := by simp
    rw [Set.mem_preimage, e, ← Set.mem_preimage (f := specMapOfRingHom₂ φ), hZ, ← Set.mem_preimage (f := specMapOfRingHom₂ (φ ^ m)), ih]
theorem commonZeros_pullback_of_commSq (hA : MixedExtensionArrowCalculus Λ) {T Q : SmallScheme₂} {ι : ℕ} {F : Fin ι → Γ(Sp R, ⊤)} {g : Sp R ⟶ Sp R}
    (hg : g ⁻¹' Zer F = Zer F) {p : T ⟶ Sp R} {p₁ : Q ⟶ Sp R} {q : Q ⟶ T} (w : p₁ ≫ g = q ≫ p) :
    Zer (pullbackSectionTuple p₁ F) = q ⁻¹' Zer (pullbackSectionTuple p F) := by
  rw [(hA.zer p₁ F).1, (hA.zer p F).1]
  ext t
  have e : (p₁ ≫ g) t = (q ≫ p) t := by rw [w]
  simp only [Scheme.Hom.comp_apply] at e
  show p₁ t ∈ Zer F ↔ p (q t) ∈ Zer F
  rw [← e, ← Set.mem_preimage (f := g) (s := Zer F), hg]
theorem commonZeros_comp_of_invariant (hA : MixedExtensionArrowCalculus Λ) {T : SmallScheme₂} {ι : ℕ} {F : Fin ι → Γ(Sp R, ⊤)} {g : Sp R ⟶ Sp R}
    (hg : g ⁻¹' Zer F = Zer F) (p : T ⟶ Sp R) : Zer (pullbackSectionTuple p F) = Zer (pullbackSectionTuple (p ≫ g) F) := by
  rw [(hA.zer p F).1, (hA.zer (p ≫ g) F).1]
  ext t
  show p t ∈ Zer F ↔ (p ≫ g) t ∈ Zer F
  rw [Scheme.Hom.comp_apply, ← Set.mem_preimage (f := g) (s := Zer F), hg]
theorem isClosed_commonZeros_pullback (hA : MixedExtensionArrowCalculus Λ) {T : SmallScheme₂} {ι : ℕ} (p : T ⟶ Sp R) (F : Fin ι → Γ(Sp R, ⊤)) :
    IsClosed (Zer (pullbackSectionTuple p F)) := by
  rw [(hA.zer p F).1]
  exact (hA.zer p F).2.preimage p.continuous
theorem tower (hA : MixedExtensionArrowCalculus Λ) (hI : StInj Λ l) (hT : StInt) (hc : IsContractingEndomorphism l f h φ)
    (x : MixedExtension Λ (Sp R) (Zer (globalSectionFamily f)) (Zer (globalSectionFamily h))) (m : ℕ) : ∀ ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (p : T ⟶ Sp R),
    (∀ ⦃Q : SmallScheme₂⦄ [IsQuasiCompactSeparated Q] (q : Q ⟶ T) (p₂ : Q ⟶ Sp R), p₂ ≫ specMapOfRingHom₂ (φ ^ m) = q ≫ p →
      ∀ (y : MixedExtension Λ Q (Zer (pullbackSectionTuple p₂ (globalSectionFamily f))) (Zer (pullbackSectionTuple p₂ (globalSectionFamily h)))) (α), y.IsCanonicalArrow₂ x p₂ α → α = 0) →
    ∀ (x' : MixedExtension Λ T (Zer (pullbackSectionTuple p (globalSectionFamily f))) (Zer (pullbackSectionTuple p (globalSectionFamily h)))) (α), x'.IsCanonicalArrow₂ x p α → α = 0 := by
  induction m with
  | zero =>
    intro T _ p H x' α hα
    exact H (𝟙 T) p (by rw [specMap_pow_zero]; simp) x' α hα
  | succ m ih =>
    intro T _ p H x' α hα
    have hf := pre_f hA hT hc
    have hh := pre_h hA hc
    have sq : IsPullback (pullback.snd p (specMapOfRingHom₂ φ)) (pullback.fst p (specMapOfRingHom₂ φ)) (specMapOfRingHom₂ φ) p :=
      (IsPullback.of_hasPullback p (specMapOfRingHom₂ φ)).flip
    have hU : IsOpen (Zer (globalSectionFamily f))ᶜ := (hA.zer (𝟙 _) (globalSectionFamily f)).2.isOpen_compl
    have et : EtP l (specMapOfRingHom₂ φ) (Zer (globalSectionFamily f))ᶜ := by rw [hA.commonZeros_spec]; exact hc.et
    have et' := hI.2 _ sq hU et
    have : IsFinite (pullback.fst p (specMapOfRingHom₂ φ)) := et'.1
    have : IsQuasiCompactSeparated (pullback p (specMapOfRingHom₂ φ)) := isQuasiCompactSeparated_of_isAffineHom (pullback.fst p (specMapOfRingHom₂ φ))
    set q₁ := pullback.fst p (specMapOfRingHom₂ φ)
    set p₁ := pullback.snd p (specMapOfRingHom₂ φ)
    have w : p₁ ≫ specMapOfRingHom₂ φ = q₁ ≫ p := sq.w
    have e1 := commonZeros_pullback_of_commSq hA hf w
    have e2 := commonZeros_pullback_of_commSq hA hh w
    obtain ⟨y⟩ := hA.ex (Zer (pullbackSectionTuple p₁ (globalSectionFamily f))) (Zer (pullbackSectionTuple p₁ (globalSectionFamily h))) (isClosed_commonZeros_pullback hA _ _) (isClosed_commonZeros_pullback hA _ _)
    obtain ⟨β, hβ, -⟩ := hA.arr y x' q₁ (isClosed_commonZeros_pullback hA _ _) e1 e2
    obtain ⟨α₁, hα₁, -⟩ := hA.arr y x p₁ (hA.zer (𝟙 _) (globalSectionFamily h)).2 (hA.zer _ _).1 (hA.zer _ _).1
    obtain ⟨αφ, hαφ, -⟩ := hA.arr x x (specMapOfRingHom₂ φ) (hA.zer (𝟙 _) (globalSectionFamily h)).2 hf.symm hh.symm
    have z₁ : α₁ = 0 := by
      refine ih p₁ ?_ y α₁ hα₁
      intro Q _ q p₂ w₂ z γ hγ
      refine H (q ≫ q₁) p₂ ?_ z γ hγ
      rw [specMap_pow_succ, ← Category.assoc, w₂, Category.assoc, w, Category.assoc]
    have c₁ := hA.comp y x' x rfl β α hβ hα
    have c₂ := hA.comp y x x w α₁ αφ hα₁ hαφ
    have pre : ∀ {ι : ℕ} (F : Fin ι → Γ(Sp R, ⊤)), specMapOfRingHom₂ φ ⁻¹' Zer F = Zer F → Zer (pullbackSectionTuple p₁ F) = (q₁ ≫ p) ⁻¹' Zer F :=
      fun F hF => by rw [commonZeros_comp_of_invariant hA hF p₁, w, (hA.zer _ _).1]
    have u := (hA.arr y x (q₁ ≫ p) (hA.zer (𝟙 _) (globalSectionFamily h)).2 (pre _ hf) (pre _ hh)).unique c₁ c₂
    rw [z₁, DerivedArrowOver.zero_comp] at u
    refine hI.1 y x' q₁ β ((p ⁻¹' (Zer (globalSectionFamily f))ᶜ)) (isClosed_commonZeros_pullback hA _ _) e1 e2 hβ (hU.preimage p.continuous) ?_ et' p x.A 0 α u
    intro t ht ht'
    refine ht (Or.inl ?_)
    rw [(hA.zer p (globalSectionFamily f)).1]
    exact ht'
theorem span_pull {X Y : SmallScheme₂} (b : X ⟶ Y) {ι : Type} (s : ι → Γ(Y, ⊤)) {u : Γ(Y, ⊤)}
    (hu : u ∈ Ideal.span (Set.range s)) : fn b u ∈ Ideal.span (Set.range fun i => fn b (s i)) := by
  have h1 := Ideal.mem_map_of_mem b.appTop.hom hu
  rw [Ideal.map_span, ← Set.range_comp] at h1
  exact h1
theorem pullR_comp {V T : SmallScheme₂} (a : V ⟶ T) (p : T ⟶ Sp R) (u : R) : pullR (a ≫ p) u = fn a (fn p (gf u)) :=
  (pullR_apply _ _).trans (fn_comp' _ _ _)
theorem locallyIntegral_of_locallyMem (hT : StInt) (hc : IsContractingEndomorphism l f h φ) {M m : ℕ} (hM : M ≤ 2 ^ m) {T Q : SmallScheme₂} {p : T ⟶ Sp R} {q : Q ⟶ T}
    {p₂ : Q ⟶ Sp R} (w : p₂ ≫ specMapOfRingHom₂ (φ ^ m) = q ≫ p) (hm : LocMem (pullbackSectionTuple p (globalSectionFamily f)) (pullbackSectionTuple p (globalSectionFamily h))) :
    LocInt M (pullbackSectionTuple p₂ (globalSectionFamily f)) (pullbackSectionTuple p₂ (globalSectionFamily h)) := by
  intro t
  obtain ⟨V, a, ia, ⟨v, hv⟩, hV⟩ := hm (q t)
  have ra : t ∈ Set.range (pullback.snd a q) := by
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v t hv
    exact ⟨z, hz⟩
  refine ⟨pullback a q, pullback.snd a q, inferInstance, ra, fun e => ?_⟩
  obtain rfl : e = 0 := Subsingleton.elim _ _
  generalize hb : pullback.fst a q = b
  generalize ha' : pullback.snd a q = a'
  have sq : b ≫ a = a' ≫ q := by rw [← hb, ← ha']; exact pullback.condition
  have key : ∀ u : R, fn b (fn a (fn p (gf u))) = pullR (a' ≫ p₂) ((φ ^ m) u) := by
    intro u
    rw [pullR_apply, ← pullback_globalSection_specMap, ← fn_comp', ← fn_comp', ← fn_comp']
    congr 1
    rw [sq, Category.assoc, Category.assoc, w]
  have hmem := span_pull b _ (hV 0)
  simp only [pullbackSectionTuple, globalSectionFamily, key] at hmem
  have h4 := integral_over_ideal_of_iterate_mem hT hc (pullR (a' ≫ p₂)) hM hmem
  simpa only [pullR_comp] using h4
theorem locallyIntegral_iterate_of_locallyMem (hT : StInt) (hc : IsContractingEndomorphism l f h φ) {M m : ℕ} (hM : M ≤ 2 ^ m) {T : SmallScheme₂} {p : T ⟶ Sp R}
    (hm : LocMem (pullbackSectionTuple p (globalSectionFamily h)) (pullbackSectionTuple p (globalSectionFamily f))) :
    LocInt M (pullbackSectionTuple (p ≫ specMapOfRingHom₂ (φ ^ m)) (globalSectionFamily h)) (pullbackSectionTuple (p ≫ specMapOfRingHom₂ (φ ^ m)) (globalSectionFamily f)) := by
  intro t
  obtain ⟨V, a, ia, ht, hV⟩ := hm t
  refine ⟨V, a, ia, ht, fun e => ?_⟩
  have key' : ∀ u : R, pullR (a ≫ p) ((φ ^ m) u) = fn a (fn (p ≫ specMapOfRingHom₂ (φ ^ m)) (gf u)) := by
    intro u
    rw [pullR_comp, fn_comp', pullback_globalSection_specMap]
  have h4 := iterate_integral_over_ideal hT hc (pullR (a ≫ p)) hM (by
    intro k
    simp only [pullR_comp]
    exact hV k) e
  simpa only [key'] using h4
theorem comp_cast {X Y Z : SmallScheme₂} {g : X ⟶ Y} {g' : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {P : D Λ Z} {m n k : ℤ}
    (a : DerivedArrowOver g m K L) (c : DerivedArrowOver g' n L P) {fg fg' : X ⟶ Z} (h₁ : g ≫ g' = fg) (h₂ : g ≫ g' = fg') (hk : m + n = k)
    (e : fg = fg') (z : a.comp c fg k h₁ hk = 0) : a.comp c fg' k h₂ hk = 0 := by
  subst e
  exact z
theorem inj_phi (hA : MixedExtensionArrowCalculus Λ) (hI : StInj Λ l) (hc : IsContractingEndomorphism l f h φ) (hT : StInt)
    (x : MixedExtension Λ (Sp R) (Zer (globalSectionFamily h)) (Zer (globalSectionFamily f))) (a : DerivedArrowOver (specMapOfRingHom₂ φ) 0 x.A x.A) (ha : x.IsCanonicalArrow₂ x (specMapOfRingHom₂ φ) a) (n : ℤ) :
    Function.Injective fun c : EtaleHypercohomology x.A n => a.act c n := by
  have hl : Function.Injective (DerivedArrowOver.actLinearMap a n n (by omega)) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc0 => ?_
    have h1 := DerivedArrowOver.act_comp_u a c (show (0 : ℤ) + n = n by omega)
    have hc1 : a.act c n = 0 := hc0
    rw [hc1, DerivedArrowOver.zero_comp] at h1
    have et : EtP l (specMapOfRingHom₂ φ) (Zer (globalSectionFamily f))ᶜ := by rw [hA.commonZeros_spec]; exact hc.et
    refine hI.1 x x (specMapOfRingHom₂ φ) a (Zer (globalSectionFamily f))ᶜ (hA.zer (𝟙 _) (globalSectionFamily f)).2 (pre_h hA hc).symm (pre_f hA hT hc).symm ha
      (hA.zer (𝟙 _) (globalSectionFamily f)).2.isOpen_compl ?_ et (𝟙 _) (done Λ _) n c ?_
    · intro t ht ht'
      exact ht (Or.inr ht')
    · exact comp_cast a c (by simp) _ _ (by simp) h1.symm
  exact hl
theorem surj_pow (hA : MixedExtensionArrowCalculus Λ) (hI : StInj Λ l) (hc : IsContractingEndomorphism l f h φ) (hT : StInt)
    (x : MixedExtension Λ (Sp R) (Zer (globalSectionFamily h)) (Zer (globalSectionFamily f))) (n : ℤ) [Finite (EtaleHypercohomology x.A n)] (m : ℕ) :
    ∀ (a : DerivedArrowOver (specMapOfRingHom₂ (φ ^ (m + 1))) 0 x.A x.A), x.IsCanonicalArrow₂ x (specMapOfRingHom₂ (φ ^ (m + 1))) a →
      Function.Surjective fun c : EtaleHypercohomology x.A n => a.act c n := by
  have hf := pre_f hA hT hc
  have hh := pre_h hA hc
  have hcl := (hA.zer (𝟙 _) (globalSectionFamily f)).2
  have base : ∀ (a : DerivedArrowOver (specMapOfRingHom₂ φ) 0 x.A x.A), x.IsCanonicalArrow₂ x (specMapOfRingHom₂ φ) a → Function.Surjective fun c : EtaleHypercohomology x.A n => a.act c n :=
    fun a ha => Finite.injective_iff_surjective.1 (inj_phi hA hI hc hT x a ha n)
  induction m with
  | zero =>
    rw [zero_add, pow_one]
    exact base
  | succ m ih =>
    intro a ha
    obtain ⟨b, hb, -⟩ := hA.arr x x (specMapOfRingHom₂ (φ ^ (m + 1))) hcl (pre_pow hh _).symm (pre_pow hf _).symm
    obtain ⟨d, hd, -⟩ := hA.arr x x (specMapOfRingHom₂ φ) hcl hh.symm hf.symm
    have w : specMapOfRingHom₂ (φ ^ (m + 1)) ≫ specMapOfRingHom₂ φ = specMapOfRingHom₂ (φ ^ (m + 1 + 1)) := (specMap_pow_succ φ (m + 1)).symm
    have c₁ := hA.comp x x x w b d hb hd
    have u := (hA.arr x x (specMapOfRingHom₂ (φ ^ (m + 1 + 1))) hcl (pre_pow hh _).symm (pre_pow hf _).symm).unique ha c₁
    intro c
    obtain ⟨c', rfl⟩ := ih b hb c
    obtain ⟨c'', rfl⟩ := base d hd c'
    refine ⟨c'', ?_⟩
    show a.act c'' n = b.act (d.act c'' n) n
    rw [u, DerivedArrowOver.act_act (a := n) (b := n) (d := 0) b d _ w (by omega) (by omega) (by omega)]
theorem kill_cast {S T : SmallScheme₂} {P N : Set S} {P₁ N₁ P₂ N₂ : Set T} (x : MixedExtension Λ S P N) (g : T ⟶ S) (y : MixedExtension Λ T P₁ N₁)
    (e₁ : P₁ = P₂) (e₂ : N₁ = N₂) (α) (hα : y.IsCanonicalArrow₂ x g α)
    (H : ∀ (y' : MixedExtension Λ T P₂ N₂) (α), y'.IsCanonicalArrow₂ x g α → α = 0) : α = 0 := by
  subst e₁ e₂
  exact H y α hα
end CohomologyPullbackPowers
open CohomologyPullbackPowers in
theorem stK5 (Λ : Type) [Field Λ] (l : ℕ) (hA : MixedExtensionArrowCalculus Λ) (hI : StInj Λ l) (hT : StInt) : StK5 Λ l := by
  intro R _ r f h φ hc hK T _ p hm x' x α hα
  obtain ⟨M, hM⟩ := hK
  refine tower hA hI hT hc x M p ?_ x' α hα
  intro Q _ q p₂ w y β hβ
  exact hM p₂ (locallyIntegral_of_locallyMem hT hc Nat.lt_two_pow_self.le w hm) y x β hβ
open CohomologyPullbackPowers in
theorem stK4 (Λ : Type) [Field Λ] (l : ℕ) (hA : MixedExtensionArrowCalculus Λ) (hI : StInj Λ l) (hT : StInt) : StK4 Λ l := by
  intro R _ r f h φ hc hK T _ p hm x' x α hα a hfin c
  obtain ⟨M, hM⟩ := hK
  have hf := pre_f hA hT hc
  have hh := pre_h hA hc
  have hcl := (hA.zer (𝟙 _) (globalSectionFamily f)).2
  obtain ⟨b, hb, -⟩ := hA.arr x x (specMapOfRingHom₂ (φ ^ (M + 1))) hcl (pre_pow hh _).symm (pre_pow hf _).symm
  obtain ⟨c', rfl⟩ := surj_pow hA hI hc hT x a M b hb c
  have c₁ := hA.comp x' x x rfl α b hα hb
  have hz : α.comp b (p ≫ specMapOfRingHom₂ (φ ^ (M + 1))) 0 = 0 := by
    have hle : M ≤ 2 ^ (M + 1) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine kill_cast x _ x' ?_ ?_ _ c₁ fun y' β hβ => hM _ (locallyIntegral_iterate_of_locallyMem hT hc hle hm) y' x β hβ
    · exact commonZeros_comp_of_invariant hA (pre_pow hh _) p
    · exact commonZeros_comp_of_invariant hA (pre_pow hf _) p
  show α.act (b.act c' a) a = 0
  rw [DerivedArrowOver.act_act (a := a) (b := a) (d := 0) α b c' rfl (by omega) (by omega) (by omega), hz]
  have h0 := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver (p ≫ specMapOfRingHom₂ (φ ^ (M + 1))) 0 x'.A x.A) c' (show (0 : ℤ) + a = a by omega)
  simpa using h0
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace LocalIntegrality
open IntegralElementClosure

theorem fn_iso {X : SmallScheme₂} [IsAffine X] (y : Γ(X, ⊤)) : fn X.isoSpec.hom (gf y) = y := by
  have : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := by
    simp [Scheme.isoSpec, Scheme.toSpecΓ_appTop]
  change X.isoSpec.hom.appTop _ = y
  rw [this]
  exact congrArg (fun u => u y) (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso _).inv_hom_id)

theorem int_local (hI : StInt) {R : Type} [CommRing R] {r q M : ℕ} {f : Fin r → Γ(Sp R, ⊤)}
    {h : Fin q → Γ(Sp R, ⊤)} {h₀ : Fin 0 → Γ(Sp R, ⊤)} {W W₀ : SmallScheme₂} {π : W ⟶ Sp R} {π₀ : W₀ ⟶ Sp R}
    (C : Ch W r q M) (C₀ : Ch W₀ r 0 0) (hC : C.IsUniversalBlowup π f h) (hC₀ : C₀.IsUniversalBlowup π₀ f h₀)
    (tW : W ⟶ W₀) (htW : tW ≫ π₀ = π) (i : Fin r) (ai : C.A i ⟶ C₀.A i)
    (sq : ai ≫ C₀.j i = C.j i ≫ tW) (hc : ∀ k, fn ai (C₀.c i k) = C.c i k)
    {Sb Sd Y₁ : SmallScheme₂} [IsAffine Sb] [IsAffine Sd] (g₀ : Sb ⟶ C₀.A i) (π₁ : Y₁ ⟶ Sb) (b₁ : Y₁ ⟶ C.A i)
    (pb : IsPullback π₁ b₁ g₀ ai) (e : Sd ⟶ Y₁) [IsClosedImmersion e]
    (hreg : ∀ d : Γ(Sd, ⊤), fn (e ≫ π₁) (fn (g₀ ≫ C₀.j i ≫ π₀) (f i)) * d = 0 → d = 0)
    (hint : ∀ a, IsIntegralOverIdealPow (Ideal.span {fn (g₀ ≫ C₀.j i ≫ π₀) (f i)}) M (fn (g₀ ≫ C₀.j i ≫ π₀) (h a))) :
    IsIntegralHom (e ≫ π₁) := by
  set φ := e ≫ π₁ with hφ
  set G := g₀ ≫ C₀.j i ≫ π₀ with hG
  let ψ : Γ(Sb, ⊤) →+* Γ(Sd, ⊤) := φ.appTop.hom
  obtain ⟨D', _, ψ', ι', hinj, hcomp, hrange, hsurj⟩ := exists_closure ψ
  have hb : b₁ ≫ C.j i ≫ π = π₁ ≫ G := by
    rw [hG, ← htW, ← reassoc_of% sq, ← reassoc_of% pb.w]
  obtain ⟨hC1, hC2, hC3⟩ := hC.1 i
  obtain ⟨hD1, hD2, -⟩ := hC₀.1 i
  let d : Fin q → Γ(Sd, ⊤) := fun a => fn (e ≫ b₁) (C.v i a)
  have hd : ∀ a, d a * ψ (fn G (f i)) ^ M = ψ (fn G (h a)) := by
    intro a
    have e1 : ∀ t, fn (e ≫ b₁) (fn (C.j i ≫ π) t) = ψ (fn G t) := fun t => by
      change _ = fn φ (fn G t)
      rw [← fnComp, ← fnComp, Category.assoc, hb, hφ, Category.assoc]
    have := congrArg (fn (e ≫ b₁)) (hC3 a)
    rwa [fnMul, fnPow, e1, e1] at this
  have hint' : ∀ a, ψ.IsIntegralElem (d a) := fun a =>
    intElem hI ψ (fn G (f i)) (fn G (h a)) M (d a) hreg (hint a) (hd a)
  choose d' hd' using fun a => hrange (d a) (hint' a)
  let sp : Sp D' ⟶ Sb := specMapOfRingHom₂ ψ' ≫ Sb.isoSpec.inv
  let qq : Sd ⟶ Sp D' := Sd.isoSpec.hom ≫ specMapOfRingHom₂ ι'
  have hq : qq ≫ sp = φ := by
    have h1 : specMapOfRingHom₂ ι' ≫ specMapOfRingHom₂ ψ' = Spec.map φ.appTop := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]; rfl
    simp only [qq, sp, Category.assoc]
    rw [reassoc_of% h1, Scheme.isoSpec_hom_naturality_assoc]
    simp
  have hfq : ∀ x : D', fn qq (gf x) = ι' x := fun x => by
    simp only [qq]
    rw [fnComp, fn_spm_gf, fn_iso]
  have hgf : ∀ y : Γ(Sp D', ⊤), ∃ x : D', gf x = y := fun y =>
    ⟨(Scheme.ΓSpecIso (.of D')).hom y, by simp [gf]⟩
  have hfi : Function.Injective (fn qq) := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := hgf x
    obtain ⟨y, rfl⟩ := hgf y
    rw [hfq, hfq] at hxy
    rw [hinj hxy]
  have hqg : qq ≫ sp ≫ G = φ ≫ G := by rw [reassoc_of% hq]
  let c : Fin r → Γ(Sp D', ⊤) := fun k => fn (sp ≫ g₀) (C₀.c i k)
  let v : Fin q → Γ(Sp D', ⊤) := fun a => gf (d' a)
  have hE1 : c i = 1 := by simp only [c, hD1]; exact fnOne _
  have hE2 : ∀ k, c k * fn (sp ≫ G) (f i) = fn (sp ≫ G) (f k) := fun k => by
    have := congrArg (fn (sp ≫ g₀)) (hD2 k)
    rw [fnMul, ← fnComp, ← fnComp] at this
    simpa only [hG, Category.assoc] using this
  have hE3 : ∀ a, v a * fn (sp ≫ G) (f i) ^ M = fn (sp ≫ G) (h a) := fun a => by
    apply hfi
    simp only [v]
    rw [fnMul, fnPow, hfq, hd', ← fnComp, ← fnComp, hqg, fnComp, fnComp]
    exact hd a
  obtain ⟨a', ⟨ha1, ha2, ha3⟩, -⟩ := hC.2 i (Sp D') (sp ≫ G) c v ⟨hE1, hE2, hE3⟩
  have hai : a' ≫ ai = sp ≫ g₀ := by
    obtain ⟨a0, -, hu⟩ := hC₀.2 i (Sp D') (sp ≫ G) c Fin.elim0 ⟨hE1, hE2, fun a => a.elim0⟩
    refine (hu _ ⟨?_, ?_, fun a => a.elim0⟩).trans (hu _ ⟨?_, ?_, fun a => a.elim0⟩).symm
    · rw [Category.assoc, reassoc_of% sq, htW, ha1]
    · intro k
      rw [fnComp, hc, ha2]
    · simp only [hG, Category.assoc]
    · intro k; rfl
  let l : Sp D' ⟶ Y₁ := pb.lift sp a' hai.symm
  have hl : qq ≫ l = e := by
    refine pb.hom_ext ?_ ?_
    · rw [Category.assoc, pb.lift_fst, hq]
    · rw [Category.assoc, pb.lift_snd]
      have e1 : ∀ t, fn (e ≫ b₁) (fn (C.j i ≫ π) t) = fn (φ ≫ G) t := fun t => by
        rw [← fnComp, Category.assoc, hb, hφ]; simp only [Category.assoc]
      obtain ⟨a1, -, hu⟩ := hC.2 i Sd (φ ≫ G) (fun k => fn (e ≫ b₁) (C.c i k))
        (fun a => fn (e ≫ b₁) (C.v i a)) ⟨by simp only [hC1]; exact fnOne _, fun k => by
          rw [← e1, ← e1, ← fnMul, hC2], fun a => by
          rw [← e1, ← e1, ← fnPow, ← fnMul, hC3]⟩
      refine (hu _ ⟨?_, ?_, ?_⟩).trans (hu _ ⟨?_, ?_, ?_⟩).symm
      · rw [Category.assoc, ha1, ← Category.assoc, hq]
      · intro k
        rw [fnComp, ha2]
        simp only [c]
        rw [← fnComp, ← hc, ← fnComp]
        congr 1
        rw [Category.assoc e b₁, ← pb.w, ← Category.assoc e, ← hφ, ← hq, Category.assoc]
        rfl
      · intro a
        rw [fnComp, ha3]
        simp only [v]
        rw [hfq, hd']
      · rw [Category.assoc, Category.assoc, hb]
      · intro k; rfl
      · intro a; rfl
  have : IsClosedImmersion (qq ≫ l) := by rw [hl]; infer_instance
  have : IsSeparated (l ≫ π₁) := by rw [pb.lift_fst]; infer_instance
  have : IsSeparated l := .of_comp l π₁
  have : IsClosedImmersion qq := .of_comp qq l
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine qq).2
  have hint2 : ψ.IsIntegral := hsurj fun x => by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨x', rfl⟩ := hgf y
    exact ⟨x', (hfq x').symm⟩
  have h3 : IsIntegralHom (Spec.map φ.appTop) := IsIntegralHom.SpecMap_iff.2 hint2
  have h4 : φ = Sd.isoSpec.hom ≫ Spec.map φ.appTop ≫ Sb.isoSpec.inv := by
    rw [Scheme.isoSpec_hom_naturality_assoc]; simp
  rw [h4]
  infer_instance
end LocalIntegrality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace GlobalIntegrality
open IntegralElementClosure

theorem int_glob (hI : StInt) {R : Type} [CommRing R] {r q M : ℕ} {f : Fin r → Γ(Sp R, ⊤)}
    {h : Fin q → Γ(Sp R, ⊤)} {h₀ : Fin 0 → Γ(Sp R, ⊤)} {W W₀ : SmallScheme₂} {π : W ⟶ Sp R} {π₀ : W₀ ⟶ Sp R}
    (C : Ch W r q M) (C₀ : Ch W₀ r 0 0) (hC : C.IsUniversalBlowup π f h) (hC₀ : C₀.IsUniversalBlowup π₀ f h₀)
    (tW : W ⟶ W₀) (htW : tW ≫ π₀ = π)
    (hTr : ∀ i, ∃ ai : C.A i ⟶ C₀.A i, IsPullback ai (C.j i) (C₀.j i) tW ∧
      ∀ k, fn ai (C₀.c i k) = C.c i k)
    {T₀ T₂ T₁ T : SmallScheme₂} (p : T₀ ⟶ Sp R) (fst₂ : T₂ ⟶ T₀) (snd₂ : T₂ ⟶ W₀)
    (w₂ : snd₂ ≫ π₀ = fst₂ ≫ p) (sn₁ : T₁ ⟶ W) (g₁ : T₁ ⟶ T₂) (hP : IsPullback sn₁ g₁ tW snd₂)
    [IsAffineHom g₁] (ι : T ⟶ T₁) [IsClosedImmersion ι] (hLoc : LocInt M (pullbackSectionTuple p f) (pullbackSectionTuple p h))
    (U : Set T) (hU : ∀ x ∈ U, ∃ k, (ι ≫ g₁ ≫ fst₂ ≫ p) x ∈ (Sp R).basicOpen (f k))
    (hden : ∀ (V : T.Opens) (s d : Γ(V.toScheme, ⊤)),
      (∀ y : V.toScheme, y.1 ∈ U → y ∈ V.toScheme.basicOpen s) → s * d = 0 → d = 0) :
    IsIntegralHom (ι ≫ g₁) := by
  have hz : IsZariskiLocalAtTarget @IsIntegralHom :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_
  obtain ⟨i, y, hy⟩ := C₀.cov (snd₂ x)
  obtain ⟨V₁, a, _, ⟨z, hz⟩, hint⟩ := hLoc (fst₂ x)
  obtain ⟨ai, sqa, hc⟩ := hTr i
  let O₂ : T₂.Opens := fst₂ ⁻¹ᵁ a.opensRange ⊓ snd₂ ⁻¹ᵁ (C₀.j i).opensRange
  have hx : x ∈ O₂ := ⟨⟨z, hz⟩, ⟨y, hy⟩⟩
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V, hxV, ?_⟩
  have : IsAffine V.toScheme := hV
  have hr₁ : Set.range (V.ι ≫ snd₂) ⊆ Set.range (C₀.j i) := by
    rintro _ ⟨u, rfl⟩
    exact (hVO u.2).2
  have hr₂ : Set.range (V.ι ≫ fst₂) ⊆ Set.range a := by
    rintro _ ⟨u, rfl⟩
    exact (hVO u.2).1
  let g₀ := IsOpenImmersion.lift (C₀.j i) (V.ι ≫ snd₂) hr₁
  let la := IsOpenImmersion.lift a (V.ι ≫ fst₂) hr₂
  have hg₀ : g₀ ≫ C₀.j i = V.ι ≫ snd₂ := IsOpenImmersion.lift_fac _ _ _
  have hla : la ≫ a = V.ι ≫ fst₂ := IsOpenImmersion.lift_fac _ _ _
  have hG : g₀ ≫ C₀.j i ≫ π₀ = la ≫ a ≫ p := by
    rw [reassoc_of% hg₀, reassoc_of% hla, w₂]
  have norms_le_uniformBound := (isPullback_morphismRestrict g₁ V).flip.paste_horiz hP
  rw [← hg₀] at norms_le_uniformBound
  have pb := IsPullback.of_right' norms_le_uniformBound sqa.flip
  rw [morphismRestrict_comp]
  have hV₁ := hV.preimage g₁
  have : IsAffine (g₁ ⁻¹ᵁ V).toScheme := hV₁
  have : IsAffine (ι ⁻¹ᵁ g₁ ⁻¹ᵁ V).toScheme := hV₁.preimage ι
  have hfg : ∀ t, fn (la ≫ a ≫ p) t = fn (g₀ ≫ C₀.j i ≫ π₀) t := fun t => by rw [hG]
  obtain ⟨-, hD2, -⟩ := hC₀.1 i
  refine LocalIntegrality.int_local hI C C₀ hC hC₀ tW htW i ai sqa.w hc g₀ (g₁ ∣_ V) _ pb.flip
    (ι ∣_ (g₁ ⁻¹ᵁ V)) ?_ ?_
  · intro d hd
    refine hden _ _ d ?_ hd
    intro y hy
    obtain ⟨k, hk⟩ := hU _ hy
    set e := ι ∣_ (g₁ ⁻¹ᵁ V) with he
    have hρ : (e ≫ g₁ ∣_ V) ≫ g₀ ≫ C₀.j i ≫ π₀ = (ι ⁻¹ᵁ g₁ ⁻¹ᵁ V).ι ≫ ι ≫ g₁ ≫ fst₂ ≫ p := by
      rw [reassoc_of% hg₀, w₂]
      simp only [Category.assoc, morphismRestrict_ι_assoc, he]
    have hb : ∀ {X Y : SmallScheme₂} (a : X ⟶ Y) (s : Γ(Y, ⊤)), X.basicOpen (fn a s) = a ⁻¹ᵁ Y.basicOpen s :=
      fun a s => (Scheme.preimage_basicOpen_top a s).symm
    have h1 : y ∈ (ι ⁻¹ᵁ g₁ ⁻¹ᵁ V).toScheme.basicOpen
        (fn ((e ≫ g₁ ∣_ V) ≫ g₀ ≫ C₀.j i ≫ π₀) (f k)) := by
      rw [hb, hρ]
      exact hk
    have h2 := congrArg (fn ((e ≫ g₁ ∣_ V) ≫ g₀)) (hD2 k)
    rw [fnMul, ← fnComp, ← fnComp, Category.assoc ((e ≫ g₁ ∣_ V)) g₀] at h2
    rw [← h2, Scheme.basicOpen_mul] at h1
    rw [← fnComp]
    exact h1.2
  · intro e'
    have hmem : (Ideal.span (Set.range (pullbackSectionTuple a (pullbackSectionTuple p f)))).map la.appTop.hom ≤
        Ideal.span {fn (g₀ ≫ C₀.j i ≫ π₀) (f i)} := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      refine Ideal.mem_span_singleton'.2 ⟨fn g₀ (C₀.c i k), ?_⟩
      have h2 := congrArg (fn g₀) (hD2 k)
      rw [fnMul, ← fnComp, ← fnComp] at h2
      rw [h2, ← hfg, fnComp, fnComp]
    have hm := hI.map la.appTop.hom _ _ M _ hmem (hint e')
    have h3 : la.appTop.hom (fn a (pullbackSectionTuple p h e')) = fn (g₀ ≫ C₀.j i ≫ π₀) (h e') := by
      rw [← hfg, fnComp, fnComp]
    rwa [h3] at hm
end GlobalIntegrality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace SchematicImageIsoOver
open IntegralElementClosure

theorem toImage_inj {X Y : SmallScheme₂} (φ : X ⟶ Y) [QuasiCompact φ] (V : φ.image.Opens) :
    Function.Injective (φ.toImage.app V) :=
  TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective (F := φ.image.sheaf) φ.toImage.c V
    fun x _ => φ.stalkFunctor_toImage_injective x

theorem reg_of_dense {U T : SmallScheme₂} (σ : U ⟶ T) (hσ : ∀ V : T.Opens, Function.Injective (σ.app V))
    (V : T.Opens) (s d : Γ(V.toScheme, ⊤))
    (hs : ∀ y : V.toScheme, y.1 ∈ Set.range σ → y ∈ V.toScheme.basicOpen s) (h0 : s * d = 0) :
    d = 0 := by
  set s' := V.topIso.hom s with hs'
  set d' := V.topIso.hom d with hd'
  have h1 : s' * d' = 0 := by rw [hs', hd', ← map_mul, h0, map_zero]
  have hu : IsUnit (σ.app V s') := by
    refine RingedSpace.isUnit_of_isUnit_germ U.toRingedSpace _ _ fun x hx => ?_
    refine (Scheme.mem_basicOpen U _ x hx).1 ?_
    rw [← Scheme.preimage_basicOpen]
    change σ x ∈ T.basicOpen s'
    rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv]
    refine ⟨⟨σ x, hx⟩, ?_, rfl⟩
    have : V.topIso.inv s' = s :=
      congrArg (fun u => u s) (congrArg CommRingCat.Hom.hom V.topIso.hom_inv_id)
    rw [this]
    exact hs _ ⟨x, rfl⟩
  have h2 : σ.app V d' = 0 := by
    have : σ.app V s' * σ.app V d' = 0 := by rw [← map_mul, h1, map_zero]
    exact (hu.mul_right_eq_zero).1 this
  have h3 : d' = 0 := hσ V (by rw [h2, map_zero])
  have : V.topIso.inv d' = d :=
    congrArg (fun u => u d) (congrArg CommRingCat.Hom.hom V.topIso.hom_inv_id)
  rw [← this, h3, map_zero]

variable {S W : SmallScheme₂} {π : W ⟶ S} {Vc : S.Opens}

theorem exists_lift (hiso : IsIso (π ∣_ Vc)) {Z : SmallScheme₂} (g : Z ⟶ S) (hr : ∀ z, g z ∈ Vc) :
    ∃ a : Z ⟶ W, a ≫ π = g := by
  have hrg : Set.range g ⊆ Set.range Vc.ι := by
    rintro _ ⟨z, rfl⟩
    simpa using hr z
  refine ⟨IsOpenImmersion.lift Vc.ι g hrg ≫ inv (π ∣_ Vc) ≫ (π ⁻¹ᵁ Vc).ι, ?_⟩
  simp [← morphismRestrict_ι]

theorem inj_over (hiso : IsIso (π ∣_ Vc)) {Z : SmallScheme₂} (a b : Z ⟶ W) (hab : a ≫ π = b ≫ π)
    (hr : ∀ z, (a ≫ π) z ∈ Vc) : a = b := by
  have hra : Set.range a ⊆ Set.range (π ⁻¹ᵁ Vc).ι := by
    rintro _ ⟨z, rfl⟩
    simpa using hr z
  have hrb : Set.range b ⊆ Set.range (π ⁻¹ᵁ Vc).ι := by
    rintro _ ⟨z, rfl⟩
    have := hr z
    rw [hab] at this
    simpa using this
  have ha := IsOpenImmersion.lift_fac (π ⁻¹ᵁ Vc).ι a hra
  have hb := IsOpenImmersion.lift_fac (π ⁻¹ᵁ Vc).ι b hrb
  rw [← ha, ← hb]
  congr 1
  rw [← cancel_mono (π ∣_ Vc), ← cancel_mono Vc.ι]
  simp only [Category.assoc, morphismRestrict_ι]
  rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, hab]

theorem isoOver {T₀ T₁ T : SmallScheme₂} (p : T₀ ⟶ S) (fs : T₁ ⟶ T₀) (sn : T₁ ⟶ W) (w : sn ≫ π = fs ≫ p)
    (ext : ∀ (Z : SmallScheme₂) (a b : Z ⟶ T₁), a ≫ fs = b ≫ fs → a ≫ sn = b ≫ sn → a = b)
    (ι : T ⟶ T₁) [Mono ι] (O : T₀.Opens) (hiso : IsIso (π ∣_ Vc)) (hO : ∀ x ∈ O, p x ∈ Vc)
    (σ : O.toScheme ⟶ T) (hσ : σ ≫ ι ≫ fs = O.ι) : IsIso ((ι ≫ fs) ∣_ O) := by
  set t := ι ≫ fs with ht
  have hr : Set.range σ ⊆ Set.range (t ⁻¹ᵁ O).ι := by
    rintro _ ⟨z, rfl⟩
    have h1 : t (σ z) = O.ι z := by rw [← hσ]; simp
    simp only [Scheme.Opens.range_ι]
    change t (σ z) ∈ O
    rw [h1]
    exact z.2
  let σ' := IsOpenImmersion.lift (t ⁻¹ᵁ O).ι σ hr
  have h1 : σ' ≫ (t ⁻¹ᵁ O).ι = σ := IsOpenImmersion.lift_fac _ _ _
  have h2 : σ' ≫ t ∣_ O = 𝟙 _ := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, reassoc_of% h1, hσ, Category.id_comp]
  have h3 : t ∣_ O ≫ σ' = 𝟙 _ := by
    rw [← cancel_mono (t ⁻¹ᵁ O).ι, ← cancel_mono ι]
    have h4 : (t ∣_ O ≫ σ' ≫ (t ⁻¹ᵁ O).ι ≫ ι) ≫ fs = (t ⁻¹ᵁ O).ι ≫ ι ≫ fs := by
      rw [reassoc_of% h1]
      simp only [Category.assoc]
      rw [hσ, morphismRestrict_ι]
    simp only [Category.assoc, Category.id_comp]
    refine ext _ _ _ (by simpa using h4) ?_
    have h5 : ((((t ⁻¹ᵁ O).ι ≫ ι) ≫ sn) ≫ π) = (t ⁻¹ᵁ O).ι ≫ t ≫ p := by
      simp only [Category.assoc, w, ht]
    refine (inj_over hiso _ _ ?_ ?_).symm
    · have h6 := congrArg (· ≫ p) h4
      simp only [Category.assoc] at h6
      rw [h5]
      simp only [Category.assoc]
      rw [w, h6, ht, Category.assoc]
    · intro z
      rw [h5]
      exact hO _ z.2
  exact ⟨σ', h3, h2⟩
end SchematicImageIsoOver
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.TowerVanishingBaseChange
variable {Λ : Type} [Field Λ]

theorem isoOver_mono {S S' : SmallScheme₂} (g : S' ⟶ S) {U V : Set S} (hU : IsOpen U) (hVU : V ⊆ U)
    (h : IsoOver g U) : IsoOver g V := by
  intro W' hW'
  have hi : IsIso (g ∣_ (⟨U, hU⟩ : S.Opens)) := h ⟨U, hU⟩ rfl
  let O : S.Opens := ⟨U, hU⟩
  have hle : W' ≤ O := by
    intro x hx
    exact hVU (hW' ▸ hx)
  let W₂ : O.toScheme.Opens := O.ι ⁻¹ᵁ W'
  have e : O.ι ''ᵁ W₂ = W' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hle
  have h₂ : IsIso ((g ∣_ O) ∣_ W₂) := inferInstance
  have h₃ : IsIso (g ∣_ (O.ι ''ᵁ W₂)) :=
    ((MorphismProperty.isomorphisms SmallScheme₂).arrow_mk_iso_iff (morphismRestrictRestrict g O W₂)).1 h₂
  rw [e] at h₃
  exact h₃

theorem comp_eq (hA : MixedExtensionArrowCalculus Λ) {S₂ S₁ S₁' S : SmallScheme₂} {P N : Set S} {P₂ N₂ : Set S₂} {P₁ N₁ : Set S₁} {P₁' N₁' : Set S₁'}
    (z : MixedExtension Λ S₂ P₂ N₂) (y : MixedExtension Λ S₁ P₁ N₁) (y' : MixedExtension Λ S₁' P₁' N₁') (x : MixedExtension Λ S P N)
    {u : S₂ ⟶ S₁} {v : S₁ ⟶ S} {u' : S₂ ⟶ S₁'} {v' : S₁' ⟶ S} {w : S₂ ⟶ S} (h : u ≫ v = w) (h' : u' ≫ v' = w)
    (hN : IsClosed N) (hP₂ : P₂ = w ⁻¹' P) (hN₂ : N₂ = w ⁻¹' N) (a b c d)
    (ha : z.IsCanonicalArrow₂ y u a) (hb : y.IsCanonicalArrow₂ x v b) (hc : z.IsCanonicalArrow₂ y' u' c) (hd : y'.IsCanonicalArrow₂ x v' d) :
    a.comp b w 0 h = c.comp d w 0 h' :=
  (hA.arr z x w hN hP₂ hN₂).unique (hA.comp z y x h a b ha hb) (hA.comp z y' x h' c d hc hd)

theorem tower_arrow_eq_zero_of_proetale_baseChange (hA : MixedExtensionArrowCalculus Λ) {S S₁ W W₁ : SmallScheme₂} [IsQuasiCompactSeparated S] {r q : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)}
    {p : W ⟶ S} {s : S₁ ⟶ S} {g : W₁ ⟶ W} {p₁ : W₁ ⟶ S₁} (hs : IsProEt s) (sq : g ≫ p = p₁ ≫ s)
    (hz : ∀ (x' : MixedExtension Λ W (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h))) (x : MixedExtension Λ S (Zer f) (Zer h)) (α), x'.IsCanonicalArrow₂ x p α → α = 0)
    (y : MixedExtension Λ W₁ (Zer (pullbackSectionTuple p₁ (pullbackSectionTuple s f))) (Zer (pullbackSectionTuple p₁ (pullbackSectionTuple s h)))) (x : MixedExtension Λ S₁ (Zer (pullbackSectionTuple s f)) (Zer (pullbackSectionTuple s h)))
    (a) (ha : y.IsCanonicalArrow₂ x p₁ a) : a = 0 := by
  have cl : ∀ {B : SmallScheme₂} {n : ℕ} (u : Fin n → Γ(B, ⊤)), IsClosed (Zer u) := fun u => (hA.zer (𝟙 _) u).2
  have ze : ∀ {A B : SmallScheme₂} (e : A ⟶ B) {n : ℕ} (u : Fin n → Γ(B, ⊤)), Zer (pullbackSectionTuple e u) = e ⁻¹' Zer u :=
    fun e _ u => (hA.zer e u).1
  have zz : ∀ {n : ℕ} (u : Fin n → Γ(S, ⊤)), Zer (pullbackSectionTuple p₁ (pullbackSectionTuple s u)) = (p₁ ≫ s) ⁻¹' Zer u := by
    intro n u
    rw [ze, ze, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  obtain ⟨xS⟩ := hA.ex (Zer f) (Zer h) (cl f) (cl h)
  obtain ⟨xW⟩ := hA.ex (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h)) (cl _) (cl _)
  have : IsQuasiCompactSeparated xS.V := hA.qs f xS
  obtain ⟨aW, haW, -⟩ := hA.arr xW xS p (cl h) (ze p f) (ze p h)
  obtain ⟨aS, haS, -⟩ := hA.arr x xS s (cl h) (ze s f) (ze s h)
  have pre : ∀ {n : ℕ} (u : Fin n → Γ(S, ⊤)), Zer (pullbackSectionTuple p₁ (pullbackSectionTuple s u)) = g ⁻¹' Zer (pullbackSectionTuple p u) := by
    intro n u
    rw [zz, ze, ← sq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  obtain ⟨aG, haG, -⟩ := hA.arr y xW g (cl _) (pre f) (pre h)
  have cS : aS.IsCartesianOfDegree := hA.cart x xS s aS (cl h) (ze s f) (ze s h) haS (bcAlong_of_isProEt _ _ hs)
  have key := comp_eq hA y x xW xS rfl sq (cl h) (zz f) (zz h) a aS aG aW ha haS haG haW
  rw [hz xW xS aW haW, DerivedArrowOver.comp_zero] at key
  have := (cS.bij p₁ (p₁ ≫ s) rfl 0 0 (by simp) y.A).1 (a₁ := a) (a₂ := 0) (by simpa using key)
  exact this

end EtaleDuality.TowerVanishingBaseChange
namespace EtaleDuality
open TowerVanishingBaseChange

theorem stKill (Λ : Type) [Field Λ] (l : ℕ) (hW : BlowupTowerProperties) (hM : StMod Λ l) (hA : MixedExtensionArrowCalculus Λ) (hP : StPush Λ) : StKill Λ l := by
  intro S _ r q f h hD R _ hl s hs
  obtain ⟨M, W, p, C, hC, hz⟩ := hD
  refine ⟨M, ?_⟩
  intro T _ pT hL x' x α hα
  have sq := IsPullback.of_hasPullback p s
  obtain ⟨C', hC'⟩ := hW.bc C sq hC
  have cl : ∀ {B : SmallScheme₂} {n : ℕ} (u : Fin n → Γ(B, ⊤)), IsClosed (Zer u) := fun u => (hA.zer (𝟙 _) u).2
  have ze : ∀ {A B : SmallScheme₂} (e : A ⟶ B) {n : ℕ} (u : Fin n → Γ(B, ⊤)), Zer (pullbackSectionTuple e u) = e ⁻¹' Zer u :=
    fun e _ u => (hA.zer e u).1
  obtain ⟨T', t, b, hpbc, hiso, hb⟩ := hM hl (pullbackSectionTuple s f) (pullbackSectionTuple s h) (pullback.snd p s) C' hC' pT hL
  obtain ⟨y⟩ := hA.ex (Zer (pullbackSectionTuple (pullback.snd p s) (pullbackSectionTuple s f))) (Zer (pullbackSectionTuple (pullback.snd p s) (pullbackSectionTuple s h))) (cl _) (cl _)
  obtain ⟨a, ha, -⟩ := hA.arr y x (pullback.snd p s) (cl _) (ze _ _) (ze _ _)
  have a0 : a = 0 := tower_arrow_eq_zero_of_proetale_baseChange hA hs sq.w hz y x a ha
  obtain ⟨z⟩ := hA.ex (t ⁻¹' Zer (pullbackSectionTuple pT (pullbackSectionTuple s f))) (t ⁻¹' Zer (pullbackSectionTuple pT (pullbackSectionTuple s h)))
    ((cl _).preimage t.continuous) ((cl _).preimage t.continuous)
  have : IsQuasiCompactSeparated x'.V := hA.qs (pullbackSectionTuple pT (pullbackSectionTuple s f)) x'
  obtain ⟨aT, haT, -⟩ := hA.arr z x' t (cl _) rfl rfl
  have zz : ∀ {n : ℕ} (u : Fin n → Γ(Sp R, ⊤)), t ⁻¹' Zer (pullbackSectionTuple pT u) = (t ≫ pT) ⁻¹' Zer u := by
    intro n u
    rw [ze, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  have zb : ∀ {n : ℕ} (u : Fin n → Γ(Sp R, ⊤)), t ⁻¹' Zer (pullbackSectionTuple pT u) = b ⁻¹' Zer (pullbackSectionTuple (pullback.snd p s) u) := by
    intro n u
    rw [zz, ze, ← hb, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  obtain ⟨aB, haB, -⟩ := hA.arr z y b (cl _) (zb _) (zb _)
  have hpush : aT.IsPush := hP z x' t aT (cl _) rfl rfl haT hpbc
    (isoOver_mono t (cl _).isOpen_compl (Set.compl_subset_compl.2 Set.subset_union_left) hiso)
  have key := comp_eq hA z x' y x rfl hb (cl _) (zz _) (zz _) aT α aB a haT hα haB ha
  rw [a0, DerivedArrowOver.comp_zero] at key
  exact (hpush.bij pT (t ≫ pT) rfl 0 0 (by simp) x.A).1 (a₁ := α) (a₂ := 0) (by simpa using key)

end EtaleDuality
end
end
