import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.ShortComplexDuality
import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def DiesExtension : Prop := ∀ (T A B C : Type) [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  [AddCommGroup C] [Module T C] (𝔪 : Ideal T) (f : A →ₗ[T] B) (g : B →ₗ[T] C), 𝔪.IsPrime → Function.Exact f g →
  LocalisationVanishes 𝔪 A → LocalisationVanishes 𝔪 C → LocalisationVanishes 𝔪 B
def DiesSubquotient : Prop := ∀ (T M M' : Type) [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M']
  (𝔪 : Ideal T), SubQ T M M' → LocalisationVanishes 𝔪 M' → LocalisationVanishes 𝔪 M
def LevDesc : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢)
  (L L' : Level S 𝒢) (a : L.Act T) (a' : L'.Act T) (N : Type) [AddCommGroup N] [Module S N] (h : L'.K ≤ L.K),
  (L'.K.subgroupOf L.K).Normal → (L'.K.subgroupOf L.K).FiniteIndex →
  (∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) → (∀ t, a.op t = a'.op t) →
  (∀ t (k : L.K), a'.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a'.op t ∈ L'.ideal) →
  (∀ (I : Ideal T) (n : ℕ), (∀ j ≤ n, ∀ t ∈ I, ∀ x : coh a' N ι j, t • x = 0) →
      ∀ t ∈ I ^ (n + 1), ∀ x : coh a N ι n, t • x = 0) ∧
  (∀ (𝔪 : Ideal T) (q : ℕ), 𝔪.IsPrime → (∀ j ≤ q, LocalisationVanishes 𝔪 (coh a' N ι j)) → ∀ j ≤ q, LocalisationVanishes 𝔪 (coh a N ι j)) ∧
  (∀ q : ℕ, (∀ j ≤ q, Finite (coh a' N ι j)) → Finite (coh a N ι q)) ∧
  (IsUnit ((L'.K.subgroupOf L.K).index : S) → ∀ j, ∃ f : coh a N ι j →ₗ[T] coh a' N ι j, Function.Injective f)
def ResInj : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (H : Subgroup Γ) (M : Rep T Γ), H.FiniteIndex →
  IsUnit (H.index : T) → ∀ j, Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) j).hom
def GeomRestr : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (_ : Geom ι K n)
  (g₀ : 𝒢) (Γ' : Subgroup Γ), Γ' ≤ K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι) →
  (Γ'.subgroupOf (K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι))).FiniteIndex →
  Nonempty (Geom (1 : Γ' →* Unit) ⊤ n)
def resSc (R : Type) {S Γ : Type} [CommRing R] [CommRing S] [Algebra R S] [Group Γ] (M : Rep S Γ) : Rep R Γ :=
  letI : Module R M.V := Module.compHom M.V (algebraMap R S)
  Rep.of (k := R) (X := M.V)
  { toFun := fun g =>
      { toFun := M.ρ g
        map_add' := map_add _
        map_smul' := fun r x => (M.ρ g).map_smul (algebraMap R S r) x }
    map_one' := LinearMap.ext fun x => by simp
    map_mul' := fun a b => LinearMap.ext fun x => by simp }
def ScalInd : Prop := ∀ (R S Γ : Type) [CommRing R] [CommRing S] [Algebra R S] [Group Γ] (M : Rep S Γ) (j : ℕ),
  Nonempty (groupCohomology (resSc R M) j ≃+ groupCohomology M j)
def FinLoc : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (_ : Geom ι K n)
  (g₀ : 𝒢) (l r : ℕ) (M : Rep ℤ (K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι))), TopFin → l.Prime → Finite M.V → (∀ x : M.V, (l ^ r : ℤ) • x = 0) →
  ∀ j, Finite (groupCohomology M j) ∧ (n < j → Subsingleton (groupCohomology M j))
def FinLocI : Prop := ∀ (Γ : Type) [Group Γ] (Γ' : Subgroup Γ) (n l r : ℕ) (M : Rep ℤ Γ), Γ'.Normal → Γ'.FiniteIndex →
  ¬ l ∣ Γ'.index → l.Prime → Finite M.V → (∀ x : M.V, (l ^ r : ℤ) • x = 0) →
  (∀ (M' : Rep ℤ Γ') j, Finite M'.V → (∀ x : M'.V, (l ^ r : ℤ) • x = 0) →
    Finite (groupCohomology M' j) ∧ (n < j → Subsingleton (groupCohomology M' j))) →
  ∀ j, Finite (groupCohomology M j) ∧ (n < j → Subsingleton (groupCohomology M j))
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem diesExt : DiesExtension := by
  intro T A B C _ _ _ _ _ _ _ 𝔪 f g h𝔪 hfg hA hC
  obtain ⟨t₁, ht₁, k₁⟩ := hA
  obtain ⟨t₂, ht₂, k₂⟩ := hC
  refine ⟨t₁ * t₂, fun hm => (h𝔪.mem_or_mem hm).elim ht₁ ht₂, fun b => ?_⟩
  have hg : g (t₂ • b) = 0 := by rw [map_smul]; exact k₂ _
  obtain ⟨a, ha⟩ := (hfg _).1 hg
  rw [mul_smul, ← ha, ← map_smul, k₁, map_zero]

theorem diesSubQ : DiesSubquotient := by
  intro T M M' _ _ _ _ _ 𝔪 hS hD
  obtain ⟨P, f, hf⟩ := hS
  obtain ⟨t, ht, k⟩ := hD
  refine ⟨t, ht, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hf x
  rw [← map_smul]
  have hp : t • p = 0 := Subtype.ext (by simpa using k (p : M'))
  rw [hp, map_zero]

theorem localisationVanishes_of_linearEquiv {T A B : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] {𝔪 : Ideal T} (e : A ≃ₗ[T] B) (hA : LocalisationVanishes 𝔪 A) : LocalisationVanishes 𝔪 B := by
  obtain ⟨t, ht, k⟩ := hA
  refine ⟨t, ht, fun x => ?_⟩
  have h := congrArg e (k (e.symm x))
  simpa using h

theorem localisationVanishes_of_subsingleton {T A : Type} [CommRing T] [AddCommGroup A] [Module T A] {𝔪 : Ideal T}
    (h𝔪 : 𝔪.IsPrime) [Subsingleton A] : LocalisationVanishes 𝔪 A :=
  ⟨1, (Ideal.ne_top_iff_one 𝔪).1 h𝔪.ne_top, fun _ => Subsingleton.elim _ _⟩

theorem localisationVanishes_prod {T A B : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (hA : LocalisationVanishes 𝔪 A) (hB : LocalisationVanishes 𝔪 B) :
    LocalisationVanishes 𝔪 (A × B) := by
  obtain ⟨s, hs, ks⟩ := hA
  obtain ⟨t, ht, kt⟩ := hB
  refine ⟨s * t, fun hm => (h𝔪.mem_or_mem hm).elim hs ht, fun x => ?_⟩
  refine Prod.ext ?_ ?_
  · change (s * t) • x.1 = 0
    rw [mul_comm, mul_smul, ks, smul_zero]
  · change (s * t) • x.2 = 0
    rw [mul_smul, kt, smul_zero]

theorem localisationVanishes_pi {T ι : Type} [CommRing T] [Finite ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Module T (A i)] {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (hA : ∀ i, LocalisationVanishes 𝔪 (A i)) :
    LocalisationVanishes 𝔪 (∀ i : ι, A i) := by
  classical
  have := Fintype.ofFinite ι
  choose t ht k using hA
  refine ⟨∏ i, t i, fun hm => ?_, fun x => ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := 𝔪) (s := Finset.univ) (x := t)).1 hm
    exact ht i hi
  · funext i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
    change (∏ j, t j) • x i = 0
    rw [hc, mul_comm, mul_smul, k, smul_zero]

end ArithmeticGroupCohomology

end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace FiniteLengthDevissage
open StratumEmbeddingCup
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
variable {A B C : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]

theorem fn_lift (a : L.Act T) (p : B →ₗ[S] C) (hp : Function.Surjective p) (x : Fn a C) :
    ∃ y : Fn a B, fnMap a p y = x := by
  choose s hs using hp
  let rp : 𝒢 → 𝒢 := fun g => Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ L.K)
  have hrp : ∀ g, (rp g)⁻¹ * g ∈ L.K := fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hrk : ∀ g (k : L.K), rp (g * k) = rp g := fun g k =>
    congrArg Quotient.out (QuotientGroup.mk_mul_of_mem g k.2)
  let c : 𝒢 → L.K := fun g => ⟨_, hrp g⟩
  have hc : ∀ g (k : L.K), c (g * k) = c g * k := fun g k => Subtype.ext (by
    show (rp (g * k))⁻¹ * (g * k) = (rp g)⁻¹ * g * k
    rw [hrk, mul_assoc])
  have hg : ∀ g, rp g * (c g : 𝒢) = g := fun g => by
    show rp g * ((rp g)⁻¹ * g) = g
    group
  refine ⟨⟨fun g => (L.χ (c g)).val • s (x.val (rp g)), fun k g => ?_⟩, Fn.ext fun g => ?_⟩
  · show (L.χ (c (g * k))).val • s (x.val (rp (g * k))) = (L.χ k).val • (L.χ (c g)).val • s (x.val (rp g))
    rw [hc, hrk, map_mul, Units.val_mul, mul_comm, mul_smul]
  · show p ((L.χ (c g)).val • s (x.val (rp g))) = x.val g
    rw [map_smul, hs]
    have := x.2 (c g) (rp g)
    rw [hg] at this
    exact this.symm

def coefficientShortComplex₃ (a : L.Act T) (i : A →ₗ[S] B) (p : B →ₗ[S] C) (ι : Γ →* 𝒢) (h : ∀ x, p (i x) = 0) :
    ShortComplex (Rep T Γ) :=
  ShortComplex.mk (fnHom a i ι) (fnHom a p ι) (by
    ext x
    exact Fn.ext (a := a) (N := C) fun g => h _)

theorem coefficientShortComplex₃_exact (a : L.Act T) (i : A →ₗ[S] B) (p : B →ₗ[S] C) (ι : Γ →* 𝒢) (h : ∀ x, p (i x) = 0)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p) :
    (coefficientShortComplex₃ a i p ι h).ShortExact where
  exact := (forget₂ (Rep T Γ) (ModuleCat T)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => by
      have h0 : ∀ g, ∃ y, i y = Fn.val (a := a) (N := B) x g := fun g => (hex _).1
        (congrArg (fun w : Fn a C => w.val g) hx)
      choose y hy using h0
      refine ⟨(⟨y, fun k g => hi ?_⟩ : Fn a A), Fn.ext (a := a) (N := B) hy⟩
      rw [map_smul, hy, hy]
      exact x.2 k g
  mono_f := (Rep.mono_iff_injective _).2 fun x y h => Fn.ext (a := a) (N := A) fun g => hi
    (congrArg (fun w : Fn a B => w.val g) h)
  epi_g := (Rep.epi_iff_surjective _).2 fun x => by
    obtain ⟨y, hy⟩ := fn_lift a p hp x
    exact ⟨y, hy⟩

theorem dies_coh_of_submodule_of_quotient (a : L.Act T) (ι : Γ →* 𝒢) {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (j : ℕ) (P : Submodule S B)
    (h1 : LocalisationVanishes 𝔪 (coh a P ι j)) (h2 : LocalisationVanishes 𝔪 (coh a (B ⧸ P) ι j)) : LocalisationVanishes 𝔪 (coh a B ι j) := by
  have hE := coefficientShortComplex₃_exact a P.subtype P.mkQ ι (fun x => by simp) P.injective_subtype
    (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
  exact diesExt T _ _ _ 𝔪 _ _ h𝔪
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact hE j)) h1 h2

theorem localisationVanishes_coh_of_subsingleton (a : L.Act T) (ι : Γ →* 𝒢) {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (j : ℕ) [Subsingleton A] :
    LocalisationVanishes 𝔪 (coh a A ι j) := by
  have : Subsingleton (Fn a A) := ⟨fun x y => Fn.ext fun g => Subsingleton.elim _ _⟩
  have h0 : 𝟙 (coef a A ι) = 0 := by
    ext x
    exact Subsingleton.elim (α := Fn a A) _ _
  have hz : Limits.IsZero ((functor T Γ j).obj (coef a A ι)) :=
    Functor.map_isZero _ ((Limits.IsZero.iff_id_eq_zero _).2 h0)
  have : Subsingleton (coh a A ι j) := ModuleCat.subsingleton_of_isZero hz
  exact localisationVanishes_of_subsingleton h𝔪

def crossMap {L' : Level S 𝒢} (a : L.Act T) (b : L'.Act T) (u : A →ₗ[S] C)
    (hs : ∀ f : 𝒢 → A, f ∈ L.sub A → (fun g => u (f g)) ∈ L'.sub C) (hop : ∀ t, a.op t = b.op t) :
    Fn a A →ₗ[T] Fn b C where
  toFun x := ⟨fun g => u (x.val g), hs _ x.2⟩
  map_add' x y := Fn.ext (a := b) fun g => map_add u _ _
  map_smul' t x := Fn.ext (a := b) fun g => by
    show u (transl A (a.op t) x.val g) = transl C (b.op t) (fun g => u (x.val g)) g
    rw [hop]
    exact transl_post u _ _ _

def crossHom {L' : Level S 𝒢} (a : L.Act T) (b : L'.Act T) (u : A →ₗ[S] C)
    (hs : ∀ f : 𝒢 → A, f ∈ L.sub A → (fun g => u (f g)) ∈ L'.sub C) (hop : ∀ t, a.op t = b.op t)
    (ι : Γ →* 𝒢) : coef a A ι ⟶ coef b C ι :=
  Rep.ofHom ⟨crossMap a b u hs hop, fun _ => rfl⟩

def crossIso (a : L.Act T) (b : (Level.triv S L.K).Act T) (e : A ≃ₗ[S] C)
    (hC : ∀ (k : L.K) (c : C), (L.χ k).val • c = c) (hop : ∀ t, a.op t = b.op t) (ι : Γ →* 𝒢) :
    coef a A ι ≅ coef b C ι where
  hom := crossHom a b e.toLinearMap (fun f hf (k : L.K) g => by
    show e (f (g * k)) = (1 : S) • e (f g)
    rw [hf k g, map_smul, hC, one_smul]) hop ι
  inv := crossHom b a e.symm.toLinearMap (fun f hf k g => by
    show e.symm (f (g * k)) = (L.χ k).val • e.symm (f g)
    have h1 : f (g * k) = (1 : S) • f g := hf k g
    rw [h1, one_smul, ← map_smul, hC]) (fun t => (hop t).symm) ι
  hom_inv_id := by
    ext x
    exact Fn.ext (a := a) (N := A) fun g => e.symm_apply_apply _
  inv_hom_id := by
    ext x
    exact Fn.ext (a := b) (N := C) fun g => e.apply_symm_apply _

theorem dies_coh_of_equiv_of_op_eq (a : L.Act T) (b : (Level.triv S L.K).Act T) (e : A ≃ₗ[S] C)
    (hC : ∀ (k : L.K) (c : C), (L.χ k).val • c = c) (hop : ∀ t, a.op t = b.op t) (ι : Γ →* 𝒢)
    {𝔪 : Ideal T} (j : ℕ) (h : LocalisationVanishes 𝔪 (coh b C ι j)) : LocalisationVanishes 𝔪 (coh a A ι j) :=
  localisationVanishes_of_linearEquiv ((functor T Γ j).mapIso (crossIso a b e hC hop ι)).symm.toLinearEquiv h

theorem simple_equiv [IsLocalRing S] (Q : Type) [AddCommGroup Q] [Module S Q] [IsSimpleModule S Q] :
    Nonempty (Q ≃ₗ[S] IsLocalRing.ResidueField S) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (inferInstance : IsSimpleModule S Q)
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  exact ⟨e⟩

theorem residue_triv [IsLocalRing S] (h : ∀ k, (L.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S) (k : L.K)
    (c : IsLocalRing.ResidueField S) : (L.χ k).val • c = c := by
  have h1 : IsLocalRing.residue S ((L.χ k : S) - 1) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (h k)
  rw [map_sub, map_one, sub_eq_zero] at h1
  rw [Algebra.smul_def]
  show IsLocalRing.residue S _ * c = c
  rw [h1, one_mul]

theorem dies_coh_of_isFiniteLength [IsLocalRing S] (ι : Γ →* 𝒢) (a : L.Act T) (b : (Level.triv S L.K).Act T)
    {𝔪 : Ideal T} (j : ℕ) (h𝔪 : 𝔪.IsPrime) (hχ : ∀ k, (L.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S)
    (hop : ∀ t, a.op t = b.op t) (hk : LocalisationVanishes 𝔪 (coh b (IsLocalRing.ResidueField S) ι j))
    {M : Type} [AddCommGroup M] [Module S M] (hM : IsFiniteLength S M) : LocalisationVanishes 𝔪 (coh a M ι j) := by
  induction hM with
  | of_subsingleton => exact localisationVanishes_coh_of_subsingleton a ι h𝔪 j
  | @of_simple_quotient M _ _ P _ _ ih =>
    obtain ⟨e⟩ := simple_equiv (S := S) (M ⧸ P)
    exact dies_coh_of_submodule_of_quotient a ι h𝔪 j P ih (dies_coh_of_equiv_of_op_eq a b e (residue_triv hχ) hop ι j hk)

end FiniteLengthDevissage
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange

theorem dies_of_injective {T M M' : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M']
    {𝔪 : Ideal T} (f : M →ₗ[T] M') (hf : Function.Injective f) (h : LocalisationVanishes 𝔪 M') : LocalisationVanishes 𝔪 M := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => hf (by rw [map_smul, hk, map_zero])⟩

theorem descent (hL : LevDesc) (hD : CharacterDevissage) {S T Γ 𝒢 : Type} [CommRing S] [IsLocalRing S] [CommRing T]
    [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (L Lθ : Level S 𝒢) (K₀ : Subgroup 𝒢)
    (hθ : Lθ.K ≤ L.K) (hθn : (Lθ.K.subgroupOf L.K).Normal) (hθi : (Lθ.K.subgroupOf L.K).FiniteIndex)
    (hθu : IsUnit ((Lθ.K.subgroupOf L.K).index : S)) (hθχ : ∀ k : Lθ.K, (Lθ.χ k : S) = L.χ ⟨k.1, hθ k.2⟩)
    (h0 : K₀ ≤ Lθ.K) (h0n : (K₀.subgroupOf Lθ.K).Normal) (h0i : (K₀.subgroupOf Lθ.K).FiniteIndex)
    (aL : L.Act T) (aθ : Lθ.Act T) (aθ0 : (Level.triv S Lθ.K).Act T) (a0 : (Level.triv S K₀).Act T)
    (e1 : ∀ t, aL.op t = aθ.op t) (e2 : ∀ t, aθ.op t = aθ0.op t) (e3 : ∀ t, aθ0.op t = a0.op t)
    (c1 : ∀ t (k : Lθ.K), a0.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a0.op t ∈
      (Level.triv S K₀).ideal)
    (c2 : ∀ t (k : L.K), aθ.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * aθ.op t ∈ Lθ.ideal)
    (hχ : ∀ k, (Lθ.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S)
    (N : Type) [AddCommGroup N] [Module S N] (hA : IsArtinian S N) (hN : IsNoetherian S N)
    (𝔪 : Ideal T) (h𝔪 : 𝔪.IsPrime) (n : ℕ)
    (hd : ∀ j ≤ n, LocalisationVanishes 𝔪 (coh a0 (IsLocalRing.ResidueField S) ι j)) : LocalisationVanishes 𝔪 (coh aL N ι n) := by
  have s1 := (hL S T Γ 𝒢 ι (Level.triv S Lθ.K) (Level.triv S K₀) aθ0 a0 (IsLocalRing.ResidueField S) h0 h0n h0i
    (fun _ => rfl) e3 c1).2.1 𝔪 n h𝔪 hd
  have s2 := hD S T Γ 𝒢 ι Lθ aθ aθ0 N 𝔪 n h𝔪 hA hN hχ e2 s1
  obtain ⟨f, hf⟩ := (hL S T Γ 𝒢 ι L Lθ aL aθ N hθ hθn hθi hθχ e1 c2).2.2.2 hθu n
  exact dies_of_injective f hf s2

end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem devChi : CharacterDevissage := by
  intro S T Γ 𝒢 _ _ _ _ _ _ ι L a a₀ N _ _ 𝔪 j h𝔪 hA hN hχ hop hk
  exact FiniteLengthDevissage.dies_coh_of_isFiniteLength ι a a₀ j h𝔪 hχ hop (hk j le_rfl)
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨hN, hA⟩)

end ArithmeticGroupCohomology

end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelTraceInjectivity

theorem homologyMap_injective {R I : Type} [CommRing R] {c : ComplexShape I}
    {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (r : ∀ i, L.X i → K.X i)
    (hd : ∀ i j (y : L.X i), r j (L.d i j y) = K.d i j (r i y))
    (hr : ∀ i (x : K.X i), r i (φ.f i x) = x) (n : I) :
    Function.Injective (HomologicalComplex.homologyMap φ n) := by
  refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ n).hom).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := UniformisedCohomology.ShortComplexDuality.pi_surj (K.sc n) x
  have h1 : HomologicalComplex.homologyMap φ n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap φ n z) :=
    congr(($(HomologicalComplex.homologyπ_naturality φ n)).hom z)
  have h2 : L.iCycles n (HomologicalComplex.cyclesMap φ n z) = φ.f n (K.iCycles n z) :=
    congr(($(HomologicalComplex.cyclesMap_i φ n)).hom z)
  have h3 : L.homologyπ n (HomologicalComplex.cyclesMap φ n z) = 0 := h1.symm.trans hx
  obtain ⟨y, hy⟩ := (UniformisedCohomology.ShortComplexDuality.pi_eq_zero (L.sc n) _).1 h3
  refine (UniformisedCohomology.ShortComplexDuality.pi_eq_zero (K.sc n) z).2 ⟨r _ y, ?_⟩
  have hy' : L.d (c.prev n) n y = φ.f n (K.iCycles n z) := hy.trans h2
  have := hd (c.prev n) n y
  rw [hy', hr] at this
  exact this.symm

def cochainMapValues {R Γ : Type} [CommRing R] [Group Γ] {A B : Rep.{0} R Γ} (P : B.V →+ A.V) (i : ℕ)
    (y : (Fin i → Γ) → B.V) : (Fin i → Γ) → A.V := fun g => P (y g)

theorem cochains_comm {R Γ : Type} [CommRing R] [Group Γ] {A B : Rep.{0} R Γ} (P : B.V →+ A.V)
    (hP : ∀ γ x, P (B.ρ γ x) = A.ρ γ (P x)) (i j : ℕ) (y : (inhomogeneousCochains B).X i) :
    cochainMapValues P j ((inhomogeneousCochains B).d i j y) = (inhomogeneousCochains A).d i j (cochainMapValues P i y) := by
  by_cases h : i + 1 = j
  · subst h
    funext g
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    simp only [cochainMapValues, inhomogeneousCochains.d_hom_apply, map_add, map_sum, hP]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases neg_one_pow_eq_or R ((m : ℕ) + 1) with e | e <;> simp [e]
  · rw [(inhomogeneousCochains B).shape i j h, (inhomogeneousCochains A).shape i j h]
    funext g
    exact map_zero P

variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] {T : Type} [CommRing T] [Algebra S T] {Γ : Type} [Group Γ]
  {L L' : Level S 𝒢} (N : Type) [AddCommGroup N] [Module S N]

def term (L : Level S 𝒢) (F : 𝒢 → N) (g : 𝒢) (k : L.K) : N := ((L.χ k)⁻¹ : Sˣ).val • F (g * k)

variable {N}

theorem term_congr (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩)
    {F : 𝒢 → N} (hF : F ∈ L'.sub N) (g : 𝒢) {k₁ k₂ : L.K}
    (hk : (QuotientGroup.mk k₁ : L.K ⧸ L'.K.subgroupOf L.K) = QuotientGroup.mk k₂) :
    term N L F g k₁ = term N L F g k₂ := by
  have hm := QuotientGroup.eq.1 hk
  have hm' : ((k₁⁻¹ * k₂ : L.K) : 𝒢) ∈ L'.K := Subgroup.mem_subgroupOf.1 hm
  have e₂ : k₂ = k₁ * (k₁⁻¹ * k₂) := by group
  have h1 := hF ⟨_, hm'⟩ (g * k₁)
  have h2 : (L'.χ ⟨_, hm'⟩ : S) = L.χ (k₁⁻¹ * k₂) := hχ ⟨_, hm'⟩
  have h3 : F (g * k₂) = (L.χ (k₁⁻¹ * k₂)).val • F (g * k₁) := by
    rw [← h2, ← h1]
    congr 1
    simp [mul_assoc]
  unfold term
  rw [h3, smul_smul, ← Units.val_mul, map_mul, map_inv]
  congr 2
  simp

def levelTraceFun (L L' : Level S 𝒢) [Fintype (L.K ⧸ L'.K.subgroupOf L.K)] (u : Sˣ) (F : 𝒢 → N) (g : 𝒢) : N :=
  u.val • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, term N L F g q.out

variable [Fintype (L.K ⧸ L'.K.subgroupOf L.K)]

theorem levelTraceFun_mem_sub (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (u : Sˣ)
    {F : 𝒢 → N} (hF : F ∈ L'.sub N) : levelTraceFun L L' u F ∈ L.sub N := by
  intro k g
  have key : ∀ q : L.K ⧸ L'.K.subgroupOf L.K, term N L F (g * k) q.out =
      (L.χ k).val • term N L F g (k • q).out := fun q => by
    have e : (QuotientGroup.mk (k * q.out) : L.K ⧸ L'.K.subgroupOf L.K) = QuotientGroup.mk (k • q).out := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [← term_congr h hχ hF g e]
    unfold term
    rw [smul_smul, ← Units.val_mul, map_mul, mul_inv, mul_inv_cancel_left]
    simp [mul_assoc]
  unfold levelTraceFun
  simp_rw [key]
  rw [← Finset.smul_sum, smul_comm]
  congr 2
  exact Equiv.sum_comp (MulAction.toPerm k) fun q : L.K ⧸ L'.K.subgroupOf L.K => term N L F g q.out

theorem term_of_mem {F : 𝒢 → N} (hF : F ∈ L.sub N) (g : 𝒢) (k : L.K) : term N L F g k = F g := by
  unfold term
  rw [hF k g, smul_smul, ← Units.val_mul]
  simp

theorem levelTraceFun_apply_of_mem {F : 𝒢 → N} (hF : F ∈ L.sub N) (u : Sˣ)
    (hu : u.val * ((L'.K.subgroupOf L.K).index : S) = 1) (g : 𝒢) : levelTraceFun L L' u F g = F g := by
  unfold levelTraceFun
  simp_rw [term_of_mem hF]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
    ← Nat.cast_smul_eq_nsmul S, smul_smul, hu, one_smul]

end LevelTraceInjectivity
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
open scoped TensorProduct
noncomputable section
namespace ArithmeticGroupCohomology
namespace AdicCompletenessTelescope

section cpl
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

def IsCompleteForIterates (u : M →+ M) : Prop :=
  (∀ x, (∀ n, ∃ y, x = u^[n] y) → x = 0) ∧
  ∀ f : ℕ → M, (∀ n, ∃ y, f n - f (n + 1) = u^[n] y) → ∃ L, ∀ n, ∃ y, f n - L = u^[n] y

theorem exists_sub_eq_iterate_telescope (u : M →+ M) (f : ℕ → M) (h : ∀ n, ∃ y, f n - f (n + 1) = u^[n] y) (m k : ℕ) :
    ∃ y, f m - f (m + k) = u^[m] y := by
  induction k with
  | zero => exact ⟨0, by simp [iterate_map_zero]⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h (m + k)
    refine ⟨y + u^[k] z, ?_⟩
    rw [iterate_map_add, ← Function.iterate_add_apply, ← hy, ← hz, ← add_assoc]
    abel

theorem IsCompleteForIterates.of_equiv {u : M →+ M} {u' : M' →+ M'} (hc : IsCompleteForIterates u) (e : M ≃+ M') (h : ∀ x, e (u x) = u' (e x)) :
    IsCompleteForIterates u' := by
  have hs : ∀ n x, e (u^[n] x) = u'^[n] (e x) := fun n x =>
    (Function.Semiconj.iterate_right (f := e) (ga := u) (gb := u') h n) x
  have hs' : ∀ n y, e.symm (u'^[n] y) = u^[n] (e.symm y) := fun n y => by
    apply e.injective; rw [hs]; simp
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · have := hc.1 (e.symm x) fun n => by
      obtain ⟨y, rfl⟩ := hx n
      exact ⟨e.symm y, hs' n y⟩
    simpa using this
  · obtain ⟨L, hL⟩ := hc.2 (fun n => e.symm (f n)) fun n => by
      obtain ⟨y, hy⟩ := hf n
      exact ⟨e.symm y, by rw [← hs', ← hy, map_sub]⟩
    refine ⟨e L, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    refine ⟨e y, ?_⟩
    rw [← hs, ← hy]
    simp

def piMap (ι : Type) (u : M →+ M) : (ι → M) →+ (ι → M) where
  toFun x i := u (x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem piMap_iter (ι : Type) (u : M →+ M) (n : ℕ) (x : ι → M) (i : ι) : (piMap ι u)^[n] x i = u^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem IsCompleteForIterates.pi {u : M →+ M} (hc : IsCompleteForIterates u) (ι : Type) : IsCompleteForIterates (piMap ι u) := by
  refine ⟨fun x hx => funext fun i => hc.1 _ fun n => ?_, fun f hf => ?_⟩
  · obtain ⟨y, hy⟩ := hx n
    exact ⟨y i, by rw [hy, piMap_iter]⟩
  · have h1 : ∀ i, ∃ L, ∀ n, ∃ y, f n i - L = u^[n] y := fun i => hc.2 (fun n => f n i) fun n => by
      obtain ⟨y, hy⟩ := hf n
      exact ⟨y i, by rw [← piMap_iter, ← hy]; rfl⟩
    choose L hL using h1
    refine ⟨L, fun n => ?_⟩
    choose y hy using fun i => hL i n
    exact ⟨y, funext fun i => by rw [piMap_iter, ← hy]; rfl⟩

end cpl

section smul
variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]

abbrev su (M : Type) [AddCommGroup M] [Module T M] (r : T) : M →+ M := DistribSMul.toAddMonoidHom M r

theorem su_iterate_eq_pow_smul (r : T) (n : ℕ) (y : M) : (su M r)^[n] y = r ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

theorem mem_span_pow (r : T) (n : ℕ) (x : M) :
    x ∈ ((Ideal.span {r}) ^ n • ⊤ : Submodule T M) ↔ ∃ y, x = r ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩

theorem adic_iff (r : T) : IsAdicComplete (Ideal.span {r}) M ↔ IsCompleteForIterates (su M r) := by
  constructor
  · intro h
    refine ⟨fun x hx => h.toIsHausdorff.haus' x fun n => ?_, fun f hf => ?_⟩
    · rw [SModEq.zero, mem_span_pow]
      obtain ⟨y, hy⟩ := hx n
      exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩
    · obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec' f (fun {m n} hmn => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [SModEq.sub_mem, mem_span_pow]
        obtain ⟨y, hy⟩ := exists_sub_eq_iterate_telescope _ f hf m k
        exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩)
      refine ⟨L, fun n => ?_⟩
      have := hL n
      rw [SModEq.sub_mem, mem_span_pow] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩
  · intro h
    refine { haus' := fun x hx => h.1 x fun n => ?_, prec' := fun f hf => ?_ }
    · have := hx n
      rw [SModEq.zero, mem_span_pow] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩
    · obtain ⟨L, hL⟩ := h.2 f fun n => by
        have := hf (Nat.le_succ n)
        rw [SModEq.sub_mem, mem_span_pow] at this
        obtain ⟨y, hy⟩ := this
        exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩
      refine ⟨L, fun n => ?_⟩
      rw [SModEq.sub_mem, mem_span_pow]
      obtain ⟨y, hy⟩ := hL n
      exact ⟨y, by rw [hy, su_iterate_eq_pow_smul]⟩

theorem IsCompleteForIterates.quot {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] (r : T) (d : A →ₗ[T] B)
    (hA : IsCompleteForIterates (su A r)) (hB : IsCompleteForIterates (su B r))
    (strict : ∀ (n : ℕ) (a : A), (∃ y, d a = r ^ n • y) → ∃ a' c, a = r ^ n • a' + c ∧ d c = 0) :
    IsCompleteForIterates (su (B ⧸ LinearMap.range d) r) := by
  have mk_iter : ∀ n (y : B), (su (B ⧸ LinearMap.range d) r)^[n] (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (r ^ n • y) := fun n y => by
    rw [su_iterate_eq_pow_smul]; rfl
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : ∀ n, ∃ (a : A) (b' : B), b = d a + r ^ n • b' := fun n => by
      obtain ⟨y, hy⟩ := hx n
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [mk_iter, Submodule.Quotient.eq] at hy
      obtain ⟨a, ha⟩ := hy
      exact ⟨a, y, by rw [ha]; abel⟩
    choose a b' hab using h1
    have h2 : ∀ n, ∃ a' c, a n - a (n + 1) = r ^ n • a' + c ∧ d c = 0 := fun n =>
      strict n _ ⟨r • b' (n + 1) - b' n, by
        have := (hab n).symm.trans (hab (n + 1))
        rw [map_sub, smul_sub, ← mul_smul, ← pow_succ]
        have e1 : d (a n) = d (a (n + 1)) + r ^ (n + 1) • b' (n + 1) - r ^ n • b' n := by
          rw [← this]; abel
        rw [e1]; abel⟩
    choose a' c hac hc using h2
    let s : ℕ → A := fun n => a n + ∑ i ∈ Finset.range n, c i
    have hs : ∀ n, ∃ y, s n - s (n + 1) = (su A r)^[n] y := fun n =>
      ⟨a' n, by
        rw [su_iterate_eq_pow_smul]
        simp only [s, Finset.sum_range_succ]
        have := hac n
        rw [sub_eq_iff_eq_add] at this
        rw [this]; abel⟩
    obtain ⟨L, hL⟩ := hA.2 s hs
    have hds : ∀ n, d (s n) = d (a n) := fun n => by
      simp [s, map_sum, hc]
    have : b - d L = 0 := hB.1 _ fun n => by
      obtain ⟨y, hy⟩ := hL n
      rw [su_iterate_eq_pow_smul] at hy
      refine ⟨b' n + d y, ?_⟩
      rw [su_iterate_eq_pow_smul, smul_add, ← map_smul, ← hy, map_sub, hds, hab n]
      abel
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨L, (sub_eq_zero.1 this).symm⟩
  ·
    have h1 : ∀ n (g : B), Submodule.Quotient.mk (p := LinearMap.range d) g = f n →
        ∃ g' : B, Submodule.Quotient.mk (p := LinearMap.range d) g' = f (n + 1) ∧ ∃ y, g - g' = r ^ n • y := fun n g hg => by
      obtain ⟨y, hy⟩ := hf n
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨g - r ^ n • y, ?_, y, by abel⟩
      rw [mk_iter] at hy
      rw [Submodule.Quotient.mk_sub, hg, ← hy]; abel
    obtain ⟨g₀, hg₀⟩ := Submodule.Quotient.mk_surjective (LinearMap.range d) (f 0)
    let G : ∀ n, {g : B // Submodule.Quotient.mk (p := LinearMap.range d) g = f n} := fun n =>
      Nat.rec ⟨g₀, hg₀⟩ (fun n g => ⟨(h1 n g.1 g.2).choose, (h1 n g.1 g.2).choose_spec.1⟩) n
    have hG : ∀ n, ∃ y, (G n).1 - (G (n + 1)).1 = (su B r)^[n] y := fun n => by
      obtain ⟨y, hy⟩ := (h1 n (G n).1 (G n).2).choose_spec.2
      exact ⟨y, by rw [su_iterate_eq_pow_smul]; exact hy⟩
    obtain ⟨L, hL⟩ := hB.2 (fun n => (G n).1) hG
    refine ⟨Submodule.Quotient.mk L, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    rw [mk_iter, ← (G n).2, ← Submodule.Quotient.mk_sub, ← su_iterate_eq_pow_smul, ← hy]

end smul

theorem finite_adic {O M : Type} [CommRing O] [IsNoetherianRing O] (I : Ideal O) [IsAdicComplete I O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] : IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  let e : O ≃ₗ[O] AdicCompletion I O := AdicCompletion.ofLinearEquiv I O
  let ψ : M ≃ₗ[O] AdicCompletion I M :=
    (TensorProduct.lid O M).symm ≪≫ₗ (e.rTensor M) ≪≫ₗ
      (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars O
  have h1 : AdicCompletion.of I O 1 = 1 := rfl
  have : ⇑(AdicCompletion.of I M) = ψ := by
    funext x
    show _ = AdicCompletion.ofTensorProduct I M (AdicCompletion.of I O 1 ⊗ₜ[O] x)
    rw [AdicCompletion.ofTensorProduct_tmul, h1, one_smul]
  rw [this]
  exact ψ.bijective

end AdicCompletenessTelescope
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HomologyAddEquivTwoRings

theorem homology_addEquiv {R S : Type} [CommRing R] [CommRing S]
    (C : CochainComplex (ModuleCat.{0} R) ℕ) (D : CochainComplex (ModuleCat.{0} S) ℕ)
    (e : ∀ i, C.X i ≃+ D.X i)
    (h : ∀ i j x, e j ((C.d i j).hom x) = (D.d i j).hom (e i x)) (n : ℕ) :
    Nonempty (C.homology n ≃+ D.homology n) := by
  let F := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let G := forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}
  let iso : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj C ≅ (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj D :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (e i).toAddCommGrpIso) (fun i j _ => by
      ext x
      exact (h i j x).symm)
  let i1 : F.obj (C.homology n) ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homology n :=
    ((C.sc n).mapHomologyIso F).symm
  let i2 : ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj D).homology n ≅ G.obj (D.homology n) :=
    (D.sc n).mapHomologyIso G
  let i3 := (HomologicalComplex.homologyFunctor _ _ n).mapIso iso
  exact ⟨(i1 ≪≫ i3 ≪≫ i2).addCommGroupIsoToAddEquiv⟩

theorem d_same (R S Γ : Type) [CommRing R] [CommRing S] [Algebra R S] [Group Γ] (M : Rep S Γ)
    (i j : ℕ) (x : (groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.resSc R M)).X i) :
    ((groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.resSc R M)).d i j).hom x =
      ((groupCohomology.inhomogeneousCochains M).d i j).hom x := by
  by_cases hj : i + 1 = j
  · subst hj
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    funext g
    simp only [inhomogeneousCochains.d_hom_apply]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    have key : ∀ v : M.V, ((-1 : R) ^ ((k : ℕ) + 1)) • (show (ArithmeticGroupCohomology.resSc R M).V from v) =
        ((-1 : S) ^ ((k : ℕ) + 1)) • v := fun v => by
      change algebraMap R S ((-1) ^ ((k : ℕ) + 1)) • v = _
      simp
    exact key _
  · rw [HomologicalComplex.shape _ _ _ hj, HomologicalComplex.shape _ _ _ hj]
    rfl

end ModularityOverCMFields.HomologyAddEquivTwoRings

namespace ArithmeticGroupCohomology

theorem scalInd : ArithmeticGroupCohomology.ScalInd := by
  intro R S Γ _ _ _ _ M j
  exact ModularityOverCMFields.HomologyAddEquivTwoRings.homology_addEquiv (groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.resSc R M))
    (groupCohomology.inhomogeneousCochains M) (fun _ => AddEquiv.refl _)
    (fun i k x => ModularityOverCMFields.HomologyAddEquivTwoRings.d_same R S Γ M i k x) j

end ArithmeticGroupCohomology

end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.FiniteStabilizerRestriction
open ArithmeticGroupCohomology
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]

theorem mem_stab {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {g₀ : 𝒢} {γ : Γ} :
    γ ∈ K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι) ↔ g₀⁻¹ * (ι γ * g₀) ∈ K := by
  simp [Subgroup.mem_comap, mul_assoc]

theorem fin_reps (S H : Subgroup Γ) (hf : (H.subgroupOf S).FiniteIndex) :
    ∃ F : Set Γ, F.Finite ∧ ∀ σ ∈ S, ∃ f ∈ F, f * σ ∈ H := by
  have : Finite (S ⧸ H.subgroupOf S) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨_, Set.finite_range fun c : S ⧸ H.subgroupOf S => ((c.out : S) : Γ)⁻¹, fun σ hσ => ?_⟩
  refine ⟨_, ⟨(QuotientGroup.mk ⟨σ, hσ⟩ : S ⧸ H.subgroupOf S), rfl⟩, ?_⟩
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨σ, hσ⟩ : S ⧸ H.subgroupOf S))
  simpa [Subgroup.mem_subgroupOf] using h

theorem fin_core (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g₀ : 𝒢) (H : Subgroup Γ)
    (hf : (H.subgroupOf (K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι))).FiniteIndex) (s : Finset 𝒢) :
    ∃ F : Set Γ, F.Finite ∧ ∀ γ, (∃ y ∈ s, y⁻¹ * (ι γ * g₀) ∈ K) → ∃ f ∈ F, f * γ ∈ H := by
  classical
  obtain ⟨F₀, hF₀, h₀⟩ := fin_reps _ H hf
  let c : 𝒢 → Γ := fun y => if h : ∃ γ, y⁻¹ * (ι γ * g₀) ∈ K then h.choose else 1
  refine ⟨Set.image2 (fun f y => f * (c y)⁻¹) F₀ (s : Set 𝒢), hF₀.image2 _ s.finite_toSet, ?_⟩
  rintro γ ⟨y, hy, hγ⟩
  have hc : y⁻¹ * (ι (c y) * g₀) ∈ K := by
    have h : ∃ γ, y⁻¹ * (ι γ * g₀) ∈ K := ⟨γ, hγ⟩
    simp only [c, dif_pos h]
    exact h.choose_spec
  have hσ : (c y)⁻¹ * γ ∈ K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι) := by
    rw [mem_stab]
    have := K.mul_mem (K.inv_mem hc) hγ
    convert this using 1
    simp [mul_assoc]
  obtain ⟨f, hf, hfσ⟩ := h₀ _ hσ
  exact ⟨_, ⟨f, hf, y, hy, rfl⟩, by simpa [mul_assoc] using hfσ⟩

def restr {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n) (g₀ : 𝒢) (H : Subgroup Γ)
    (hH : H ≤ K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι))
    (hf : (H.subgroupOf (K.comap ((MulAut.conj g₀⁻¹).toMonoidHom.comp ι))).FiniteIndex) :
    Geom (1 : H →* Unit) ⊤ n where
  D := X.D
  cts := ⟨fun γ => continuous_const_smul (γ : Γ)⟩
  cell := X.cell
  ori m hm γ := X.ori m hm γ
  cnt := by
    have := X.cnt
    infer_instance
  cls := ⟨{()}, fun _ => ⟨1, (), by simp, Subgroup.mem_top _⟩⟩
  prop C hC _ _ := by
    refine ((X.prop C hC g₀ g₀).preimage (f := ((↑) : H → Γ)) Subtype.val_injective.injOn).subset ?_
    rintro γ ⟨hx, -⟩
    exact ⟨hx, mem_stab.1 (hH γ.2)⟩
  free γ x _ h _ := Subtype.ext (X.free γ x g₀ h (mem_stab.1 (hH γ.2)))
  Lin := X.Lin
  Pln := X.Pln
  inc := X.inc
  inc_smul γ := X.inc_smul γ
  uniq := X.uniq
  two := X.two
  ht ℓ _ x := X.ht ℓ g₀ x
  pos ℓ _ x := X.pos ℓ g₀ x
  cont ℓ _ := X.cont ℓ g₀
  inv γ ℓ _ x := by
    have h := X.invK (γ.1 • ℓ) g₀ (γ.1 • x) _ (mem_stab.1 (hH γ.2))
    rw [mul_inv_cancel_left] at h
    exact h.symm.trans (X.inv γ.1 ℓ g₀ x)
  invK _ _ _ _ _ := rfl
  shift _ := ⟨1, one_pos, fun ℓ _ x => by simp⟩
  heightLocallyFinite _ C hC := X.heightLocallyFinite g₀ C hC
  span _ x ℓ ℓ' := X.span g₀ x ℓ ℓ'
  conv₁ ℓ _ ε := X.conv₁ ℓ g₀ ε
  conv₂ W _ ε := X.conv₂ W g₀ ε
  core ε hε := by
    obtain ⟨C, hC, s, h⟩ := X.core ε hε
    obtain ⟨F, hF, hs⟩ := fin_core ι K g₀ H hf s
    refine ⟨⋃ f ∈ F, (fun x : X.D => f • x) '' C,
      hF.isCompact_biUnion fun f _ => hC.image (continuous_const_smul f), {()}, fun _ x hx => ?_⟩
    obtain ⟨γ, hγ, hy⟩ := h g₀ x hx
    obtain ⟨f, hf', hfγ⟩ := hs γ hy
    exact ⟨⟨f * γ, hfγ⟩, Set.mem_iUnion₂.2 ⟨f, hf', _, hγ, (mul_smul f γ x).symm⟩, (), by simp, Subgroup.mem_top _⟩

end ModularityOverCMFields.FiniteStabilizerRestriction
namespace ArithmeticGroupCohomology
theorem geomRestr : ArithmeticGroupCohomology.GeomRestr := fun _ _ _ _ _ _ _ X g₀ H hH hf => ⟨ModularityOverCMFields.FiniteStabilizerRestriction.restr X g₀ H hH hf⟩
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
noncomputable section
namespace ModularityOverCMFields.ZModCoefficientIso

variable {Γ : Type} [Group Γ]

def toZMod (m : ℕ) (M : Rep ℤ Γ) (h : ∀ x : M.V, m • x = 0) : Rep (ZMod m) Γ :=
  letI : Module (ZMod m) M.V := AddCommGroup.zmodModule h
  Rep.of (k := ZMod m) (X := M.V)
  { toFun := fun g => (M.ρ g).toAddMonoidHom.toZModLinearMap m
    map_one' := LinearMap.ext fun x => by simp
    map_mul' := fun a b => LinearMap.ext fun x => by simp }

theorem toZMod_apply (m : ℕ) (M : Rep ℤ Γ) (h : ∀ x : M.V, m • x = 0) (g : Γ) (x : M.V) :
    (toZMod m M h).ρ g x = M.ρ g x := rfl

def isoRestrictScalarsToZMod (m : ℕ) (M : Rep ℤ Γ) (h : ∀ x : M.V, m • x = 0) : M ≅ ArithmeticGroupCohomology.resSc ℤ (toZMod m M h) :=
  let e := AddEquiv.toIntLinearEquiv (modM := M.hV2) (modM₂ := (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).hV2)
      (AddEquiv.refl M.V : M.V ≃+ (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).V)
  @Rep.mkIso ℤ Γ _ _ _ _ _ _ M.hV2 (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).hV2 M.ρ (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).ρ
    (letI : Module ℤ M.V := M.hV2
     letI : Module ℤ (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).V := (ArithmeticGroupCohomology.resSc ℤ (toZMod m M h)).hV2
     { e with isIntertwining' := fun _ => LinearMap.ext fun _ => rfl })

theorem inj_fin {A B : Type} (f : A → B) (hf : Function.Injective f) (j n : ℕ)
    (h : Finite B ∧ (n < j → Subsingleton B)) : Finite A ∧ (n < j → Subsingleton A) :=
  ⟨by have := h.1; exact Finite.of_injective f hf,
   fun hj => by have := h.2 hj; exact hf.subsingleton⟩

end ModularityOverCMFields.ZModCoefficientIso

namespace ArithmeticGroupCohomology

theorem finLocI (hR : ArithmeticGroupCohomology.ResInj) (hS : ArithmeticGroupCohomology.ScalInd) : ArithmeticGroupCohomology.FinLocI := by
  intro Γ _ Γ' n l r M _ hfi hl hp hfin hkill hyp j
  have hk : ∀ x : M.V, (l ^ r) • x = 0 := fun x => by
    have := hkill x
    rwa [show ((l : ℤ) ^ r) = ((l ^ r : ℕ) : ℤ) by push_cast; rfl, Nat.cast_smul_eq_nsmul] at this
  let N := ModularityOverCMFields.ZModCoefficientIso.toZMod (l ^ r) M hk
  let M' : Rep ℤ Γ' := ArithmeticGroupCohomology.resSc ℤ (Rep.res Γ'.subtype N)
  have hu : IsUnit ((Γ'.index : ℕ) : ZMod (l ^ r)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hl).symm.pow_right r)
  have hinj := hR (ZMod (l ^ r)) Γ Γ' N hfi hu j
  have hM' : Finite M'.V := hfin
  have hkM' : ∀ x : M'.V, (l ^ r : ℤ) • x = 0 := fun x => hkill x
  obtain ⟨e2⟩ := hS ℤ (ZMod (l ^ r)) Γ N j
  obtain ⟨e3⟩ := hS ℤ (ZMod (l ^ r)) Γ' (Rep.res Γ'.subtype N) j
  let e1 := ((groupCohomology.functor ℤ Γ j).mapIso (ModularityOverCMFields.ZModCoefficientIso.isoRestrictScalarsToZMod (l ^ r) M hk)).toLinearEquiv
  exact ModularityOverCMFields.ZModCoefficientIso.inj_fin (fun x => e3.symm ((groupCohomology.map Γ'.subtype (𝟙 (Rep.res Γ'.subtype N)) j).hom (e2 (e1 x))))
    (e3.symm.injective.comp (hinj.comp (e2.injective.comp e1.injective))) j n (hyp M' j hM' hkM')

end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.TorsionCohomologyFiniteness
open ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {G : Type} [Group G]
def FZ (n j : ℕ) (A : Type) : Prop := Finite A ∧ (n < j → Subsingleton A)
theorem FZ.of_inj {n j : ℕ} {A B : Type} (f : A → B) (hf : Function.Injective f) (h : FZ n j B) : FZ n j A :=
  ⟨have := h.1; Finite.of_injective f hf, fun hj => have := h.2 hj; hf.subsingleton⟩
theorem FZ.of_exact {n j : ℕ} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Function.Exact f g) (hA : FZ n j A) (hC : FZ n j C) : FZ n j B := by
  refine ⟨?_, fun hj => ?_⟩
  · have := hA.1
    have := hC.1
    refine Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers g (Set.toFinite _) ?_)
    rintro _ ⟨b, -, rfl⟩
    refine (Set.finite_range fun a => b + f a).subset ?_
    rintro y ⟨-, hy⟩
    obtain ⟨a, ha⟩ := (h (y - b)).1 (by simpa [sub_eq_zero] using hy)
    exact ⟨a, by simp [ha]⟩
  · have := hA.2 hj
    have := hC.2 hj
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, ha⟩ := (h (x - y)).1 (Subsingleton.elim _ _)
    have : f a = 0 := by rw [Subsingleton.elim a 0, map_zero]
    exact sub_eq_zero.1 (ha.symm.trans this)
theorem FZ.FZ_groupCohomology_of_shortExact {A B C : Rep.{0} ℤ G} (E : RepShortExact A B C) {n j : ℕ} (hA : FZ n j (groupCohomology A j))
    (hC : FZ n j (groupCohomology C j)) : FZ n j (groupCohomology B j) :=
  FZ.of_exact (E.i.coh j).toAddMonoidHom (E.p.coh j).toAddMonoidHom (E.ex2 j) hA hC
theorem coh_sub (M : Rep.{0} ℤ G) (h : Subsingleton M.V) (j : ℕ) : Subsingleton (groupCohomology M j) := by
  have h1 : Subsingleton (cocycles M j) := ⟨fun a b =>
    (ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance (funext fun _ => Subsingleton.elim _ _)⟩
  exact ((ModuleCat.epi_iff_surjective (π M j)).1 inferInstance).subsingleton
def permHom (M : Rep.{0} ℤ G) : G →* Equiv.Perm M.V where
  toFun g := ⟨M.ρ g, M.ρ g⁻¹, fun x => by simp [← Module.End.mul_apply, ← map_mul],
    fun x => by simp [← Module.End.mul_apply, ← map_mul]⟩
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
theorem permHom_apply (M : Rep.{0} ℤ G) (g : G) (x : M.V) : permHom M g x = M.ρ g x := rfl
theorem exists_tors {V : Type} [AddCommGroup V] (l : ℕ) (r : ℕ) : ∀ y : V, y ≠ 0 → (l ^ r : ℤ) • y = 0 →
    ∃ m : ℤ, m • y ≠ 0 ∧ (l : ℤ) • (m • y) = 0 := by
  induction r with
  | zero => intro y h0 h; simp at h; exact absurd h h0
  | succ r ih =>
    intro y h0 h
    by_cases hl : (l : ℤ) • y = 0
    · exact ⟨1, by simpa using h0, by simpa using hl⟩
    · obtain ⟨m, h1, h2⟩ := ih _ hl (by rw [smul_smul, ← pow_succ]; exact h)
      exact ⟨m * l, by rwa [mul_smul], by rwa [mul_smul]⟩
theorem exists_fixed (l r : ℕ) [Fact l.Prime] (M : Rep.{0} ℤ G) [Finite M.V] (hk : ∀ x : M.V, (l ^ r : ℤ) • x = 0)
    (hp : ∀ g : G, ∃ k : ℕ, ∀ x, M.ρ (g ^ (l ^ k)) x = x) (h0 : Nontrivial M.V) :
    ∃ x : M.V, x ≠ 0 ∧ (l : ℤ) • x = 0 ∧ ∀ g, M.ρ g x = x := by
  have hl : l.Prime := Fact.out
  have hQ : IsPGroup l (permHom M).range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk'⟩ := hp g
    refine ⟨k, Subtype.ext ?_⟩
    ext x
    have : (permHom M g) ^ (l ^ k) = permHom M (g ^ (l ^ k)) := (map_pow _ _ _).symm
    show ((permHom M g) ^ (l ^ k)) x = x
    rw [this]
    exact hk' x
  have hd : l ∣ Nat.card M.V := by
    obtain ⟨y, hy⟩ := exists_ne (0 : M.V)
    obtain ⟨m, h1, h2⟩ := exists_tors l r y hy (hk y)
    have h3 : addOrderOf (m • y) = l := addOrderOf_eq_prime (by simpa [natCast_zsmul] using h2) h1
    exact h3 ▸ addOrderOf_dvd_natCard _
  have hz : (0 : M.V) ∈ MulAction.fixedPoints (permHom M).range M.V := by
    rintro ⟨_, g, rfl⟩
    exact map_zero (M.ρ g)
  obtain ⟨b, hb, hb0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd hz
  obtain ⟨m, h1, h2⟩ := exists_tors l r b hb0.symm (hk b)
  refine ⟨m • b, h1, h2, fun g => ?_⟩
  have : M.ρ g b = b := hb ⟨permHom M g, g, rfl⟩
  rw [map_zsmul, this]
def incl (l : ℕ) (M : Rep.{0} ℤ G) (x : M.V) (hx : (l : ℤ) • x = 0) : ZMod l →+ M.V :=
  ZMod.lift l ⟨zmultiplesHom M.V x, by simpa using hx⟩
theorem incl_cast (l : ℕ) (M : Rep.{0} ℤ G) (x : M.V) (hx : (l : ℤ) • x = 0) (m : ℤ) :
    incl l M x hx (m : ZMod l) = m • x := by
  simp [incl]
def toL {A B : Type} [AddCommGroup A] [AddCommGroup B] {iA : Module ℤ A} {iB : Module ℤ B} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := map_add f
  map_smul' n x := by
    obtain rfl := Subsingleton.elim iA (AddCommGroup.toIntModule A)
    obtain rfl := Subsingleton.elim iB (AddCommGroup.toIntModule B)
    exact f.toIntLinearMap.map_smul n x
theorem rho_zsmul (M : Rep.{0} ℤ G) (g : G) (m : ℤ) (x : M.V) : M.ρ g (m • x) = m • M.ρ g x :=
  map_zsmul (M.ρ g).toAddMonoidHom m x
def line (l : ℕ) (M : Rep.{0} ℤ G) (x : M.V) (hx : (l : ℤ) • x = 0) (hf : ∀ g, M.ρ g x = x) :
    EquivariantRepMap (MonoidHom.id G) (Rep.trivial ℤ G (ZMod l)) M where
  l := toL (incl l M x hx)
  h g z := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    show incl l M x hx (m : ZMod l) = M.ρ g (incl l M x hx (m : ZMod l))
    rw [incl_cast, rho_zsmul, hf]
def cokernelShortExact₂ {T : Type} [CommRing T] {A B : Rep.{0} T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) (h : Function.Injective φ.l) :
    RepShortExact A B (cokernelRep₂ φ) :=
  ⟨φ, ⟨(LinearMap.range φ.l).mkQ, fun _ _ => rfl⟩, h, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
theorem devis (l : ℕ) [Fact l.Prime] (n : ℕ)
    (ht : ∀ j, FZ n j (groupCohomology (Rep.trivial ℤ G (ZMod l)) j)) (c : ℕ) :
    ∀ (M : Rep.{0} ℤ G) (r : ℕ), Nat.card M.V = c → Finite M.V → (∀ x : M.V, (l ^ r : ℤ) • x = 0) →
      (∀ g : G, ∃ k : ℕ, ∀ x, M.ρ (g ^ (l ^ k)) x = x) → ∀ j, FZ n j (groupCohomology M j) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro M r hc hfin hk hp j
  by_cases h0 : Nontrivial M.V
  · obtain ⟨x, hx0, hx, hf⟩ := exists_fixed l r M hk hp h0
    have hl : (l : ℕ).Prime := Fact.out
    let φ := line l M x hx hf
    have hinj : Function.Injective φ.l := by
      show Function.Injective (incl l M x hx)
      refine (injective_iff_map_eq_zero (incl l M x hx)).2 fun z hz => ?_
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      rw [incl_cast] at hz
      have h3 : addOrderOf x = l := addOrderOf_eq_prime (by simpa [natCast_zsmul] using hx) hx0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m l).2 (h3 ▸ addOrderOf_dvd_iff_zsmul_eq_zero.2 hz)
    let E : RepShortExact (Rep.trivial ℤ G (ZMod l)) M (cokernelRep₂ φ) := cokernelShortExact₂ φ hinj
    have hsurj : Function.Surjective E.p.l := E.surj
    have hfinC : Finite (cokernelRep₂ φ).V := Finite.of_surjective _ hsurj
    have hlt : Nat.card (cokernelRep₂ φ).V < c := by
      by_contra hge
      have hb := hsurj.bijective_of_nat_card_le (hc.le.trans (not_lt.1 hge))
      have : E.p.l (φ.l 1) = E.p.l 0 := by rw [map_zero]; exact E.ex.apply_apply_eq_zero 1
      have h1 := hinj (hb.1 this |>.trans (map_zero φ.l).symm)
      exact one_ne_zero h1
    refine FZ.FZ_groupCohomology_of_shortExact E (ht j) (ih _ hlt (cokernelRep₂ φ) r rfl hfinC ?_ ?_ j)
    · intro y
      obtain ⟨y, rfl⟩ := hsurj y
      exact (map_zsmul E.p.l _ y).symm.trans (by rw [hk, map_zero])
    · intro g
      obtain ⟨k, hk'⟩ := hp g
      refine ⟨k, fun y => ?_⟩
      obtain ⟨y, rfl⟩ := hsurj y
      exact (E.p.h _ y).symm.trans (congrArg _ (hk' y))
  · have hs : Subsingleton M.V := not_nontrivial_iff_subsingleton.1 h0
    have := coh_sub M hs j
    exact ⟨Finite.of_subsingleton, fun _ => inferInstance⟩
end ModularityOverCMFields.TorsionCohomologyFiniteness
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.TorsionCohomologyFiniteness
open ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {G G' : Type} [Group G] [Group G']
def cohEqT {T : Type} [CommRing T] (e : G ≃* G') (A : Rep.{0} T G) (B : Rep.{0} T G') (f : A.V ≃ₗ[T] B.V)
    (h : ∀ g x, f (A.ρ g x) = B.ρ (e g) (f x)) (j : ℕ) : groupCohomology A j ≃ₗ[T] groupCohomology B j :=
  (groupCohomology.mapIso (A := B) (B := A) e f (fun g => LinearMap.ext fun x => h g x) j).toLinearEquiv
def toLE {A B : Type} [AddCommGroup A] [AddCommGroup B] {iA : Module ℤ A} {iB : Module ℤ B} (f : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { toL f.toAddMonoidHom with
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv }
def cohEq (e : G ≃* G') (A : Rep.{0} ℤ G) (B : Rep.{0} ℤ G') (f : A.V ≃+ B.V)
    (h : ∀ g x, f (A.ρ g x) = B.ρ (e g) (f x)) (j : ℕ) : groupCohomology A j ≃+ groupCohomology B j :=
  (cohEqT e A B (toLE f) h j).toAddEquiv
def repZModOfTorsion (N : ℕ) (M : Rep.{0} ℤ G) (h : ∀ x : M.V, N • x = 0) : Rep.{0} (ZMod N) G :=
  letI : Module (ZMod N) M.V := AddCommGroup.zmodModule h
  Rep.of (k := ZMod N) (X := M.V)
  { toFun := fun g => (M.ρ g).toAddMonoidHom.toZModLinearMap N
    map_one' := LinearMap.ext fun x => by simp
    map_mul' := fun a b => LinearMap.ext fun x => by simp }
theorem fz_groupCohomology_iff_repZModOfTorsion (hS : ScalInd) (N : ℕ) (M : Rep.{0} ℤ G) (h : ∀ x : M.V, N • x = 0) (j n : ℕ) :
    FZ n j (groupCohomology M j) ↔ FZ n j (groupCohomology (repZModOfTorsion N M h) j) := by
  obtain ⟨e⟩ := hS ℤ (ZMod N) G (repZModOfTorsion N M h) j
  let c := cohEq (MulEquiv.refl G) M (resSc ℤ (repZModOfTorsion N M h)) (AddEquiv.refl M.V) (fun _ _ => rfl) j
  exact ⟨fun H => H.of_inj _ (c.symm.toEquiv.injective.comp e.symm.toEquiv.injective),
    fun H => H.of_inj _ (e.toEquiv.injective.comp c.toEquiv.injective)⟩
theorem scal_res (hS : ScalInd) (N : ℕ) (M : Rep.{0} ℤ G) (h : ∀ x : M.V, N • x = 0) (H : Subgroup G) (j n : ℕ) :
    FZ n j (groupCohomology (Rep.res H.subtype M) j) → FZ n j (groupCohomology (Rep.res H.subtype (repZModOfTorsion N M h)) j) := by
  obtain ⟨e⟩ := hS ℤ (ZMod N) H (Rep.res H.subtype (repZModOfTorsion N M h)) j
  let c := cohEq (MulEquiv.refl H) (Rep.res H.subtype M) (resSc ℤ (Rep.res H.subtype (repZModOfTorsion N M h)))
    (AddEquiv.refl M.V) (fun _ _ => rfl) j
  exact fun F => F.of_inj _ (c.symm.toEquiv.injective.comp e.symm.toEquiv.injective)
def evalAtPointEquiv (Λ : Type) [Field Λ] (K : Subgroup Unit) : Fn (Level.triv Λ K).scalarHeckeAction Λ ≃+ Λ where
  toFun f := f.val ()
  invFun z := ⟨fun _ => z, fun k g => by simp [Level.triv]⟩
  left_inv f := Fn.ext fun g => rfl
  right_inv z := rfl
  map_add' _ _ := rfl
theorem triv_of_top (hS : ScalInd) (l : ℕ) [Fact l.Prime] (H : Type) [Group H] (H' : Type) [Group H'] (e : H ≃* H') (n j : ℕ)
    (h : FZ n j (coh (Level.triv (ZMod l) (⊤ : Subgroup Unit)).scalarHeckeAction (ZMod l) (1 : H' →* Unit) j)) :
    FZ n j (groupCohomology (Rep.trivial ℤ H (ZMod l)) j) := by
  obtain ⟨e'⟩ := hS ℤ (ZMod l) H' (coef (Level.triv (ZMod l) (⊤ : Subgroup Unit)).scalarHeckeAction (ZMod l) (1 : H' →* Unit)) j
  let c := cohEq e (Rep.trivial ℤ H (ZMod l))
    (resSc ℤ (coef (Level.triv (ZMod l) (⊤ : Subgroup Unit)).scalarHeckeAction (ZMod l) (1 : H' →* Unit)))
    (evalAtPointEquiv (ZMod l) ⊤).symm (fun _ _ => rfl) j
  exact h.of_inj _ (e'.toEquiv.injective.comp c.toEquiv.injective)
theorem core {Γ : Type} [Group Γ] (S : Subgroup Γ) (n l r : ℕ) (M : Rep.{0} ℤ S)
    (h : ∀ Γ' : Subgroup Γ, Γ' ≤ S → (Γ'.subgroupOf S).FiniteIndex → Nonempty (Geom (1 : Γ' →* Unit) ⊤ n))
    (hR : ArithmeticGroupCohomology.ResInj) (hS : ArithmeticGroupCohomology.ScalInd) (hT : TopFin) (hl : l.Prime) (hfin : Finite M.V)
    (hk : ∀ x : M.V, (l ^ r : ℤ) • x = 0) (j : ℕ) : FZ n j (groupCohomology M j) := by
  haveI : Fact l.Prime := ⟨hl⟩
  haveI := hfin
  let φ := permHom M
  let P : Sylow l φ.range := default
  let H : Subgroup S := (P : Subgroup φ.range).comap φ.rangeRestrict
  have hidx : H.index = (P : Subgroup φ.range).index :=
    Subgroup.index_comap_of_surjective _ φ.rangeRestrict_surjective
  have hnd : ¬ l ∣ H.index := hidx ▸ P.not_dvd_index
  have hfi : H.FiniteIndex := ⟨by rw [hidx]; exact Subgroup.index_ne_zero_of_finite⟩
  have hp : ∀ g : H, ∃ k : ℕ, ∀ x, (Rep.res H.subtype M).ρ (g ^ (l ^ k)) x = x := by
    intro g
    obtain ⟨k, hk'⟩ := P.isPGroup' ⟨φ.rangeRestrict g.1, g.2⟩
    refine ⟨k, fun x => ?_⟩
    have h1 : φ ((g : S) ^ (l ^ k)) = 1 := by
      have := congrArg (fun y : P => ((y : φ.range) : Equiv.Perm M.V)) hk'
      simpa using this
    exact congrArg (fun p : Equiv.Perm M.V => p x) h1
  let Γ' : Subgroup Γ := H.map S.subtype
  have hsub : Γ'.subgroupOf S = H := Subgroup.comap_map_eq_self_of_injective S.subtype_injective H
  obtain ⟨X'⟩ := h Γ' (Subgroup.map_subtype_le H) (by rw [hsub]; exact hfi)
  have ht : ∀ j, FZ n j (groupCohomology (Rep.trivial ℤ H (ZMod l)) j) := fun j =>
    triv_of_top hS l H Γ' (H.equivMapOfInjective S.subtype S.subtype_injective) n j
      (hT Γ' Unit 1 ⊤ n X' (ZMod l) j)
  have hk' : ∀ x : (Rep.res H.subtype M).V, (l ^ r : ℤ) • x = 0 := hk
  have h1 := devis l n ht _ (Rep.res H.subtype M) r rfl hfin hk' hp j
  have hN : ∀ x : M.V, (l ^ r) • x = 0 := fun x => by
    have := hk x
    rwa [← Nat.cast_pow, natCast_zsmul] at this
  have h2 := scal_res hS (l ^ r) M hN H j n h1
  have hu : IsUnit (H.index : ZMod (l ^ r)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hnd).symm)
  exact (fz_groupCohomology_iff_repZModOfTorsion hS (l ^ r) M hN j n).2 (h2.of_inj _ (hR (ZMod (l ^ r)) S H (repZModOfTorsion _ M hN) hfi hu j))
end ModularityOverCMFields.TorsionCohomologyFiniteness
namespace ArithmeticGroupCohomology
theorem finLoc_of (h : ArithmeticGroupCohomology.GeomRestr) (hR : ArithmeticGroupCohomology.ResInj) (hS : ArithmeticGroupCohomology.ScalInd) : ArithmeticGroupCohomology.FinLoc := by
  intro Γ 𝒢 _ _ ι K n X g₀ l r M hT hl hfin hk j
  exact ModularityOverCMFields.TorsionCohomologyFiniteness.core _ n l r M (fun Γ' a b => h Γ 𝒢 ι K n X g₀ Γ' a b) hR hS hT hl hfin hk j
end ArithmeticGroupCohomology
namespace ModularityOverCMFields
end ModularityOverCMFields
end
end
