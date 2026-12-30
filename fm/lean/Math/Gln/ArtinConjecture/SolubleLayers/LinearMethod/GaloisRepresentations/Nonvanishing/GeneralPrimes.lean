import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Existence
noncomputable section
namespace ArtinSoluble.L.Rep.KatzDeterminantNonvanishing
open R.Moduli R.Setting Iwasawa IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T Q Z : Set (Place p)} {E : ImagQuad p} {v w : Place p} {x y φ : D.GK}
local notation "𝐙" => Multiplicative ℤ_[p]

theorem ae_ne {M : Type} [CommGroup M] [IsMulTorsionFree M] {a b : M} (h : a ≠ 1 ∨ b ≠ 1) : ∀ᶠ n : ℕ in cofinite, a * b ^ n ≠ 1 := by
  by_cases e : b = 1
  · simp_all
  simpa only [Ne, mul_eq_one_iff_eq_inv'] using
    (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree e)).tendsto_cofinite.eventually (eventually_cofinite_ne a⁻¹)

section
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] {φ τ : G} {θ θ' : Iwasawa (ZMod p) G}

theorem exists_kill (a f : G →ₜ* 𝐙) (h : a φ ≠ 1) : ∃ b : G →ₜ* 𝐙, b φ = 1 ∧ ∀ x, a x = 1 → (b x = 1 ↔ f x = 1) :=
  ⟨⟨.mk' (fun x => .ofAdd ((a φ).toAdd * (f x).toAdd - (f φ).toAdd * (a x).toAdd)) fun _ _ => by
      rw [← ofAdd_add]; congr 1; simp only [map_mul, toAdd_mul]; ring,
    continuous_ofAdd.comp ((continuous_const.mul (continuous_toAdd.comp f.continuous)).sub (continuous_const.mul (continuous_toAdd.comp a.continuous)))⟩,
    ofAdd_eq_one.2 (by ring), fun x e => ofAdd_eq_one.trans (by simp [e, h])⟩

theorem exists_all {ι : Type} (x : ι → G) (h : ∀ i, ∃ a : G →ₜ* 𝐙, a φ = 1 ∧ a (x i) ≠ 1) (s : Finset ι) :
    ∃ a : G →ₜ* 𝐙, a φ = 1 ∧ ∀ i ∈ s, a (x i) ≠ 1 := by
  classical
  refine s.induction_on ⟨1, rfl, by simp⟩ fun i s _ ⟨a, a1, ha⟩ => ?_
  obtain ⟨b, b1, hb⟩ := h i
  obtain ⟨n, hn⟩ := ((insert i s).eventually_all.2 fun j m => ae_ne (b := b (x j)) ((Finset.mem_insert.1 m).symm.imp (ha j) fun e => by rwa [e])).exists
  exact ⟨a * b ^ n, by simp [a1, b1], by simpa using hn⟩

def IsPrimitiveOnQuotient (φ : G) (θ : Iwasawa (ZMod p) G) : Prop :=
  ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (c : G →ₜ* H), c φ = 1 ∧ IsPrimitive (push (ZMod p) c θ)

theorem IsPrimitiveOnQuotient.of_push (π : G →ₜ* H) : IsPrimitiveOnQuotient (π φ) (push (ZMod p) π θ) → IsPrimitiveOnQuotient φ θ :=
  fun ⟨K, _, _, z, c, e, h⟩ => ⟨K, _, _, z, c.comp π, e, by rwa [← push_push]⟩

theorem IsPrimitiveOnQuotient.of_dvd (d : θ ∣ θ') : IsPrimitiveOnQuotient φ θ' → IsPrimitiveOnQuotient φ θ := fun ⟨K, _, _, z, c, e, h⟩ => ⟨K, _, _, z, c, e, primitive_of_dvd (map_dvd _ d) h⟩

theorem IsPrimitiveOnQuotient.mul : IsPrimitiveOnQuotient φ θ → IsPrimitiveOnQuotient φ θ' → IsPrimitiveOnQuotient φ (θ * θ') := fun ⟨H, _, _, _, c, e, h⟩ ⟨K, _, _, _, c', e', h'⟩ =>
  ⟨H × K, inferInstance, inferInstance, inferInstance, c.prod c', Prod.ext e e', by
    rw [map_mul]; exact isPrimitive_mul.2 ⟨.of_push (.fst H K) (by rw [push_push]; exact h), .of_push (.snd H K) (by rw [push_push]; exact h')⟩⟩

theorem IsPrimitiveOnQuotient.prod {ι : Type} [Fintype ι] {θ : ι → Iwasawa (ZMod p) G} (h : ∀ i, IsPrimitiveOnQuotient φ (θ i)) : IsPrimitiveOnQuotient φ (∏ i, θ i) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) ⟨𝐙, inferInstance, inferInstance, inferInstance, 1, rfl, .of_isUnit (by simp)⟩ fun i _ => h i

theorem IsPrimitiveOnQuotient.notMem : IsPrimitiveOnQuotient φ θ → θ ∉ (Ideal.span {of (ZMod p) φ - 1}).radical := fun ⟨H, _, _, _, c, e, h⟩ ⟨n, m⟩ =>
  primitive_iff.1 h ⟨n, by simpa [e] using map_dvd (push (ZMod p) c) (Ideal.mem_span_singleton.1 m)⟩
end

theorem isOver (D : Setting p) : D.B.Over D.K.toSubgroup := inferInstance

def el (D : Setting p) : D.GK →* Multiplicative ℚ_[p] :=
  .mk' (fun x => .ofAdd (D.B.ell x)) fun x y => D.B.ell_mul ((isOver D).le_E x.2) ((isOver D).le_E y.2)

theorem el_cK_eq_inv : el D (D.cK x) = (el D x)⁻¹ := by
  have : D.c ∉ D.E.E := D.c_notMem_E
  change D.B.ell (D.c * x * D.c⁻¹) = -D.B.ell x
  rw [D.B.ell_conj, Base.sign, if_neg (D.E_eq ▸ this)]; simp

theorem of_cl (hS : pPlaces p ⊆ S) (e : toCl _ S x = toCl _ S y) : D.toΓ x = D.toΓ y ∧ el D x = el D y :=
  have := isOver D
  have l := (D.B.hasEll_cl (L := D.K) hS).ellOn_apply
  ⟨by simpa using congrArg (D.clToΓ hS) e, (l x).symm.trans (e ▸ l y)⟩

theorem cl_frob (n : v ∉ S) (hx : v.IsFrob D.K x) (hy : v.IsFrob D.K y) : toCl _ S x = toCl _ S y := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_I n (hx.isFrob_iff.1 hy).1

theorem cl_ram (h : x.1⁻¹ * y ∈ ramKer D.K S) : toCl _ S x = toCl _ S y := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer h

theorem map_toCl (h : S ⊆ T) (x : D.GK) : Cl.map le_rfl h (toCl _ T x) = toCl _ S x := by simpa using Cl.map_cl le_rfl h x.2

theorem exists_at_p (φ : D.GK) (h : v ∈ pPlaces p) : ∃ x : D.GK, x.1 ∈ v.I ∧ ∃ α : D.Γ →ₜ* 𝐙, α (D.toΓ φ) = 1 ∧ α (D.toΓ x) ≠ 1 := by
  obtain ⟨g, b, hg, hb⟩ := D.local_rank h (n := 2) (by have := D.seven_le; omega)
  by_cases e : b 0 (D.toΓ φ) = 1
  · exact ⟨_, hg 0, _, e, by simp [hb]⟩
  obtain ⟨a, e, k⟩ := exists_kill _ (b 1) e
  exact ⟨_, hg 1, a, e, by rw [Ne, k] <;> simp [hb]⟩

variable (α : D.Γ →ₜ* Multiplicative ℤ_[p])

def Gen (x : D.GK) : Prop := α (D.toΓ x) ≠ 1 ∧ el D x ≠ 1

structure IsAdmissiblePrime (w v : Place p) : Prop where
  tame : v ∉ pPlaces p
  deep : v.IsDeep D.K
  ne : ∀ g : 𝔾 p, g • v ≠ w
  gen : ∃ x : D.GK, v.IsFrob D.K x ∧ Gen α x

def EventuallyInModuli (w : Place p) (P : Set (Place p) → Prop) : Prop :=
  ∃ Q, IsPrimeSet D.K.toSubgroup Q ∧ (∀ v ∈ Q, IsAdmissiblePrime α w v) ∧ ∀ S, D.IsGoodModulus S → Q ⊆ S → P S

variable {α}

theorem Gen.congr (h : Gen α x) (hS : pPlaces p ⊆ S) (e : toCl _ S x = toCl _ S y) : Gen α y := by simpa only [Gen, of_cl hS e] using h

theorem IsAdmissiblePrime.smul (h : IsAdmissiblePrime α w v) {k} (hk : k ∈ D.K.toSubgroup) : IsAdmissiblePrime α w (k • v) :=
  let ⟨x, f, g⟩ := h.gen
  ⟨by simpa using h.tame, h.deep.smul hk, fun g => mul_smul g k v ▸ h.ne _, ⟨k, hk⟩ * x * ⟨k, hk⟩⁻¹, f.smul hk, by simpa [Gen] using g⟩

theorem c_norm (x) : D.c * x * D.c⁻¹ ∈ D.K.toSubgroup ↔ x ∈ D.K.toSubgroup :=
  ⟨fun e => by simpa [mul_assoc] using D.conj_mem_K (inv_mem D.c_mem_F) e, D.conj_mem_K D.c_mem_F⟩

theorem IsAdmissiblePrime.conj (h : IsAdmissiblePrime α w v) : IsAdmissiblePrime α w (D.c • v) :=
  let ⟨x, f, g⟩ := h.gen
  ⟨by simpa using h.tame, h.deep.conj c_norm, fun g => mul_smul g D.c v ▸ h.ne _, D.cK x, f.conj c_norm,
    by simpa [Gen, el_cK_eq_inv, show D.toΓ (D.cK x) = (D.toΓ x)⁻¹ from D.toT_cK_eq_inv ..] using g⟩

theorem good (hQ : IsPrimeSet D.K.toSubgroup Q) (h : ∀ v ∈ Q, IsAdmissiblePrime α w v) : D.IsGoodModulus (D.pR ∪ Q) :=
  Fresh.isGoodModulus (Z := ∅) ⟨hQ, fun v m => let ⟨t, d, _, x, f, g⟩ := h v m; ⟨⟨t, x, f.mem_D, x.2, ne_one_of_map g.1⟩, d, fun _ => id⟩⟩ D.isGoodModulus_basePlaces

theorem EventuallyInModuli.and {P P'} : EventuallyInModuli α w P → EventuallyInModuli α w P' → EventuallyInModuli α w fun S => P S ∧ P' S := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
  ⟨_, a.union a', fun v m => m.elim (b v) (b' v), fun S g l => (Set.union_subset_iff.1 l).imp (c S g) (c' S g)⟩

theorem of_aux {P : D.GK → Prop} (hT : IsLevel D.K T) (h : Aux.IsAux D.K (T ∪ w.prime D.K) (Subtype.val '' {x | Gen α x ∧ P x}) Q)
    (d : ∀ v ∈ Q, v.IsDeep D.K) (v) (m : v ∈ Q) : IsAdmissiblePrime α w v := by
  obtain ⟨y, f⟩ := Place.exists_isFrob D.K v
  obtain ⟨_, ⟨x, g, rfl⟩, -, e⟩ := h.cl_frob m f
  exact ⟨fun k => h.avoid v m 1 (.inl (hT.pPlaces_subset (by simpa))), d v m, fun g e => h.avoid v m g (.inr (e ▸ Place.mem_prime_self _ _)),
    ⟨y, f.1⟩, f, g.1.congr hT.pPlaces_subset (by rw [← cl_coe, ← cl_coe]; exact (e _ Set.subset_union_left).symm)⟩

theorem exists_gen {γ} (h : α γ ≠ 1) : ∃ z : D.GK, eps p z = 1 ∧ Gen α z := by
  obtain ⟨x, -, e, rfl⟩ := D.exists_toΓ_eq γ
  obtain ⟨y, ne⟩ : ∃ y, el D y ≠ 1 := let ⟨y, _, m, k⟩ := D.B.exists_ell_ne D.K D.E.v_mem; ⟨⟨y, m⟩, k⟩
  obtain ⟨y, e', ne⟩ : ∃ y : D.GK, eps p y = 1 ∧ el D y ≠ 1 :=
    ⟨y / D.cK y, show eps p (y / (D.c * y * D.c⁻¹)) = 1 by simp, by simpa [el_cK_eq_inv, ← pow_two]⟩
  obtain ⟨n, hn⟩ := ((ae_ne (b := α (D.toΓ y)) (.inl h)).and (ae_ne (a := el D x) (.inr ne))).exists
  exact ⟨x * y ^ n, by simp [e, e'], by simpa [Gen] using hn⟩

variable (D) in
def L1 (S : Set (Place p)) : Prop := ∀ q : Marked p, q.IsDeep D.K → q.w ∈ S → ∀ w ∉ q.w.prime D.K,
    ∃ F : Cl (D.K : Subgroup (𝔾 p)) S →ₜ* Multiplicative ℤ_[p],
      F (cl _ S q.τ) = .ofAdd 1 ∧ ∀ x ∈ w.I, F (cl _ S x) = 1

def TwistIsPrimitive (φ : D.GK) (E : ImagQuad p) (k : ℕ) (S : Set (Place p)) : Prop := IsPrimitiveOnQuotient (toCl _ S φ) ((MatRep.ofChar (tw D.toR S k)).SelmerDeterminant (ClassGroupIwasawaAlgebra D.toR S) E S)

theorem TwistIsPrimitive.mono {k : ℕ} (h : TwistIsPrimitive φ E k S) (α1 : α (D.toΓ φ) = 1) (hE : D.K ≤ E.E) (hS : IsLevel D.K S) (hT : D.IsGoodModulus T)
    (hST : S ⊆ T) (ok : ∀ v ∈ T \ S, IsAdmissiblePrime α w v) : TwistIsPrimitive φ E k T := by
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have := zpFinite_proPClassGroup₂ hT.toIsPrimeSet
  have : CA.IsCNL (ClassGroupIwasawaAlgebra D.toR S) := {}
  let π := Cl.map (le_refl D.K.toSubgroup) hST
  have h1 := (isRep_tw D.toR (S := T) k).selmerDetGenerator_localHom (.xi hE hT.toIsLevel) (push (ZMod p) π : ClassGroupIwasawaAlgebra D.toR T →+* ClassGroupIwasawaAlgebra D.toR S)
  rw [show (MatRep.ofChar (tw D.toR T k)).map (push (ZMod p) π : ClassGroupIwasawaAlgebra D.toR T →+* ClassGroupIwasawaAlgebra D.toR S) = .ofChar (tw D.toR S k) by
    ext g i j
    have : π (toCl _ T g) = toCl _ S g := by simpa using Cl.map_cl le_rfl hST g.2
    simp [coe_tw, this]] at h1
  obtain ⟨n, v, hv⟩ := (hT.toIsPrimeSet.diff hS.stable).exists_reps
  choose x f g using fun i => (ok _ (hv.mem i)).gen
  have h2 := Selmer.span_Xi_level D.p_ne_two hE hS hT.toIsLevel hST (isRep_tw D.toR k) hv (φ := x) f
  refine IsPrimitiveOnQuotient.of_push π (.of_dvd (h1.symm.dvd.trans (Ideal.span_singleton_le_span_singleton.1 h2.ge)) ?_)
  rw [map_toCl]
  refine .mul (.prod fun i => ⟨𝐙, inferInstance, inferInstance, inferInstance, α.comp (D.clToΓ hS.pPlaces_subset), by simpa, ?_⟩) h
  simpa [coe_tw] using isPrimitive_aeval (A := ZMod p) (not_isOfFinOrder_of_isMulTorsionFree (g i).1)
    (P := 1 - .X * .C (((D.ω (x i) : ℤ) : ZMod p) ^ k)) (Polynomial.map_ne_zero fun e => by simpa using congrArg (Polynomial.eval 0) e)

theorem isPrimitiveOnQuotient_universalTwist (hE : D.K ≤ E.E) (hS : D.IsGoodModulus S) (h : ∀ k : Fin 2, TwistIsPrimitive φ E k S) (k) :
    IsPrimitiveOnQuotient (toCl _ S φ) ((D.VbarUniversalTwist (ZMod p) S k).SelmerDeterminant (ClassGroupIwasawaAlgebra D.toR S) E S) := by
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have : CA.IsCNL (ClassGroupIwasawaAlgebra D.toR S) := {}
  have hb := IsBalanced.xi hE hS.toIsLevel
  have hV := isRep_vbarUniversalTwist D.toR hS.pPlaces_subset k
  have h1 := Selmer.selIdeal_prod D.p_ne_two hb hV (fun i : ZMod p => isRep_tw D.toR (S := S) (k + i.val)) fun g =>
    (D.charpoly_smul_permutationModuleBar (tw D.toR S k g : ClassGroupIwasawaAlgebra D.toR S) g).trans (Finset.prod_congr rfl fun i _ => by
      rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, MatRep.ofChar_apply, coe_tw, coe_tw, coe_ωK,
        pow_add, mul_assoc])
  simp only [← hV.span_selDet hb, ← (isRep_tw D.toR _).span_selDet hb, Ideal.prod_span_singleton] at h1
  refine .of_dvd (Ideal.span_singleton_le_span_singleton.1 h1.ge) (.prod fun i => ?_)
  rw [tw_mod]; exact h ⟨_, Nat.mod_lt _ two_pos⟩

variable {z : D.GK} (zε : eps p z = 1) (gz : Gen α z)
include zε gz

theorem rich_generalPrimes (a : D.GK →ₜ* 𝐙) (e : eps p x = 1) (h : a x ≠ 1) : Aux.Rich D.K.toSubgroup (Subtype.val '' {x | Gen α x ∧ a x ≠ 1}) := by
  have key : ∀ x z : D.GK, Gen α z → a x ≠ 1 ∨ a z ≠ 1 → ∃ n : ℕ, Gen α (x * z ^ n) ∧ a (x * z ^ n) ≠ 1 := fun x z g h => by
    simp only [Gen, map_mul, map_pow]; exact (((ae_ne (.inr g.1)).and (ae_ne (.inr g.2))).and (ae_ne h)).exists
  obtain ⟨y, e, g⟩ : ∃ y : D.GK, eps p y = 1 ∧ Gen α y ∧ a y ≠ 1 := let ⟨n, k⟩ := key x z gz (.inl h); ⟨_, by simp [e, zε], k⟩
  rintro u ⟨m, (e' : eps p u = 1)⟩
  obtain ⟨n, k⟩ := key ⟨u, m⟩ y g.1 (.inr g.2)
  refine Subgroup.le_topologicalClosure _ ((Subgroup.mul_mem_cancel_right _ (x := y.1 ^ n) (pow_mem (Subgroup.subset_closure ?_) n)).1 (Subgroup.subset_closure ?_))
  exacts [⟨⟨y, g, rfl⟩, y.2, e⟩, ⟨⟨_, k, rfl⟩, (⟨u, m⟩ * y ^ n).2, show eps p _ = 1 by simp [e, e']⟩]

theorem exists_new (w) (hZ : IsPrimeSet D.K.toSubgroup Z) : ∃ Q, IsPrimeSet D.K.toSubgroup Q ∧ (∀ v ∈ Q, IsAdmissiblePrime α w v) ∧ (∀ v ∈ Q, v ∉ Z) ∧
    ∀ q : Marked p, q.IsDeep D.K → q.w ∉ Q → ∃ F : Cl D.K (Q ∪ q.w.prime D.K) →ₜ* 𝐙, F (cl D.K _ q.τ) = .ofAdd 1 := by
  have l := (isLevel_pPlaces _).union hZ
  obtain ⟨Q, hQ, d, h⟩ := Aux.exists_uniform D.p_ne_two D.K_complex (l.union (Place.isPrimeSet_prime _ w)) (rich_generalPrimes zε gz (α.comp D.toΓ) zε gz.1)
  exact ⟨Q, hQ.primeSet, of_aux l hQ d, fun v m k => hQ.avoid v m 1 (.inl (.inr (by simpa))), h⟩

theorem eventually_L1₂ (w) : EventuallyInModuli α w (L1 D) := by
  obtain ⟨Q₁, f₁, o₁, -, h₁⟩ := exists_new zε gz w (Place.isPrimeSet_prime _ w)
  obtain ⟨Q₂, f₂, o₂, a, h₂⟩ := exists_new zε gz w f₁
  obtain ⟨Q₃, f₃, o₃, b, h₃⟩ := exists_new zε gz w (f₁.union f₂)
  refine ⟨_, f₁.union (f₂.union f₃), fun v m => m.elim (o₁ v) (·.elim (o₂ v) (o₃ v)),
    fun S hS hQ q hq hqS w hw => ?_⟩
  simp only [Set.union_subset_iff] at hQ
  obtain ⟨Q, hQS, hwQ, F, hF⟩ : ∃ Q : Set (Place p), Q ⊆ S ∧ w ∉ Q ∧
      ∃ F : Cl D.K.toSubgroup (Q ∪ q.w.prime D.K) →ₜ* Multiplicative ℤ_[p], F (cl D.K.toSubgroup _ q.τ) = .ofAdd 1 := by
    obtain h | h | h : (w ∉ Q₁ ∧ q.w ∉ Q₁) ∨ (w ∉ Q₂ ∧ q.w ∉ Q₂) ∨ (w ∉ Q₃ ∧ q.w ∉ Q₃) := by clear * - a b; grind
    exacts [⟨_, hQ.1, h.1, h₁ q hq h.2⟩, ⟨_, hQ.2.1, h.1, h₂ q hq h.2⟩, ⟨_, hQ.2.2, h.1, h₃ q hq h.2⟩]
  have hs : Q ∪ q.w.prime D.K ⊆ S := Set.union_subset hQS (by rintro _ ⟨g, hg, rfl⟩; exact hS.stable g hg _ hqS)
  have e : ∀ x, Cl.map le_rfl hs (cl D.K S x) = cl D.K _ x := fun x => by
    by_cases hx : x ∈ D.K.toSubgroup
    · exact Cl.map_cl _ _ hx
    · simp only [cl, dif_neg hx, map_one]
  refine ⟨F.comp (Cl.map le_rfl hs), (congrArg F (e _)).trans hF, fun x hx => (congrArg F (e _)).trans ?_⟩
  rw [cl_eq_one_of_mem_I (fun h => Or.elim h hwQ hw) hx, map_one]

theorem eventuallyInModuli_exists_notMem_pPlaces (w) : EventuallyInModuli α w fun S => ∃ v ∈ S, v ∉ pPlaces p := by
  have l := (isLevel_pPlaces D.K.toSubgroup).union (Place.isPrimeSet_prime _ w)
  obtain ⟨q, hq, -, -, av, r, e, -⟩ := chebotarev l.toIsPrimeSet z.2 Set.countable_empty
  have t := hq.moving.not_mem_pPlaces
  have ok : IsAdmissiblePrime α w q.w := ⟨t, (hq.isFrob.isDeep_iff t).2 (e.trans zε), fun g e => av g (.inr (e ▸ Place.mem_prime_self _ _)),
    ⟨_, hq.isFrob.1⟩, hq.isFrob, gz.congr l.pPlaces_subset (cl_ram r)⟩
  exact ⟨_, Place.isPrimeSet_prime _ q.w, by rintro _ ⟨k, m, rfl⟩; exact ok.smul m, fun S _ l => ⟨_, l (Place.mem_prime_self _ _), t⟩⟩

theorem eventuallyInModuli_isFreeFamily_frobenius (hg : D.Good w) (f : w.IsFrob D.K φ) : EventuallyInModuli α w fun S => IsFreeFamily p ![toCl _ S φ, toCl _ S (D.cK φ)] := by
  have l := (isLevel_pPlaces D.K.toSubgroup).union (Place.isPrimeSet_prime _ (D.c • w))
  obtain ⟨Q, hQ, d, h⟩ := Aux.exists_onto D.p_ne_two D.K_complex (l.union (Place.isPrimeSet_prime _ w)) (rich_generalPrimes zε gz (α.comp D.toΓ) zε gz.1)
  refine ⟨Q, hQ.primeSet, of_aux l hQ d, fun S _ le i => ?_⟩
  obtain ⟨F, hF⟩ := h.frob_basis ![w, D.c • w] ![φ.1, (D.cK φ).1] (Fin.forall_fin_two.2 ⟨f, f.conj c_norm⟩)
    (Fin.forall_fin_two.2 ⟨.inr (Place.mem_prime_self _ _), .inl (.inr (Place.mem_prime_self _ _))⟩) (fun i j g m e => by
      fin_cases i <;> fin_cases j
      exacts [rfl, (hg.c_notMem_prime ⟨g, m, e⟩).elim, (hg.c_notMem_prime ⟨g⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩).elim, rfl]) le
  have e : ∀ j, (F (![toCl _ S φ, toCl _ S (D.cK φ)] j)).toAdd = Pi.single j 1 := fun j => Eq.trans (congrArg F (by fin_cases j <;> exact (cl_coe _).symm)) (hF j)
  exact ⟨⟨.mk' (fun x => .ofAdd ((F x).toAdd i)) (by simp), continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp F.continuous))⟩,
    (congrFun (e i) i).trans (Pi.single_eq_same ..), fun j n => (congrFun (e j) i).trans (Pi.single_eq_of_ne' n _)⟩

theorem exists_arc (hφ : D.toΓ φ ≠ 1) (α1 : α (D.toΓ φ) = 1) (hS : D.IsGoodModulus S) (l1 : L1 D S) (hv : v ∈ S) (t : v ∉ pPlaces p) :
    ∃ (a e : Cl D.K.toSubgroup S →ₜ* 𝐙) (g : D.GK), a (toCl _ S φ) = 1 ∧ (∀ v ∈ S, ∃ x : D.GK, x.1 ∈ v.I ∧ a (toCl _ S x) ≠ 1) ∧
      Gen α g ∧ eps p g = 1 ∧ D.ω g = 1 ∧ a (toCl _ S g) = 1 ∧ e (toCl _ S g) = 1 ∧ e (toCl _ S φ) ≠ 1 := by
  obtain ⟨b, hb⟩ := MatRep.SelmerDeterminantNonvanishing.exists_form (p := p) (fun _ : Fin 1 => D.toΓ φ) fun _ => hφ
  let π := D.clToΓ hS.pPlaces_subset
  have b1 : b.comp π (toCl _ S φ) ≠ 1 := by simpa [π] using hb 0
  have loc : ∀ v ∈ S, ∃ x : D.GK, x.1 ∈ v.I ∧ ∃ a : Cl D.K.toSubgroup S →ₜ* 𝐙, a (toCl _ S φ) = 1 ∧ a (toCl _ S x) ≠ 1 := fun v m => by
    by_cases t : v ∈ pPlaces p
    · obtain ⟨x, I, a, h⟩ := exists_at_p φ t; exact ⟨x, I, a.comp π, by simpa [π] using h⟩
    have d := hS.deep v m t
    obtain ⟨q, rfl, hq⟩ : ∃ q : Marked p, q.w = v ∧ q.IsDeep D.K := by
      obtain ⟨q, rfl, h⟩ := d.1.exists_marked D.K
      exact ⟨q, rfl, h, d⟩
    obtain ⟨F, e, -⟩ := l1 q hq m D.E.v fun ⟨k, _, e⟩ => t (by simpa [← e] using D.E.v_mem)
    obtain ⟨a, a1, h⟩ := exists_kill _ F b1
    refine ⟨⟨_, hq.isTau.1.2⟩, hq.isTau.1.1, a, a1, ?_⟩
    rw [Ne, h _ (by simp [π, (of_cl (x := ⟨_, hq.isTau.1.2⟩) (y := 1) le_rfl (toCl_inertia t hq.isTau.1.1)).1]), ← cl_of_mem, e]; simp
  obtain ⟨m, u, hu⟩ := hS.toIsPrimeSet.exists_reps
  choose x I h using fun i => loc _ (hu.mem i)
  obtain ⟨a, a1, ha⟩ := exists_all _ h .univ
  have reg : ∀ v ∈ S, ∃ x : D.GK, x.1 ∈ v.I ∧ a (toCl _ S x) ≠ 1 := fun v m => by
    obtain ⟨i, k, hk, rfl⟩ := hu.surj v m
    exact ⟨⟨k, hk⟩ * x i * ⟨k, hk⟩⁻¹, by simpa [Place.mem_I_smul, mul_assoc] using I i, by simpa using ha i⟩
  obtain ⟨τ, I, (ne : (a (toCl _ S τ)).toAdd ≠ 0)⟩ := reg v hv
  obtain ⟨n, n0, c, ec⟩ : ∃ n : ℕ, n ≠ 0 ∧ (a (toCl _ S τ)).toAdd ∣ n :=
    let ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne PadicInt.irreducible_p; ⟨p ^ n, NeZero.ne _, by simpa using h.dvd⟩
  have cl : IsClosed ((fun x : D.GK => (a (toCl _ S x)).toAdd) '' {x | x.1 ∈ v.I}) :=
    ((v.isClosed_I.preimage continuous_subtype_val).isCompact.image (continuous_toAdd.comp (a.comp (toCl _ S)).continuous)).isClosed
  obtain ⟨y, yI, ey⟩ : (a (toCl _ S τ)).toAdd * (c * (a (toCl _ S z)).toAdd) ∈ (fun x : D.GK => (a (toCl _ S x)).toAdd) '' {x | x.1 ∈ v.I} :=
    PadicInt.denseRange_natCast.induction_on (c * (a (toCl _ S z)).toAdd) (cl.preimage (by fun_prop)) fun n => ⟨τ ^ n, v.I.pow_mem I n, by simp [mul_comm]⟩
  have gg : Gen α ((z ^ n / y) ^ 2) := Gen.congr (x := (z ^ n) ^ 2) (by simpa [Gen, n0] using gz) le_rfl (by simp [toCl_inertia t yI])
  obtain ⟨e, e1, he⟩ := exists_kill (φ := toCl _ S ((z ^ n / y) ^ 2)) (α.comp π) (b.comp π) (by simpa [π] using gg.1)
  exact ⟨a, e, _, a1, reg, gg, by simp [zε, Place.eps_eq_one_of_mem_I t yI], by rw [Subgroup.coe_pow, map_pow, Int.units_sq],
    by apply Multiplicative.toAdd.injective; simp [ey, ec, mul_assoc], e1, (he _ (by simpa [π])).not.2 b1⟩

open MatRep.SelmerDeterminantNonvanishing Lines MatRep in
set_option maxHeartbeats 800000 in
theorem exists_nz (w) (hφ : D.toΓ φ ≠ 1) (α1 : α (D.toΓ φ) = 1) (gd : D.IsGoodModulus S) (l1 : L1 D S) (hv : v ∈ S) (t : v ∉ pPlaces p)
    (hK : D.K ≤ E.E) (k : ℕ) : ∃ T, IsLevel D.K.toSubgroup T ∧ S ⊆ T ∧ (∀ v ∈ T \ S, IsAdmissiblePrime α w v) ∧ TwistIsPrimitive φ E k T := by
  obtain ⟨a₀, e₀, g, aφ, ha₀, gg, hgε, gω, haγ, eg, eφ⟩ := exists_arc zε gz hφ α1 gd l1 hv t
  have hS := gd.toIsLevel
  have hp := D.p_ne_two
  have hX := (Set.finite_singleton w).image Place.char
  obtain ⟨ω, hω, hu, hgω, eω⟩ : ∃ ω : D.GK →* (ZMod p)ˣ, IsLocallyConstant ω ∧ (∀ g ∈ inertiaOff D.K.toSubgroup S, ω g = 1) ∧ ω g = 1 ∧
      ∀ T, D.ωK _ ^ k = (Units.map (algebraMap (ZMod p) (ClassGroupIwasawaAlgebra D.toR T)).toMonoidHom).comp ω :=
    ⟨D.ωK _ ^ k, (R.Moduli.isLocallyConstant_ω D.toR).comp fun u => Units.map (Int.castRingHom (ZMod p)).toMonoidHom u ^ k,
      fun g hg => by ext; simp [R.Moduli.ω_inertia D.toR hg], by ext; simp [gω], fun _ => by ext; simp⟩
  let a := a₀.comp (toCl D.K.toSubgroup S)
  have : CA.IsCNL (Iwasawa (ZMod p) (Multiplicative ℤ_[p])) := {}
  have hρ := isRep_U hω hu a₀
  obtain ⟨H, hH⟩ : ∃ H : Subgroup D.K.toSubgroup, ∀ x, x ∈ H ↔ toCl _ S x = 1 ∧ ω x = 1 ∧ eps p x = 1 :=
    ⟨(toCl _ S).toMonoidHom.ker ⊓ (ω.ker ⊓ (epsKer p).subgroupOf _), fun _ => .rfl⟩
  obtain ⟨n, Q, hQ, hL, h0⟩ := exists_lines (H := H) (g := g) hp hK hS hX
    (hρ.base (FractionRing (Iwasawa (ZMod p) (Multiplicative ℤ_[p]))))
    ⟨fun x hx => (hH x).2 ⟨(cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer hx),
      mem_of_mem_ramKer hS.stable (H := ω.ker) (hω.isClosed_fiber 1) hu hx,
      (ramKer_le_iff hS.stable (L := epsKer p) (isClosed_singleton.preimage (eps p).continuous)).2
        (fun w hw _ h => Place.eps_eq_one_of_mem_I (fun e => hw (hS.pPlaces_subset e)) h.1) hx⟩,
      fun x hx => ((hH x).1 hx).2.2, hgε⟩ (fun x y => (hH _).2 (by simp))
    (fun x hx => by simp [(hH x).1 hx]) (by simp [haγ, hgω])
    fun v hv => (ha₀ v hv).imp fun z h => ⟨v.I_le_D h.1, ne_one (a := a) h.2⟩
  have hPQ : IsPrimeSet D.K.toSubgroup (primes D.K.toSubgroup Q) := by
    convert isPrimeSet_primesOf D.K.toSubgroup ((Set.finite_range fun i => (Q i).w).image _)
    ext w; simp [primesOf, Place.prime]
  obtain ⟨τ, I, aτ⟩ := ha₀ v hv
  obtain ⟨Q₁, hA, hd, hO⟩ := Aux.exists_onto hp D.K_complex ((hS.union hPQ).union (Place.isPrimeSet_prime _ w))
    (rich_generalPrimes zε gz a (Place.eps_eq_one_of_mem_I t I) aτ)
  have hfr : ∀ w ∈ Q₁, ∀ φ, w.IsFrob D.K φ → a₀ (cl D.K S φ) ≠ 1 := fun w hw φ hφ => by
    obtain ⟨_, ⟨x, hx, rfl⟩, -, h⟩ := hA.cl_frob hw hφ
    rw [h S fun _ h => .inl (.inl h), cl_coe]; exact hx.2
  obtain ⟨hL', h0'⟩ := add_primes hL h0 hA.primeSet (fun w hw e => hA.avoid w hw 1 (.inl (by rwa [one_smul])))
    fun w hw φ hφ => (ne_one (a := a) (by simpa [a] using hfr w hw φ hφ)).1
  have hT := (hS.union hA.primeSet).union hPQ
  have hST : S ⊆ S ∪ Q₁ ∪ primes D.K.toSubgroup Q := fun _ h => .inl (.inl h)
  refine ⟨_, hT, hST, ?_, ?_⟩
  · rintro w ⟨(hw | hw) | hw, hn⟩
    · exact (hn hw).elim
    · exact of_aux (hS.union hPQ) hA hd w hw
    obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.1 hw
    obtain ⟨x, hx, e⟩ := (hQ i).1
    exact .smul ⟨fun h => hL.new.not_mem i (hS.pPlaces_subset h), (hL.new.deep i).deep, (hQ i).2, x * g, e ▸ (hL.new.deep i).isFrob,
      gg.congr hS.pPlaces_subset (by simp [(hH x).1 hx])⟩ hk
  obtain ⟨b, hb⟩ := hO.free Q hL.new.deep (fun i => .inl (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)))
    hL.new.inj hT.stable (fun _ h => .inl (.inr h)) fun i => .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)
  obtain ⟨b', bφ, hb'⟩ := KatzDeterminantNonvanishing.exists_kill (φ := toCl _ _ φ) (e₀.comp (Cl.map le_rfl hST))
    ⟨.mk' (fun x => .ofAdd (∑ i, (b x).toAdd (.inl i)))
      (by simp only [map_mul, toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, ofAdd_add, implies_true]),
      continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_toAdd.comp b.continuous))⟩ (by rwa [← KatzDeterminantNonvanishing.map_toCl hST] at eφ)
  obtain ⟨c, cφ, hc1, hc2⟩ : ∃ c : Cl D.K.toSubgroup (S ∪ Q₁ ∪ primes D.K.toSubgroup Q) →ₜ* 𝐙 × 𝐙, c (toCl _ _ φ) = 1 ∧
      (∀ x, (c (toCl _ _ x)).1 = a₀ (toCl _ S x)) ∧
      ∀ x, e₀ (toCl _ S x) = 1 → ((c (toCl _ _ x)).2 = 1 ↔ ∑ i, (b (toCl _ _ x)).toAdd (.inl i) = 0) :=
    ⟨(a₀.comp (Cl.map le_rfl hST)).prod b', Prod.ext ((congrArg a₀ (KatzDeterminantNonvanishing.map_toCl hST φ)).trans aφ) bφ, fun x => congrArg a₀ (KatzDeterminantNonvanishing.map_toCl hST x),
      fun x e => hb' _ ((congrArg e₀ (KatzDeterminantNonvanishing.map_toCl hST x)).trans e)⟩
  have : CA.IsCNL (Iwasawa (ZMod p) (Multiplicative ℤ_[p] × Multiplicative ℤ_[p])) := {}
  have hu' := fun g hg => hu g (inertiaOff_anti hST hg)
  have hne := Xi_ne_zero hL' h0' (isRep_U hω hu' c)
    (RingHomClass.toRingHom (push (ZMod p) (ContinuousMonoidHom.fst (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p]))))
    (by ext x i j; simp [hc1]) (fun i => by
      rw [U_apply]
      refine of_mul_ne_one (fun e => ?_) _
      have := (hc2 (inK D.K.toSubgroup (Q i).τ) (by
        rw [inK_of_mem (hL.new.deep i).isTau.1.2, toCl_inertia (hL.new.not_mem i) (hL.new.deep i).isTau.1.1, map_one])).1 (congrArg Prod.snd e)
      rw [inK_of_mem (hL.new.deep i).isTau.1.2, ← cl_of_mem, (hb i).1] at this
      simp [Pi.single_apply] at this) fun i => by
      obtain ⟨x, hx, e⟩ := (hQ i).1
      have : c (toCl _ _ (x * g)) = 1 := Prod.ext (by rw [hc1]; simp [(hH x).1 hx, haγ]) (by
        refine (hc2 _ (by simp [(hH x).1 hx, eg])).2 ?_
        rw [← cl_coe, ← e, (hb i).2]; simp)
      rw [U_apply, e, inK_coe, ContinuousMonoidHom.comp_toFun, this]
      simp [(hH x).1 hx, hgω]
  have : IsFiniteZpModule p (Cl D.K.toSubgroup (S ∪ Q₁ ∪ primes D.K.toSubgroup Q)) :=
    ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
      (Cl.fg hT.toIsPrimeSet).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩
  have h := (isRep_U hω hu' (.id _)).selmerDetGenerator_localHom (.xi hK hT) (RingHomClass.toRingHom (push (ZMod p) c))
  rw [U_map] at h
  rw [TwistIsPrimitive, R.Moduli.tw, eω]
  exact ⟨𝐙 × 𝐙, inferInstance, inferInstance, inferInstance, c, cφ, primitive_iff.2 fun hn => hne (h.eq_zero_iff.2 hn.eq_zero)⟩

end ArtinSoluble.L.Rep.KatzDeterminantNonvanishing
