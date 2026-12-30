import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginKuriharaRelation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LocalIdealMembership
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerVanishing
open Matrix Lines IsLocalRing Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A' R R' ν ι κ : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R']
  [Algebra A R] [Algebra A' R'] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {W' : MatRep K.toSubgroup ν R'}

theorem of_localization (N : Submonoid R) {B : Type} [CommRing B] [Algebra R B] [IsLocalization N B] {f : B →+* R'} {θ : R}
    {X Y : ι → R} {d} (h : HasExpansion f (algebraMap R B θ) (fun i => algebraMap R B (X i)) (fun i => algebraMap R B (Y i)) d) :
    HasExpansion (f.comp (algebraMap R B)) θ X Y d := by
  obtain ⟨s, c, u, e, hc⟩ := h
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite N (Option.elim' s c)
  choose r hr using ha
  simp only [Algebra.smul_def] at hr
  obtain ⟨b, hb⟩ := IsLocalization.exists_of_eq (M := N) (S := B) (x := r none * θ) (y := form (fun J => r (some J)) X Y) (by
    simp only [map_mul, map_form, hr, Option.elim'_none, Option.elim'_some, mul_assoc, e, mul_form])
  refine ⟨b * r none, fun J => b * r (some J), ?_, by rw [mul_assoc, hb, mul_form], fun J => by simp [hr, hc, mul_assoc]⟩
  simpa [hr] using ⟨(IsLocalization.map_units B b).map f, (IsLocalization.map_units B a).map f, u⟩

theorem expansion_unique {f : R →+* R'} {θ : R} {X Y : ι → R} (free : ∀ c, form c X Y = 0 → ∀ J, f (c J) = 0) {d d'}
    (h : HasExpansion f θ X Y d) (h' : HasExpansion f θ X Y d') : d = d' := by
  obtain ⟨s, c, u, e, hc⟩ := h
  obtain ⟨s', c', u', e', hc'⟩ := h'
  refine funext fun J => (u.mul u').mul_left_cancel ?_
  have := free (fun J => s' * c J - s * c' J) (by
    simp only [form, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at e e' ⊢
    rw [← e, ← e']; ring) J
  simp only [map_sub, map_mul, hc, hc'] at this
  linear_combination this

theorem lift_line [IsLocalRing R] (f : R →+* R') [IsLocalHom f] {N : Matrix ν ν R} (h0 : N.charpolyRev.eval 1 = 0) {l}
    (h : IsLineMat 1 (N.map f) l 0 0) (x : R) {y : R} (hy : f y = 0) :
    ∃ (l₁ : ν → R) (a : R'), IsUnit a ∧ f ∘ l₁ = a • l ∧ IsLineMat ((1 + x) • 1) ((1 - y) • N) l₁ x y := by
  obtain ⟨l₁, h₁⟩ := Fix.line_of_simple h0 (isUnit_of_map_unit f _ (by
    have := Fix.simple_of_line h
    rwa [Amitsur.charpolyRev_map, Polynomial.derivative_map, Polynomial.eval_one_map] at this))
  obtain ⟨e, he, u⟩ := h.exists_unit
  obtain ⟨e₁, he₁, u₁⟩ := h₁.exists_unit
  have k : f ∘ l₁ = (f ∘ l₁ ⬝ᵥ e) • l := vecMul_injective_of_isUnit u (by
    simp [vecMul_add, vecMul_sub, smul_vecMul, h.vecMul_φ, (h₁.map f).vecMul_φ, vecMul_vecMulVec, he])
  refine ⟨l₁, _, .of_mul_eq_one (l ⬝ᵥ f ∘ e₁) ?_, k, by rw [vecMul_smul, vecMul_one], by simp [vecMul_smul, h₁.vecMul_φ], e₁, he₁, ?_⟩
  · rw [← smul_eq_mul, ← smul_dotProduct, ← k, ← RingHom.map_dotProduct, he₁, map_one]
  · rw [isUnit_iff_isUnit_det, ← isUnit_map_iff f, RingHom.map_det] at u₁ ⊢
    convert u₁ using 2
    ext i j; simp [hy]

omit [Fact p.Prime] in
theorem num_smul (M : GModel A W T Z (κ ⊕ ι)) (a : ι → R) (ℓ : ι → ν → R) (c) :
    M.num Q (fun i => a i • ℓ i) c = (∏ i, a i) • M.num Q ℓ c := by
  ext J
  have : ∏ i, a i = ∏ i : Fin M.n ⊕ κ ⊕ ι, Sum.elim 1 (Sum.elim 1 a) i := by simp
  rw [Pi.smul_apply, smul_eq_mul, this, GModel.num, GModel.num, GModel.det, GModel.det, ← det_mul_column]
  congr 1
  ext (i | i | i) j <;> simp [smul_vecMul]

omit [Fact p.Prime] [Fintype ν] [DecidableEq ν] in
theorem map_map {B : Type} [CommRing B] (g : R →+* B) (f : B →+* R') (c : Chain K R ν) : (c.map g).map f = c.map (f.comp g) := by
  ext; rfl

theorem exists_marked (hT : IsPrimeSet K T) (h : ∀ w ∈ T, w.IsDeep K) :
    ∃ (n : ℕ) (P : Fin n → Marked p), IsNew K ∅ P ∧ primes K P = T := by
  obtain ⟨n, v, hv⟩ := hT.exists_reps
  choose P e d using fun i => (h _ (hv.mem i)).1.exists_marked K
  obtain rfl : (fun i => (P i).w) = v := funext e
  exact ⟨n, P, ⟨fun i => ⟨d i, h _ (hv.mem i)⟩, fun _ => id, hv.inj⟩, (Set.iUnion_subset fun i => System.prime_subset hT.stable (hv.mem i)).antisymm
    fun w hw => Set.mem_iUnion.2 (hv.surj w hw)⟩

variable (A' W' S T Q) in
structure Below (ℓ : ι → ν → R') : Prop where
  tame : Tame K S
  new : IsNew K S Q
  rep : W'.IsRep A' S
  line : ∀ i, IsLineMat 1 (W' (inK K (Q i).φ)) (ℓ i) 0 0
  level : IsLevel K T
  le : S ∪ primes K Q ⊆ T
  rest : ∀ w ∈ T \ (S ∪ primes K Q), w.IsDeep K ∧ ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (1 - W' φ).det

variable [CA.IsCNL A] [CA.IsCNL A'] [IsLocalRing R'] {ℓ : ι → ν → R'} (b : Below A' S T Q W' ℓ) (j : A →+* A') [IsLocalHom j]
  (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) (hW : W.IsRep A T) (e : W.map f = W') {X Y : ι → R}
  (h0 : ∀ i, f (X i) = 0 ∧ f (Y i) = 0) (hτ : ∀ i, W (inK K (Q i).τ) = (1 + X i) • 1)
  (hφ : ∀ i, ∃ N : Matrix ν ν R, N.charpolyRev.eval 1 = 0 ∧ W (inK K (Q i).φ) = (1 - Y i) • N)
  (M : GModel A W T (T \ pPlaces p) (Fin (half K ν))) (M' : LModel A' W' S Q) {c : Fin (half K ν) → Chain K R ν}
  (hc : ∀ k, c k ∈ cycles W)
include b hf hW e h0 hτ hφ hc

theorem Below.expand_local [IsLocalRing R] [IsLocalHom f] : ∃ u : R'ˣ, HasExpansion f (M.det c) X Y (u • M'.num Q ℓ (Chain.map f ∘ c)) := by
  subst e
  have lev := Bundle.level b.tame.level Q
  obtain ⟨n, P, hP, eP⟩ := exists_marked (b.level.toIsPrimeSet.diff lev.stable) fun w hw => (b.rest w hw).1
  have mP (i) := eP.subset (Bundle.mem_primes _ P i)
  have hQ : IsNew K (S ∪ primes K P) Q := ⟨b.new.deep, fun i h => h.elim (b.new.not_mem i)
    fun h => (eP.subset h).2 (.inr (Bundle.mem_primes _ Q i)), b.new.inj⟩
  have hS : Tame K (S ∪ primes K P) := ⟨b.tame.odd, b.tame.complex, Bundle.level b.tame.level P,
    b.tame.tame.mono (Set.diff_subset_diff_left Set.subset_union_left)⟩
  obtain rfl : T = S ∪ primes K P ∪ primes K Q := by rw [Set.union_right_comm, eP, Set.union_diff_cancel b.le]
  choose N root hN using hφ
  choose l a ua el hl using fun i => lift_line f (root i) (l := ℓ i) (by
    convert b.line i using 1; ext; simp [hN, h0]) (X i) (h0 i).2
  simp only [← hτ, ← hN] at hl
  let _ := (f.comp (algebraMap A R)).toAlgebra
  let F : R →ₐ[A] R' := ⟨f, fun _ => rfl⟩
  obtain ⟨M₁, ex⟩ := M.hasExpansion hS hQ hW hl F h0
  obtain ⟨M₂, e₂⟩ : ∃ M₂ : LModel A' (W.map f) (S ∪ primes K P) Q, ∀ c, M₂.det (Chain.map (.id R') ∘ c) = M₁.det c :=
    M₁.exists_map b.level (hS.level.toIsPrimeSet.diff fun g _ w h => by simpa using h).stable (fun _ h => .inl h.1) (hW.map F) j (.id R') hf
  rw [show Chain.map (K := K) (ν := ν) (.id R') = id by ext; rfl] at e₂
  obtain ⟨v, hv⟩ := GModel.num_level b.tame b.new b.rep b.line ⟨hP.deep, fun i => (mP i).2, hP.inj⟩ M' M₂
  obtain ⟨u, hu⟩ := (IsUnit.prod_univ_iff.2 ua).mul (v.isUnit.mul (IsUnit.prod_univ_iff.2 fun i =>
    (b.rest _ (mP i)).2 (inK K (P i).φ) (by rw [Bundle.coe_φ (hP.deep i)]; exact (hP.deep i).isFrob)))
  refine ⟨u, ?_⟩
  rw [Units.smul_def, hu, mul_smul, ← hv (Chain.map f ∘ c) fun k => map_mem_cycles (hc k) f, ← num_smul]
  simp only [← el]
  rw [show M₂.num = M₁.num from funext₂ fun _ _ => funext₂ fun _ _ => e₂ _]
  exact ex c hc

theorem Below.expand : ∃ u : R'ˣ, HasExpansion f (M.det c) X Y (u • M'.num Q ℓ (Chain.map f ∘ c)) := by
  let 𝔭 := (maximalIdeal R').comap f
  let B := Localization.AtPrime 𝔭
  obtain ⟨g, hg⟩ : ∃ g : B →+* R', ∀ a, g (algebraMap R B a) = f a :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := f) fun y => not_not.1 y.2, IsLocalization.lift_eq _⟩
  have : IsLocalHom g := ⟨fun z u => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj 𝔭.primeCompl z
    refine isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units B (⟨a, fun n => n ?_⟩ : 𝔭.primeCompl))
    rw [← hg, ← h, map_mul]; exact u.mul ((IsLocalization.map_units B s).map g)⟩
  obtain ⟨M₁, e₁⟩ := M.exists_map b.level (b.level.toIsPrimeSet.diff fun g _ w h => by simpa using h).stable Set.diff_subset hW
    (.id A) (algebraMap R B) fun _ => rfl
  have eg : g.comp (algebraMap R B) = f := RingHom.ext hg
  obtain ⟨u, h⟩ := b.expand_local j g (fun a => (hg _).trans (hf a)) (hW.base B) ((congrArg W.map eg).trans e)
    (X := fun i => algebraMap R B (X i)) (Y := fun i => algebraMap R B (Y i)) (by simpa only [hg] using h0)
    (fun i => by ext x y; by_cases h : x = y <;> simp [hτ, h]) (fun i => by
      obtain ⟨N, a, b⟩ := hφ i
      exact ⟨N.map (algebraMap R B), by rw [Amitsur.charpolyRev_map, Polynomial.eval_one_map, a, map_zero], by ext; simp [b]⟩)
    M₁ M' (c := Chain.map (algebraMap R B) ∘ c) fun k => map_mem_cycles (hc k) _
  rw [e₁] at h
  exact ⟨u, by simpa only [Function.comp_def, map_map, eg] using of_localization 𝔭.primeCompl h⟩

end ArtinSoluble.L.Rep.SelmerVanishing
