import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.UniqueMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.SaturatedLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
theorem part06_lemma8 {G H : Type} [Group G] [Group H] (W : G → ℤ → Prop) (hm : ∀ {σ n σ' n'}, W σ n → W σ' n' → W (σ * σ') (n + n')) (hi : ∀ {σ n}, W σ n → W σ⁻¹ (-n))
    (hu : ∀ {σ n n'}, W σ n → W σ n' → n = n') (u : G → H) (um : ∀ {σ n σ' n'}, W σ n → W σ' n' → 0 ≤ n → 0 ≤ n' → u (σ * σ') = u σ * u σ') :
    ∃ w : G → H, ∀ σ n, W σ n → (0 ≤ n → w σ = u σ) ∧ w σ⁻¹ = (w σ)⁻¹ ∧ ∀ σ' n', W σ' n' → w (σ * σ') = w σ * w σ' := by
  classical
  let w : G → H := fun σ => if ∃ n, W σ n ∧ 0 ≤ n then u σ else (u σ⁻¹)⁻¹
  have a : ∀ {σ n}, W σ n → 0 ≤ n → w σ = u σ := fun h o => if_pos ⟨_, h, o⟩
  have a' : ∀ {σ n}, W σ n → n < 0 → w σ = (u σ⁻¹)⁻¹ := fun h o => if_neg fun ⟨m, h', o'⟩ => by have := hu h h'; omega
  have m : ∀ {σ n σ' n'}, W σ n → W σ' n' → w (σ * σ') = w σ * w σ' := by
    intro σ n σ' n' h h'
    have h2 := hm h h'
    rcases le_or_gt 0 n with o | o <;> rcases le_or_gt 0 n' with o' | o' <;> rcases le_or_gt 0 (n + n') with o2 | o2
    · rw [a h o, a h' o', a h2 o2, um h h' o o']
    · omega
    · have := um h2 (hi h') o2 (by omega)
      rw [mul_inv_cancel_right] at this
      rw [a h o, a' h' o', a h2 o2, this, mul_inv_cancel_right]
    · have := um (hi h2) h (by omega) o
      rw [mul_inv_rev, inv_mul_cancel_right] at this
      rw [a h o, a' h' o', a' h2 o2, this, mul_inv_rev, mul_inv_rev, mul_inv_cancel_left]
    · have := um (hi h) h2 (by omega) o2
      rw [inv_mul_cancel_left] at this
      rw [a' h o, a h' o', a h2 o2, this, inv_mul_cancel_left]
    · have := um h' (hi h2) o' (by omega)
      rw [mul_inv_rev, mul_inv_cancel_left] at this
      rw [a' h o, a h' o', a' h2 o2, this, mul_inv_rev, mul_inv_rev, inv_mul_cancel_right]
    · omega
    · rw [a' h o, a' h' o', a' h2 o2, mul_inv_rev, um (hi h') (hi h) (by omega) (by omega), mul_inv_rev]
  refine ⟨w, fun σ n h => ⟨a h, ?_, fun _ _ h' => m h h'⟩⟩
  have e := m h (hm (hi h) h)
  rw [m (hi h) h, inv_mul_cancel, mul_one] at e
  exact eq_inv_of_mul_eq_one_left (left_eq_mul.1 e)
theorem part06_lemma10 {l : ℕ} [Fact l.Prime] {G U E : Type} [Group G] [AddCommGroup U] [Module ℚ_[l] U] [FiniteDimensional ℚ_[l] U] [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l G E)
    (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (i : IndependenceExtendsToPadics L) (h : ∀ σ ∈ C.H, ∃ g : End ℚ_[l] U, Injective g ∧ ∀ j ∈ L, j ∘ₗ g = C.t σ ∘ₗ j)
    (A : (End ℚ_[l] E)ˣ) (g : End ℚ_[l] U) (gi : Injective g) (k : ∀ j ∈ L, A.1 ∘ₗ j ∘ₗ g ∈ L) : ∃ g' : End ℚ_[l] U, g * g' = 1 ∧ ∀ j ∈ L, (A⁻¹).1 ∘ₗ j ∘ₗ g' ∈ L := by
  choose! f f1 f2 using h
  have r : Module.rank (RationalSubfieldOfPadics l) L < (2 * finrank ℚ_[l] U + 1 : ℕ) := by
    by_contra hn
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 (not_lt.1 hn)
    have := C.rb U f _ (fun i => (v i).1) (fun σ o => ⟨⟨f1 σ o, LinearMap.injective_iff_surjective.1 (f1 σ o)⟩, fun i => f2 σ o _ (v i).2⟩)
      (i _ _ (fun i => (v i).2) (hv.map' L.subtype (Submodule.ker_subtype _)))
    omega
  have : FiniteDimensional (RationalSubfieldOfPadics l) L := Module.rank_lt_aleph0_iff.1 (r.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨g', e⟩ : ∃ g' : End ℚ_[l] U, g * g' = 1 := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 gi))
  have z : ∀ j : U →ₗ[ℚ_[l]] E, (A⁻¹).1 ∘ₗ (A.1 ∘ₗ j ∘ₗ g) ∘ₗ g' = j := fun j => LinearMap.ext fun v => by
    show ((A⁻¹).1 * A.1) (j ((g * g') v)) = j v
    rw [e, Units.inv_mul]; rfl
  let Φ : L →ₗ[RationalSubfieldOfPadics l] L :=
    { toFun := fun j => ⟨_, k j j.2⟩
      map_add' := fun x y => Subtype.ext (LinearMap.ext fun v => A.1.map_add _ _)
      map_smul' := fun c x => Subtype.ext (LinearMap.ext fun v => A.1.map_smul c.1 _) }
  have s : Surjective Φ := LinearMap.injective_iff_surjective.1 fun x y o => Subtype.ext (by
    rw [← z x, ← z y]; exact congrArg (fun j : L => (A⁻¹).1 ∘ₗ j.1 ∘ₗ g') o)
  refine ⟨g', e, fun j m => ?_⟩
  obtain ⟨x, o⟩ := s ⟨j, m⟩
  rw [← show A.1 ∘ₗ x.1 ∘ₗ g = j from congrArg Subtype.val o, z]
  exact x.2
section
variable {l : ℕ} [Fact l.Prime]
theorem part06_lemma13 : ‖(l : ℂ_[l])‖ < 1 := by
  rw [norm_prime_padicComplex₂]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
theorem part06_lemma24 {x y z : ℂ_[l]} (h : ‖x - y‖ < 1) (h' : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  rw [show x - z = (x - y) + (y - z) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h h')
theorem part06_lemma17 {x : ℂ_[l]} (h : ‖x‖ ≤ 1) (m : ℕ) : ‖x ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
theorem part06_lemma22 {x y : ℂ_[l]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) : ‖x ^ l ^ m - y ^ l ^ m‖ < 1 ↔ ‖x - y‖ < 1 := by
  have d : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have a : ‖(y + (x - y)) ^ l ^ m - y ^ l ^ m - (x - y) ^ l ^ m‖ < 1 :=
    lt_of_le_of_lt ((isApproximateHom_pow_prime_pow₂ (T := ℂ_[l]) (m := m) (Fact.out : l.Prime) (norm_nonneg _) le_rfl).2 y (x - y) hy d).2.1 part06_lemma13
  rw [add_sub_cancel] at a
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg (x - y)) (pow_ne_zero m (Fact.out : l.Prime).ne_zero), ← norm_pow]
  constructor
  · intro h
    have := part06_lemma24 (z := 0) (by rw [norm_sub_rev]; exact a) (by rwa [sub_zero])
    rwa [sub_zero] at this
  · intro h
    have := part06_lemma24 (z := 0) a (by rwa [sub_zero])
    rwa [sub_zero] at this
def qwD (σ : Au l) (a b : ℕ) : Prop := ∀ c, ‖c‖ ≤ 1 → ‖σ c ^ l ^ a - c ^ l ^ b‖ < 1
theorem part06_lemma23 {σ : Au l} (i : ∀ z, ‖σ z‖ = ‖z‖) (a b e : ℕ) : qwD σ (a + e) (b + e) ↔ qwD σ a b :=
  forall_congr' fun c => forall_congr' fun h => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact part06_lemma22 (part06_lemma17 (by rwa [i]) _) (part06_lemma17 h _) e
theorem part06_lemma16 {σ : Au l} (i : ∀ z, ‖σ z‖ = ‖z‖) {a b a' b' : ℕ} (e : a + b' = a' + b) (h : qwD σ a b) : qwD σ a' b' := by
  have := (part06_lemma23 i a b b').2 h
  rw [e, add_comm b] at this
  exact (part06_lemma23 i _ _ _).1 this
variable {k : FinitePadicSubfield l} {σ σ' : Au l} {n n' : ℤ}
theorem part06_lemma15 (h : HasFrobeniusDegree₂ k σ n) (h' : HasFrobeniusDegree₂ k σ' n') : HasFrobeniusDegree₂ k (σ * σ') (n + n') := by
  have g := Gk_mul₂ h.1 h'.1
  refine ⟨g, part06_lemma16 g.1 (a := n.toNat + n'.toNat) (b := (-n').toNat + (-n).toNat) (by omega) fun c o => ?_⟩
  have a := (part06_lemma23 h.1.1 _ _ n'.toNat).2 h.2 (σ' c) (by rwa [h'.1.1])
  have a' := (part06_lemma23 h'.1.1 _ _ (-n).toNat).2 h'.2 c o
  rw [add_comm n'.toNat] at a'
  exact part06_lemma24 a a'
theorem part06_lemma11 (h : HasFrobeniusDegree₂ k σ n) : HasFrobeniusDegree₂ k σ⁻¹ (-n) := by
  refine ⟨Gk_inv₂ h.1, fun c hc => ?_⟩
  have e : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  have := h.2 (σ⁻¹ c) (by rw [(Gk_inv₂ h.1).1]; exact hc)
  rw [e] at this
  rwa [norm_sub_rev, neg_neg]
theorem part06_lemma19 (d : ℕ) (h : qwD (1 : Au l) (d + 1) 0) : False := by
  have q : 1 < l ^ (d + 1) := Nat.one_lt_pow d.succ_ne_zero (Fact.out : l.Prime).one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ l ^ (d + 1) - (Polynomial.X + Polynomial.C 1) : Polynomial ℂ_[l]) (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]; exact_mod_cast q), Polynomial.degree_X_pow]
    exact_mod_cast (by omega : l ^ (d + 1) ≠ 0))
  have e : x ^ l ^ (d + 1) = x + 1 := by simpa [sub_eq_zero] using hx
  have o : ‖x‖ ≤ 1 := by
    by_contra o
    have o := not_le.1 o
    have a : ‖x + 1‖ ≤ ‖x‖ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_one]; exact o.le))
    rw [← e, norm_pow] at a
    exact absurd (lt_self_pow₀ o q) (not_lt.2 a)
  have : ‖x ^ l ^ (d + 1) - x ^ l ^ 0‖ < 1 := h x o
  rw [e, pow_zero, pow_one, add_sub_cancel_left, norm_one] at this
  exact lt_irrefl _ this
theorem part06_lemma14 (h : HasFrobeniusDegree₂ k σ n) (h' : HasFrobeniusDegree₂ k σ n') : n ≤ n' := by
  by_contra o
  have a := part06_lemma15 h (part06_lemma11 h')
  rw [mul_inv_cancel] at a
  exact part06_lemma19 (n - n' - 1).toNat (part06_lemma16 a.1.1 (by omega) a.2)
theorem part06_lemma26 {k' : FinitePadicSubfield l} (N : FieldPairCondition k k') (h : HasFrobeniusDegree₂ k σ n) (o : 0 ≤ n) : IsInverseFrobeniusPowerLift k' σ n.toNat :=
  ⟨h.1.1, N.2 σ h.1, fun c m => by have := part06_lemma16 h.1.1 (a' := n.toNat) (b' := 0) (by omega) h.2 c m; rwa [pow_zero, pow_one] at this⟩
variable {f : ℕ} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)
theorem part06_lemma18 (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (i : ∀ z, ‖σ z‖ = ‖z‖) (m : ℕ) : IsApproximateHom (fun c => σ c ^ l ^ m) ρ := by
  have h := isApproximateHom_pow_prime_pow₂ (T := ℂ_[l]) (m := m) (Fact.out : l.Prime) (q2_pos P).le (by rw [norm_prime_padicComplex₂]; exact P.ul.2.2.1)
  refine ⟨by simpa using (q2_pos P).le, fun x y hx hy => ?_⟩
  have := h.2 (σ x) (σ y) (by rwa [i]) (by rwa [i])
  rw [i x] at this
  simpa only [map_add, map_mul] using this
theorem part06_lemma25 {m : ℕ} (h : IsInverseFrobeniusPowerLift k σ m) (x y : End ℚ_[l] E.toSv.Z) (hx : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ x.toAddMonoidHom)
    (hy : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ y.toAddMonoidHom) : x = y := by
  have hc : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖σ (E.C.ι c) ^ l ^ m - E.C.ι c‖ ≤ ρ := by
    intro c _
    have hι : E.C.ι c = c.1 := by rw [E.V.md.1]; rfl
    rw [hι]
    obtain ⟨hck, hcn⟩ := Ob_mem_and_norm_le_one c
    exact (P.cs ⟨_, sub_mem (pow_mem ((h.2.1 c.1).2 hck) _) hck⟩).2.2.2.1 (h.2.2 c.1 hcn)
  obtain ⟨ψ, -, u⟩ := Pf.hW2 l 0 (IntegerSubring₃ k) ℂ_[l] E.K ℂ_[l] E.K E.D E.C E.C _ ρ Fact.out part06_lemma13 part06_lemma13 (q2_pos P) P.ul.2.2.2.1 (part06_lemma18 P h.1 m) hc
  exact LinearMap.ext fun z => DFunLike.congr_fun ((u _ hx).trans (u _ hy).symm) z
theorem part06_lemma7 {m m' : ℕ} (i : ∀ z, ‖σ z‖ = ‖z‖) (i' : ∀ z, ‖σ' z‖ = ‖z‖) (x y : End ℚ_[l] E.toSv.Z) (hx : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ x.toAddMonoidHom)
    (hy : E.C.LiftsCoefficientMap E.C (fun c => σ' c ^ l ^ m') ρ y.toAddMonoidHom) : E.C.LiftsCoefficientMap E.C (fun c => (σ * σ') c ^ l ^ (m + m')) ρ (x * y).toAddMonoidHom := by
  have e : (fun c => (σ * σ') c ^ l ^ (m + m')) = (fun c => σ c ^ l ^ m) ∘ fun c => σ' c ^ l ^ m' := funext fun c => by
    show σ (σ' c) ^ l ^ (m + m') = σ (σ' c ^ l ^ m') ^ l ^ m
    rw [map_pow, ← pow_mul, ← pow_add, add_comm]
  rw [e]
  exact lifts_comp₂ Pf.hN1 E.C E.C E.C _ _ (q2_pos P) P.ul.2.2.2.1 (part06_lemma18 P i' m') (part06_lemma18 P i m) _ _ hy hx
variable {F : Type} [Field F] [Algebra Ω F] {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} {M : GaussModel b F} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem part06_lemma20 (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ) (ht : s.σ M.t = M.t) {m : ℕ} (W : IsInverseFrobeniusPowerLift k σ m) (w : (End ℚ_[l] Λ.E.toSv.Z)ˣ)
    (lf : Λ.E.C.LiftsCoefficientMap Λ.E.C (fun x => σ x ^ l ^ m) Λ.ρ w.1.toAddMonoidHom) : ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ c.lat, (w⁻¹).1 ∘ₗ j ∘ₗ g ∈ c.lat :=
  o.elim fun g o => (weil_twist_saturation_La Pf.hU5 Λ.E Λ.Y M τ c.S c.X s g σ m w o.1 o.2 W ht lf).elim fun s' h =>
    (q3_res c _ s' h.1).elim fun g e => ⟨g, e.1, q3_p5 (q3_mem c) e.2 h.2⟩
theorem part06_lemma12 (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ) : ∃ s' : ConstantPreservingAut₃ Ω F, s'.σ = s.σ⁻¹ ∧ AutLiesOver b s' σ⁻¹ ∧ ms T s * ms T s' = 1 := by
  obtain ⟨g, o, o'⟩ := o
  obtain ⟨u, u1, -⟩ := PadicSections.G.EquivariantMatrixRingMap.pow_ex T s 0
  rw [pow_zero] at u1
  refine ⟨⟨s.σ.symm, s.3, s.2⟩, rfl, ⟨g.symm, fun x => s.σ.injective ?_, fun x => σ.injective ?_⟩, (lq_mul T (t := u) (u1.trans (mul_inv_cancel s.σ).symm)).symm.trans (lq_one T u1)⟩
  · exact (s.σ.apply_symm_apply _).trans ((o _).trans (congrArg _ (g.apply_symm_apply x))).symm
  · exact ((o' _).symm.trans (congrArg _ (g.apply_symm_apply x))).trans (σ.apply_symm_apply _).symm
theorem part06_lemma9 {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} {s : ConstantPreservingAut₃ Ω F} {g : End ℚ_[l] U} (h : ∀ v, (g v).1 = ms T s v) : Injective g := fun y y' o =>
  Subtype.ext ((injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T s) (by rw [← h, ← h, o]))
theorem part06_lemma21 {E : Type} [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E) {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (t : F) (i : IndependenceExtendsToPadics L)
    (h : ∀ σ ∈ C.H, ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ L, j ∘ₗ g = C.t σ ∘ₗ j) (w : Au l → (End ℚ_[l] E)ˣ) (wi : ∀ σ n, HasFrobeniusDegree₂ k σ n → w σ⁻¹ = (w σ)⁻¹)
    (p : ∀ σ n s, HasFrobeniusDegree₂ k σ n → 0 ≤ n → AutLiesOver b s σ → s.σ t = t → ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ L, ((w σ)⁻¹).1 ∘ₗ j ∘ₗ g ∈ L) : WeightActionCondition b L t k fun σ => (w σ).1 := by
  intro σ n s W o ht
  show ∃ g : End ℚ_[l] U, _ ∧ ∀ j ∈ L, (w σ⁻¹).1 ∘ₗ j ∘ₗ g ∈ L
  rcases le_or_gt 0 n with z | z
  · rw [wi σ n W]; exact p σ n s W z o ht
  obtain ⟨s', e, o', m⟩ := part06_lemma12 (T := T) s o
  obtain ⟨g, g1, g2⟩ := p _ _ s' (part06_lemma11 W) (by omega) o' (by rw [e]; exact s.σ.symm_apply_eq.2 ht.symm)
  obtain ⟨g', e1, e2⟩ := part06_lemma10 C L i (fun σ m => (h σ m).imp fun g x => ⟨part06_lemma9 x.1, x.2⟩) _ g (part06_lemma9 g1) g2
  refine ⟨g', fun v => ?_, by rwa [inv_inv] at e2⟩
  have := congrArg (ms T s) (g1 (g' v))
  rw [← End.mul_apply, ← End.mul_apply (ms T s), m, e1] at this
  exact this.symm
end
theorem part06_lemma6 {R : Type} [Monoid R] {u w : Rˣ} {x : R} (e : u = w⁻¹) (h : Commute u.1 x) : Commute w.1 x := by
  rw [← inv_inv w, ← e]; exact h.units_inv_left
theorem qw_holds : WeightActionLemma := by
  intro l _ Ω κ F₀ _ _ _ _ b a ε _ _ _ _ _ _ k₀ k Λ C h
  have g4 := (Pf.hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ F₀ Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.2.2
  have key : ∀ σ : Au l, ∃ g : (End ℚ_[l] Λ.E.toSv.Z)ˣ, ∀ n, HasFrobeniusDegree₂ k₀ σ n → 0 ≤ n →
      Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => σ c ^ l ^ n.toNat) Λ.ρ g.1.toAddMonoidHom ∧ ∀ s, Commute g.1 (Λ.Y.I s) := by
    intro σ
    by_cases o : ∃ n, HasFrobeniusDegree₂ k₀ σ n ∧ 0 ≤ n
    · refine Exists.elim o fun n o => Exists.elim (g4 σ _ (part06_lemma26 h.1 o.1 o.2)) fun g e => ⟨g, fun n' W' _ => ⟨?_, e.2⟩⟩
      exact (congrArg (fun n : ℤ => Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => σ c ^ l ^ n.toNat) Λ.ρ g.1.toAddMonoidHom) (le_antisymm (part06_lemma14 o.1 W') (part06_lemma14 W' o.1))).mp e.1
    · exact ⟨1, fun n W z => absurd ⟨n, W, z⟩ o⟩
  refine Exists.elim (Classical.skolem.1 key) fun u hu => ?_
  have ex := part06_lemma8 (HasFrobeniusDegree₂ k₀) part06_lemma15 part06_lemma11 (fun W W' => le_antisymm (part06_lemma14 W W') (part06_lemma14 W' W)) u fun {σ n σ' n'} W W' o o' => Units.ext (by
    have e := part06_lemma7 Λ.E W.1.1 W'.1.1 _ _ (hu _ _ W o).1 (hu _ _ W' o').1
    exact part06_lemma25 Λ.E (part06_lemma26 h.1 (part06_lemma15 W W') (add_nonneg o o')) _ _ (hu _ _ (part06_lemma15 W W') (add_nonneg o o')).1
      ((congrArg (fun m : ℕ => Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => (σ * σ') c ^ l ^ m) Λ.ρ ((u σ).1 * (u σ').1).toAddMonoidHom) (Int.toNat_add o o')).mpr e))
  refine Exists.elim ex fun w hw => ?_
  refine ⟨fun σ => (w σ).1, fun σ n W => ⟨fun z => ?_, fun i => ?_, fun σ' n' W' => congrArg Units.val ((hw σ n W).2.2 σ' n' W')⟩, fun F _ _ τ T M c =>
    part06_lemma21 C c.lat M.t (q3_p1 c) (exists_endomorphism_intertwining_lattice c h) w (fun σ n W => (hw σ n W).2.1) fun σ n s W z o ht => part06_lemma20 c s o ht (part06_lemma26 h.1 W z) _ ?_⟩
  · have W : HasFrobeniusDegree₂ k₀ σ 0 := z ▸ W
    have m := part06_lemma26 h.1 W le_rfl
    have e0 : σ = fun x => σ x ^ l ^ (0 : ℤ).toNat := funext fun x => (pow_one _).symm
    have i : σ ∈ C.I := (h.2.2 σ).2.1.2 ⟨W.1, fun x o => (congrArg (fun y => ‖y - x‖ < 1) (congrFun e0 x)).mpr (m.2.2 x o)⟩
    exact (congrArg Units.val ((hw σ 0 W).1 le_rfl)).trans (part06_lemma25 Λ.E m _ _ (hu σ 0 W le_rfl).1
      ((congrArg (fun f => Λ.E.C.LiftsCoefficientMap Λ.E.C f Λ.ρ (C.t σ).toAddMonoidHom) e0).mp ((h.2.2 σ).2.2.2 i)))
  · refine (congrArg (Commute (w σ).1) (congrFun h.2.1 i)).mpr ((le_or_gt 0 n).elim (fun z => ?_) fun z => ?_)
    · exact (congrArg (fun g : (End ℚ_[l] Λ.E.toSv.Z)ˣ => Commute g.1 (Λ.Y.I i)) ((hw σ n W).1 z)).mpr ((hu σ n W z).2 i)
    · exact part06_lemma6 (((hw _ _ (part06_lemma11 W)).1 (by omega)).symm.trans (hw σ n W).2.1) ((hu _ _ (part06_lemma11 W) (by omega)).2 i)
  · exact (congrArg (fun g : (End ℚ_[l] Λ.E.toSv.Z)ˣ => Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => σ c ^ l ^ n.toNat) Λ.ρ g.1.toAddMonoidHom) ((hw σ n W).1 z)).mpr (hu σ n W z).1
end ProPGrothendieck.CurveTowers.L
