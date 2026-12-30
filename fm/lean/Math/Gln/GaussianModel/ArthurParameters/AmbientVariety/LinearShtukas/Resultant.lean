import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.HomogeneousPolynomials

noncomputable section

namespace ArthurParameters.Ambient.Poly

open MvPolynomial Matrix Finset

variable {k K A B V : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Fintype V] [DecidableEq V] {D : ℕ}

variable (k V D) in
abbrev Coeffs : Type := MvPolynomial (V × Mon V D) k

def ev (G : V → MvPolynomial V A) : Coeffs k V D →ₐ[k] A := aeval fun p => (G p.1).coeff p.2.1

variable (k V D) in
def generic (i : V) : MvPolynomial V (Coeffs k V D) := ∑ α : Mon V D, monomial α.1 (X (i, α))

theorem homog_generic (i) : (generic k V D i).IsHomogeneous D := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (mem_mon.1 α.2)

@[simp] theorem ev_generic : ev (generic k V D) = .id k (Coeffs k V D) := by ext1; simp [ev, generic, coeff_sum, ← Subtype.ext_iff]

theorem map_generic {G : V → MvPolynomial V A} (h : ∀ i, (G i).IsHomogeneous D) (i) : map (ev G).toRingHom (generic k V D i) = G i := by
  simpa [generic, ev] using sum_monomial (h i)

theorem map_ev (f : A →ₐ[k] B) (G) (a : Coeffs k V D) : f (ev G a) = ev (fun i => map f.toRingHom (G i)) a := by simp [ev, comp_aeval_apply, coeff_map]

variable (k V D) in
def bad : Ideal (Coeffs k V D) := ⨅ (K : Type) (_ : Field K) (_ : Algebra k K) (G : V → MvPolynomial V K) (_ : ∀ i, (G i).IsHomogeneous D)
  (_ : HasZero G), RingHom.ker (ev G)

theorem mem_bad {a} : a ∈ bad k V D ↔ ∀ (K : Type) [Field K] [Algebra k K] (G : V → MvPolynomial V K), (∀ i, (G i).IsHomogeneous D) →
    HasZero G → ev G a = 0 := by simp only [bad, Ideal.mem_iInf, RingHom.mem_ker]

variable (k V D) in
theorem exists_gcd : ∃ g : Coeffs k V D, ∀ d, d ∣ g ↔ ∀ a ∈ bad k V D, d ∣ a := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid (Coeffs k V D)) := inferInstance
  obtain ⟨s, e : Ideal.span _ = _⟩ := IsNoetherian.noetherian (bad k V D)
  refine ⟨s.gcd id, fun d => Finset.dvd_gcd_iff.trans ?_⟩
  simp only [← Ideal.mem_span_singleton, ← e]; exact Ideal.span_le.symm

variable (k V D) in
@[irreducible] def common : Coeffs k V D := (exists_gcd k V D).choose

theorem dvd_common {d} : d ∣ common k V D ↔ ∀ a ∈ bad k V D, d ∣ a := by rw [common]; exact (exists_gcd k V D).choose_spec d

theorem exists_bad [IsAlgClosed K] {G : V → MvPolynomial V K} (h : ∀ i, (G i).IsHomogeneous D) (n : ¬HasZero G) : ∃ a ∈ bad k V D, ev G a ≠ 0 :=
  (exists_eliminant homog_generic (ev (k := k) G).toRingHom (by simpa only [map_generic h])).imp fun _ e =>
    ⟨mem_bad.2 fun L _ _ G h z => e.2 L (ev G).toRingHom (by simpa only [map_generic h]), e.1⟩

theorem ev_common [IsAlgClosed K] {G : V → MvPolynomial V K} (h : ∀ i, (G i).IsHomogeneous D) (n : ¬HasZero G) : ev G (common k V D) ≠ 0 :=
  let ⟨a, m, n⟩ := exists_bad (k := k) h n; ne_zero_of_dvd_ne_zero n (map_dvd _ (dvd_common.1 dvd_rfl a m))

variable (k A) in
theorem exists_closed [IsDomain A] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (f : A →ₐ[k] K), Function.Injective f :=
  ⟨AlgebraicClosure (FractionRing A), _, inferInstance, _, (IsScalarTower.toAlgHom k (FractionRing A) _).comp (IsScalarTower.toAlgHom ..),
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)⟩

variable [IsAlgClosed k]

theorem exists_ne_zero : ∃ a ∈ bad k V D, a ≠ 0 :=
  (exists_bad (K := k) (isHomogeneous_X_pow · D) fun ⟨v, n, z⟩ => n (funext fun i => by simp at z; exact (z i).1)).imp fun _ => .imp_right ne_zero_of_map

theorem common_ne_zero : common k V D ≠ 0 := let ⟨a, m, n⟩ := exists_ne_zero (k := k) (V := V) (D := D); ne_zero_of_dvd_ne_zero n (dvd_common.1 dvd_rfl a m)

theorem not_isUnit (pos : 0 < D) (o : V) : ¬IsUnit (common k V D) := by
  obtain ⟨K, _, _, _, f, inj⟩ := exists_closed k (Coeffs k V D)
  obtain ⟨v, nv, z⟩ := hasZero (G := fun i : {i // i ≠ o} => map f.toRingHom (generic k V D i)) pos (fun _ => (homog_generic _).map _)
    (Fintype.card_subtype_lt (x := o) (by simp))
  obtain ⟨j, n : v j ≠ 0⟩ := Function.ne_iff.1 nv
  let G (i) := map f.toRingHom (generic k V D i) - monomial (.single j D) (eval v (map f.toRingHom (generic k V D i)) / v j ^ D)
  let c : V × Mon V D := (o, ⟨.single j D, by simp⟩)
  have le : bad k V D ≤ RingHom.ker (ev G) := fun a m => mem_bad.1 m K G (fun i => ((homog_generic i).map _).sub (isHomogeneous_monomial _ (by simp)))
    ⟨v, nv, fun i => by simp [G, eval_monomial, n]⟩
  let e := (renameEquiv k (Equiv.optionSubtypeNe c).symm).trans (optionEquivLeft k _)
  have const (b) : ev G (e.symm (.C b)) = f (rename Subtype.val b) := by
    refine AlgHom.congr_fun (φ₁ := ((ev G).comp e.symm.toAlgHom).comp Polynomial.CAlgHom) (φ₂ := f.comp (rename _)) (algHom_ext fun ⟨⟨i, α⟩, n⟩ => ?_) b
    have := (map_ev f (generic k V D) (X (i, α))).symm
    rw [ev_generic, ev, aeval_X] at this
    suffices .single j D = α.1 → eval v (map f.toRingHom (generic k V D i)) = 0 by simp_all [e, ev, G]
    exact fun h => z ⟨i, fun l => n (Prod.ext l (Subtype.ext h.symm))⟩
  obtain ⟨a, m, ne⟩ := exists_ne_zero (k := k) (V := V) (D := D)
  let Q := RingHom.ker ((ev G).comp e.symm.toAlgHom)
  obtain ⟨π, mem, prime⟩ := (RingHom.ker_isPrime _ : Q.IsPrime).exists_mem_prime_of_ne_bot (Submodule.ne_bot_iff _ |>.2 ⟨e a, by simpa using le m, by simpa⟩)
  suffices Q ≤ .span {π} from fun u => prime.not_isUnit (by
    simpa using (isUnit_of_dvd_unit (x := e.symm π) (dvd_common.2 fun a m => by
      simpa using map_dvd e.symm (Ideal.mem_span_singleton.1 (this (x := e a) (by simpa [Q] using le m)))) u).map e)
  intro P p
  have zero {b} (m : Polynomial.C b ∈ Q) : b = 0 := rename_injective _ Subtype.val_injective (inj (by simpa using (const b).symm.trans m))
  have := (Ideal.span_singleton_prime prime.ne_zero).2 prime
  have deg : π.natDegree ≠ 0 := fun h => by obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.1 h; simp [zero mem] at prime
  obtain ⟨s, t, -, -, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant π P le_rfl le_rfl (.inl deg)
  replace h := zero (h ▸ add_mem (Q.mul_mem_right _ mem) (Q.mul_mem_right _ p))
  have prim := prime.irreducible.isPrimitive deg
  let F := FractionRing (MvPolynomial {p // p ≠ c} k)
  refine Ideal.mem_span_singleton.2 ((prim.dvd_iff_fraction_map_dvd_fraction_map F).2 ?_)
  refine ((prim.irreducible_iff_irreducible_map_fraction_map (K := F)).1 prime.irreducible).dvd_iff_not_isCoprime.2 (Polynomial.resultant_eq_zero_iff.1 ?_).2
  simp [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial {p // p ≠ c} k) F), h]

theorem exists_character (c : V → kˣ) (g : GL V k) : ∃ χ : k, ev (fun i => (c i).1 • compose (g.1.map C) (generic k V D i)) (common k V D) = χ • common k V D := by
  have homog (c : V → kˣ) (g : GL V k) (i) : ((c i).1 • compose (g.1.map C) (generic k V D i)).IsHomogeneous D :=
    (homogeneousSubmodule ..).smul_of_tower_mem _ (homog_compose (homog_generic i) _)
  let θ (c : V → kˣ) (g : GL V k) : Coeffs k V D →ₐ[k] _ := ev fun i => (c i).1 • compose (g.1.map C) (generic k V D i)
  have key {A : Type} [CommRing A] [Algebra k A] {G : V → MvPolynomial V A} (h : ∀ i, (G i).IsHomogeneous D) (c g a) :
      ev G (θ c g a) = ev (fun i => (c i).1 • compose (g.1.map (algebraMap k A)) (G i)) a := by
    rw [map_ev]; simp only [Algebra.smul_def, map_mul, map_compose, map_generic h]; simp [Function.comp_def]
  have inv (c g a) : θ c g (θ c⁻¹ g⁻¹ a) = a := by
    simp only [θ, key (homog c g), AlgHom.map_smul_of_tower]
    simp [-coe_units_inv, -AlgHom.coe_comp, -Matrix.map_mul, ← AlgHom.comp_apply, ← compose_mul, ← Matrix.map_mul,
      Matrix.map_one (C (σ := V × Mon V D) (R := k)) C_0 C_1]
  have dvd (c g) : θ c g (common k V D) ∣ common k V D := dvd_common.2 fun a m => inv c g a ▸ map_dvd _ (dvd_common.1 dvd_rfl _ (mem_bad.2
    fun K _ _ G h ⟨v, n, z⟩ => (key h ..).trans <| mem_bad.1 m K _ (fun i => (homogeneousSubmodule ..).smul_of_tower_mem _ (homog_compose (h i) _)) <| by
      have : v ᵥ* g.1.map (algebraMap k K) ᵥ* g⁻¹.1.map (algebraMap k K) = v := by rw [vecMul_vecMul, ← Matrix.map_mul, g.mul_inv]; simp
      exact ⟨v ᵥ* g.1.map (algebraMap k K), fun z => n (by rw [← this, z, zero_vecMul]), fun i => by simp only [Algebra.smul_def, map_mul, eval_compose, this, z, mul_zero]⟩))
  obtain ⟨u, e⟩ := associated_of_dvd_dvd (by simpa only [inv] using map_dvd (θ c g) (dvd c⁻¹ g⁻¹)) (dvd c g)
  obtain ⟨χ, -, h⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  exact ⟨χ, e.symm.trans (by rw [h, mul_comm, C_mul'])⟩

theorem exists_degree (i : V) : ∃ e, ∀ d ∈ (common k V D).support, ∑ α, d (i, α) = e := by
  obtain ⟨d, m⟩ := support_nonempty.2 (common_ne_zero (k := k) (V := V) (D := D))
  refine ⟨∑ α, d (i, α), fun d' m' => by_contra fun n => ?_⟩
  obtain ⟨c, z, n⟩ := exists_pow_ne k n
  obtain ⟨χ, e⟩ := exists_character (D := D) (fun j => if j = i then .mk0 c z else 1) 1
  replace e : aeval (fun p : V × Mon V D => C (if p.1 = i then c else 1) * X p) (common k V D) = χ • common k V D := by
    refine .trans (congrArg (aeval · (common k V D)) (funext fun p => ?_)) e
    obtain ⟨j, α⟩ := p
    by_cases h : j = i <;> simp [h, Matrix.map_one (C (σ := V × Mon V D) (R := k)) C_0 C_1, generic, coeff_sum, ← Subtype.ext_iff, C_mul']
  generalize common k V D = P at e m m'
  have (d) (m : d ∈ P.support) : c ^ ∑ α, d (i, α) = χ := mul_right_cancel₀ (mem_support_iff.1 m) <| by
    rw [← smul_eq_mul χ, ← coeff_smul, ← e, coeff_scale, Fintype.prod_prod_type, Fintype.prod_eq_single i] <;> simp +contextual [prod_pow_eq_pow_sum]
  exact n ((this _ m').trans (this _ m).symm)

theorem map_transvection (f : A →+* B) (i j : V) (c) : (transvection i j c).map f = transvection i j (f c) := by simp [transvection, Matrix.map_add]

theorem exists_smul {g : Matrix V V k} (n : g.det ≠ 0) : ∃ χ : k, ∀ G : V → MvPolynomial V A, (∀ i, (G i).IsHomogeneous D) →
    ev (fun l => compose (g.map (algebraMap k A)) (G l)) (common k V D) = χ • ev G (common k V D) :=
  (exists_character (D := D) 1 (.mkOfDetNeZero g n)).imp fun χ e G h => by
    have := congr(ev G $e)
    rw [map_ev] at this
    simp only [Pi.one_apply, Units.val_one, one_smul, map_compose, map_generic h] at this
    simpa [Function.comp_def] using this

theorem ev_transvection (p : ℕ) [Fact p.Prime] [CharP k p] {i j : V} (n : i ≠ j) (c : k) (G : V → MvPolynomial V K) (h : ∀ i, (G i).IsHomogeneous D) :
    ev (fun l => compose (transvection i j (algebraMap k K c)) (G l)) (common k V D) = ev G (common k V D) := by
  obtain ⟨χ, e⟩ := exists_smul (A := K) (D := D) ((det_transvection_of_ne i j n c).trans_ne one_ne_zero)
  rw [map_transvection] at e
  have (m : ℕ) : ev (fun l => compose (transvection i j (algebraMap k K (m * c))) (G l)) (common k V D) = χ ^ m • ev G (common k V D) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_one_mul, add_comm, map_add, ← transvection_mul_transvection_same _ _ n, compose_mul, pow_succ', mul_smul, ← ih]
      exact e _ fun l => homog_compose (h l) _
  rw [e G h]; obtain z | z := eq_or_ne (ev G (common k V D)) 0
  · rw [z, smul_zero]
  rw [frobenius_inj k p (a₁ := χ) (a₂ := 1) (smul_left_injective k z (by simpa [frobenius_def] using (this p).symm)), one_smul]

theorem ev_transvection' (p : ℕ) [Fact p.Prime] [CharP k p] {i j : V} (n : i ≠ j) (c : K) (G : V → MvPolynomial V K) (h : ∀ i, (G i).IsHomogeneous D) :
    ev (fun l => compose (transvection i j c) (G l)) (common k V D) = ev G (common k V D) := by
  obtain ⟨P, e⟩ : ∃ P : Polynomial K, ∀ c : K, P.eval c = ev (fun l => compose (transvection i j c) (G l)) (common k V D) := by
    refine ⟨ev (A := Polynomial K) (fun l => compose (transvection i j Polynomial.X) ((G l).map Polynomial.C)) (common k V D), fun c => ?_⟩
    obtain ⟨f, a, b, e⟩ : ∃ f : Polynomial K →ₐ[k] K, f.toRingHom.comp Polynomial.C = .id _ ∧ f.toRingHom .X = c ∧ ∀ P : Polynomial K, P.eval c = f P :=
      ⟨(Polynomial.aeval (R := K) c).restrictScalars k, by ext; simp, by simp, fun _ => rfl⟩
    rw [e, map_ev]; simp only [map_compose, map_transvection, MvPolynomial.map_map, a, b, MvPolynomial.map_id]
  rw [← e, P.eq_of_infinite_eval_eq (.C (ev G (common k V D))) ((Set.infinite_range_of_injective (algebraMap k K).injective).mono
    (Set.range_subset_iff.2 fun c => (e _).trans ((ev_transvection p n c G h).trans Polynomial.eval_C.symm))), Polynomial.eval_C]

theorem special_mem (M : Submonoid (Matrix V V K)) (t : ∀ {i j : V}, i ≠ j → ∀ c, transvection i j c ∈ M) (g : SpecialLinearGroup V K) : g.1 ∈ M := by
  obtain _ | _ := subsingleton_or_nontrivial V
  · exact Subsingleton.elim 1 g ▸ M.one_mem
  refine SpecialLinearGroup.diagonal_transvection_induction' (·.1 ∈ M) g (fun i j n c z => ?_) (fun _ _ => t) fun _ _ => M.mul_mem
  convert mul_mem (t n.symm (c⁻¹ - 1)) (mul_mem (t n 1) (mul_mem (t n.symm (c - 1)) (mul_mem (t n (-c⁻¹)) M.one_mem))) using 1
  ext a b
  by_cases u : a = i <;> by_cases v : a = j <;> simp [-mul_one, SpecialLinearGroup.diag2n_coe, u, v, n, n.symm, diagonal_apply] <;>
    simp [transvection, one_apply, Matrix.single_apply] <;> grind

theorem ev_special (p : ℕ) [Fact p.Prime] [CharP k p] (g : SpecialLinearGroup V K) :
    ∀ G : V → MvPolynomial V K, (∀ i, (G i).IsHomogeneous D) → ev (fun i => compose g (G i)) (common k V D) = ev G (common k V D) := by
  let M : Submonoid (Matrix V V K) :=
    ⟨⟨{g | ∀ G : V → MvPolynomial V K, (∀ i, (G i).IsHomogeneous D) → ev (fun i => compose g (G i)) (common k V D) = ev G (common k V D)},
      fun a b G h => by rw [compose_mul]; exact (a _ fun i => homog_compose (h i) _).trans (b G h)⟩, by simp⟩
  exact special_mem M (fun n => ev_transvection' p n) g

variable (k V D) in
structure Resultant where
  e : ℕ
  pos : 0 < e
  val {A : Type} [CommRing A] [Algebra k A] : (V → MvPolynomial V A) → A
  map {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (G) : f (val G) = val fun i => (G i).map f.toRingHom
  mul {A : Type} [CommRing A] [Algebra k A] (c : V → A) (G : V → MvPolynomial V A) : (val fun i => C (c i) * G i) = (∏ i, c i) ^ e * val G
  mem {A : Type} [CommRing A] [Algebra k A] {I : Ideal A} {G : V → MvPolynomial V A} (i) : (∀ α, (G i).coeff α ∈ I) → val G ∈ I ^ e
  ne {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] {G : V → MvPolynomial V K} : (∀ i, (G i).IsHomogeneous D) → ¬HasZero G → val G ≠ 0
  special {K : Type} [Field K] [Algebra k K] {G : V → MvPolynomial V K} (g : SpecialLinearGroup V K) :
    (∀ i, (G i).IsHomogeneous D) → (val fun i => compose g (G i)) = val G

theorem nonempty_resultant (p : ℕ) [Fact p.Prime] [CharP k p] (pos : 0 < D) (o : V) : Nonempty (Resultant k V D) := by
  choose e deg using exists_degree (k := k) (V := V) (D := D)
  have eq {A : Type} [CommRing A] [Algebra k A] (G : V → MvPolynomial V A) :
      ev G (common k V D) = ∑ d ∈ (common k V D).support, algebraMap k A ((common k V D).coeff d) * ∏ i, ∏ α, (G i).coeff α.1 ^ d (i, α) := by
    simp only [ev, aeval_def, eval₂_eq', Fintype.prod_prod_type]
  have sum (i) : ∑ π : Equiv.Perm V, e (π i) = ∑ π : Equiv.Perm V, e (π o) := Fintype.sum_equiv (.mulRight (.swap i o)) _ _ (by simp)
  refine ⟨∑ π : Equiv.Perm V, e (π o), Nat.pos_of_ne_zero fun z => not_isUnit (k := k) pos o ?_,
    fun G => ∏ π : Equiv.Perm V, ev (fun i => G (π.symm i)) (common k V D), by simp [map_ev], fun c G => ?_, fun i m => ?_,
    fun h n => prod_ne_zero_iff.2 fun π _ => ev_common (fun _ => h _) fun ⟨v, a, z⟩ => n ⟨v, a, π.symm.surjective.forall.2 z⟩,
    fun g h => prod_congr rfl fun π _ => ev_special p g _ fun _ => h _⟩
  · have (i : V) : e i = 0 := sum_eq_zero_iff.1 ((sum i).trans z) 1 (mem_univ _)
    replace := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun d m x => sum_eq_zero_iff.1 ((deg x.1 d m).trans (this _)) x.2 (mem_univ _))
    exact this ▸ (ne_zero_of_map (this ▸ common_ne_zero)).isUnit.map C
  · have {A : Type} [CommRing A] [Algebra k A] (c : V → A) (G : V → MvPolynomial V A) :
        ev (fun i => C (c i) * G i) (common k V D) = (∏ i, c i ^ e i) * ev G (common k V D) := by
      simp only [eq, mul_sum, coeff_C_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
      exact sum_congr rfl fun d m => by simp only [deg _ d m, mul_left_comm]
    simp only [this, prod_mul_distrib, ← prod_pow]; congr 1
    exact (prod_congr rfl fun (π : Equiv.Perm V) _ => (Equiv.prod_comp π _).symm).trans (prod_comm.trans (by simp [prod_pow_eq_pow_sum, sum]))
  · rw [← sum i, ← prod_pow_eq_pow_sum]
    refine Ideal.prod_mem_prod fun π _ => ?_
    rw [eq]; refine sum_mem fun d h => Ideal.mul_mem_left _ _ (Ideal.prod_mem _ (mem_univ (π i)) ?_)
    rw [← deg _ d h, ← prod_pow_eq_pow_sum, π.symm_apply_apply]
    exact Ideal.prod_mem_prod fun α _ => Ideal.pow_mem_pow (m _) _

theorem Resultant.compose [Nonempty V] (Φ : Resultant k V D) {G : V → MvPolynomial V A} (h : ∀ i, (G i).IsHomogeneous D) {g : Matrix V V A} (one : g.det = 1) :
    (Φ.val fun i => compose g (G i)) = Φ.val G := by
  have key {B : Type} [CommRing B] [IsDomain B] [Algebra k B] {G : V → MvPolynomial V B} (h : ∀ i, (G i).IsHomogeneous D) {g : Matrix V V B} (n : g.det ≠ 0) :
      (Φ.val fun i => Poly.compose g (G i)) = (g.det ^ D) ^ Φ.e * Φ.val G := by
    obtain ⟨K, _, _, _, f, inj⟩ := exists_closed k B
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (f g.det) (Fintype.card_pos (α := V))
    replace n := (map_ne_zero_iff f inj).2 n
    have z : c ≠ 0 := by rintro rfl; simp [← e] at n
    obtain ⟨s, k⟩ : ∃ s : SpecialLinearGroup V K, g.map f.toRingHom = c • s.1 :=
      ⟨⟨c⁻¹ • f.mapMatrix g, by rw [det_smul, ← f.map_det, inv_pow, e, inv_mul_cancel₀ n]⟩, by simp [z]⟩
    apply inj
    simp only [map_mul, map_pow f, Φ.map, map_compose, k, compose_smul ((h _).map _), Φ.mul, Φ.special s fun i => (h i).map _, ← e]
    simp [pow_right_comm]
  let f : MvPolynomial (V × V) (Coeffs k V D) →ₐ[k] A := aevalTower (ev G) fun p => g p.1 p.2
  have a : (mvPolynomialX V V _).map f.toRingHom = g := by ext; simp [f]
  have b : f.toRingHom.comp C = (ev G).toRingHom := RingHom.ext (aevalTower_C _ _)
  have := congr(f $(key (fun i => (homog_generic i).map C) (det_mvPolynomialX_ne_zero V (Coeffs k V D))))
  simpa only [map_mul, map_pow, Φ.map, map_compose, a, MvPolynomial.map_map, b, map_generic h,
    show f _ = 1 from (f.map_det _).trans (congr(($a).det).trans one), one_pow, one_mul] using this

end ArthurParameters.Ambient.Poly
