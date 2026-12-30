import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open NumberField Filter RamanujanSelberg Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open FiniteCoverTheory.Join (under)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

namespace ZerosAux
variable (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ)

theorem exists_motive {u : GalQ → ℂ} (h : IsMotive (emb j) C.H u) : ∃ (S : System C.k ℓ) (U : Motive S (emb j)), U.char = u := by
  obtain ⟨f, s, m⟩ := h
  obtain ⟨S, rfl⟩ := s.exists_system (k := C.k) rfl
  exact ⟨S, Links.mem_pieces.1 m⟩

def normalizedFrobeniusEigenvalues (u : GalQ → ℂ) : Sys K := fun v => (eigen u (frobAt (under C.e v)).1).map fun z => z / ‖z‖

theorem pole (P : St_pole K) {u : GalQ → ℂ} (h : IsMotive (emb j) C.H u) :
    HasPole (normalizedFrobeniusEigenvalues C u) (if ∃ k, u = unit C.H * ⇑(cycloPow (emb j) k) then 1 else 0) := by
  obtain ⟨S, U, rfl⟩ := exists_motive C j h
  obtain ⟨F, h1, h2, h3, -, -⟩ := GaussianFoundations.Fourth.riemann.1 C.k ℓ S (emb j) U
  refine P.one _ (fun v => if S.GoodAt (under C.e v) then normalizedFrobeniusEigenvalues C U.char v else 0) _ ?_ ?_ ⟨F, h2, h3, fun s hs => ?_⟩
  · filter_upwards [FiniteCoverTheory.Join.eventually_goodAt C.e S] with v g using ite_eq_left g
  · intro v z hz
    split_ifs at hz
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    · simp at hz
  · have := (under C.e).hasProd_iff.2 ((hasProd_subtype_iff_mulIndicator (s := {𝔭 | S.GoodAt 𝔭})
      (f := fun 𝔭 => Consequences.eulerFactor (fun 𝔭 => Consequences.angles (U.ρ (Consequences.frobAt 𝔭))) 𝔭 s)).1 (h1 s hs))
    simp only [U.isPower_iff] at this
    convert this using 2 with v
    by_cases g : S.GoodAt (under C.e v)
    · simp only [Function.comp, Set.mulIndicator, Set.mem_ofPred_eq, g, ite_true, Consequences.eulerFactor, FiniteCoverTheory.Join.normOf_under, eulerFactorPolynomial, qs, q, normalizedFrobeniusEigenvalues,
        Consequences.angles, Motive.char, eigen_char]
      rfl
    · simp [Set.mulIndicator, g, eulerFactorPolynomial]

theorem isChar {d : ℕ} (t : LAdicRep K ℓ d) : IsChar C.H (C.ch j t) := isChar_char _

theorem eig_eq {d : ℕ} {t : LAdicRep K ℓ d} {β : Sys K} (h : Matches j t β) : ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → eig j t σ = β v := by
  filter_upwards [h] with v h σ f
  rw [eig, Traces.charpoly_eq h f, Polynomial.map_map, Traces.roots_pol]
  simp

theorem one_lt (v : Pl K) : 1 < q v := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm v
  unfold q
  exact_mod_cast this

theorem integral (B : St_chart C j) (P : St_pole K) {d : ℕ} {t : LAdicRep K ℓ d} (G : C.Good j (C.ch j t)) {w a} (p : PureOf j t w a) :
    ∃ n, HasPole a n ∧ (Odd w → n = 0) ∧ ∀ k, w = 2 * k → n = mult C.H (C.ch j t) (unit C.H * ⇑(cycloPow (emb j) k)) := by
  have E : ∀ᶠ v in cofinite, (pieces C.H (C.ch j t)).bind (eigen · (frobAt (under C.e v)).1) = weighted w a v := by
    filter_upwards [eig_eq j p.2] with v h
    obtain ⟨σ, hσ⟩ := C.g.surjective (frobAt (under C.e v))
    rw [← G.1.eigen_eq_bind (frobAt (under C.e v)).2, ← h σ ((MotiveRepresentation.frob_iff C.ok v σ).2 (hσ ▸ Ideals.isFrobAt_frobAt _)), ← hσ, (B.val d t σ).2]
  have N (v : Pl K) (z : ℂ) (hz : ‖z‖ = 1) : ‖(√(q v) : ℂ) ^ w * z‖ = √(q v) ^ w := by
    rw [norm_mul, hz, mul_one, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have pw (k : ℤ) (m : unit C.H * ⇑(cycloPow (emb j) k) ∈ pieces C.H (C.ch j t)) : w = 2 * k := by
    have T := (tendsto_primeOf (k := C.k)).comp (under C.e).injective.tendsto_cofinite
    obtain ⟨v, h, n, i, l⟩ := (E.and (p.1.and ((T.eventually (inertia_le_of_isOpen (G.2 _ m).isOpen)).and (T.eventually (eventually_ne_atTop ℓ))))).exists
    have c := cyclo_frobAt (ι := emb j) (Ideals.isFrobAt_frobAt (under C.e v)) (i (Ideals.prime_primeOf _)) l
    have e : eigen (unit C.H * ⇑(cycloPow (emb j) k)) (frobAt (under C.e v)).1 = {((q v : ℝ) : ℂ) ^ k} := eigen_eq fun i => by
      rw [Pi.mul_apply, unit_of_mem (pow_mem (frobAt (under C.e v)).2 i), map_pow, cycloPow_apply, c, FiniteCoverTheory.Join.normOf_under]
      simp [q]
    have : ((q v : ℝ) : ℂ) ^ k ∈ weighted w a v := h ▸ Multiset.mem_bind.2 ⟨_, m, e ▸ Multiset.mem_singleton_self _⟩
    obtain ⟨z, hz, ez⟩ := Multiset.mem_map.1 this
    have q1 := one_lt v
    have := N v z (n z hz)
    rw [ez, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      show q v ^ k = √(q v) ^ (2 * k) by rw [_root_.zpow_mul, zpow_ofNat, Real.sq_sqrt (by linarith)]] at this
    have s1 : 1 < √(q v) := Real.lt_sqrt_of_sq_lt (by simpa using q1)
    exact (zpow_right_injective₀ (by linarith) s1.ne' this).symm
  obtain ⟨l, hl⟩ := Quot.exists_rep (pieces C.H (C.ch j t))
  replace hl : (l : Multiset (GalQ → ℂ)) = pieces C.H (C.ch j t) := hl
  have mem (i : Fin l.length) : l[i.1] ∈ pieces C.H (C.ch j t) := hl ▸ List.getElem_mem _
  refine ⟨_, P.sum l.length a (fun i => normalizedFrobeniusEigenvalues C l[i.1]) _ ?_ fun i => pole C j P (G.2 _ (mem i)), fun o => ?_, fun k hk => ?_⟩
  · filter_upwards [E, p.1] with v h n
    have : (weighted w a v).map (fun z : ℂ => z / ‖z‖) = a v := by
      rw [weighted, Multiset.map_map]
      refine (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id _)
      have : (√(q v) : ℂ) ^ w ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by linarith [one_lt v])).ne')
      simp only [Function.comp, N v z (n z hz), id]
      push_cast
      field_simp
    rw [← this, ← h, ← hl, Finset.sum_apply, Fin.sum_univ_fun_getElem l fun x => normalizedFrobeniusEigenvalues C x v, Multiset.map_bind]
    simp [Multiset.bind, Multiset.join, normalizedFrobeniusEigenvalues]
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun ⟨k, e⟩ => ?_
    have := pw k (e ▸ mem i)
    obtain ⟨_, rfl⟩ := o
    omega
  · rw [Finset.sum_congr rfl (g := fun i : Fin l.length => if l[i.1] = unit C.H * ⇑(cycloPow (emb j) k) then 1 else 0) fun i _ => ?_,
      Fin.sum_univ_fun_getElem l fun x => if x = unit C.H * ⇑(cycloPow (emb j) k) then 1 else 0, mult, ← hl]
    · generalize unit C.H * ⇑(cycloPow (emb j) k) = u
      clear hl mem
      induction l with
      | nil => simp
      | cons x l ih => rw [List.map_cons, List.sum_cons, ih, ← Multiset.cons_coe, Multiset.count_cons, add_comm]; simp only [eq_comm]
    · refine if_congr ⟨fun ⟨k', e⟩ => ?_, fun e => ⟨k, e⟩⟩ rfl rfl
      have := pw k' (e ▸ mem i)
      obtain rfl : k' = k := by omega
      exact e

theorem pure (B : St_chart C j) {d : ℕ} {t : LAdicRep K ℓ d} (u : Unramified t) (G : C.Good j (C.ch j t)) (i : Irreducible t) : ∃ w a, PureOf j t w a := by
  have irr : IsIrr C.H (C.ch j t) := ⟨d, _, FiniteCoverTheory.FrobeniusIntegralMatrices.Reps.irreducible_map j (ρ := fun σ : C.H => (t (C.g.symm σ)).val)
    ⟨i.1, fun V h => i.2 V fun σ => by simpa using h (C.g σ)⟩, rfl⟩
  obtain ⟨S, U, e⟩ := exists_motive C j (G.2 _ (irr.pieces_eq ▸ Multiset.mem_singleton_self _))
  obtain ⟨w, h, -⟩ := GaussianFoundations.Fourth.purity C.k ℓ S (emb j) U
  refine ⟨w, (B.purity₄ d t w).2 ⟨u, ?_⟩⟩
  filter_upwards [FiniteCoverTheory.Join.eventually_goodAt C.e S] with v g σ f z hz
  rw [← (B.val d t σ).2, ← e, Motive.char, eigen_char] at hz
  rw [h _ _ g ((MotiveRepresentation.frob_iff C.ok v σ).1 f) z hz, FiniteCoverTheory.Join.normOf_under, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_intCast (by linarith [one_lt v]), mul_comm, mul_one_div, q]

end ZerosAux
open ZerosAux

theorem s_zeros (B : Base K ℓ) (P : St_pole K) (I : ∀ (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ), St_inv C j) : Zeros K ℓ := by
  intro j d r h
  obtain ⟨C⟩ := Chart.nonempty K
  have ch := B.chart C j
  obtain ⟨u, m, G⟩ := ((B.dict C j).ari d r).1 h
  have tw : IsTateTwist m r (Tate.tw ℓ m r) := Tate.tw_val m r
  have ne (σ : GaloisGroup K) : cycloChar ℓ σ ≠ 0 := (Tate.chi K ℓ (PadicAlgCl ℓ) σ).ne_zero
  obtain ⟨-, e, pt⟩ := ch.twist d m r _ tw
  rw [← e] at G
  refine ⟨fun i => ?_, fun w a p => ?_⟩
  · obtain ⟨w, a, p⟩ := pure C j ch (Tate.unramified m r u) G ⟨i.1, fun V s => i.2 V ((Tate.stable_iff (fun σ => zpow_ne_zero m (ne σ)) tw V).1 s)⟩
    refine ⟨_, a, (ch.twist d (-m) _ r fun σ => ?_).2.2 w a p⟩
    rw [tw, smul_smul, ← zpow_add₀ (ne σ), neg_add_cancel, zpow_zero, one_smul]
  · obtain ⟨n, hn, o, ev⟩ := integral C j ch P G (pt w a p)
    refine ⟨n, hn, ?_⟩
    rcases Int.even_or_odd' w with ⟨k, rfl | rfl⟩
    · have : unit C.H * ⇑(cycloPow (emb j) (k + m)) = ⇑(cycloPow (emb j) m) * (unit C.H * ⇑(cycloPow (emb j) k)) := by
        funext σ
        simp only [Pi.mul_apply, cycloPow_apply, zpow_add₀ cyclo_ne_zero]
        ring
      have E := ev (k + m) (by ring)
      rw [e, this, (isChar C j r).mult_twist] at E
      obtain ⟨a1, a2⟩ := I C j d r k n E
      exact ⟨a1, fun h => h.elim a2 fun ⟨_, h⟩ => by omega⟩
    · have : tateRank r (2 * k + 1) = 0 := ite_eq_right (by rintro ⟨_, h⟩; omega)
      rw [this, o ⟨k + m, by ring⟩]
      exact ⟨le_rfl, fun _ => rfl⟩

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
