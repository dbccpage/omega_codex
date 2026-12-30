import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LetterModulesDefs
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open Function TensorProduct Polynomial
variable {R L k A B H : Type} [CommRing R] [Field k] [Ring A] [Algebra R A] [Ring B] [AddCommGroup H] {M M' M'' : GeometricPointModule R L}

namespace ModuleAnnihilators
section
variable {k : Type} [CommRing k] [Algebra k B] (g : R →+* k) (ρ : L → B)

theorem ev_single (w r) : ev g ρ (.single w r) = g r • FreeMonoid.lift ρ w := (MonoidAlgebra.liftNC_single _ _ _ _).trans (Algebra.smul_def (g r) _).symm
theorem ev_alg (r : R) : ev g ρ (algebraMap R _ r) = algebraMap k B (g r) := by simp [ev_single, ← Algebra.algebraMap_eq_smul_one]
theorem ev_smul (r : R) (f) : ev g ρ (r • f) = g r • ev g ρ f := by rw [Algebra.smul_def, map_mul, ev_alg, Algebra.smul_def]

variable (k) in
def evA : Pol k L →ₐ[k] B := ⟨ev (.id k) ρ, ev_alg _ _⟩
theorem evalAlgHom_apply₃ (f) : evA k ρ f = ev (.id k) ρ f := rfl
theorem evalAlgHom_single_of (l) : evA k ρ (.single (.of l) 1) = ρ l := by simp [evalAlgHom_apply₃, ev_single]
end

theorem alg_mem {r : R} : algebraMap R _ r ∈ M.ker ↔ M.g r = 0 := by rw [RingHom.mem_ker, ev_alg, map_eq_zero]
theorem smul_mem {r : R} {f} : r • f ∈ M.ker ↔ M.g r = 0 ∨ f ∈ M.ker := by simp [ev_smul]

theorem surj (s : M.Simple) : Surjective (evA M.k M.ρ) := fun _ =>
  Algebra.adjoin_le (S := (evA M.k M.ρ).range) (Set.range_subset_iff.2 fun l => ⟨_, evalAlgHom_single_of _ l⟩) (s.ge trivial)

theorem dense [Module M.k H] (s : M.Simple) (T : Module.End M.k M.V →ₗ[M.k] H) (h : ∀ f, T (ev M.g M.ρ f) = 0) (x) : T x = 0 := by
  obtain ⟨F, rfl⟩ := surj s x
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | single w r => have := h (.single w 1); rw [ev_single, map_one, one_smul] at this; simp [evalAlgHom_apply₃, ev_single, this]

theorem prime (s : M.Simple) {a b} (i : a ∉ M.ker) (j : b ∉ M.ker) : ∃ x, a * x * b ∉ M.ker := by
  by_contra! h
  obtain ⟨v, i : _ ≠ 0⟩ := DFunLike.ne_iff.1 (mt RingHom.mem_ker.2 i)
  obtain ⟨w, j : _ ≠ 0⟩ := DFunLike.ne_iff.1 (mt RingHom.mem_ker.2 j)
  obtain ⟨ℓ, e⟩ := Module.Projective.exists_dual_eq_one M.k j
  simpa [e, i] using LinearMap.congr_fun (dense s (LinearMap.mulLeftRight M.k (ev M.g M.ρ a, ev M.g M.ρ b)) (by simpa using h) (ℓ.smulRight v)) w

theorem exists_not_nil (s : M.Simple) {b} (j : b ∉ M.ker) : ∃ x, ¬ IsNilpotent (ev M.g M.ρ (x * b)) := by
  by_contra! h
  obtain ⟨w, j : _ ≠ 0⟩ := DFunLike.ne_iff.1 (mt RingHom.mem_ker.2 j)
  obtain ⟨ℓ, e⟩ := Module.Projective.exists_dual_eq_one M.k j
  have : LinearMap.trace M.k M.V ((ℓ ∘ₗ ev M.g M.ρ b).smulRight w) = 0 := dense s (LinearMap.trace M.k M.V ∘ₗ LinearMap.mulRight M.k (ev M.g M.ρ b))
    (fun x => by simpa using (LinearMap.isNilpotent_trace_of_isNilpotent (h x)).eq_zero) (ℓ.smulRight w)
  simp [e] at this

theorem kill_all [Module R H] [Module.Finite R H] (a : A →ₐ[R] Module.End R H) (S : Submonoid A) (N : Submodule R H) (st : ∀ e, ∀ x ∈ N, a e x ∈ N)
    (h : ∀ x, ∃ e ∈ S, a e x ∈ N) : ∃ e ∈ S, ∀ x, a e x ∈ N := by
  have (s : Finset H) : ∃ e ∈ S, ∀ x ∈ s, a e x ∈ N := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | cons x s _ ih =>
      obtain ⟨e, m, k⟩ := ih
      obtain ⟨e', m', k'⟩ := h (a e x)
      exact ⟨_, mul_mem m' m, by simpa [k'] using fun y i => st e' _ (k y i)⟩
  obtain ⟨s, t⟩ := Module.Finite.fg_top (R := R) (M := H)
  exact (this s).imp fun e => .imp_right fun k x => (Submodule.span_le (p := N.comap (a e))).2 k (t.ge trivial)

variable (k B) in
theorem exists_simple [IsAlgClosed k] [Algebra k B] [Module.Finite k B] [Nontrivial B] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V) (_ : Nontrivial V) (ρ : B →ₐ[k] Module.End k V), Surjective ρ := by
  obtain ⟨m, h⟩ := Ideal.exists_maximal B
  have := isSimpleModule_iff_isCoatom.2 h.out
  refine ⟨B ⧸ m, inferInstance, inferInstance, inferInstance, IsSimpleModule.nontrivial B _, Algebra.lsmul k k _, fun f => ?_⟩
  obtain ⟨s, t⟩ := Module.Finite.fg_top (R := k) (M := B ⧸ m)
  refine (jacobson_density (R := B) ⟨f.toAddHom, fun e x => ?_⟩ s).imp fun b e => (LinearMap.ext_on t e).symm
  obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 e
  exact f.map_smul c x

theorem exists_over [IsAlgClosed k] [CharZero k] [Algebra R k] [Module.Finite R A] [Nontrivial (k ⊗[R] A)] (q : Pol R L →ₐ[R] A) (su : Surjective q) :
    ∃ M : GeometricPointModule R L, M.Simple ∧ (∀ f, q f = 0 → f ∈ M.ker) ∧ ∀ c, M.g c = 0 → algebraMap R k c = 0 := by
  obtain ⟨V, _, _, _, _, ρ, h⟩ := exists_simple k (k ⊗[R] A)
  let φ : Pol R L →+* Module.End k V := ρ.toRingHom.comp (Algebra.TensorProduct.includeRight.comp q).toRingHom
  let σ (l : L) := φ (.single (.of l) 1)
  have w : FreeMonoid.lift σ = φ.toMonoidHom.comp (MonoidAlgebra.of R _) := FreeMonoid.hom_eq fun _ => rfl
  have e : ev (algebraMap R k) σ = φ := MonoidAlgebra.ringHom_ext (fun r => (ev_alg _ _ r).trans ((ρ.commutes _).symm.trans
    (congrArg ρ ((Algebra.TensorProduct.includeRight.comp q).commutes r).symm))) fun m => by simp [ev_single, w]
  have mem (f) : ev (algebraMap R k) σ f ∈ Algebra.adjoin k (.range σ) := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simpa using add_mem a b
    | single w r =>
      rw [ev_single, FreeMonoid.lift_apply]
      exact Subalgebra.smul_mem _ (list_prod_mem (List.forall_mem_map.2 fun l _ => Algebra.subset_adjoin (Set.mem_range_self l))) _
  rw [e] at mem
  refine ⟨⟨k, V, algebraMap R k, σ⟩, Algebra.eq_top_iff.2 (h.forall.2 fun x => show ρ x ∈ Algebra.adjoin k (.range σ) from ?_),
    fun f z => (RingHom.congr_fun e f).trans (by simp [φ, z]), fun _ => id⟩
  induction x with
  | zero => simp
  | add _ _ a b => simpa using add_mem a b
  | tmul c a => obtain ⟨f, rfl⟩ := su a; rw [tmul_eq_smul_one_tmul, map_smul]; exact Subalgebra.smul_mem _ (mem f) c

theorem down {f : Pol R L} (q : PrimeSpectrum R[X]) (le : M.ker.comap (aeval f) ≤ q.1) :
    ∃ q' ≤ q, M.ker.comap (aeval f) ≤ q'.1 ∧ ∀ r, C r ∈ q'.1 ↔ M.g r = 0 := by
  obtain ⟨q', m, l⟩ := Ideal.exists_minimalPrimes_le le
  refine ⟨⟨q', m.1.1⟩, l, m.1.2, fun r => ⟨fun h => ?_, fun h => m.1.2 (by rwa [Ideal.mem_comap, aeval_C, alg_mem])⟩⟩
  obtain ⟨y, n, e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes m h
  rw [C_mul', Ideal.mem_comap, map_smul, smul_mem] at e
  exact e.resolve_right n

theorem between (J : Ideal R) (h : IsNoetherianRing (R ⧸ J)) {q₀ q₁ q₂ : PrimeSpectrum R} (le : J ≤ q₀.1) (a : q₀ < q₁) (b : q₁ < q₂) {t} (m : t ∈ q₂.1) :
    ∃ q : PrimeSpectrum R, t ∈ q.1 ∧ q₀ < q ∧ q < q₂ := by
  let e := J.primeSpectrumQuotientOrderIsoZeroLocus
  have su {q} (l : q₀ ≤ q) : ∃ x, (e x).1 = q := ⟨e.symm ⟨q, fun _ m => l (le m)⟩, by simp⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, z, rfl⟩ := And.intro (su le_rfl) (And.intro (su a.le) (su (a.trans b).le))
  obtain ⟨q, m, a, b⟩ := PrimeSpectrum.exist_mem_one_of_mem_two (e.lt_iff_lt.1 a) (e.lt_iff_lt.1 b) (x := Ideal.Quotient.mk J t) m
  exact ⟨(e q).1, m, e.lt_iff_lt.2 a, e.lt_iff_lt.2 b⟩

theorem inj [IsNoetherian R A] [Nontrivial B] (pr : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ x, a * x * b ≠ 0) (φ : A →+* B)
    (h : ∀ c, algebraMap R A c ≠ 0 → IsUnit (φ (algebraMap R A c))) {i} (zi : φ i = 0) : i = 0 := by
  by_contra ni
  obtain ⟨W, ⟨z, nz, dj⟩, mx⟩ := exists_maximal_of_wellFoundedGT (fun W : Submodule R A => ∃ z ≠ 0, ∀ a, a * z ∈ W → a * z = 0) ⟨⊥, i, ni, fun _ => id⟩
  obtain ⟨e, u : IsUnit (φ e), k⟩ := kill_all (Algebra.lmul R A) ((IsUnit.submonoid B).comap φ) (LinearMap.ker (LinearMap.mulRight R z))
    (by simp +contextual [mul_assoc]) fun a => show ∃ e, IsUnit (φ e) ∧ e * a * z = 0 by
      by_cases n : a * z = 0
      · exact ⟨1, by simpa⟩
      obtain ⟨x, nx⟩ := pr _ _ ni n
      obtain ⟨b, m, nb⟩ : ∃ b, b * (i * x * (a * z)) ∈ W ⊔ R ∙ (a * z) ∧ b * (i * x * (a * z)) ≠ 0 := by
        by_contra! o
        exact n (dj a (mx ⟨_, nx, o⟩ le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
      obtain ⟨w, hw, _, s, e⟩ := Submodule.mem_sup.1 m
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 s
      have := dj ((b * i * x - algebraMap R A c) * a) (by rw [mul_assoc] at e; simpa [sub_mul, mul_assoc, ← e, Algebra.smul_def])
      exact ⟨_, by simpa [zi] using h c fun o => nb (by simpa [o, mul_assoc] using this), this⟩
  exact (pr e z (ne_zero_of_map u.ne_zero) nz).elim fun x n => n (k x)

variable (P : Ideal (Pol R L)) [P.IsTwoSided] [IsNoetherian R (Pol R L ⧸ P)]

theorem ker_eq (pr : ∀ a b, a ∉ P → b ∉ P → ∃ x, a * x * b ∉ P) (le : P ≤ M.ker) (h : ∀ c, M.g c = 0 → algebraMap R _ c ∈ P) : M.ker = P := by
  refine le.antisymm' fun f z => Ideal.Quotient.eq_zero_iff_mem.1 (inj (R := R) ?_ (Ideal.Quotient.lift P (ev M.g M.ρ) le) (fun c n => ?_) z)
  · simpa only [Ideal.Quotient.mk_surjective.forall, Ideal.Quotient.mk_surjective.exists, ← map_mul, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · exact (congrArg IsUnit (ev_alg M.g M.ρ c)).mpr (.map _ (Ne.isUnit fun z => n (Ideal.Quotient.eq_zero_iff_mem.2 (h c z))))

theorem exists_prime (G : Ideal (Pol R L) → Prop) (mul : ∀ I J K, G I → G J → (∀ a ∈ I, ∀ b ∈ J, a * b ∈ K) → G K) (n : ¬ G P) :
    ∃ N ≥ P, N.IsTwoSided ∧ ¬ G N ∧ ∀ a b, (∀ x, a * x * b ∈ N) → a ∈ N ∨ b ∈ N := by
  have : IsNoetherian (Pol R L) (Pol R L ⧸ P) := isNoetherian_of_tower R inferInstance
  have := (Submodule.comapMkQRelIso P).symm.strictMono.wellFoundedGT
  obtain ⟨⟨N, le⟩, ⟨ts : N.IsTwoSided, n⟩, mx⟩ := exists_maximal_of_wellFoundedGT (fun N : Set.Ici P => N.1.IsTwoSided ∧ ¬ G N.1) ⟨⟨P, le_refl P⟩, ‹_›, n⟩
  refine ⟨N, le, ts, n, fun a b h => ?_⟩
  by_contra! o
  let I : Ideal (Pol R L) := ⟨⟨⟨{a | ∀ x, a * x * b ∈ N}, fun i j x => by simpa [add_mul] using add_mem (i x) (j x)⟩, by simp⟩,
    fun c a i x => by simpa [mul_assoc] using N.mul_mem_left c (i x)⟩
  have tI : I.IsTwoSided := ⟨fun c i x => by simpa [mul_assoc] using i (c * x)⟩
  let J : Ideal (Pol R L) := ⟨⟨⟨{b | ∀ a ∈ I, a * b ∈ N}, fun i j x m => by simpa [mul_add] using add_mem (i x m) (j x m)⟩, by simp⟩,
    fun c b i a m => by simpa [mul_assoc] using i _ (I.mul_mem_right c m)⟩
  have big (I : Ideal (Pol R L)) (t : I.IsTwoSided) (l : N ≤ I) {a} (n : a ∉ N) (m : a ∈ I) : G I :=
    by_contra fun g => n (@mx ⟨I, le_trans le l⟩ ⟨t, g⟩ l _ m)
  exact n (mul I J N (big I tI (fun _ m _ => N.mul_mem_right _ (N.mul_mem_right _ m)) o.1 h)
    (big J ⟨fun c i a m => by simpa [mul_assoc] using N.mul_mem_right c (i a m)⟩ (fun _ m _ _ => N.mul_mem_left _ m) o.2 fun a m => by simpa using m 1)
    fun a i b j => j a i)

theorem noeth_image {C : Type} [CommRing C] [Algebra R C] [IsNoetherian R A] (φ : C →ₐ[R] A) : IsNoetherianRing (C ⧸ RingHom.ker φ) :=
  isNoetherian_of_tower R (isNoetherian_of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ))

theorem exists_quot : ∃ (A : Type) (_ : Ring A) (_ : Algebra R A) (_ : IsNoetherian R A) (π : Pol R L →ₐ[R] A), ∀ {f}, π f = 0 ↔ f ∈ P :=
  ⟨Pol R L ⧸ P, inferInstance, inferInstance, ‹_›, Ideal.Quotient.mkₐ R P, Ideal.Quotient.eq_zero_iff_mem⟩

theorem nil_of_chain [IsNoetherian R (Pol R L ⧸ M.ker)] (l : M.ker ≤ M'.ker) (l' : M'.ker ≤ M''.ker) {y t : R} (y₀ : M.g y ≠ 0) (y₁ : M'.g y = 0) (t₁ : M'.g t ≠ 0)
    (t₂ : M''.g t = 0) {f : Pol R L} {n : ℕ} (h : ∀ r, M''.g r = 0 → ∃ a, r ^ n • f - t • a ∈ M.ker) : IsNilpotent (ev M''.g M''.ρ f) := by
  suffices X ∈ (M''.ker.comap (aeval (R := R) f)).radical from Exists.imp (by simp) this
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro q ⟨le, pq⟩
  obtain ⟨q₂, l₂, j₂, c₂⟩ := down ⟨q, pq⟩ le
  obtain ⟨q₁, l₁, j₁, c₁⟩ := down q₂ ((Ideal.comap_mono l').trans j₂)
  obtain ⟨q₀, l₀, j₀, c₀⟩ := down q₁ ((Ideal.comap_mono l).trans j₁)
  obtain ⟨A, _, _, _, π, hπ⟩ := exists_quot M.ker
  obtain ⟨⟨N, pN⟩, mt : _ ∈ N, lo, hi⟩ := between (q₀ := q₀) (RingHom.ker (π.comp (aeval f)))
    (noeth_image _) (fun _ z => j₀ (by rw [Ideal.mem_comap, ← hπ]; rwa [RingHom.mem_ker, AlgHom.comp_apply] at z)) (l₀.lt_of_ne fun e => y₀ (by rwa [← c₀, e, c₁]))
    (l₁.lt_of_ne fun e => t₁ (by rwa [← c₁, e, c₂])) ((c₂ t).2 t₂)
  have root {Q T : R[X]} (z : aeval (π (aeval f Q)) T = 0) : aeval Q T ∈ N := lo.le (j₀ (by
    rw [aeval_algHom_apply, aeval_algHom_apply] at z; exact Ideal.mem_comap.2 (hπ.1 z)))
  obtain ⟨r, i, o⟩ : ∃ r, C r ∈ q₂.1 ∧ C r ∉ N := by
    obtain ⟨Q, m⟩ := SetLike.exists_of_lt (show N < q₂.1 from hi)
    obtain ⟨T, mo, z⟩ := IsIntegral.of_finite R (π (aeval f Q))
    obtain ⟨i, k⟩ := Ideal.exists_coeff_mem_comap_sdiff_comap_of_root_mem_sdiff (f := C) (I := N) (J := q₂.1) hi.le m (mo.map _).ne_zero (root z)
    exact ⟨_, k⟩
  obtain ⟨a, e⟩ := h r ((c₂ r).1 i)
  obtain ⟨T, mo, z⟩ := IsIntegral.of_finite R (π a)
  have := root (Q := r ^ n • X) (T := T.scaleRoots t) (by
    rw [map_smul (aeval f), aeval_X, show π (r ^ n • f) = π (t • a) by rwa [← sub_eq_zero, ← map_sub, hπ], map_smul, Algebra.smul_def]; exact scaleRoots_aeval_eq_zero z)
  rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_def, hom_eval₂, ← eval_map, map_scaleRoots _ _ _ (by rw [mo.leadingCoeff, map_one]; exact one_ne_zero),
    show (Ideal.Quotient.mk N).comp (algebraMap R _) t = 0 from Ideal.Quotient.eq_zero_iff_mem.2 mt, scaleRoots_zero, (mo.map _).leadingCoeff, one_smul, eval_pow,
    eval_X, smul_eq_C_mul, C_pow] at this
  exact l₂ (hi.le ((pN.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_pow_eq_zero this))).resolve_left fun m => o (pN.mem_of_pow_mem _ m)))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModuleAnnihilators
