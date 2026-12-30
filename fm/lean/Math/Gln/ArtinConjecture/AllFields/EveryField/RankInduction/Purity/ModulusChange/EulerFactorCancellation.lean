import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open ArtinSoluble ArtinSoluble.Iwasawa Polynomial
variable {p N : ℕ} [hp : Fact p.Prime] {R A G : Type} {Q Q' : Type*} [CommRing R] [CommRing A] [CommGroup G] [TopologicalSpace G] [AddCommGroup Q] [Module R Q]
  [AddCommGroup Q'] [Module R Q'] {φ : G} {a : OpenSubgroup G → G → Q}

theorem cayley [Algebra R A] [Module.Finite R Q] (x : A) (μ : Q →ₗ[R] A) (h : ∀ m, ∃ c : ℕ → Q, c 0 = m ∧ ∑ i ∈ .range (N + 1), x ^ i * μ (c i) = 0) :
    ∃ P : R[X], P.coeff 0 = 1 ∧ ∀ m, aeval x P * μ m = 0 := by
  let := (aeval (R := R) x).toAlgebra
  have : IsScalarTower R R[X] A := .of_algHom _
  obtain ⟨P, m, z⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {X}) (Submodule.span R[X] (LinearMap.range μ : Set A))
    (Submodule.fg_range μ).span (Submodule.span_le.2 (by
      rintro _ ⟨m, rfl⟩
      obtain ⟨c, rfl, e⟩ := h m
      rw [Finset.sum_range_succ', pow_zero, one_mul, add_eq_zero_iff_neg_eq] at e
      rw [← e]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      rw [← aeval_X_pow (R := R)]
      exact Submodule.smul_mem_smul (r := (X ^ (i + 1) : R[X])) (Ideal.mem_span_singleton.2 (dvd_pow_self _ i.succ_ne_zero)) (Submodule.subset_span (LinearMap.mem_range_self μ _))))
  exact ⟨P, by simpa [Ideal.mem_span_singleton, X_dvd_iff, sub_eq_zero] using m, fun m => z _ (Submodule.subset_span ⟨m, rfl⟩)⟩

variable (a) in
def Dist : Prop := ∀ (U V : OpenSubgroup G) (s : Finset (G ⧸ U.toSubgroup)) (g : G), (∀ x : G, ↑x ∈ s ↔ (x : G ⧸ V.toSubgroup) = g) → a V g = ∑ x ∈ s, a U x.out

theorem Dist.map (h : Dist a) (f : Q →ₗ[R] Q') : Dist fun U g => f (a U g) := fun U V s g e => (congrArg f (h U V s g e)).trans (map_sum ..)

theorem Dist.exists_meas [∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup)] {a : OpenSubgroup G → G → A} (add : Dist a) :
    ∃ θ : Iwasawa A G, ∀ U (g : G), (proj U θ).coeff g = a U g := by
  have (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine ⟨.mk (fun U => ∑ x : G ⧸ U.toSubgroup, .single x (a U x.out)) fun U V h => ?_, fun U g => by
    rw [add U U {↑g} g fun _ => Finset.mem_singleton]; simp [Finsupp.single_apply]⟩
  let π := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) h
  have (x : G ⧸ U.toSubgroup) (c : A) : transition _ h (.single x c) = .single (π x) c := QuotientGroup.induction_on x fun _ => transition_single _ h _ _
  ext g : 2
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have sum := (add U V {x | π x = g} g fun x => by rw [Finset.mem_filter_univ]; rfl).symm.trans (add V V {↑g} g fun _ => Finset.mem_singleton)
  simpa [this, Finsupp.single_apply, Finset.sum_filter] using sum

variable [IsFiniteZpModule p G] (inf : ¬ IsOfFinOrder φ)
include inf

theorem Dist.form {k : Type} [Field k] [CharP k p] [Algebra R k] [IsNoetherian R k] [Module.Finite R Q] (add : Dist a) (h : ℕ → Module.End R Q) (one : h 0 = 1)
    (rel : ∀ U g, ∑ i ∈ .range (N + 1), h i (a U (g / φ ^ i)) = 0) (f : Q →ₗ[R] k) (U g) : f (a U g) = 0 := by
  choose μ e using fun f : Q →ₗ[R] k => (add.map f).exists_meas
  have ex {x y : Iwasawa k G} (h : ∀ U (g : G), (proj U x).coeff g = (proj U y).coeff g) : x = y := ext_coeff fun U => QuotientGroup.forall_mk.2 (h U)
  obtain ⟨P, o, z⟩ := cayley (R := R) (N := N) (of k φ) ⟨⟨μ, fun _ _ => ex (by simp [e])⟩, fun r f => ex fun U g => by
    dsimp only; rw [Algebra.smul_def _ (μ f), Iwasawa.algebraMap_apply, coeff_proj_algebraMap_mul, e, e]; exact Algebra.smul_def ..⟩
    fun f => ⟨fun i => f ∘ₗ h i, by dsimp only; rw [one]; rfl, ex fun U g => by
      have (c : G) (x : Iwasawa k G) : (proj U (of k c * x)).coeff g = (proj U x).coeff ↑(g / c) := by simp [div_eq_inv_mul]
      simp only [← map_pow (of k), map_sum, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, this, LinearMap.coe_mk, AddHom.coe_mk, e]
      simpa using congrArg f (rel U g)⟩
  have : PComplete p k := .of_isNilpotent (by simp)
  have pr := isPrimitive_aeval inf (P := P.map (algebraMap R k)) fun z => by simpa [o] using congrArg (coeff · 0) z
  rw [aeval_map_algebraMap] at pr
  rw [← e, (mem_nonZeroDivisors_of_not_isNilpotent fun n => pr (n.map _)).1 (μ f) (z f)]; rfl

variable (jac : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → (p : R) ∈ 𝔪)
include jac

theorem Dist.vanish [IsNoetherian R Q] (add : Dist a) (h : ℕ → Module.End R Q) (one : h 0 = 1) (rel : ∀ U g, ∑ i ∈ .range (N + 1), h i (a U (g / φ ^ i)) = 0) (U g) : a U g = 0 := by
  let s := {M : Submodule R Q | (∀ U g, a U g ∈ M) ∧ ∀ i, ∀ x ∈ M, h i x ∈ M}
  obtain ⟨M, ⟨mem, st⟩, min⟩ : ∃ M ∈ s, ∀ M' ∈ s, M ≤ M' :=
    ⟨sInf s, ⟨fun U g => Submodule.mem_sInf.2 fun _ m => m.1 U g, fun i x k => Submodule.mem_sInf.2 fun _ m => m.2 i x (sInf_le m k)⟩, fun _ => sInf_le⟩
  by_contra ne
  have : Nontrivial M := ⟨⟨_, mem U g⟩, 0, fun e => ne (congrArg Subtype.val e)⟩
  obtain ⟨C, co⟩ := IsCoatomic.exists_coatom (Submodule R M)
  obtain ⟨𝔪, max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 co)
  let := Ideal.Quotient.field 𝔪
  have : CharP (R ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp.1).2 (Ideal.Quotient.eq_zero_iff_mem.2 (jac 𝔪 max))
  have := isNoetherian_of_linearEquiv e
  have z := Dist.form (p := p) (N := N) inf (k := R ⧸ 𝔪) (a := fun U g => (⟨_, mem U g⟩ : M)) (fun U V s g e => Subtype.ext (by simpa using add U V s g e))
    (fun i => (h i).restrict (st i)) (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun one x)) fun U g => Subtype.ext (by simpa using rel U g)
  obtain ⟨x, hx⟩ := (e.surjective.comp C.mkQ_surjective) 1
  obtain ⟨y, m, eq⟩ := min ((⨅ f : M →ₗ[R] R ⧸ 𝔪, LinearMap.ker f).map M.subtype) ⟨fun U g => ⟨⟨_, mem U g⟩, (Submodule.mem_iInf _).2 fun f => z f U g, rfl⟩, by
    rintro i _ ⟨y, m, rfl⟩
    exact ⟨(h i).restrict (st i) y, (Submodule.mem_iInf _).2 fun f => (Submodule.mem_iInf _).1 m (f ∘ₗ (h i).restrict (st i)), rfl⟩⟩ x.2
  obtain rfl : y = x := Subtype.ext eq
  exact one_ne_zero (hx.symm.trans ((Submodule.mem_iInf _).1 m (e.toLinearMap ∘ₗ C.mkQ)))

theorem mem_of_euler {E : Type*} [Ring E] [Algebra R E] {K : Subalgebra R E} (_ : IsNoetherian R (E ⧸ K.toSubmodule)) (a : OpenSubgroup G → G → E)
    (add : ∀ (U V : OpenSubgroup G) (s : Finset (G ⧸ U.toSubgroup)) (g : G), (∀ x : G, ↑x ∈ s ↔ (x : G ⧸ V.toSubgroup) = g) → a V g - ∑ x ∈ s, a U x.out ∈ K)
    {h : ℕ → E} (mem : ∀ i, h i ∈ K) (one : ∀ x, x * h 0 - x ∈ K) (s : Bool)
    (rel : ∀ U g, ∑ i ∈ .range (N + 1), a U (g / φ ^ i) * h (cond s (N - i) i) ∈ K) (U g) : a U g ∈ K := by
  have key {φ : G} (inf : ¬ IsOfFinOrder φ) (rel : ∀ U g, ∑ i ∈ .range (N + 1), a U (g / φ ^ i) * h i ∈ K) : a U g ∈ K :=
    (Submodule.Quotient.mk_eq_zero K.toSubmodule).1 (Dist.vanish (N := N) inf jac (a := fun U g => K.toSubmodule.mkQ (a U g))
      (fun U V s g e => ((Submodule.Quotient.eq K.toSubmodule).2 (add U V s g e)).trans (map_sum K.toSubmodule.mkQ _ _))
      (fun i => Submodule.mapQ _ _ (.mulRight R (h i)) fun _ m => K.mul_mem m (mem i))
      (Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.eq K.toSubmodule).2 (one x)))
      (fun U g => (map_sum K.toSubmodule.mkQ (fun i => a U (g / φ ^ i) * h i) _).symm.trans ((Submodule.Quotient.mk_eq_zero K.toSubmodule).2 (rel U g))) U g)
  cases s; · exact key inf rel
  refine key (mt isOfFinOrder_inv_iff.1 inf) fun U g => Set.mem_of_eq_of_mem ?_ (rel U (g * φ ^ N))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i m => ?_
  rw [Nat.add_sub_cancel, inv_pow, div_inv_eq_mul, pow_sub _ (Finset.mem_range_succ_iff.1 m), div_eq_mul_inv, mul_assoc]; rfl

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
