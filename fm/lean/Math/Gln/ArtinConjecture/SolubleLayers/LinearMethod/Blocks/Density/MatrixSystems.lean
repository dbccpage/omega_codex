import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.LocalExponentialMatrix
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.MatrixPolynomials
open Filter Topology MvPolynomial
open Matrix (diagonal)
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars
variable {F n ι k : Type} [NormedField F] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

section
variable {Y : Type} {𝒜 : Subalgebra F (Y → F)} {A : Y → Mat ι n F} {P : Y → Pol ι n F}

def matrixDerivationBilin : Mat ι n F →ₗ[F] Pol ι n F →ₗ[F] Pol ι n F := .mk₂ F (der · ·) (fun _ _ _ => der_add) (fun c _ _ => der_smul c) (by simp) (by simp)

theorem IsVectorFunctionOver.subst (a : IsVectorFunctionOver 𝒜 A) (h : IsVectorFunctionOver 𝒜 P) : IsVectorFunctionOver 𝒜 fun x => subst (A x) (P x) := by
  induction h with
  | add _ _ a b => simpa using a.add b
  | single h Q =>
    simp only [map_smul]
    refine (IsVectorFunctionOver.of_mem h).smul ?_
    induction Q using induction_on with
    | C c => simpa using .const _
    | add _ _ a b => simpa using a.add b
    | mul_X Q v ih => simp only [map_mul, subst_X]; exact ih.mul (.sum _ fun b => ((a.app _).entry _ _).smul (.const _))

theorem IsVectorFunctionOver.minor {P : Y → k → Pol ι n F} (h : ∀ b, IsVectorFunctionOver 𝒜 (P · b)) (μ) : IsVectorFunctionOver 𝒜 fun x => minor (P x) μ := .det fun b a => (h b).map (lcoeff F (μ a))
end

theorem exists_indep {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (M : Submodule F V) (f : V →ₗ[F] W) :
    ∃ P : Fin (Module.finrank F (M.map f)) → V, (∀ b, P b ∈ M) ∧ LinearIndependent F fun b => f (P b) := by
  obtain ⟨v, h⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank F (M.map f)))
  choose P hP e using fun b => (v b).2
  exact ⟨P, hP, by simp only [e]; exact h.map' _ (M.map f).ker_subtype⟩

abbrev sp (P : k → Pol ι n F) : Submodule F (Pol ι n F) := .span F (.range P)

theorem sp_subst_eq_map (A : Mat ι n F) (P : k → Pol ι n F) : sp (fun b => subst A (P b)) = (sp P).map (subst A).toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]; rfl

theorem indep_subst {A : Mat ι n F} (u : IsUnit A) {P : k → Pol ι n F} (h : LinearIndependent F P) : LinearIndependent F fun b => subst A (P b) :=
  h.map' (subst A).toLinearMap (LinearMap.ker_eq_bot.2 (subst_injective u))

theorem lie_iff {A Z Y : Mat ι n F} (u : IsUnit A) (P : k → Pol ι n F) (h : Z * A = A * Y) :
    Y ∈ lie (sp fun b => subst A (P b)) ↔ Z ∈ lie (sp P) := by
  refine ⟨fun m => ?_, fun m => sp_subst_eq_map A P ▸ lie_map h.symm m⟩
  obtain ⟨A, rfl⟩ := u
  have := lie_map (A := A⁻¹.1) (Z' := Z) (by rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, h, Units.inv_mul_cancel_left]) m
  simpa only [← sp_subst_eq_map, subst_subst, Units.mul_inv, subst_one] using this

theorem onto_iff {A : Mat ι n F} (u : IsUnit A) (P : k → Pol ι n F) (i) :
    (Onto (lie (sp fun b => subst A (P b))) i ↔ Onto (lie (sp P)) i) ∧ ∀ j, Sep (lie (sp fun b => subst A (P b))) i j ↔ Sep (lie (sp P)) i j := by
  obtain ⟨A, rfl⟩ := u
  have a (Z) := (lie_iff (Z := Z) (Y := A⁻¹.1 * Z * A.1) A.isUnit P (by rw [mul_assoc, Units.mul_inv_cancel_left])).2
  have b (Y) := (lie_iff (Z := A.1 * Y * A⁻¹.1) (Y := Y) A.isUnit P (Units.inv_mul_cancel_right ..)).1
  exact ⟨⟨.conj (MulEquiv.piUnits A⁻¹) b, .conj (MulEquiv.piUnits A) a⟩, fun j => ⟨.conj (MulEquiv.piUnits A⁻¹) b, .conj (MulEquiv.piUnits A) a⟩⟩

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsUltrametricDist F]
  [NormedAlgebra ℚ_[p] F] [CompleteSpace F] [IsAlgClosed F] [IsMulTorsionFree G]
  (r : Rad F) (x : n → Chars G F) (α : Chars G F) (Po : Set (Chars G F)) (E : Chars G F → Mat ι n F)

def Compat (y : Chars G F) (A : Chars G F → Mat ι n F) : Prop :=
  IsVectorFunctionOver (hol G r) A ∧ ∀ χ ∈ bl G r, χ ∈ Po → χ * y ∈ Po → ∃ c : ι → n → F, A χ * E χ = E (χ * y) * fun i => diagonal (c i)

structure Sys : Prop where
  mem : ∀ σ, x σ ∈ bl G r
  pos : ∀ χ ∈ Po, ∀ τ σ (m k j : ℕ), χ * (x τ ^ m * x σ ^ k * α ^ j) ∈ Po
  dense : ∀ χ ∈ Po, GermDense {η | χ * η ∈ Po}
  unit : ∀ᶠ χ in gen G r, χ ∈ Po → IsUnit (E χ)
  col : ∀ χ ∈ bl G r, χ ∈ Po → ∀ i, ∃ E' : Chars G F → Matrix n n F, IsVectorFunctionOver (germ G F) E' ∧ E' 1 = E (χ * 1) i ∧
    ∀ σ, ∀ᶠ q in nr, ∀ a, ∀ ρ ≠ σ, E' (x σ ^ q.1 * α ^ q.2) a ρ = E (χ * (x σ ^ q.1 * α ^ q.2)) i a ρ
  shift : ∀ᶠ χ in gen G r, χ ∈ Po → ∀ τ σ, τ ≠ σ → ∀ᶠ r' in atBot, ∀ᶠ M in dv, ∃ (A : _) (u : Chars G F → F), Compat r Po E ((x σ / x τ) ^ M) A ∧
    ∀ i, Step r' (x τ) (x σ) α M (fun η => E (χ * η) i) fun η => u η • A (χ * η) i
  neg : ∀ U ∈ gen G r, ∀ χ ∈ bl G r, χ ∈ Po → ∃ χ' ∈ U, ∃ B : Mat ι n F, IsUnit B ∧ ∀ a, ∃ (b : n) (M : ℕ) (A S T : Chars G F → Mat ι n F) (w : Chars G F → F),
    Compat r Po E ((x b / x a) ^ M) A ∧ IsVectorFunctionOver (hol G r) S ∧ IsVectorFunctionOver (hol G r) T ∧ IsVectorFunctionOver (hol G r) w ∧ S χ = E χ ∧ T (χ' / (x b / x a) ^ M) = B ∧
    (∀ᶠ ψ in gen G r, w ψ ≠ 0 ∧ ∃ h : F, h ≠ 0 ∧ A ψ * S ψ = T ψ * fun _ : ι => diagonal fun c => h * if c = a then w ψ else 1) ∧
    ∀ f g : Chars G F → F, IsVectorFunctionOver (hol G r) f → IsVectorFunctionOver (hol G r) g → f χ ≠ 0 → g (χ' / (x b / x a) ^ M) ≠ 0 → ∃ ψ ∈ bl G r, w ψ = 0 ∧ f ψ * g ψ ≠ 0
  euler : ∀ i, ∃ᶠ χ in gen G r, χ ∈ Po ∧ ∀ τ, (¬ Tame fun m k => (E (χ * (x τ ^ m * α ^ k)) i).det) ∧ ∀ j ≠ i, ∀ N > 0,
    ¬ Tame fun m k => ((E (χ * (x τ ^ m * α ^ k)) i).det / (E (χ * (x τ ^ m * α ^ k)) j).det) ^ (N : ℕ)

structure Stab (d : ι →₀ ℕ) (P : Chars G F → k → Pol ι n F) : Prop where
  sc : ∀ b, IsVectorFunctionOver (hol G r) (P · b)
  hom : ∀ χ b, IsWeightedHomogeneous blockDegree₂ (P χ b) d
  indep : ∀ᶠ χ in gen G r, LinearIndependent F (P χ)
  stab : ∀ τ σ (M : ℕ) A, Compat r Po E ((x σ / x τ) ^ M) A → ∀ χ ∈ bl G r, LinearIndependent F (P χ) →
    ∀ b, subst (A χ) (P (χ * (x σ / x τ) ^ M) b) ∈ sp (P χ)

variable {r x α Po E} (Y : Sys r x α Po E)

namespace Stab
variable {d : ι →₀ ℕ} {P : Chars G F → k → Pol ι n F} (N : Stab r x Po E d P)
include N

theorem ext (l : Mat ι n F →ₗ[F] Matrix n n F) : ∀ᶠ χ in gen G r, ∀ Z ∈ lie (sp (P χ)), l Z = 0 →
    ∃ s, IsVectorFunctionOver (hol G r) s ∧ s χ = Z ∧ ∀ ψ ∈ bl G r, s ψ ∈ lie (sp (P ψ)) ∧ l (s ψ) = 0 := by
  obtain ⟨L, e⟩ : ∃ L : Chars G F → Mat ι n F × (k → k → F) →ₗ[F] (k → Pol ι n F) × Matrix n n F,
      ∀ χ v, L χ v = (fun b => ∑ a, v.2 b a • P χ a - der v.1 (P χ b), l v.1) :=
    ⟨fun χ => .prod (.pi fun b => Fintype.linearCombination F (P χ) ∘ₗ LinearMap.proj (φ := fun _ : k => k → F) b ∘ₗ .snd .. -
      matrixDerivationBilin.flip (P χ b) ∘ₗ .fst ..) (l ∘ₗ .fst ..), fun _ _ => rfl⟩
  refine (IsVectorFunctionOver.ker (r := r) (L := L) fun s h => ?_).mono fun χ h Z m z => ?_
  · have a : IsVectorFunctionOver _ fun χ => (s χ).1 := h.map (.fst ..); have c : IsVectorFunctionOver _ fun χ => (s χ).2 := h.map (.snd ..)
    have := IsVectorFunctionOver.pi (A := hol G r) (s := fun χ b => ∑ a, (s χ).2 b a • P χ a - der (s χ).1 (P χ b)) fun b =>
      (IsVectorFunctionOver.sum .univ fun a => ((c.app b).app a).smul (N.sc a)).sub (a.bilin (N.sc b) matrixDerivationBilin)
    simpa [e] using (this.map (LinearMap.inl F _ (Matrix n n F))).add ((a.map l).map (LinearMap.inr F (k → Pol ι n F) _))
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun F).1 (m _ (Submodule.subset_span ⟨b, rfl⟩))
  simp only [e, Prod.mk_eq_zero, _root_.funext_iff, Pi.zero_apply, sub_eq_zero] at h
  obtain ⟨s, a, b, c⟩ := h (Z, c) ⟨hc, z⟩
  exact ⟨fun χ => (s χ).1, a.map (.fst ..), congrArg Prod.fst b, fun ψ m => ⟨(Submodule.span_le (p := (sp (P ψ)).comap (matrixDerivationBilin (s ψ).1))).2
    (Set.range_subset_iff.2 fun b => (Submodule.mem_span_range_iff_exists_fun F).2 ⟨_, (c ψ m).1 b⟩), (c ψ m).2⟩⟩

include Y

theorem tor : ∀ᶠ χ in gen G r, χ ∈ Po → IsUnit (E χ) ∧ Tor (lie (sp fun b => subst (E χ) (P χ b))) := by
  filter_upwards [Y.unit, N.indep, gen_mem G r] with χ u ind m po
  obtain ⟨χ', ind', B, uB, H⟩ := Y.neg _ N.indep χ m po
  obtain ⟨ν, hν⟩ := exists_minor (indep_subst uB ind')
  have tot {χ A μ} (h : minor (fun b => subst A (P χ b)) μ ≠ 0) : ∑ a, ∑ c, rdeg a (μ c) = ∑ _ : k, ∑ i, d i := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => by_contra fun ne => h (Matrix.det_eq_zero_of_column_eq_zero c fun b => ?_))
    exact by_contra fun z => ne (sum_rowDegree (hom_subst (N.hom χ b)) z)
  suffices key : ∀ μ, minor (fun b => subst (E χ) (P χ b)) μ ≠ 0 → ∀ a ∈ Finset.univ, ∑ c, rdeg a (μ c) = ∑ c, rdeg a (ν c) by
    obtain ⟨μ, hμ⟩ := exists_minor (indep_subst (u po) ind)
    exact ⟨u po, fun _ a _ b => commutator_mem_lie a b, fun a => (Submodule.span_le (p := (sp fun b => subst (E χ) (P χ b)).comap (matrixDerivationBilin (proj a)))).2 (Set.range_subset_iff.2
      (stable_of_minor (matrixDerivationBilin (proj a)) (rdeg a) (fun m _ => coeff_der_proj a m) hμ fun μ' h => (key _ h a (by simp)).trans (key _ hμ a (by simp)).symm))⟩
  refine fun μ hμ => (Finset.sum_eq_sum_iff_of_le fun a _ => ?_).1 ((tot hμ).trans (tot hν).symm)
  by_contra! lt
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨b, M, A, S, T, w, hA, hS, hT, hw, s0, t0, rel, irr⟩ := H a
  have st := N.stab _ _ _ _ hA
  have hy := pow_mem (div_mem (Y.mem b) (Y.mem a)) M
  generalize (x b / x a) ^ M = y at *
  have f := IsVectorFunctionOver.minor fun b => hS.subst (N.sc b)
  have g := IsVectorFunctionOver.minor fun b => hT.subst ((N.sc b).right hy)
  obtain ⟨ψ, mψ, w0, ne⟩ := irr _ _ (f μ) (g ν) (by rwa [s0]) (by rwa [t0, div_mul_cancel])
  suffices h : _ from ne (by simpa [w0] using (((f μ).mul (g ν)).sub ((hw.pow (e + 1)).mul ((f ν).mul (g μ)))).eq_zero h mψ)
  refine (rel.and (N.indep.and (gen_mem G r))).frequently.mono ?_
  rintro ψ ⟨⟨w0, h, h0, rel⟩, ind, mψ⟩
  obtain ⟨c, hc⟩ := minor_of_span (P := fun b => subst (S ψ) (P ψ b)) (Q := fun b => subst (A ψ * S ψ) (P (ψ * y) b)) fun b =>
    (sp_subst_eq_map (S ψ) (P ψ)).ge ⟨_, st ψ mψ ind b, subst_subst⟩
  replace hc (μ) : h ^ (∑ a, ∑ c, rdeg a (μ c)) * w ψ ^ (∑ c, rdeg a (μ c)) * minor (fun b => subst (T ψ) (P (ψ * y) b)) μ =
      c * minor (fun b => subst (S ψ) (P ψ b)) μ := by
    rw [← hc, Finset.sum_comm, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, minor, ← Matrix.det_mul_row, rel]
    simp only [minor, ← subst_subst, coeff_subst_row, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp
  have h1 := hc μ; have h2 := hc ν
  rw [tot hμ, he] at h1; rw [tot hν] at h2
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (∑ _ : k, ∑ i, d i) h0) (pow_ne_zero (∑ c, rdeg a (ν c)) w0))
  linear_combination minor (fun b => subst (S ψ) (P ψ b)) μ * h2 - minor (fun b => subst (S ψ) (P ψ b)) ν * h1

theorem loc : ∀ᶠ χ in gen G r, χ ∈ Po → Loc x α (fun η => E (χ * η)) fun η => lie (sp (P (χ * η))) := by
  filter_upwards [gen_tiny (N.tor Y), gen_tiny (N.ext 0), gen_tiny N.indep, Y.shift, gen_mem G r] with χ tor ext ind sh m po
  refine ⟨tor.mono fun η h τ σ m k j e => ?_, Y.col χ m po, ?_, fun τ σ ne => ?_⟩
  · obtain ⟨u, t⟩ := h (e ▸ Y.pos χ po ..)
    refine ⟨u, fun d => ?_⟩
    obtain ⟨Z, e⟩ : ∃ Z, Z * E (χ * η) = E (χ * η) * fun _ => diagonal d := u.unit.mulRight.surjective _
    refine ⟨Z, (lie_iff u _ e).1 ?_, e⟩
    convert Submodule.sum_mem (t := .univ) _ fun a _ => Submodule.smul_mem _ (d a) (t.proj a) using 1
    ext i a b; simp [Matrix.sum_apply, Matrix.diagonal_apply, Pi.single_apply]
  · filter_upwards [eventually_characterBall_forall ext, eventually_le_atBot r] with r' h l η mη Z hZ
    obtain ⟨s, a, b, c⟩ := h η mη Z hZ rfl
    exact ⟨_, (a.left m).mono l, b, fun ψ k => (c _ (mul_mem m (characterBall_mono l k))).1⟩
  filter_upwards [sh po τ σ ne, eventually_characterBall_forall ind, eventually_le_atBot r] with r' h ind l
  filter_upwards [h, eventually_pow_mem_characterBall (x σ / x τ) r'] with M ⟨A, u, hA, st⟩ y
  refine ⟨fun η => u η • A (χ * η), st, fun η mη un Z hZ => ?_⟩
  replace un : IsUnit (A (χ * η)) := isUnit_mat.2 fun i z => isUnit_mat.1 un i (by simp [z])
  obtain ⟨Z', e⟩ := un.dvd (a := Z * A (χ * η))
  refine ⟨Z', ?_, by simp [e]⟩
  have := FiniteDimensional.span_of_finite F (Set.finite_range (P (χ * η)))
  have eq : (sp fun b => subst (A (χ * η)) (P (χ * (η * (x σ / x τ) ^ M)) b)) = sp (P (χ * η)) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 (mul_assoc χ η _ ▸ N.stab _ _ _ _ hA _ (mul_mem m (characterBall_mono l mη)) (ind η mη))))
      ((finrank_span_eq_card (indep_subst un (ind _ (mul_mem mη y)))).trans (finrank_span_eq_card (ind η mη)).symm)
  exact eq ▸ (lie_iff un _ e).2 hZ

variable [Nontrivial n] [CharZero F]

theorem onto (i) : ∀ᶠ χ in gen G r, Onto (lie (sp (P χ))) i := by
  have : ∃ᶠ χ in gen G r, Onto (lie (sp (P χ))) i := fun no => by
    obtain ⟨χ, ⟨po, eu⟩, L, m⟩ := ((Y.euler i).and_eventually ((N.loc Y).and (gen_mem G r))).exists
    refine ((L po).tame_of_red (i := i) ?_).elim fun τ => (eu τ).1
    filter_upwards [eventually_le_atBot r] with r' l
    refine ((gen_dense (Y.dense χ po)).and_eventually ((gen_left m (no.and (N.tor Y))).filter_mono (gen_mono l))).mono ?_
    rintro η ⟨po, no, h⟩
    obtain ⟨u, t⟩ := h po
    obtain ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, h⟩ := t.reducible (mt (onto_iff u _ i).1.1 no)
    have ui := (isUnit_mat.1 u i).isUnit
    refine Red.conj (g := lie (sp fun b => subst (E (χ * η)) (P (χ * η) b))) ⟨Pi.spanSubset F S,
      ⟨_, Submodule.subset_span ⟨a, ha, rfl⟩, by simp⟩, ⟨1, fun k => one_ne_zero (Pi.mem_spanSubset_iff.1 k b hb)⟩, fun Z m v hv =>
      Pi.mem_spanSubset_iff.2 fun a ha => Finset.sum_eq_zero fun b _ => mul_eq_zero.2 ((em (b ∈ S)).imp (h Z m a ha b) (Pi.mem_spanSubset_iff.1 hv b))⟩
      (Matrix.nonsing_inv_mul _ ui) fun Z m => ?_
    obtain ⟨Z', e⟩ := u.dvd (a := Z * E (χ * η))
    exact ⟨Z', (lie_iff u _ e).2 m, by simpa [mul_assoc, ui.ne_zero] using congr((E (χ * η) i)⁻¹ * $e i * (E (χ * η) i)⁻¹)⟩
  obtain ⟨χ, o, ext, m⟩ := (this.and_eventually ((N.ext 0).and (gen_mem G r))).exists
  let b := Matrix.stdBasis F n n
  choose Z hZ e using fun a => o (b a)
  choose s hs s0 mem using fun a => ext _ (hZ a) rfl
  have : IsVectorFunctionOver (hol G r) fun ψ => b.det fun a => s a ψ i := .det (s := fun ψ => b.toMatrix _) fun c a => ((hs a).app i).map (b.coord c)
  filter_upwards [this.gen_ne m (by simp [s0, e, b.det_self]), gen_mem G r] with ψ z m V
  exact (Submodule.span_le (p := (lie (sp (P ψ))).map (LinearMap.proj i))).2 (Set.range_subset_iff.2 fun a => ⟨_, (mem a ψ m).1, rfl⟩)
    ((b.is_basis_iff_det.2 z.isUnit).2.ge (Submodule.mem_top (x := V)))

theorem sep {i j} (ne : j ≠ i) : ∀ᶠ χ in gen G r, Sep (lie (sp (P χ))) i j := by
  have : ∃ᶠ χ in gen G r, Sep (lie (sp (P χ))) i j := fun no => by
    obtain ⟨χ, ⟨po, eu⟩, L, h⟩ := ((Y.euler i).and_eventually ((N.loc Y).and (gen_tiny ((eventually_all.2 (N.onto Y)).and (no.and (N.tor Y)))))).exists
    let τ := Classical.arbitrary n
    refine ((L po).tame_of_link (i := i) τ ((at_one h).1 j) ?_).elim fun N h => (eu τ).2 j ne N h.1 h.2
    filter_upwards [(nr_tiny (x τ) α).eventually h] with q ⟨o, no, h⟩
    obtain ⟨u, t⟩ := h (by simpa using Y.pos χ po τ τ q.1 0 q.2)
    obtain ⟨l, a, b, c⟩ := t.link ((onto_iff u _ i).1.2 (o i)) ((onto_iff u _ j).1.2 (o j)) (mt ((onto_iff u _ i).2 j).1 no)
    exact ⟨l, a, b, fun Z m V e => c V ((lie_iff u _ e).2 m)⟩
  obtain ⟨χ, ⟨Z, hZ, z, V, e⟩, ext, m⟩ := (this.and_eventually ((N.ext (.proj j)).and (gen_mem G r))).exists
  obtain ⟨s, hs, rfl, mem⟩ := ext Z hZ z
  filter_upwards [(((hs.app i).mul (.const V)).sub ((IsVectorFunctionOver.const V).mul (hs.app i))).gen_ne m (sub_ne_zero.2 e), gen_mem G r] with ψ z m
  exact ⟨_, (mem ψ m).1, (mem ψ m).2, V, sub_ne_zero.1 z⟩

theorem isEmpty (h : ∃ᶠ χ in gen G r, χ ∈ Po ∧ ∀ b, val (E χ) (P χ b) = 0) : IsEmpty k := by
  obtain ⟨χ, ⟨po, z⟩, ind, t, o, s⟩ := (h.and_eventually (N.indep.and ((N.tor Y).and ((eventually_all.2 (N.onto Y)).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 (N.sep Y (i := i) (j := j))))))).exists
  obtain ⟨u, t⟩ := t po
  refine ⟨fun b => (indep_subst u ind).ne_zero b (eq_zero_of_lie (fun i => t.single_mem ((onto_iff u _ i).1.2 (o i))
    (fun j ne => ((onto_iff u _ i).2 j).2 (s i j ne)) fun Q m => ?_) ?_ (Submodule.subset_span ⟨b, rfl⟩))⟩
  · rw [der_block ((Submodule.span_le (p := weightedHomogeneousSubmodule F blockDegree₂ d)).2 (Set.range_subset_iff.2 fun b => hom_subst (N.hom χ b)) m)]
    exact Submodule.smul_mem _ _ m
  · exact (Submodule.span_le (p := LinearMap.ker (val 1).toLinearMap)).2 (Set.range_subset_iff.2 fun b => by simp [val_subst, z])

end Stab

include Y in
theorem Sys.density [Nontrivial n] [CharZero F] {l : Filter (Chars G F)} [l.NeBot] (le : l ≤ gen G r) (po : ∀ᶠ χ in l, χ ∈ Po)
    (inv : ∀ τ σ (M : ℕ), Tendsto (· * (x σ / x τ) ^ M) l l) {Q : Chars G F → Pol ι n F} (hQ : IsVectorFunctionOver (hol G r) Q)
    (z : ∀ᶠ χ in l, ∀ c : ι → n → F, val (E χ * fun i => diagonal (c i)) (Q χ) = 0) {χ} (m : χ ∈ bl G r) : Q χ = 0 := by
  suffices ∀ d, weightedHomogeneousComponent blockDegree₂ d (Q χ) = 0 by rw [← sum_weightedHomogeneousComponent blockDegree₂ (Q χ)]; simp [this]
  intro d
  let W := weightedHomogeneousSubmodule F (blockDegree₂ (n := n)) d
  have : FiniteDimensional F W := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ F (∑ i, d i)) fun P h =>
    (mem_restrictTotalDegree ..).2 (Finset.sup_le fun m k => by simp [← h (mem_support_iff.1 k), weight_bdeg_eq_sum, Finsupp.sum_fintype, Fintype.sum_prod_type])
  let M : Submodule F (Chars G F → Pol ι n F) :=
    { carrier := {P | IsVectorFunctionOver (hol G r) P ∧ (∀ χ, P χ ∈ W) ∧ ∀ᶠ χ in l, ∀ c : ι → n → F, val (E χ * fun i => diagonal (c i)) (P χ) = 0}
      zero_mem' := ⟨.const 0, by simp⟩
      add_mem' a b := ⟨a.1.add b.1, fun χ => add_mem (a.2.1 χ) (b.2.1 χ), (a.2.2.and b.2.2).mono fun _ h => by simp [h]⟩
      smul_mem' c _ a := ⟨(IsVectorFunctionOver.const c).smul a.1, fun χ => W.smul_mem c (a.2.1 χ), a.2.2.mono fun _ h => by simp [h]⟩ }
  let N (χ) : Submodule F (Pol ι n F) := M.map (LinearMap.proj χ)
  have NW (χ) : N χ ≤ W := by rintro _ ⟨P, h, rfl⟩; exact h.2.1 χ
  have (χ : Chars G F) := Submodule.finiteDimensional_of_le (NW χ)
  obtain ⟨_, ⟨ψ, mψ, rfl⟩, mx⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun χ => Module.finrank F (N χ)) '' bl G r)
    ⟨Module.finrank F W, Set.forall_mem_image.2 fun χ _ => Submodule.finrank_mono (NW χ)⟩ ⟨_, χ, m, rfl⟩
  obtain ⟨P, hP, ind⟩ := exists_indep M (LinearMap.proj ψ)
  obtain ⟨μ, hμ⟩ := exists_minor (P := (P · ψ)) ind
  have ind := ((IsVectorFunctionOver.minor (P := fun χ b => P b χ) (fun b => (hP b).1) μ).gen_ne mψ hμ).mono fun _ => indep_of_minor
  have span {χ} (m : χ ∈ bl G r) (h : LinearIndependent F (P · χ)) {R} (hR : R ∈ M) : R χ ∈ sp (P · χ) :=
    (Submodule.eq_of_le_of_finrank_le (S₂ := N χ) (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => ⟨_, hP b, rfl⟩))
      ((mx ⟨χ, m, rfl⟩).trans ((finrank_span_eq_card h).trans (Fintype.card_fin _)).ge)).ge ⟨R, hR, rfl⟩
  have st : Stab r x Po E d fun χ b => P b χ := by
    refine ⟨fun b => (hP b).1, fun χ b => (hP b).2.1 χ, ind, fun τ σ M A hA χ m h b => span m h
      ⟨hA.1.subst ((hP b).1.right (pow_mem (div_mem (Y.mem σ) (Y.mem τ)) M)), fun χ => hom_subst ((hP b).2.1 _), ?_⟩⟩
    filter_upwards [po, le (gen_mem G r), (inv τ σ M).eventually (po.and (hP b).2.2)] with χ a m h c
    obtain ⟨c', e⟩ := hA.2 χ m a h.1
    rw [val_subst, ← mul_assoc, e, mul_assoc]
    convert h.2 fun i a => c' i a * c i a using 4; funext i; simp
  have := st.isEmpty Y ((po.and (eventually_all.2 fun b => (hP b).2.2.mono fun χ h => by rw [← mul_one (E χ)]; exact h 1)).frequently.filter_mono le)
  have hd := hQ.map (weightedHomogeneousComponent blockDegree₂ d)
  refine hd.eq_zero (((gen_mem G r).and ind).frequently.mono fun χ h => ?_) m
  have := span h.1 h.2 ⟨hd, fun _ => weightedHomogeneousComponent_mem _ _ _, z.mono fun χ h c => val_component (fun t => by
    convert h fun i => t i • c i using 3; funext i; simp) d⟩
  rwa [sp, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at this

end ArtinSoluble.L.Blk.Dens
