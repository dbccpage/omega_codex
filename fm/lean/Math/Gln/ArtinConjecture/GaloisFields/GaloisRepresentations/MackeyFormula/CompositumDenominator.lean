import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_mackey
variable (F K₁ K₂ : Type) [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  [Algebra F K₁] [Algebra F K₂]

abbrev T : Type := K₂ ⊗[F] K₁

instance t_finite : Module.Finite K₂ (T F K₁ K₂) := inferInstance
instance t_art : IsArtinianRing (T F K₁ K₂) := IsArtinianRing.of_finite K₂ _
theorem fu : Algebra.FormallyUnramified F K₁ :=
  haveI : FiniteDimensional F K₁ := Module.Finite.of_restrictScalars_finite ℚ F K₁
  haveI : Algebra.IsSeparable F K₁ := Algebra.IsSeparable.of_integral F K₁
  Algebra.FormallyUnramified.of_isSeparable F K₁

instance t_red : IsReduced (T F K₁ K₂) :=
  haveI : Algebra.FormallyUnramified F K₁ := fu F K₁
  Algebra.FormallyUnramified.isReduced_of_field K₂ _

variable {F K₁ K₂}

theorem comm_one (x : F) : ((1 : K₂) ⊗ₜ[F] algebraMap F K₁ x) = algebraMap F K₂ x ⊗ₜ[F] (1 : K₁) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem ext_t {N : Type} [Semiring N] {f g : T F K₁ K₂ →+* N} (h₁ : ∀ a : K₁, f (1 ⊗ₜ a) = g (1 ⊗ₜ a))
    (h₂ : ∀ b : K₂, f (b ⊗ₜ 1) = g (b ⊗ₜ 1)) : f = g := by
  refine RingHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b a =>
    have : (b ⊗ₜ[F] a : T F K₁ K₂) = (b ⊗ₜ 1) * (1 ⊗ₜ a) := by simp
    rw [this, map_mul, map_mul, h₁, h₂]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem exists_hom {N : Type} [CommRing N] (σ₁ : K₁ →+* N) (σ₂ : K₂ →+* N)
    (h : σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂)) :
    ∃ ψ : T F K₁ K₂ →+* N, (∀ a, ψ (1 ⊗ₜ a) = σ₁ a) ∧ ∀ b, ψ (b ⊗ₜ 1) = σ₂ b := by
  letI : Algebra F N := (σ₂.comp (algebraMap F K₂)).toAlgebra
  let f₂ : K₂ →ₐ[F] N := { σ₂ with commutes' := fun x => rfl }
  let f₁ : K₁ →ₐ[F] N := { σ₁ with commutes' := fun x => RingHom.congr_fun h x }
  refine ⟨(Algebra.TensorProduct.lift f₂ f₁ fun _ _ => Commute.all _ _).toRingHom, fun a => ?_, fun b => ?_⟩
  · simp [f₁, f₂]
  · simp [f₁, f₂]

theorem ker_max {N : Type} [Field N] (ψ : T F K₁ K₂ →+* N) : (RingHom.ker ψ).IsMaximal :=
  haveI := RingHom.ker_isPrime ψ
  inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem dec_exists : Nonempty (ArtinGalois.BaseChangeIntermediate.Dec F K₁ K₂) := by
  letI : Fintype (MaximalSpectrum (T F K₁ K₂)) := Fintype.ofFinite _
  let ι : Fin (Fintype.card (MaximalSpectrum (T F K₁ K₂))) ≃ MaximalSpectrum (T F K₁ K₂) :=
    (Fintype.equivFin _).symm
  have key : ∀ P : MaximalSpectrum (T F K₁ K₂), ∃ (M : DworkFamily.St.Fld) (π : T F K₁ K₂ →+* M),
      NumberField M ∧ Function.Surjective π ∧ RingHom.ker π = P.asIdeal := by
    intro P
    haveI : Module.Finite K₂ (T F K₁ K₂ ⧸ P.asIdeal) := inferInstance
    haveI := P.isMaximal
    letI := Ideal.Quotient.field P.asIdeal
    letI : Algebra K₂ DworkFamily.St.Qb := ((IsAlgClosed.lift : K₂ →ₐ[ℚ] DworkFamily.St.Qb).toRingHom).toAlgebra
    let φ : (T F K₁ K₂ ⧸ P.asIdeal) →ₐ[K₂] DworkFamily.St.Qb := IsAlgClosed.lift
    let M : DworkFamily.St.Fld := φ.toRingHom.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    let π : T F K₁ K₂ →+* M := (φ.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)).codRestrict M fun z => ⟨_, rfl⟩
    refine ⟨M, π, ?_, ?_, ?_⟩
    · haveI : CharZero (T F K₁ K₂ ⧸ P.asIdeal) := charZero_of_injective_algebraMap (algebraMap K₂ _).injective
      haveI : Module.Finite ℚ (T F K₁ K₂ ⧸ P.asIdeal) := Module.Finite.trans K₂ _
      let e : (T F K₁ K₂ ⧸ P.asIdeal) →+* M := φ.toRingHom.codRestrict M fun z => ⟨_, rfl⟩
      have he : Function.Surjective e := fun ⟨y, hy⟩ => by
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, Subtype.ext hz⟩
      exact @NumberField.mk _ _ inferInstance (Module.Finite.of_surjective e.toAddMonoidHom.toRatLinearMap he)
    · rintro ⟨y, z, hz⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨a, Subtype.ext hz⟩
    · ext a
      rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _ φ.toRingHom.injective]
      exact Subtype.ext_iff
  choose M π hM hs hk using key
  refine ⟨{
    r := _
    M := fun i => M (ι i)
    nf := fun i => hM _
    a₁ := fun i => ((π (ι i)).comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
    a₂ := fun i => ((π (ι i)).comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra
    comm := fun i x => congrArg (π (ι i)) (comm_one x)
    univ := ?_ }⟩
  intro N _ σ₁ σ₂ h
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_hom σ₁ σ₂ h
  obtain ⟨i, hi⟩ := ι.surjective ⟨RingHom.ker ψ, ker_max ψ⟩
  have hle : RingHom.ker (π (ι i)) ≤ RingHom.ker ψ := by rw [hk, hi]
  let g : M (ι i) →+* N := (π (ι i)).liftOfSurjective (hs _) ⟨ψ, hle⟩
  have hg : g.comp (π (ι i)) = ψ := RingHom.liftOfRightInverse_comp _ _ _ ⟨ψ, hle⟩
  refine ⟨⟨i, g⟩, ⟨RingHom.ext fun a => ?_, RingHom.ext fun b => ?_⟩, ?_⟩
  · exact (RingHom.congr_fun hg _).trans (hψ₁ a)
  · exact (RingHom.congr_fun hg _).trans (hψ₂ b)
  rintro ⟨j, g'⟩ ⟨h₁, h₂⟩
  have hj : g'.comp (π (ι j)) = ψ := ext_t
    (fun a => (RingHom.congr_fun h₁ a).trans (hψ₁ a).symm) (fun b => (RingHom.congr_fun h₂ b).trans (hψ₂ b).symm)
  have : ι j = ι i := by
    rw [hi]
    exact MaximalSpectrum.ext ((hk (ι j)).symm.trans
      (show RingHom.ker (π (ι j)) = RingHom.ker ψ by rw [← hj, RingHom.ker_comp_of_injective _ g'.injective]))
  obtain rfl := ι.injective this
  congr 1
  exact RingHom.ext fun y => by
    obtain ⟨a, rfl⟩ := hs _ y
    exact (RingHom.congr_fun hj a).trans (RingHom.congr_fun hg a).symm

section prop
variable {r : ℕ} {L : Fin r → Type} [∀ i, Field (L i)] [∀ i, NumberField (L i)]
  [∀ i, Algebra K₁ (L i)] [∀ i, Algebra K₂ (L i)]

variable (F K₁ K₂ L) in
def Univ : Prop := ∀ (N : Type) [Field N] (σ₁ : K₁ →+* N) (σ₂ : K₂ →+* N),
    σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂) →
    ∃! p : Σ i, L i →+* N, p.2.comp (algebraMap K₁ (L p.1)) = σ₁ ∧ p.2.comp (algebraMap K₂ (L p.1)) = σ₂

variable (F K₁ K₂ L) in
def AlgebraMapsAgreeOnBase : Prop := ∀ i (x : F), algebraMap K₁ (L i) (algebraMap F K₁ x) = algebraMap K₂ (L i) (algebraMap F K₂ x)

theorem proj_exists (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) : ∃ ψ : T F K₁ K₂ →+* L i,
    (∀ a, ψ (1 ⊗ₜ a) = algebraMap K₁ (L i) a) ∧ ∀ b, ψ (b ⊗ₜ 1) = algebraMap K₂ (L i) b :=
  exists_hom _ _ (RingHom.ext (hc i))

def pr (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) : T F K₁ K₂ →+* L i := (proj_exists hc i).choose

theorem compositumProj_spec (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) :
    (∀ a, pr hc i (1 ⊗ₜ a) = algebraMap K₁ (L i) a) ∧ ∀ b, pr hc i (b ⊗ₜ 1) = algebraMap K₂ (L i) b :=
  (proj_exists hc i).choose_spec

theorem compositumProj_tmul (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) (b : K₂) (a : K₁) :
    pr hc i (b ⊗ₜ a) = algebraMap K₁ (L i) a * algebraMap K₂ (L i) b := by
  rw [← (compositumProj_spec hc i).1, ← (compositumProj_spec hc i).2, ← map_mul]; simp

theorem existsUnique_factor_through_pr (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) {N : Type} [Field N] (ψ : T F K₁ K₂ →+* N) :
    ∃! p : Σ i, L i →+* N, p.2.comp (pr hc p.1) = ψ := by
  have h := hu N (ψ.comp Algebra.TensorProduct.includeRight.toRingHom) (ψ.comp Algebra.TensorProduct.includeLeftRingHom)
    (RingHom.ext fun x => congrArg ψ (comm_one x))
  refine (existsUnique_congr fun p => ⟨fun ⟨h₁, h₂⟩ => ext_t (fun a => ?_) (fun b => ?_), fun e => ⟨?_, ?_⟩⟩).1 h
  · exact (congrArg p.2 ((compositumProj_spec hc _).1 a)).trans (RingHom.congr_fun h₁ a)
  · exact (congrArg p.2 ((compositumProj_spec hc _).2 b)).trans (RingHom.congr_fun h₂ b)
  · exact RingHom.ext fun a => (congrArg p.2 ((compositumProj_spec hc _).1 a)).symm.trans (RingHom.congr_fun e _)
  · exact RingHom.ext fun b => (congrArg p.2 ((compositumProj_spec hc _).2 b)).symm.trans (RingHom.congr_fun e _)

theorem maximal_ideal_aux (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) (P : Ideal (T F K₁ K₂)) [P.IsMaximal] :
    ∃ i, RingHom.ker (pr hc i) = P := by
  letI := Ideal.Quotient.field P
  obtain ⟨⟨i, g⟩, hg, -⟩ := existsUnique_factor_through_pr hc hu (Ideal.Quotient.mk P)
  exact ⟨i, by rw [← RingHom.ker_comp_of_injective _ g.injective, hg, Ideal.mk_ker]⟩

theorem compositumProj_surjective (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) (i : Fin r) : Function.Surjective (pr hc i) := by
  haveI := ker_max (pr hc i)
  letI := Ideal.Quotient.field (RingHom.ker (pr hc i))
  obtain ⟨⟨j, g⟩, hg, -⟩ := existsUnique_factor_through_pr hc hu (Ideal.Quotient.mk (RingHom.ker (pr hc i)))
  let l := RingHom.kerLift (pr hc i)
  have h₁ : (l.comp g).comp (pr hc j) = pr hc i := by
    rw [RingHom.comp_assoc, hg]; exact RingHom.ext fun a => rfl
  have e := (existsUnique_factor_through_pr hc hu (pr hc i)).unique (y₁ := ⟨j, l.comp g⟩) (y₂ := ⟨i, RingHom.id _⟩) h₁ rfl
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g y)
  exact ⟨a, (congrArg l ha).trans (RingHom.congr_fun (eq_of_heq e) y)⟩

theorem injective_ker_pr (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) :
    Function.Injective fun i => RingHom.ker (pr hc i) := by
  intro i j h
  have hle : RingHom.ker (pr hc j) ≤ RingHom.ker (pr hc i) := h.ge
  let g := (pr hc j).liftOfSurjective (compositumProj_surjective hc hu j) ⟨pr hc i, hle⟩
  have hg : g.comp (pr hc j) = pr hc i := RingHom.liftOfRightInverse_comp _ _ _ ⟨pr hc i, hle⟩
  exact congrArg Sigma.fst ((existsUnique_factor_through_pr hc hu (pr hc i)).unique (y₁ := ⟨i, RingHom.id _⟩) (y₂ := ⟨j, g⟩) rfl hg)

theorem pi_compositumProj_bijective (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) :
    Function.Bijective (RingHom.pi fun i => pr hc i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun y => ?_⟩
  · have : a ∈ nilradical (T F K₁ K₂) := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      haveI : P.IsPrime := hP
      obtain ⟨i, hi⟩ := maximal_ideal_aux hc hu P
      rw [← hi]; exact congrFun ha i
    rw [nilradical_eq_zero] at this
    exact this
  · choose z hz using fun i => compositumProj_surjective hc hu i (y i)
    have hco : Pairwise fun i j => IsCoprime (RingHom.ker (pr hc i)) (RingHom.ker (pr hc j)) := fun i j hij =>
      Ideal.isCoprime_iff_sup_eq.2 ((ker_max _).coprime_of_ne (ker_max _) ((injective_ker_pr hc hu).ne hij))
    obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hco fun i => Ideal.Quotient.mk _ (z i)
    refine ⟨a, funext fun i => ?_⟩
    show pr hc i a = y i
    rw [← hz i, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
    exact Ideal.Quotient.eq.1 (ha i)

theorem rank_sum (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) :
    ∑ i, Module.finrank K₂ (L i) = Module.finrank F K₁ := by
  let f : T F K₁ K₂ →ₐ[K₂] ∀ i, L i := { RingHom.pi fun i => pr hc i with commutes' := fun b => funext fun i => (compositumProj_spec hc i).2 b }
  rw [← Module.finrank_pi_fintype, ← (LinearEquiv.ofBijective f.toLinearMap (pi_compositumProj_bijective hc hu)).finrank_eq,
    Module.finrank_baseChange]

variable (K₁ K₂ L) in
def prods : Set (∀ i, 𝓞 (L i)) :=
  Set.range fun p : 𝓞 K₁ × 𝓞 K₂ => fun i => algebraMap (𝓞 K₁) (𝓞 (L i)) p.1 * algebraMap (𝓞 K₂) (𝓞 (L i)) p.2

theorem int_mult {K : Type} [Field K] [NumberField K] (x : K) : ∃ m : ℤ, m ≠ 0 ∧ ∃ a : 𝓞 K, (a : K) = m * x := by
  obtain ⟨m, m0, hm⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple
  exact ⟨m, m0, ⟨m • x, hm⟩, zsmul_eq_mul x m⟩

theorem tors (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (z : T F K₁ K₂) : ∃ D : ℤ, D ≠ 0 ∧ ∃ y ∈ AddSubgroup.closure (prods K₁ K₂ L),
    ∀ i, (y i : L i) = D * pr hc i z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, fun i => by simp⟩
  | tmul b a =>
    obtain ⟨m, m0, a', ha⟩ := int_mult a
    obtain ⟨n, n0, b', hb⟩ := int_mult b
    refine ⟨m * n, mul_ne_zero m0 n0, _, AddSubgroup.subset_closure ⟨(a', b'), rfl⟩, fun i => ?_⟩
    show algebraMap K₁ (L i) a' * algebraMap K₂ (L i) b' = _
    rw [compositumProj_tmul, ha, hb, map_mul, map_mul, map_intCast, map_intCast]
    push_cast; ring
  | add z z' hz hz' =>
    obtain ⟨D, D0, y, hy, e⟩ := hz
    obtain ⟨D', D0', y', hy', e'⟩ := hz'
    refine ⟨D * D', mul_ne_zero D0 D0', D' • y + D • y', add_mem (zsmul_mem hy _) (zsmul_mem hy' _), fun i => ?_⟩
    have e1 : ((D' • y + D • y') i : L i) = D' * (y i : L i) + D * (y' i : L i) := by
      simp [zsmul_eq_mul]
    rw [e1, e, e', map_add]; push_cast; ring

theorem denom (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ y, D • y ∈ AddSubgroup.closure (prods K₁ K₂ L) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := ∀ i, 𝓞 (L i))
  have h : ∀ y : ∀ i, 𝓞 (L i), ∃ D : ℤ, D ≠ 0 ∧ D • y ∈ AddSubgroup.closure (prods K₁ K₂ L) := by
    intro y
    obtain ⟨z, hz⟩ := (pi_compositumProj_bijective hc hu).2 fun i => (y i : L i)
    obtain ⟨D, D0, y', hy', e⟩ := tors hc z
    refine ⟨D, D0, ?_⟩
    convert hy'
    funext i
    refine RingOfIntegers.ext ?_
    rw [e, show pr hc i z = (y i : L i) from congrFun hz i]
    simp [zsmul_eq_mul]
  choose D D0 hD using h
  refine ⟨∏ y ∈ s, D y, Finset.prod_ne_zero_iff.2 fun y _ => D0 y, fun y => ?_⟩
  have hy : y ∈ Submodule.span ℤ (s : Set (∀ i, 𝓞 (L i))) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem t ht =>
    rw [← Finset.mul_prod_erase s D ht, mul_comm, mul_smul]
    exact zsmul_mem (hD t) _
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact zsmul_mem ha c

end prop
end ArtinGaloisProofs.e_mackey
