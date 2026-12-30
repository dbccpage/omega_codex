import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.ComplexModel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CuspidalClasses
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.Cl
set_option linter.unusedSectionVars false
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {v w : RamanujanSelberg.Pl K}
  {F δ : Type} [Field F] [CharZero F] [Fintype δ] [DecidableEq δ] {ι : ℂ →+* F} {η : AdelicCochain K N F δ} {θ : AdelicCochain K N ℂ δ} {L : Level K N F δ}
  {V : GL (Fin N) K →* Matrix δ δ ℂ} {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {f : Z.Form} {T : FiniteAdelicGeneralLinear₂ K N →* Matrix δ δ F}

variable (V f) in
structure Cu where
  H : Type
  [group : AddCommGroup H]
  [module : Module ℂ H]
  ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H
  irr : ρ.IsIrreducible
  smooth : ∀ x, IsOpen (stab ρ x : Set (FiniteAdelicGeneralLinear₂ K N))
  adm : ∀ U, IsNeat U → FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype))
  cl : AdelicCochain K N ℂ δ →ₗ[ℂ] H
  image : ∀ U, IsNeat U → cl '' {η | IsClass (IsComplexCochain V U) (eulerAt K f) η} = {x | ∀ u ∈ U, ρ u x = x}
  ker : ∀ U, IsNeat U → ∀ η, IsClass (IsComplexCochain V U) (eulerAt K f) η → (cl η = 0 ↔ Exact (IsComplexCochain V U) η)
  smul : ∀ U, IsNeat U → ∀ η, IsClass (IsComplexCochain V U) (eulerAt K f) η → ∀ x, cl (rt x η) = ρ x (cl η)
  unr : ∀ w, ∃ v, ArtinGalois.Z.Under K v w ∧ (f.Unr v ↔ ∃ x ≠ 0, ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) x = x)
  sph : ∀ w x, (∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) x = x) → ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N,
    ∑ h ∈ (finite_orbit (N := N) (RamanujanSelberg.blockScalarDiagonal j ϖ)).toFinset, ρ (finitePlaceInclusion₂ w h.out) x = eigen w (eulerAt K f w) j • x

attribute [instance] Cu.group Cu.module

theorem eulerAt_self (f : Z.Form) : eulerAt f.K f = f.euler := funext fun w => by
  obtain ⟨v, rfl : f.pl v = w⟩ := C.Zeta.place_surjective_of_field f.K w
  obtain ⟨u, h, e⟩ := Classical.epsilon_spec (p := fun H => ∃ u, ArtinGalois.Z.Under f.K u (f.pl v) ∧ H = f.euler (f.pl u)) ⟨_, v, rfl, rfl⟩
  exact e.trans (congrArg _ (HeightOneSpectrum.ext h.symm))

theorem nonempty_cuspClassData_of_hasWts [IsTotallyComplex K] {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) {𝒱 : Weight N} (k : E → ℤ)
    (h : ArtinGalois.Z.HasWeights₂ f K fun σ i => 𝒱.wt i + k (e.symm σ)) : Nonempty (Cu (complexTwistedRep e 𝒱 k) f) := by
  obtain rfl : f.K = K := (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField h.1).trans (InfiniteGalois.fixedField_fixingSubgroup _))
  obtain rfl : f.f.n = N := h.2.1
  obtain ⟨c⟩ := cuspClasses f E e 𝒱 k h
  refine ⟨c.H, c.ρ, c.irr, c.smooth, c.adm, c.cl, ?_, ?_, ?_, (C.Zeta.place_surjective_of_field f.K).forall.2 fun v => ⟨v, rfl, c.unr v⟩, ?_⟩ <;> rw [eulerAt_self]
  exacts [c.image, c.ker, c.smul, fun w x h ϖ u j l => (eq_or_ne x 0).elim (by simp +contextual) fun n =>
    (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans ((c.sph w x n h).2 ϖ u j l)]

variable (K) in
theorem nonempty_finitePlace : Nonempty (RamanujanSelberg.Pl K) := (Ideal.exists_maximal (𝓞 K)).elim fun I h =>
  ⟨I, h.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h (RingOfIntegers.not_isField _)⟩

theorem isComplexCochain_hop {I : Type} (s : Finset I) (x : I → FiniteAdelicGeneralLinear₂ K N) (e : ℂ) (h : IsComplexCochain V U θ)
    (r : ∀ u ∈ U', ∀ t a, hop s x e θ t (a * u) = hop s x e θ t a) : IsComplexCochain V U' (hop s x e θ) :=
  ⟨by ext1; simp [heckeOperator_apply₂, h.nil], by simp [heckeOperator_apply₂, sub_vecMul, smul_vecMul, sum_vecMul, mul_assoc, h.left], r⟩

variable (V) in
def classes (H : RamanujanSelberg.Pl K → Polynomial ℂ) (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {θ | IsClass (IsComplexCochain V U) H θ}
  zero_mem' := ⟨(cx V U).zero_mem, fun _ _ => rfl, map_zero cochainCoboundaryEnd, .of_forall fun _ _ _ _ _ => ⟨0, ((cx V U).map cochainCoboundaryEnd).zero_mem⟩⟩
  smul_mem' c θ h := ⟨(cx V U).smul_mem c h.mem, fun t l => by simp [h.deg t l], (map_smul cochainCoboundaryEnd c θ).trans (smul_eq_zero_of_right c h.closed),
    h.eig.mono fun _ k ϖ u j l => (k ϖ u j l).imp fun _ => by simp only [iter_sph, map_smul]; exact ((cx V U).map cochainCoboundaryEnd).smul_mem c⟩
  add_mem' {θ θ'} h h' := by
    refine ⟨(cx V U).add_mem h.mem h'.mem, fun t l => by simp [h.deg t l, h'.deg t l], (LinearMap.ker cochainCoboundaryEnd).add_mem h.closed h'.closed, ?_⟩
    filter_upwards [h.eig, h'.eig, eventually_jF_mem (o.mem_nhds U.one_mem)] with w a b c ϖ u j l
    obtain ⟨m, a⟩ := a ϖ u j l
    obtain ⟨n, b⟩ := b ϖ u j l
    generalize (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) = y, eigen w (H w) j = e at a b
    have st : Set.MapsTo (fun θ : AdelicCochain K N ℂ δ => sph w y θ - e • θ) ((cx V U).map cochainCoboundaryEnd) ((cx V U).map cochainCoboundaryEnd) := by
      rintro _ ⟨β, k, rfl⟩
      simp only [sph_eq]
      refine ⟨_, isComplexCochain_hop _ _ _ k fun u m t a => ?_, coboundary_hop_comm ..⟩
      rw [heckeOperator_mul_right₃ (fun g m => k.right _ (c g m)) (le u m w) (A := 1) (by simp [k.right u m]), vecMul_one]
    have := add_mem (st.iterate n a) (st.iterate m b)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm n, iter_sph, iter_sph, ← map_add, ← iter_sph] at this
    exact ⟨_, this⟩

theorem Fits.shrink (h : Fits ι L V T) (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) :
    ∃ L₁, Fits ι L₁ V T ∧ Finer L₁ L ∧ L₁.U ≤ L.U ⊓ U ∧ ∀ u ∈ L₁.U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N := by
  obtain ⟨W, le, hW, J, m, l, -⟩ := exists_neat_product_subgroup (W := L.U ⊓ U) (L.neat.isOpen.inter o) (nonempty_finitePlace K).some
  exact ⟨⟨W, hW, T.comp W.subtype⟩, ⟨h.left, fun _ => rfl⟩, fun u => ⟨(le u.2).1, h.right _⟩, le, fun u k w => l w ((m u).1 k w)⟩

variable (C : Cu V f) (h : Fits ι L V T) {H : RamanujanSelberg.Pl K → Polynomial F} (tw : Twists ι T H (eulerAt K f))
include C h tw

theorem Cu.exists_sum (hη : IsClass L.IsCo H η) : ∃ (n : ℕ) (c : Fin n → F) (θ : Fin n → AdelicCochain K N ℂ δ),
    (∀ i, ∃ ℓ : ComplexLinearForm ι, θ i = dn T ℓ η) ∧ (∀ i, IsClass (IsComplexCochain V L.U) (eulerAt K f) (θ i)) ∧ Exact L.IsCo (η - ∑ i, c i • rise ι T (θ i)) := by
  have := C.adm _ L.neat
  let x (ℓ : ComplexLinearForm ι) : Representation.invariants (C.ρ.comp L.U.subtype) :=
    ⟨C.cl (dn T ℓ η), fun u => (C.image _ L.neat).subset ⟨_, h.isClass_dn ℓ tw hη, rfl⟩ u u.2⟩
  obtain ⟨b, m, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (.range x)
  choose l e using m
  let θ i := dn T (l i) η
  have hθ (i) : IsClass _ _ (θ i) := h.isClass_dn (l i) tw hη
  obtain ⟨L₁, h₁, fin, le, int⟩ := h.shrink L.neat.isOpen
  have M {θ} (k : IsClass (IsComplexCochain V L.U) (eulerAt K f) θ) : θ ∈ classes V (eulerAt K f) L₁.neat.isOpen int :=
    class_mono k fun _ k => ⟨k.nil, k.left, fun u m => k.right u (le m).1⟩
  obtain ⟨c, ex⟩ := h₁.exists_sum (η := η) θ fun ℓ => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.subset_span ⟨ℓ, rfl⟩))
    refine ⟨c, (C.ker _ L₁.neat _ (sub_mem (M (h.isClass_dn ℓ tw hη)) (sum_mem fun i _ => Submodule.smul_mem _ (c i) (M (hθ i))))).1 ?_⟩
    simpa [← e, x, sub_eq_zero] using congrArg Subtype.val hc.symm
  have k (i) := (h.isClass_rise tw (hθ i)).mem
  exact ⟨_, c, θ, fun _ => ⟨_, rfl⟩, hθ, fin.of_exact ⟨by simp [hη.mem.nil, (k _).nil], by simp [hη.mem.left, (k _).left],
    by simp [hη.mem.right, (k _).right, sub_vecMul, sum_vecMul, smul_vecMul]⟩ ex⟩

theorem Cu.exists_class {x} (x0 : x ≠ 0) (le : L.U ≤ stab C.ρ x) : ∃ η, IsClass L.IsCo H η ∧ ¬ Exact L.IsCo η := by
  obtain ⟨θ, k, rfl⟩ := (Set.ext_iff.1 (C.image _ L.neat) x).2 le
  exact ⟨_, h.isClass_rise tw k, fun e => x0 ((C.ker _ L.neat θ k).2 (h.exact_rise.1 e))⟩

theorem Cu.exact_heckeOperator₂ {L₀ : Level K N F δ} (fin : Finer L L₀) (hη : IsClass L₀.IsCo H η) {I : Type} {s : Finset I} {x : I → FiniteAdelicGeneralLinear₂ K N} {c e : F} {e' : ℂ}
    (co : L₀.IsCo (hop s x e η)) (c0 : c ≠ 0) (hT : ∀ i ∈ s, T (x i)⁻¹ = c • 1) (he : ι e' = c * e)
    (comm : ∀ᶠ w in cofinite, ∀ i g, Commute (x i) (finitePlaceInclusion₂ w g))
    (rel : ∀ z, (∀ g, T g⁻¹ = 1 → (∀ t a, η t (a * g) = η t a) → C.ρ g z = z) → ∑ i ∈ s, C.ρ (x i) z = e' • z) : Exact L₀.IsCo (hop s x e η) := by
  obtain ⟨L₁, h₁, fin₁, le, -⟩ := h.shrink (U := ⨅ i : s, L.U.comap (MulAut.conj (x i)⁻¹).toMonoidHom) (by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => L.neat.isOpen.preimage (IsTopologicalGroup.continuous_conj _))
  refine fin.of_exact co (fin₁.of_exact (fin.isCo co) (((exacts L₁).smul_mem_iff c0).1 (h₁.exact_iff.2 fun ℓ => ?_)))
  have k := h.isClass_dn ℓ tw (class_mono hη fun _ => fin.isCo)
  replace rel := rel (C.cl (dn T ℓ η)) fun g a b => (C.smul _ L.neat _ k g).symm.trans (congrArg _ (by ext; simp [rt, dn, a, b]))
  rw [← hop_dn_eq_dn_smul_hop ℓ hT he]
  generalize dn T ℓ η = θ at k rel
  have M {θ} (k : IsComplexCochain V L.U θ) : IsComplexCochain V L₁.U (hop s x e' θ) := isComplexCochain_hop _ _ _ k fun u m t a => by
    simp only [heckeOperator_apply₂, k.right u (le m).1]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i hi => ?_)
    simpa [mul_assoc] using k.right _ (Subgroup.mem_iInf.1 (le m).2 ⟨i, hi⟩) t (a * x i)
  refine (C.ker _ L₁.neat _ ⟨M k.mem, fun t l => by ext1; simp [heckeOperator_apply₂, k.deg t l], by rw [coboundary_hop_comm, k.closed, map_zero], ?_⟩).1
    (by simp [hop, C.smul _ L.neat _ k, rel])
  filter_upwards [k.eig, comm] with w a b ϖ u j l
  obtain ⟨n, β, m, e⟩ := a ϖ u j l
  refine ⟨n, _, M m, ?_⟩
  rw [coboundary_hop_comm, e, iter_sph, iter_sph]
  refine LinearMap.congr_fun (Commute.pow_right (a := hop s x e') ?_ n).eq θ
  refine .sub_left (.sub_right (.sum_left _ _ _ fun i _ => .sum_right _ _ _ fun g _ => ?_) ((Commute.one_right _).smul_right _))
    ((Commute.one_left _).smul_left _)
  exact LinearMap.ext fun θ => funext₂ fun t a => congrArg (θ t) ((b i g.out).right_comm a)

end ArtinSoluble.L.Op.Cl
