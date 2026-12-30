import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.Lo
open RankInduction₂.Purity₃ Function TensorProduct Polynomial
variable {R T L k K A : Type} [CommRing R] [CommRing T] [Field k] [Field K] [Ring A] [Algebra R A] {𝔮 : Ideal R} [q : 𝔮.IsPrime]

theorem goingDown_of_normal [IsDomain T] {f : R →+* T} (int : f.IsIntegral) (r : IsRegularLocalRing (R ⧸ RingHom.ker f)) (Q : Ideal T) [Q.IsPrime]
    (ge : RingHom.ker f ≤ 𝔮) (le : 𝔮 ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = 𝔮 := by
  have := RegularLocalRings.isDomain (R ⧸ RingHom.ker f)
  have := RegularLocalRings.ufd (R ⧸ RingHom.ker f)
  let _ := f.kerLift.toAlgebra
  have : Algebra.IsIntegral (R ⧸ RingHom.ker f) T := ⟨int.kerLift⟩
  have : FaithfulSMul (R ⧸ RingHom.ker f) T := (faithfulSMul_iff_algebraMap_injective ..).2 f.kerLift_injective
  have := Ideal.isPrime_map_quotientMk_of_isPrime ge
  obtain ⟨P, l, h, e⟩ := Q.exists_ideal_le_liesOver_of_le (p := 𝔮.map (Ideal.Quotient.mk (RingHom.ker f))) (q := Q.under _) (Ideal.map_le_iff_le_comap.2 le)
  exact ⟨P, l, h, by rw [← Ideal.comap_map_mk ge, e.over]; rfl⟩

theorem goingDown_of_regAt [IsDomain T] {f : R →+* T} (int : f.IsIntegral) (Q : Ideal T) [pr : Q.IsPrime] (r : RegAt (RingHom.ker f) (Q.comap f))
    (ge : RingHom.ker f ≤ 𝔮) (le : 𝔮 ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = 𝔮 := by
  let S := (Q.comap f).primeCompl
  let T' := Localization (S.map (f : R →* T))
  have dj : Disjoint (S.map (f : R →* T) : Set T) Q := Set.disjoint_left.2 (by rintro _ ⟨a, h, rfl⟩; exact h)
  have dq : Disjoint (S : Set R) 𝔮 := Set.disjoint_left.2 fun _ h m => h (le m)
  have : IsDomain T' := IsLocalization.isDomain_localization (le_nonZeroDivisors_of_noZeroDivisors (Set.disjoint_right.1 dj Q.zero_mem))
  have := IsLocalization.isPrime_of_isPrime_disjoint _ T' Q pr dj
  have := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization S) 𝔮 q dq
  have e := IsLocalization.ker_map (S := Localization S) (M := S) (T := S.map (f : R →* T)) T' f rfl
  obtain ⟨P, l, h, k⟩ := goingDown_of_normal (𝔮 := 𝔮.map (algebraMap R (Localization S))) (isIntegral_localization' int S) (by rw [e]; exact r.2)
    (Q.map (algebraMap T T')) (e.le.trans (Ideal.map_mono ge)) (Ideal.map_le_iff_le_comap.2 fun a m => by
      rw [Ideal.mem_comap, Ideal.mem_comap]; erw [IsLocalization.map_eq]; exact Ideal.mem_map_of_mem _ (le m))
  refine ⟨P.comap (algebraMap T T'), (Ideal.comap_mono l).trans (IsLocalization.under_map_of_isPrime_disjoint _ T' pr dj).le, inferInstance, ?_⟩
  rw [← IsLocalization.under_map_of_isPrime_disjoint _ (Localization S) q dq, ← k]
  ext; simp only [Ideal.under, Ideal.mem_comap]; erw [IsLocalization.map_eq]

theorem kills (M : GeometricPointModule R L) [Module.Finite R A] (π : Pol R L →ₐ[R] A) (hπ : ∀ f, π f = 0 → f ∈ M.ker) {g : R →+* k} {θ : L → k}
    (r : RegAt (RingHom.ker M.g) (RingHom.ker g)) (h : M.ker ≤ kerOf g θ) (ge : RingHom.ker M.g ≤ 𝔮) (le : 𝔮 ≤ RingHom.ker g)
    {f u} (hu : u ∉ 𝔮) (m : u • π f ∈ 𝔮 • (⊤ : Submodule R A)) : ev g θ f = 0 := by
  obtain ⟨P, mo, -, co, e⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R (Algebra.lmul R A (u • π f)) 𝔮 <| by
    rintro _ ⟨b, rfl⟩
    exact Submodule.smul_top_le_comap_smul_top 𝔮 (LinearMap.mulRight R b) m
  rw [aeval_algHom_apply, map_eq_zero_iff _ Algebra.lmul_injective] at e
  let φ : R[X] →+* k := (ev g θ).comp (aeval f).toRingHom
  obtain ⟨⟨I, _⟩, l, lI, c⟩ := ModuleAnnihilators.down (M := M) (f := f) ⟨_, RingHom.ker_isPrime φ⟩ fun _ m => h m
  have mem (Q : R[X]) (z : aeval (π f) Q = 0) : Q ∈ I := lI (hπ _ (by rwa [← aeval_algHom_apply]))
  have : Module.Finite R (R[X] ⧸ I) := by
    obtain ⟨Q, m, z⟩ := IsIntegral.of_finite R (π f)
    have := m.finite_quotient
    have l := I.span_singleton_le_iff_mem.2 (mem Q z)
    exact .of_surjective (Ideal.Quotient.factorₐ R l).toLinearMap (Ideal.Quotient.factor_surjective l)
  let ψ := Ideal.Quotient.lift I φ fun _ m => l m
  have := RingHom.ker_isPrime ψ
  have e₁ : RingHom.ker (algebraMap R (R[X] ⧸ I)) = RingHom.ker M.g := Ideal.ext fun a => Ideal.Quotient.eq_zero_iff_mem.trans (c a)
  have e₂ : (RingHom.ker ψ).comap (algebraMap R _) = RingHom.ker g := Ideal.ext fun a => by
    show ev g θ (aeval f (C a)) = 0 ↔ _
    rw [aeval_C, TowerConstituents.ev_C]; rfl
  obtain ⟨Q, lQ, pQ, eQ⟩ := goingDown_of_regAt (Algebra.IsIntegral.of_finite R (R[X] ⧸ I)).1 (RingHom.ker ψ) (by rwa [e₁, e₂]) (e₁.le.trans ge) (le.trans e₂.ge)
  let J := Q.comap (Ideal.Quotient.mk I)
  have pJ : J.IsPrime := pQ.comap _
  have : P.comp (C u * X) ∈ J := Ideal.ker_le_comap _ (Ideal.mk_ker.ge (mem _ (by simpa [aeval_comp, Algebra.smul_def] using e)))
  rw [mo.as_sum, add_comp, X_pow_comp, Polynomial.sum_comp, J.add_mem_iff_left (sum_mem fun i lt => ?_)] at this
  · have z : ev g θ (aeval f (X : R[X])) = 0 := lQ ((pJ.mem_or_mem (pJ.mem_of_pow_mem _ this)).resolve_left fun m => hu (eQ.le m))
    rwa [aeval_X] at z
  · rw [C_mul_comp]
    exact J.mul_mem_right _ (eQ.ge (Ideal.pow_le_self (by have := Finset.mem_range.1 lt; omega) (co i)))

theorem of_tmul [Algebra (FractionRing (R ⧸ 𝔮)) K] [Algebra R K] [IsScalarTower R (FractionRing (R ⧸ 𝔮)) K] {a : A} (h : (1 : K) ⊗ₜ[R] a = 0) :
    ∃ u ∉ 𝔮, u • a ∈ 𝔮 • (⊤ : Submodule R A) := by
  have ex (F : Type) [Field F] [Algebra F K] : ∃ r : K →ₗ[F] F, r 1 = 1 := Module.Projective.exists_dual_eq_one F one_ne_zero
  obtain ⟨r, e⟩ : ∃ r : K →ₗ[FractionRing (R ⧸ 𝔮)] FractionRing (R ⧸ 𝔮), r 1 = 1 := ex _
  have := congrArg (mapOfCompatibleSMul (R ⧸ 𝔮) R R _ _ ∘ₗ TensorProduct.map (r.restrictScalars R) (𝔮 • ⊤ : Submodule R A).mkQ) h
  rw [map_zero, LinearMap.comp_apply, map_tmul, LinearMap.restrictScalars_apply, e] at this
  obtain ⟨⟨⟨u⟩, n⟩, z⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (R ⧸ 𝔮))
    (TensorProduct.mk (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (A ⧸ (𝔮 • ⊤ : Submodule R A)) 1)).1 this
  exact ⟨u, fun m => nonZeroDivisors.ne_zero n (Ideal.Quotient.eq_zero_iff_mem.2 m), (Submodule.Quotient.mk_eq_zero _).1 z⟩

variable (K) in
theorem exists_simple {B : Type} [Ring B] [IsAlgClosed K] [Algebra K B] [Module.Finite K B] (S : Submonoid B) (z : 0 ∉ S) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Finite K V) (_ : Nontrivial V) (ρ : B →ₐ[K] Module.End K V), Surjective ρ ∧ ∀ s ∈ S, ρ s ≠ 0 := by
  obtain ⟨V, _, _, _, h⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module B V), IsSimpleModule B V ∧ ∀ s ∈ S, ¬ ∀ x : V, s • x = 0 := by
    by_contra! H
    have key (V : Type) [AddCommGroup V] [Module B V] (f : IsFiniteLength B V) : ∃ s ∈ S, ∀ x : V, s • x = 0 := by
      induction f with
      | of_subsingleton => exact ⟨1, S.one_mem, fun _ => Subsingleton.elim _ _⟩
      | @of_simple_quotient V _ _ N si _ ih =>
        obtain ⟨⟨s, a, b⟩, t, c, d⟩ := And.intro ih (H _ _ _ si)
        exact ⟨s * t, mul_mem a c, fun x => (mul_smul ..).trans (congrArg Subtype.val (b ⟨t • x, (Submodule.Quotient.mk_eq_zero N).1 (d (N.mkQ x))⟩))⟩
    obtain ⟨s, m, e⟩ := key B (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨isNoetherian_of_tower K inferInstance, isArtinian_of_tower K inferInstance⟩)
    exact z (by rwa [← e 1, smul_eq_mul, mul_one])
  let _ := Module.compHom V (algebraMap K B)
  have : IsScalarTower K B V := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite K V := .trans B V
  refine ⟨V, _, _, this, IsSimpleModule.nontrivial B _, Algebra.lsmul K K _, fun f => ?_, fun s m e => h s m (LinearMap.congr_fun e)⟩
  obtain ⟨s, t⟩ := this.fg_top
  refine (jacobson_density (R := B) ⟨f.toAddHom, fun e x => ?_⟩ s).imp fun b e => (LinearMap.ext_on t e).symm
  obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2 e
  exact f.map_smul c x

theorem exists_over [IsAlgClosed K] [CharZero K] [Algebra R K] [Module.Finite R A] (π : Pol R L →ₐ[R] A) (su : Surjective π) (θ : Pol R L →+* k)
    (H : ∀ f, (1 : K) ⊗ₜ[R] π f = 0 → θ f = 0) :
    ∃ N : GeometricPointModule R L, N.Simple ∧ RingHom.ker N.g = RingHom.ker (algebraMap R K) ∧ (∀ f, π f = 0 → f ∈ N.ker) ∧ N.ker ≤ RingHom.ker θ := by
  let ι : Pol R L →ₐ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight.comp π
  obtain ⟨V, _, _, _, _, ρ, h, n⟩ := exists_simple K (((nonZeroDivisors k).comap θ).map ι) fun ⟨f, m, e⟩ => nonZeroDivisors.ne_zero (x := θ f) m (H f e)
  let σ (l : L) := ρ (ι (TowerConstituents.X R l))
  have e (f) : ev (algebraMap R K) σ f = ρ (1 ⊗ₜ π f) := RingHom.congr_fun (TowerConstituents.ext (f' := ρ.toRingHom.comp ι.toRingHom)
    (fun r => (TowerConstituents.ev_C r).trans ((ρ.commutes _).symm.trans (congrArg ρ (ι.commutes r).symm))) TowerConstituents.ev_X) f
  have mem (f) : ev (algebraMap R K) σ f ∈ Algebra.adjoin K (.range σ) := by
    induction f using TowerConstituents.ind with
    | C r => rw [TowerConstituents.ev_C]; exact algebraMap_mem _ _
    | X l => rw [TowerConstituents.ev_X]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    | add _ _ a b => rw [RingHom.map_add]; exact add_mem a b
    | mul _ _ a b => rw [RingHom.map_mul]; exact mul_mem a b
  refine ⟨⟨K, V, algebraMap R K, σ⟩, Algebra.eq_top_iff.2 (h.forall.2 fun x => show ρ x ∈ Algebra.adjoin K (.range σ) from ?_), rfl,
    fun f z => (e f).trans (by simp [z]), fun f z => by_contra fun c => n _ ⟨f, mem_nonZeroDivisors_of_ne_zero (x := θ f) c, rfl⟩ ((e f).symm.trans z)⟩
  induction x with
  | zero => simp
  | add _ _ a b => simpa using add_mem a b
  | tmul c a => obtain ⟨f, rfl⟩ := su a; rw [tmul_eq_smul_one_tmul, map_smul, ← e]; exact Subalgebra.smul_mem _ (mem f) c

theorem going_down (M : GeometricPointModule R L) [Module.Finite R (Pol R L ⧸ M.ker)] {g : R →+* k} {θ : L → k} (r : RegAt (RingHom.ker M.g) (RingHom.ker g)) (h : M.ker ≤ kerOf g θ)
    (ge : RingHom.ker M.g ≤ 𝔮) (le : 𝔮 ≤ RingHom.ker g) (ch : CharZero (FractionRing (R ⧸ 𝔮))) :
    ∃ N : GeometricPointModule R L, N.Simple ∧ RingHom.ker N.g = 𝔮 ∧ M.ker ≤ N.ker ∧ N.ker ≤ kerOf g θ := by
  obtain ⟨K, _, _, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (FractionRing (R ⧸ 𝔮)) K) (_ : Algebra R K),
      IsScalarTower R (FractionRing (R ⧸ 𝔮)) K ∧ IsAlgClosed K ∧ CharZero K :=
    ⟨AlgebraicClosure (FractionRing (R ⧸ 𝔮)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨N, s, e, a, b⟩ := exists_over (K := K) (Ideal.Quotient.mkₐ R M.ker) Ideal.Quotient.mk_surjective (ev g θ) fun f z =>
    have ⟨u, n, m⟩ := of_tmul (𝔮 := 𝔮) z
    kills M (Ideal.Quotient.mkₐ R M.ker) (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) r h ge le n m
  refine ⟨N, s, ?_, fun f m => a f (Ideal.Quotient.eq_zero_iff_mem.2 m), b⟩
  rw [e, IsScalarTower.algebraMap_eq R (FractionRing (R ⧸ 𝔮)) K, RingHom.ker_comp_of_injective _ (RingHom.injective _),
    IsScalarTower.algebraMap_eq R (R ⧸ 𝔮), RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)]
  exact Ideal.mk_ker

variable {B B' : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra K B'] (φ : T →+* R)

theorem ev_comp (g : R →+* k) (ρ : L → B) (f) : ev (g.comp φ) ρ f = ev g ρ (MonoidAlgebra.mapRingHom _ φ f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp only [RingHom.map_zero]
  | add _ _ a b => simp only [RingHom.map_add, a, b]
  | single w r => rw [MonoidAlgebra.mapRingHom_single, ModuleAnnihilators.ev_single, ModuleAnnihilators.ev_single]; rfl

theorem comp_le {g : R →+* k} {ρ : L → B} {g' : R →+* K} {ρ' : L → B'} (h : kerOf g ρ ≤ kerOf g' ρ') : kerOf (g.comp φ) ρ ≤ kerOf (g'.comp φ) ρ' :=
  fun f m => (ev_comp φ g' ρ' f).trans (h ((ev_comp φ g ρ f).symm.trans m))

theorem finite (M : GeometricPointModule R L) (N : Ideal (Pol T L)) (fin : Module.Finite T (Pol T L ⧸ N)) (l : N ≤ kerOf (M.g.comp φ) M.ρ) : Module.Finite R (Pol R L ⧸ M.ker) := by
  let F₀ : Pol T L →ₛₗ[φ] Pol R L := ⟨(MonoidAlgebra.mapRingHom (FreeMonoid L) φ).toAddMonoidHom.toAddHom, fun r f => by ext; simp⟩
  let F : Pol T L ⧸ N →ₛₗ[φ] Pol R L ⧸ M.ker := (N.restrictScalars T).mapQ (M.ker.restrictScalars R) F₀ fun f m => (ev_comp φ M.g M.ρ f).symm.trans (l m)
  obtain ⟨s, e⟩ := fin.fg_top
  refine ⟨Submodule.fg_def.2 ⟨F '' s, s.finite_toSet.image _, Submodule.eq_top_iff'.2 ((Submodule.Quotient.mk_surjective _).forall.2 fun f => ?_)⟩⟩
  induction f using MonoidAlgebra.induction_on with
  | of w =>
    exact Submodule.image_span_subset_span F _ ⟨Submodule.Quotient.mk (.single w 1), e.ge trivial,
      congrArg Submodule.Quotient.mk (show F₀ (.single w 1) = _ by simp [F₀])⟩
  | add _ _ a b => exact Submodule.add_mem _ a b
  | smul r _ a => exact Submodule.smul_mem _ r a

theorem relation {M N : GeometricPointModule R L} (l : M.ker ≤ N.ker) {ι : Type} (s : Finset ι) (z : ι → ℤ) (x : ι → M.k) (y : ι → N.k) (ℓ : ι → L)
    (H : ∀ i, TowerConstituents.IsFractionSpecialization M.g N.g (x i) (y i)) (h : ∑ i ∈ s, z i • x i • M.ρ (ℓ i) = 0) : ∑ i ∈ s, z i • y i • N.ρ (ℓ i) = 0 := by
  classical
  choose a c n _ e e' using H
  have key (M : GeometricPointModule R L) (x : ι → M.k) (e : ∀ i, M.g (c i) * x i = M.g (a i)) :
      ev M.g M.ρ (∑ i ∈ s, (z i * a i * ∏ j ∈ s.erase i, c j) • TowerConstituents.X R (ℓ i)) = M.g (∏ j ∈ s, c j) • ∑ i ∈ s, z i • x i • M.ρ (ℓ i) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i m => ?_
    rw [ModuleAnnihilators.ev_smul, TowerConstituents.ev_X, ← s.mul_prod_erase c m]
    simp only [map_mul, map_intCast, ← e]
    module
  exact (smul_eq_zero.1 ((key N y e').symm.trans (l ((key M x e).trans (by rw [h, smul_zero]))))).resolve_left
    (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => n i)

end ArtinAllFields.EF.Rat.LinkedModules.Lo
