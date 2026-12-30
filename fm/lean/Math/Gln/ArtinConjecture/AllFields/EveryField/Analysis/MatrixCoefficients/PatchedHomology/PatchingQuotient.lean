import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.FiniteComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh Function
open PatchedBaseChange (SemilinearChainMap₂ Univ)

section
variable {A B B' M M' N ι : Type} [CommRing A] [CommRing B] [CommRing B'] {φ : B →+* B'} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M']
  [AddCommGroup N] [Module A N] [Fintype ι] {q : M →ₛₗ[φ] M'} (U : Univ q)
include U

theorem univ_lift {f : B' →+* A} (k : M →ₛₗ[f.comp φ] N) : ∃ μ : M' →ₛₗ[f] N, ∀ v, μ (q v) = k v :=
  let _ := Module.compHom N f
  let ⟨μ, h⟩ := U.lift (N := N) ⟨k.toAddHom, k.map_smulₛₗ⟩
  ⟨⟨μ.toAddHom, μ.map_smul⟩, h⟩

theorem univ_ker (su : Surjective φ) {g : ι → B} (ker : RingHom.ker φ = .span (.range g)) {v} (z : q v = 0) : ∃ c : ι → M, ∑ k, g k • c k = v := by
  let P := LinearMap.range (∑ k, g k • LinearMap.proj (R := B) (φ := fun _ : ι => M) k)
  obtain ⟨a, e⟩ : ∃ a : B' →+* Module.End B (M ⧸ P), ∀ b, a (φ b) = algebraMap _ _ b :=
    ⟨φ.liftOfSurjective su ⟨algebraMap _ _, ker.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun k => LinearMap.ext (P.mkQ_surjective.forall.2 fun v =>
      (Submodule.Quotient.mk_eq_zero P (x := g k • v)).2 ⟨Pi.single k v, by simp [Pi.single_apply]⟩)))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  let _ := Module.compHom (M ⧸ P) a
  obtain ⟨μ, h⟩ := U.lift (N := M ⧸ P) ⟨P.mkQ.toAddHom, fun b v => (LinearMap.congr_fun (e b) (P.mkQ v)).symm⟩
  simpa [P] using (Submodule.Quotient.mk_eq_zero P (x := v)).1 ((h v).symm.trans (z ▸ μ.map_zero))
end

variable {A A' ι : Type} [CommRing A] [CommRing A'] [Fintype ι] {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] {f : A →+* A'} {d : ℤ}

structure IsRed {P P'} (μ : SemilinearChainMap₂ f P P') : Prop where
  lift : ∀ n (L : P.X n →ₗ[A] A), ∃ L' : P'.X n →ₗ[A'] A', ∀ v, L' (μ.f n v) = f (L v)
  ext : ∀ n (L L' : P'.X n →ₗ[A'] A'), (∀ v, L (μ.f n v) = L' (μ.f n v)) → ∀ v, L v = L' v

theorem IsRed.coef {P P'} {μ : SemilinearChainMap₂ f P P'} (h : IsRed μ) (v) (L : DualCohomology₂ P d) : ∃ (w : P'.homology d) (ℓ : _ →ₗ[A'] A'), ∀ t t', μ.IsCommutingSemilinearSquare μ t t' →
    f (DualCohomology₂.ev v (DualCohomology₂.map t L)) = ℓ (hmap t' d w) ∧ ∀ (n : ℕ) (b : A), (n : A) • DualCohomology₂.map t L = b • L → ∀ w, n * ℓ (hmap t' d w) = f b * ℓ w := by
  obtain ⟨L, rfl⟩ := DualCohomology₂.onto L
  obtain ⟨L', e⟩ := h.lift d L.1
  obtain ⟨ℓ, k⟩ := factor (cl_onto (Y := P') (d := d)) (L' ∘ₗ Submodule.subtype _) fun v z => (cl_zero.1 z).elim fun w k => (congrArg L' k.symm).trans <|
    h.ext _ (L' ∘ₗ (P'.d (d - 1) d).hom) 0 (fun v => by rw [LinearMap.comp_apply, μ.d, e]; exact (congrArg f (LinearMap.congr_fun (LinearMap.mem_ker.1 L.2) v)).trans f.map_zero) w
  refine ⟨cl _ _ ⟨μ.f d v.1, by rw [LinearMap.mem_ker, μ.d, LinearMap.mem_ker.1 v.2, map_zero]⟩, ℓ, fun t t' sq => ⟨?_, fun n b z => cl_onto.forall.2 fun w => ?_⟩⟩
  · rw [homologyMap_class, k]; exact ((congrArg L' (sq d v.1)).trans (e _)).symm
  obtain ⟨σ, z⟩ := (DualCohomology₂.mk_eq (φ := (n : A) • DualCohomology₂.pull t L) (ψ := b • L)).1 z
  obtain ⟨σ', s⟩ := h.lift _ σ
  replace z (v) : σ ((P.d d (d + 1)).hom v) = n * L.1 ((t.f d).hom v) - b * L.1 v := LinearMap.congr_fun z v
  rw [homologyMap_class, k, k]
  exact sub_eq_zero.1 ((h.ext d ((n : A') • L' ∘ₗ (t'.f d).hom - f b • L') (σ' ∘ₗ (P'.d d (d + 1)).hom) (fun v => by simp [sq d v, μ.d, e, s, z]) w.1).trans
    ((congrArg σ' w.2).trans σ'.map_zero))

section
variable {M M' : StageIndex₂ → Type} [∀ i, AddCommGroup (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] [∀ i, AddCommGroup (M' i)] [∀ i : StageIndex₂, Module (R' i.1) (M' i)]

theorem ae_congr {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) {N : Type} [AddCommGroup N] [Module A N] (k : (∀ i, M i) →ₛₗ[x] N) {v w : ∀ i, M i} (h : ∀ᶠ i in StageUltrafilter₃, v i = w i) : k v = k w := by
  let a : StageRingProduct R := fun i => if v i = w i then 0 else 1
  rw [← sub_eq_zero, ← map_sub, show v - w = a • (v - w) from funext fun i => by by_cases h : v i = w i <;> simp [a, h], k.map_smulₛₗ, ae a (h.mono fun _ h => if_pos h), zero_smul]

variable {φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1} (su : ∀ i, Surjective (φ i)) {g : ι → StageRingProduct R} (ker : ∀ i, RingHom.ker (φ i) = .span (.range (g · i))) {x' : StageRingProduct R' →+* A'} (ae : FactorsThroughGerm x')
include su ker ae

theorem pi_lift {z : StageRingProduct R →+* A'} (hx : ∀ a, z a = x' fun i => φ i (a i)) (m : ∀ i, M i →ₛₗ[φ i] M' i) (U : ∀ᶠ i in StageUltrafilter₃, Univ (m i)) :
    (∀ w : ∀ i, M' i, ∃ v : ∀ i, M i, ∀ᶠ i in StageUltrafilter₃, m i (v i) = w i) ∧ ∀ L : (∀ i, M i) →ₛₗ[z] A', ∃ L' : (∀ i, M' i) →ₛₗ[x'] A', ∀ v : ∀ i, M i, L' (fun i => m i (v i)) = L v := by
  have onto (w : ∀ i, M' i) : ∃ v : ∀ i, M i, ∀ᶠ i in StageUltrafilter₃, m i (v i) = w i :=
    ⟨fun i => invFun (m i) (w i), U.mono fun i U => have := RingHomSurjective.mk (su i); invFun_eq (U.mem (LinearMap.range (m i)) (⟨·, rfl⟩) _)⟩
  refine ⟨onto, fun L => ?_⟩
  choose s hs using onto
  have key {w : ∀ i, M' i} (v : ∀ i, M i) (h : ∀ᶠ i in StageUltrafilter₃, m i (v i) = w i) : L (s w) = L v := by
    have (i) (U : Univ (m i)) (z : m i (s w i - v i) = 0) := univ_ker U (su i) (ker i) z
    choose! c e using this
    rw [← sub_eq_zero, ← map_sub, ← ae_congr (v := ∑ k, g k • (c · k)) (fun a h => (hx a).trans (ae _ (h.mono fun i h => by rw [h, map_zero]))) L, map_sum]
    · exact Finset.sum_eq_zero fun k _ => by rw [L.map_smulₛₗ, hx, ae _ (.of_forall fun i => (ker i).ge (Ideal.subset_span ⟨k, rfl⟩)), zero_smul]
    · filter_upwards [U, h, hs w] with i U a b using (Finset.sum_apply ..).trans (e i U (by rw [map_sub, a, b, sub_self]))
  refine ⟨⟨⟨fun w => L (s w), fun v w => (key _ ?_).trans (L.map_add ..)⟩, (Surjective.piMap su).forall.2 fun a w => (key (a • s w) ?_).trans (by rw [L.map_smulₛₗ, hx]; rfl)⟩,
    fun v => key v (.of_forall fun _ => rfl)⟩
  · filter_upwards [hs v, hs w] with i a b; simp [a, b]
  · filter_upwards [hs w] with i b; simp [b]

theorem exists_red {x : StageRingProduct R →+* A} (hx : ∀ a, f (x a) = x' fun i => φ i (a i)) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R' i.1)}
    (m : ∀ i, SemilinearChainMap₂ (φ i) (Y i) (Y' i)) (U : ∀ᶠ i in StageUltrafilter₃, ∀ n, Univ ((m i).f n)) : ∃ μ : SemilinearChainMap₂ f ((patchingFunctor x).obj Y) ((patchingFunctor x').obj Y'), IsRed μ ∧
      ∀ (t : Y ⟶ Y) (t' : Y' ⟶ Y'), (∀ᶠ i in StageUltrafilter₃, (m i).IsCommutingSemilinearSquare (m i) (t i) (t' i)) → μ.IsCommutingSemilinearSquare μ ((patchingFunctor x).map t) ((patchingFunctor x').map t') := by
  obtain ⟨q, u, s⟩ := PatchedBaseChange.exists_tens x (ArtinAllFields.OperatorCalculus.pi Y)
  obtain ⟨q', u', s'⟩ := PatchedBaseChange.exists_tens x' (ArtinAllFields.OperatorCalculus.pi Y')
  let k (n) (v : (ArtinAllFields.OperatorCalculus.pi Y).X n) : (ArtinAllFields.OperatorCalculus.pi Y').X n := fun i => (m i).f n (v i)
  have cg {n} {v w : (ArtinAllFields.OperatorCalculus.pi Y').X n} (h : ∀ᶠ i in StageUltrafilter₃, v i = w i) : q'.f n v = q'.f n w := ae_congr (M := fun i => (Y' i).X n) ae (q'.f n) h
  have (n : ℤ) : ∃ μ : ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi Y)).X n →ₛₗ[f] ((ArtinAllFields.OperatorCalculus.tens x').cx.obj (ArtinAllFields.OperatorCalculus.pi Y')).X n, ∀ v, μ (q.f n v) = q'.f n (k n v) :=
    univ_lift (u n) ⟨⟨fun v => q'.f n (k n v), fun v w => .trans (cg (.of_forall fun i => ((m i).f n).map_add (v i) (w i))) ((q'.f n).map_add (k n v) (k n w))⟩, fun a v => by
      rw [RingHom.comp_apply, hx, ← (q'.f n).map_smulₛₗ]; exact cg (.of_forall fun i => ((m i).f n).map_smulₛₗ (a i) (v i))⟩
  choose μ e using this
  have P (n) := pi_lift su ker ae (z := f.comp x) hx (fun i => (m i).f n) (U.mono fun _ U => U n)
  have sq {i j} (a : _ →ₗ[A] _) (b : _ →ₗ[A'] _) (h : ∀ v, b (μ i (q.f i v)) = μ j (a (q.f i v))) (v) : b (μ i v) = μ j (a v) := (u i).mem (LinearMap.eqLocus (b.comp (μ i)) ((μ j).comp a)) h v
  refine ⟨(⟨μ, fun i j => sq _ _ fun v => ?_⟩ : SemilinearChainMap₂ f ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi Y)) ((ArtinAllFields.OperatorCalculus.tens x').cx.obj (ArtinAllFields.OperatorCalculus.pi Y'))),
    ⟨fun n L => ?_, fun n L L' h => (u' n).mem (LinearMap.eqLocus L L') fun w => ?_⟩,
    fun t t' h n => sq (((ArtinAllFields.OperatorCalculus.tens x).cx.map (ArtinAllFields.OperatorCalculus.piMap t)).f n).hom (((ArtinAllFields.OperatorCalculus.tens x').cx.map (ArtinAllFields.OperatorCalculus.piMap t')).f n).hom fun v => ?_⟩
  · rw [q.d, e, e, q'.d]; exact cg (.of_forall fun l => (m l).d i j (v l))
  · obtain ⟨L₁, a⟩ := (P n).2 ⟨⟨fun v => f (L.comp (q.f n) v), fun v w => (congrArg f ((L.comp (q.f n)).map_add v w)).trans (f.map_add ..)⟩,
      fun a v => (congrArg f ((L.comp (q.f n)).map_smulₛₗ a v)).trans (f.map_mul ..)⟩
    obtain ⟨L', b⟩ := (u' n).lift L₁
    exact ⟨L', (u n).mem (LinearMap.eqLocus (L'.comp (μ n)) (f.toSemilinearMap.comp L)) fun v => (congrArg L' (e n v)).trans ((b _).trans (a v))⟩
  · obtain ⟨v, a⟩ := (P n).1 w
    rw [← cg (v := k n v) a, ← e n v]; exact h _
  · rw [s _ n, e, e, s' _ n]; exact cg (h.mono fun i h => h n (v i))
end

theorem exists_quot {p : ℕ} [Nontrivial A] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {x : StageRingProduct (TruncatedStageRing Λ) →+* A} (ae : FactorsThroughGerm x) (st : ∀ j, IsSt p (TruncatedStageRing Λ j)) :
    ∃ (R : ℕ → Type) (_ : ∀ j, CommRing (R j)) (_ : ∀ j, IsSt p (R j)) (φ : ∀ j, TruncatedStageRing Λ j →+* R j) (x' : StageRingProduct R →+* A),
      FactorsThroughGerm x' ∧ x = x'.comp (sqMap (R := TruncatedStageRing Λ) fun i => φ i.1) ∧ (∀ j, Surjective (φ j)) ∧ (∀ j, RingHom.ker (φ j) = (RingHom.ker (x.comp (algebraMap Λ _))).map (algebraMap Λ _)) ∧
      ∀ a b : Λ, x (algebraMap _ _ a) = x (algebraMap _ _ b) → ∀ j, φ j (algebraMap _ _ a) = φ j (algebraMap _ _ b) := by
  let I := RingHom.ker (x.comp (algebraMap Λ _))
  let φ (j) := Ideal.Quotient.mk (I.map (algebraMap Λ (TruncatedStageRing Λ j)))
  let Φ := sqMap (R := TruncatedStageRing Λ) (R' := fun j => TruncatedStageRing Λ j ⧸ I.map (algebraMap Λ (TruncatedStageRing Λ j))) fun i => φ i.1
  have su : Function.Surjective Φ := Function.Surjective.piMap fun _ => Ideal.Quotient.mk_surjective
  have key (a) (h : ∀ᶠ i in StageUltrafilter₃, Φ a i = 0) : x a = 0 := by
    obtain ⟨n, g, e⟩ : ∃ (n : ℕ) (g : Fin n → Λ), Ideal.span (Set.range g) = I := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    have ex (i : StageIndex₂) : ∃ c : Fin n → TruncatedStageRing Λ i.1, Φ a i = 0 → ∑ k, c k * algebraMap _ _ (g k) = a i := by
      by_cases h : Φ a i = 0; swap; exact ⟨0, (absurd · h)⟩
      have : a i ∈ I.map (algebraMap Λ (TruncatedStageRing Λ i.1)) := Ideal.Quotient.eq_zero_iff_mem.1 h
      rw [← e, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at this
      exact this.imp fun _ h _ => h
    choose c hc using ex
    have z (k) : x (algebraMap _ _ (g k)) = 0 := e.le (Ideal.subset_span ⟨k, rfl⟩)
    simpa [z] using ae (∑ k, (c · k) * algebraMap _ (StageRingProduct (TruncatedStageRing Λ)) (g k) - a) (h.mono fun i h => by simp [hc i h])
  obtain ⟨x', e⟩ : ∃ x' : _ →+* A, ∀ a, x' (Φ a) = x a :=
    ⟨Φ.liftOfSurjective su ⟨x, fun a h => key a (.of_forall (congrFun h))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  refine ⟨_, inferInstance, fun j => ?_, φ, x', su.forall.2 fun a h => (e a).trans (key a h), (RingHom.ext e).symm, fun _ => Ideal.Quotient.mk_surjective, fun _ => Ideal.mk_ker,
    fun a b h j => Ideal.Quotient.eq.2 (map_sub (algebraMap Λ (TruncatedStageRing Λ j)) a b ▸ Ideal.mem_map_of_mem _ ((RingHom.sub_mem_ker_iff _).2 h))⟩
  obtain ⟨_, _, n⟩ := st j
  have := IsLocalHom.of_surjective (algebraMap Λ (TruncatedStageRing Λ j)) Ideal.Quotient.mk_surjective
  have := Ideal.Quotient.nontrivial_iff.2 ((Ideal.map_mono (IsLocalRing.le_maximalIdeal (J := I) (RingHom.ker_ne_top _))).trans_lt
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap Λ (TruncatedStageRing Λ j)))).ne
  exact ⟨.of_surjective' (φ j) Ideal.Quotient.mk_surjective, inferInstance, by simpa using n.map (φ j)⟩

end ArtinAllFields.EF.An.Find
