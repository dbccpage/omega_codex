import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory ModuleAnnihilators Polynomial TensorProduct
open Sh.OperatorProjectors (hAlg)
attribute [-simp] End.mul_def End.one_def
variable {R L : Type} [CommRing R] {M M' M'' : GeometricPointModule R L}

namespace ModuleAnnihilators

theorem ev_map {k : Type} [CommRing k] {g : R →+* k} (C : ArtinAllFields.OperatorCalculus.Coeff g) {Y : ArtinAllFields.OperatorCalculus.Cx R} (op : L → End Y) (f) :
    C.cx.map (ev (.id R) op f : End Y) = ev (B := End (C.cx.obj Y)) g (fun l => C.cx.map (op l)) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact C.cx.map_zero _ _
  | add _ _ a b => rw [map_add, map_add, ← a, ← b]; exact C.cx.map_add
  | single w r => rw [ev_single, ev_single]; exact (C.coeffComplex_map_smul _ _).trans (congrArg (g r • ·) (FreeMonoid.hom_map_lift (C.cx.mapEnd Y) op w))

theorem nontrivial_up (κ k N : Type) [Field κ] [Field k] [Algebra R κ] [Algebra R k] [Algebra κ k] [IsScalarTower R κ k] [AddCommGroup N] [Module R N]
    (h : Nontrivial (κ ⊗[R] N)) : Nontrivial (k ⊗[R] N) :=
  have := Module.FaithfullyFlat.lTensor_nontrivial κ k (κ ⊗[R] N)
  (AlgebraTensorModule.cancelBaseChange R κ k k N).symm.nontrivial

variable {Z : ArtinAllFields.OperatorCalculus.Cx M.k} {op : L → End Z}

theorem of_sub (h : Sub Z op M.ρ) : ∃ j, ∀ f, hAlg j Z (ev M.g op f) = 0 → f ∈ M.ker := by
  obtain ⟨j, N, π, su, h : ∀ l, ∀ x ∈ N, hAlg j Z (op l) x ∈ N ∧ π (hAlg j Z (op l) x) = M.ρ l (π x)⟩ := h
  refine ⟨j, fun f z => LinearMap.ext fun v => ?_⟩
  obtain ⟨x, m, rfl⟩ := su.ge (Submodule.mem_top (x := v))
  have this (w) : hAlg j Z (FreeMonoid.lift op w) x ∈ N ∧ π (hAlg j Z (FreeMonoid.lift op w) x) = FreeMonoid.lift M.ρ w (π x) :=
    FreeMonoid.recOn w (by simpa using m) fun l w ih => by simpa [ih.2] using h l _ ih.1
  have this (f) : ev M.g M.ρ f (π x) = π (hAlg j Z (ev M.g op f) x) := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single w r => simp [ev_single, this]
  simp [this, z]

theorem sub_of (s : M.Simple) (j) (fin : Module.Finite M.k (Z.homology j))
    (h : ∀ F, hAlg j Z (evA M.k op F) = 0 → LinearMap.trace M.k M.V (evA M.k M.ρ F) = 0) : Sub Z op M.ρ := by
  obtain ⟨a, ha⟩ : ∃ a : Pol M.k L →ₐ[M.k] Module.End M.k (Z.homology j), ∀ F, hAlg j Z (evA M.k op F) = a F := ⟨(hAlg j Z).comp (evA M.k op), fun _ => rfl⟩
  obtain ⟨v, nv⟩ := exists_ne (0 : M.V)
  have tr {v : M.V} (n : v ≠ 0) (w) : ∃ F, evA M.k M.ρ F v = w :=
    (Module.Projective.exists_dual_eq_one M.k n).elim fun ℓ e => (surj s (ℓ.smulRight w)).imp fun F k => by simp [k, e]
  obtain ⟨x, hx⟩ : ∃ x, ∀ F, a F x = 0 → evA M.k M.ρ F v = 0 := by
    by_contra! n
    obtain ⟨F, e : _ = v, z⟩ := kill_all a ⟨⟨{F | evA M.k M.ρ F v = v}, by simp +contextual⟩, by simp⟩ ⊥ (by simp) fun x => by
      obtain ⟨F, z, n⟩ := n x
      obtain ⟨G, e⟩ := tr n v
      exact ⟨G * F, by simpa, by simp [z]⟩
    obtain ⟨ℓ, o⟩ := Module.Projective.exists_dual_eq_one M.k nv
    obtain ⟨G, k⟩ := surj s (ℓ.smulRight v)
    have := h (F * G) (by rw [ha, map_mul]; exact LinearMap.ext fun _ => z _)
    rw [show evA M.k M.ρ (F * G) = ℓ.smulRight v by ext; simp [k, e]] at this
    simp [o] at this
  let w := LinearMap.applyₗ (R := M.k) x ∘ₗ a.toLinearMap
  obtain ⟨π, e⟩ : ∃ π : Z.homology j →ₗ[M.k] M.V, ∀ F, π (w F) = evA M.k M.ρ F v := by
    obtain ⟨γ, e⟩ := exists_inv w
    exact ⟨LinearMap.applyₗ (R := M.k) v ∘ₗ (evA M.k M.ρ).toLinearMap ∘ₗ γ, fun F => .symm (by simpa [sub_eq_zero] using hx _ (e F))⟩
  refine ⟨j, LinearMap.range w, π, eq_top_iff.2 fun y _ => (tr nv y).elim fun F k => ⟨_, ⟨F, rfl⟩, (e F).trans k⟩, ?_⟩
  rintro l _ ⟨F, rfl⟩
  have : w (.single (.of l) 1 * F) = (HomologicalComplex.homologyMap (op l) j).hom (w F) := by
    change a _ x = _; rw [map_mul, ← ha, evalAlgHom_single_of]; rfl
  exact ⟨⟨_, this⟩, by rw [← this, e, e, map_mul, evalAlgHom_single_of]; rfl⟩

end ModuleAnnihilators

theorem sub_iff_deg {u : R} {Y : ArtinAllFields.OperatorCalculus.Cx R} {r} (h : Sh.Betti u Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) (op : L → End Y) (s : M.Simple) (hu : M.g u ≠ 0) :
    Sub ((ArtinAllFields.OperatorCalculus.tens M.g).cx.obj Y) (fun l => (ArtinAllFields.OperatorCalculus.tens M.g).cx.map (op l)) M.ρ ↔
      ∃ j, ∀ f, HomologicalComplex.homologyMap (ev (.id R) op f : End Y) j = 0 → f ∈ M.ker := by
  refine ⟨fun k => ?_, fun ⟨j, k⟩ => sub_of s j (Sh.HomotopyMultiplicities.finite_homology (h.coeff _) hu j).1 fun F z => ?_⟩
  · by_contra! n
    obtain ⟨b, bd⟩ := bd
    have hi (j) (l : b < j) : ∃ f ∉ M.ker, NullAt (j - 1) j (ev (.id R) op f : End Y) :=
      ⟨1, by simp, 0, 0, ModuleCat.hom_ext (LinearMap.ext fun _ => (bd j l).elim _ _)⟩
    have this (j) : ∃ f ∉ M.ker, NullAt (j - 1) j (ev (.id R) op f : End Y) := by
      refine Int.inductionOn' j (b + 1) (hi _ (by omega)) (fun _ _ _ => hi _ (by omega)) fun j _ ⟨g, ng, z⟩ => ?_
      obtain ⟨f, kf, nf⟩ := n (j - 1)
      obtain ⟨x, nx⟩ := prime s nf ng
      obtain ⟨e, o⟩ := NullAt.step (j := j - 1) (g := (ev (.id R) op g : End Y)) (f := (ev (.id R) op (f * x) : End Y)) h (by rwa [sub_add_cancel])
        (kills_iff.1 (by rw [map_mul, End.mul_def, HomologicalComplex.homologyMap_comp, kf, Limits.comp_zero]))
      exact ⟨u ^ e • (f * x * g), fun m => (smul_mem.1 m).elim (by simp [hu]) nx, by rw [ev_smul, map_mul]; exact o⟩
    obtain ⟨j, k⟩ := of_sub k
    obtain ⟨f, n, z⟩ := this j
    exact n (k f (by rw [← ev_map]; exact congrArg ModuleCat.Hom.hom (kills_iff.2 (z.coeff _).kills)))
  let _ := M.g.toAlgebra
  obtain ⟨Λ, e, o⟩ := exists_form (j := j) h (evA R op).toLinearMap
    ⟨⟨fun f => LinearMap.trace M.k M.V (ev M.g M.ρ f), by simp⟩, fun c f => by simp only [ev_smul, map_smul]; rfl⟩ fun f Q n e q z => by
      have := k (u ^ e • aeval (u ^ e • f) Q) (by rw [← evalAlgHom_apply₃, map_smul, ← aeval_algHom_apply, map_smul]; exact kills_iff.2 z)
      rw [smul_mem, RingHom.mem_ker, map_aeval_eq_aeval_map (φ := algebraMap R M.k) (RingHom.ext fun c => (ev_alg M.g M.ρ c).symm), q] at this
      exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, by simpa [hu, ev_smul, _root_.smul_pow] using this⟩).eq_zero
  obtain ⟨Λ, e, o⟩ : ∃ Λ : End ((ArtinAllFields.OperatorCalculus.tens M.g).cx.obj Y) →ₗ[M.k] M.k,
      (∀ f, Λ ((ArtinAllFields.OperatorCalculus.tens M.g).cx.map (ev (.id R) op f : End Y)) = LinearMap.trace M.k M.V (ev M.g M.ρ f)) ∧ ∀ f : End _, Kills j f → Λ f = 0 :=
    ⟨Λ ∘ₗ ⟨⟨fun f => (f.f j).hom, fun _ _ => rfl⟩, fun _ _ => rfl⟩, e, fun f => o (f.f j).hom⟩
  refine .trans ?_ (o _ (kills_iff.1 (ModuleCat.hom_ext z)))
  clear z
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | single w c =>
    have := e (.single w 1)
    rw [ev_map, ev_single, ev_single, map_one, one_smul, one_smul] at this
    simp only [evalAlgHom_apply₃, ev_single, map_smul, ← this]

theorem sub_iff {u : R} {Y : ArtinAllFields.OperatorCalculus.Cx R} (h : Sh.Perf u Y) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) (op : L → End Y) (s : M.Simple) (hu : M.g u ≠ 0) :
    Sub ((ArtinAllFields.OperatorCalculus.tens M.g).cx.obj Y) (fun l => (ArtinAllFields.OperatorCalculus.tens M.g).cx.map (op l)) M.ρ ↔
      ∀ f, (∀ j, ∃ e : ℕ, u ^ e • HomologicalComplex.homologyMap (ev (.id R) op f : End Y) j = 0) → f ∈ M.ker := by
  obtain ⟨r, h⟩ := h
  simp only [sub_iff_deg h bd op s hu, ModuleCat.hom_ext_iff]
  change (∃ j, ∀ f, hAlg j Y (evA R op f) = 0 → _) ↔ ∀ f, (∀ j, ∃ e : ℕ, u ^ e • hAlg j Y (evA R op f) = 0) → _
  refine ⟨fun ⟨j, k⟩ f z => (z j).elim fun e z => (smul_mem.1 (k (u ^ e • f) (by rwa [map_smul, map_smul]))).resolve_left (by simp [hu]), fun k => ?_⟩
  by_contra! n
  have (T : Finset ℤ) : ∃ f ∉ M.ker, ∀ j ∈ T, hAlg j Y (evA R op f) = 0 := by
    induction T using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert j T _ ih =>
      obtain ⟨⟨g, ng, a⟩, f, b, nf⟩ := And.intro ih (n j)
      exact (prime s nf ng).elim fun x nx => ⟨_, nx, (Finset.forall_mem_insert ..).2 ⟨by simp [b], fun i m => by simp [a i m]⟩⟩
  obtain ⟨f, n, z⟩ := this r.support
  refine n (k f fun j => ?_)
  by_cases c : r j = 0
  · exact (kills_of_zero h c (evA R op f)).imp fun e o => by rw [← map_smul]; exact congrArg ModuleCat.Hom.hom (kills_iff.2 o)
  · exact ⟨0, by rw [z j (by simpa), smul_zero]⟩

theorem nil_fibre {u : R} {Y : ArtinAllFields.OperatorCalculus.Cx R} (h : Sh.Perf u Y) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {f : End Y}
    (z : ∀ j, ∃ e : ℕ, u ^ e • HomologicalComplex.homologyMap f j = 0) {k : Type} [Field k] (g : R →+* k) (hu : g u ≠ 0) :
    ∃ m : ℕ, ∀ j, HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map (f ^ m : End Y)) j = 0 := by
  obtain ⟨⟨r, h⟩, b, bd⟩ := And.intro h bd
  have hi (j) (l : b < j) : ∃ n, ∀ m ≥ n, ∃ e : ℕ, NullAt (j - 1) j (u ^ e • f ^ m : End Y) :=
    ⟨0, fun _ _ => ⟨0, 0, 0, ModuleCat.hom_ext (LinearMap.ext fun _ => (bd j l).elim _ _)⟩⟩
  have this (j) : ∃ n, ∀ m ≥ n, ∃ e : ℕ, NullAt (j - 1) j (u ^ e • f ^ m : End Y) := by
    refine Int.inductionOn' j (b + 1) (hi _ (by omega)) (fun _ _ _ => hi _ (by omega)) fun j _ ⟨n, ih⟩ => ⟨n + 1, fun m l => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
    obtain ⟨⟨e, a⟩, e', c⟩ := And.intro (ih m (by omega)) (z (j - 1))
    obtain ⟨e'', o⟩ := NullAt.step (j := j - 1) (g := (u ^ e • f ^ m : End Y)) (f := (u ^ e' • f : End Y)) h (by rwa [sub_add_cancel])
      (kills_iff.1 (ModuleCat.hom_ext ((map_smul (hAlg (j - 1) Y) (u ^ e') f).trans (congrArg ModuleCat.Hom.hom c))))
    exact ⟨e'' + (e' + e), by rw [pow_succ' f, pow_add, mul_smul, pow_add, ← smul_mul_smul_comm]; exact o⟩
  choose n a using this
  refine ⟨r.support.sup n, fun j => ?_⟩
  have can {Z : ArtinAllFields.OperatorCalculus.Cx k} (F : End Z) : (∃ e : ℕ, Kills j (g u ^ e • F : End Z)) → HomologicalComplex.homologyMap F j = 0 := fun ⟨e, o⟩ => by
    have : hAlg j Z (g u ^ e • F) = 0 := congrArg ModuleCat.Hom.hom (kills_iff.2 o)
    rw [map_smul, smul_eq_zero] at this
    exact ModuleCat.hom_ext (this.resolve_left (pow_ne_zero _ hu))
  by_cases c : r j = 0
  · exact can _ (kills_of_zero (h.coeff _) c _)
  obtain ⟨e, o⟩ := a j (r.support.sup n) (Finset.le_sup (Finsupp.mem_support_iff.2 c))
  exact can _ ⟨e, by rw [← map_pow]; exact (congrArg (Kills j) ((ArtinAllFields.OperatorCalculus.tens g).coeffComplex_map_smul _ _)).mp (o.coeff (ArtinAllFields.OperatorCalculus.tens g)).kills⟩

theorem exists_simple_module_ker_eq (P : Ideal (Pol R L)) [P.IsTwoSided] [IsNoetherian R (Pol R L ⧸ P)] (pr : ∀ a b, (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P)
    (ch : ∀ n : ℕ, (n : Pol R L) ∈ P → n = 0) : ∃ M : GeometricPointModule R L, M.Simple ∧ M.ker = P := by
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum R, ∀ c, c ∈ q.1 ↔ algebraMap R _ c ∈ P :=
    ⟨⟨centre P, Ideal.comap_ne_top _ fun e => one_ne_zero (ch 1 (e.ge trivial)), @fun a b m => pr _ _ fun x => by
      rw [Algebra.commutes, mul_assoc, ← map_mul]; exact P.mul_mem_left x m⟩, fun _ => .rfl⟩
  have : Nontrivial (q.1.ResidueField ⊗[R] (Pol R L ⧸ P)) := (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).1 (Module.mem_support_iff'.2
    ⟨1, fun c n z => n ((hq c).2 (Ideal.Quotient.eq_zero_iff_mem.1 ((Algebra.algebraMap_eq_smul_one (A := Pol R L ⧸ P) c).trans z)))⟩)
  let k := AlgebraicClosure q.1.ResidueField
  have : Nontrivial (k ⊗[R] (Pol R L ⧸ P)) := nontrivial_up q.1.ResidueField k _ this
  have ker (c) (z : algebraMap R k c = 0) : algebraMap R _ c ∈ P := by
    rwa [IsScalarTower.algebraMap_apply R q.1.ResidueField, _root_.map_eq_zero, Ideal.algebraMap_residueField_eq_zero, hq] at z
  have : CharZero k := charZero_of_inj_zero fun n z => ch n (by simpa only [map_natCast] using ker n (by rwa [map_natCast]))
  obtain ⟨M, s, le, h⟩ := exists_over (k := k) (Ideal.Quotient.mkₐ R P) Ideal.Quotient.mk_surjective
  exact ⟨M, s, ker_eq P (fun a b i j => not_forall.1 fun h => (pr a b h).elim i j) (fun f m => le f (Ideal.Quotient.eq_zero_iff_mem.2 m)) fun c z => ker c (h c z)⟩

theorem GeometricPointModule.krull [IsNoetherian R (Pol R L ⧸ M.ker)] (s : M.Simple) (s' : M'.Simple) (s'' : M''.Simple) (l : M.ker < M'.ker) (l' : M'.ker < M''.ker)
    {t : R} (ht : M''.g t = 0) : ∃ N : GeometricPointModule R L, N.Simple ∧ M.ker ≤ N.ker ∧ N.ker < M''.ker ∧ N.g t = 0 := by
  by_cases t₁ : M'.g t = 0
  · exact ⟨M', s', l.le, l', t₁⟩
  obtain ⟨y, y₁, y₀⟩ : ∃ y, M'.g y = 0 ∧ M.g y ≠ 0 := by
    by_contra! n
    exact l.ne' (ker_eq _ (fun _ _ => prime s) l.le fun c z => alg_mem.2 (n c z))
  have fin {I} (l : M.ker ≤ I) : IsNoetherian R (Pol R L ⧸ I) :=
    isNoetherian_of_surjective (f := (Submodule.factor l).restrictScalars R) (LinearMap.range_eq_top.2 (Submodule.factor_surjective l))
  let I : Ideal (Pol R L) := ⟨⟨⟨{f | ∃ a, f - t • a ∈ M.ker}, fun ⟨a, i⟩ ⟨b, j⟩ => ⟨a + b, by rw [smul_add, add_sub_add_comm]; exact add_mem i j⟩⟩, 0, by simp⟩,
    fun c _ ⟨a, i⟩ => ⟨c * a, by simpa only [mul_sub, mul_smul_comm, smul_eq_mul] using M.ker.mul_mem_left c i⟩⟩
  have : I.IsTwoSided := ⟨fun c ⟨a, i⟩ => ⟨a * c, by simpa only [sub_mul, smul_mul_assoc] using M.ker.mul_mem_right c i⟩⟩
  have le : M.ker ≤ I := fun f m => ⟨0, by rwa [smul_zero, sub_zero]⟩
  have := fin le
  obtain ⟨P, ge, _, n, pr⟩ := exists_prime I (fun I => ∃ f ∉ M''.ker, ∃ n : ℕ, ∀ r, M''.g r = 0 → r ^ n • f ∈ I)
    (fun I J K ⟨f, i, n, a⟩ ⟨g, j, m, b⟩ h => (prime s'' i j).elim fun x o => ⟨_, o, m + n, fun r z => by
      simpa only [mul_smul_comm, smul_mul_assoc, pow_add, mul_smul, mul_assoc] using h _ (a r z) _ (J.mul_mem_left x (b r z))⟩)
    fun ⟨f, i, n, a⟩ => (exists_not_nil s'' i).elim fun x o => o (nil_of_chain (n := n) l.le l'.le y₀ y₁ t₁ ht fun r z => by
      rw [← mul_smul_comm]; exact I.mul_mem_left x (a r z))
  have lt : P < M''.ker := lt_of_le_not_ge (fun f m => by_contra fun o => n ⟨f, o, 0, fun _ _ => by simpa⟩)
    fun l => n ⟨1, by simp, 1, fun r z => l (smul_mem.2 (.inl (by simpa)))⟩
  have := fin (le.trans ge)
  obtain ⟨N, sN, rfl⟩ := exists_simple_module_ker_eq P pr fun n m => Nat.cast_eq_zero.1 ((map_natCast M''.g n).symm.trans (alg_mem.1 (lt.le (by rwa [map_natCast]))))
  exact ⟨N, sN, le.trans ge, lt, alg_mem.1 (ge ⟨1, by rw [Algebra.algebraMap_eq_smul_one, sub_self]; exact zero_mem _⟩)⟩

theorem ModuleAnnihilators.noetherian (P : Ideal (Pol R L)) [Module.Finite R (Pol R L ⧸ P)] [IsNoetherianRing (R ⧸ centre P)] : IsNoetherian R (Pol R L ⧸ P) := by
  have key (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] (h : Module.IsTorsionBySet R N (centre P)) : IsNoetherian R N := by
    let _ := h.module
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ centre P) N
    exact (h.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).2 inferInstance
  refine key _ fun x c => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def, Algebra.commutes]; exact P.mul_mem_left x c.2

theorem GeometricPointModule.krull' [IsNoetherianRing (R ⧸ centre M.ker)] [Module.Finite R (Pol R L ⧸ M.ker)] (s : M.Simple) (s' : M'.Simple) (s'' : M''.Simple) (l : M.ker < M'.ker)
    (l' : M'.ker < M''.ker) {t : R} (ht : M''.g t = 0) : ∃ N : GeometricPointModule R L, N.Simple ∧ M.ker ≤ N.ker ∧ N.ker < M''.ker ∧ N.g t = 0 :=
  have := ModuleAnnihilators.noetherian M.ker
  GeometricPointModule.krull s s' s'' l l' ht

end ArtinAllFields.EF.RankInduction₂.Purity₃
