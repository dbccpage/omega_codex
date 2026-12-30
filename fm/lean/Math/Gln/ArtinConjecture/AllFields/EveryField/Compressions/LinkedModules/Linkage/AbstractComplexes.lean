import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.CoefficientAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.GenericSimpleModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
open CategoryTheory RankInduction₂ RankInduction₂.Purity₃ RankInduction₂.Purity₃.ModuleAnnihilators RankInduction₂.Purity₃.TowerConstituents IsLocalRing Function TensorProduct
open ArtinAllFields.OperatorCalculus (tens)
open Sh (Betti)
open Sh.OperatorProjectors (hAlg)
variable {U R R' K L : Type} [CommRing U] [CommRing R] [CommRing R'] [Field K] {Y Z : ArtinAllFields.OperatorCalculus.Cx R} {Y' : ArtinAllFields.OperatorCalculus.Cx R'} {j : ℤ} {r : ℤ → ℕ}

def null (Y : ArtinAllFields.OperatorCalculus.Cx R) (j : ℤ) : Submodule R (End Y) where
  carrier := {f | NullAt (j - 1) j f}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' {f g} := fun ⟨a, b, e⟩ ⟨c, d, h⟩ => ⟨a + c, b + d, show f.f j + g.f j = _ by simp [e, h]; abel⟩
  smul_mem' c f := fun ⟨a, b, e⟩ => ⟨c • a, c • b, show c • f.f j = _ by simp [e]⟩

theorem null_conj {f : Y ⟶ Y} (h : NullAt (j - 1) j f) (u : Z ⟶ Y) (w : Y ⟶ Z) : NullAt (j - 1) j (u ≫ f ≫ w) :=
  let ⟨a, b, e⟩ := h; ⟨u.f _ ≫ a ≫ w.f _, u.f _ ≫ b ≫ w.f _, by simp [e]⟩

theorem hAlg_zero {f : End Y} : hAlg j Y f = 0 ↔ ModuleAnnihilators.Kills j f := (ModuleCat.hom_ext_iff (f := HomologicalComplex.homologyMap f j) (g := 0)).symm.trans kills_iff

theorem null_of_kills {Y : ArtinAllFields.OperatorCalculus.Cx K} {f : End Y} (h : ModuleAnnihilators.Kills j f) : f ∈ null Y j := by
  obtain ⟨γ, e⟩ := ModuleAnnihilators.exists_inv (Y.d j (j + 1)).hom
  obtain ⟨α, k⟩ := ModuleAnnihilators.lifts ((f.f j).hom ∘ₗ (.id - γ ∘ₗ (Y.d j (j + 1)).hom)) (Y.d (j - 1) j).hom fun x => h _ (e x)
  exact ⟨ModuleCat.ofHom α, ModuleCat.ofHom γ ≫ f.f j, by ext x; simp [k]⟩

def coef (c : Vec Y j) : End Y →ₗ[R] R := ThetaCoefficients.matrixCoeffLinearMap c

theorem kills_mem (c : Vec Y j) {f : End Y} (h : ModuleAnnihilators.Kills j f) : f ∈ ann (coef c) := fun x y => by
  obtain ⟨z, e⟩ := h _ (InductionComplexes.cyc c y)
  exact (congrArg (fun t => c.ℓ ((x.f j).hom t)) e).symm.trans (LinearMap.congr_fun (InductionComplexes.cocyc c x) z)

theorem htpy_mem (c : Vec Y j) {f g : End Y} (h : ArtinAllFields.OperatorCalculus.Htpy f g) : f - g ∈ ann (coef c) := kills_mem c <| hAlg_zero.1 <| by
  rw [map_sub, sub_eq_zero]; exact congrArg ModuleCat.Hom.hom (h.some.homologyMap_eq j)

theorem kills_pow {u} (h : Betti u Y r) (un : IsUnit u) {φ : R →+* R'} (su : Surjective φ) {m : ℕ} (nil : RingHom.ker φ ^ m = ⊥) {f : End Y}
    (z : NullAt (j - 1) j ((tens φ).cx.map f)) : ModuleAnnihilators.Kills j (f ^ m : End Y) := by
  let := φ.toAlgebra
  replace h : Betti 1 Y r := fun i => ⟨0, by simpa using h.rankAt un i⟩
  obtain ⟨α, β, z⟩ : ∃ (α : R' ⊗[R] Y.X j →ₗ[R'] R' ⊗[R] Y.X (j - 1)) (β : R' ⊗[R] Y.X (j + 1) →ₗ[R'] R' ⊗[R] Y.X j), ∀ x,
      (1 : R') ⊗ₜ[R] (f.f j).hom x = (Y.d (j - 1) j).hom.baseChange R' (α (1 ⊗ₜ x)) + β (1 ⊗ₜ (Y.d j (j + 1)).hom x) :=
    let ⟨a, b, e⟩ := z; ⟨a.hom, b.hom, fun x => congrArg (·.hom ((1 : R') ⊗ₜ[R] x)) e⟩
  obtain ⟨s, e, w, t, de, cy⟩ : ∃ (s : Y.X j →ₗ[R] Fin (r j) → R) (e : (Fin (r j) → R) →ₗ[R] Y.X j) (w : (Fin (r j) → R) →ₗ[R] Fin (r (j + 1)) → R)
      (t : _ →ₗ[R] Y.X (j + 1)), (∀ x, (Y.d j (j + 1)).hom (e x) = t (w x)) ∧ ∀ x, (Y.d j (j + 1)).hom x = 0 → w (s x) = 0 ∧ ∃ y, e (s x) = x - (Y.d (j - 1) j).hom y := by
    obtain ⟨n, a, b, s, t, e⟩ := ModuleAnnihilators.exists_parts h _ j rfl
    obtain ⟨n', a', b', s', t', e'⟩ := ModuleAnnihilators.exists_parts h j (j + 1) (by omega)
    exact ⟨s, t - a' ∘ₗ (Y.d j _).hom ∘ₗ t, s' ∘ₗ (Y.d j _).hom ∘ₗ t, t', by simp [e', ModuleAnnihilators.dd], fun x c => ⟨by simp [e, c, ModuleAnnihilators.dd], a x, by simp [e, c, ModuleAnnihilators.dd]⟩⟩
  obtain ⟨a, ha : ∀ x, (1 : R') ⊗ₜ[R] a x = α (1 ⊗ₜ e x)⟩ := ModuleAnnihilators.lifts (α.restrictScalars R ∘ₗ TensorProduct.mk R R' _ 1 ∘ₗ e) (TensorProduct.mk R R' _ 1)
    fun _ => TensorProduct.mk_surjective _ _ _ su _
  obtain ⟨b, hb : ∀ x, (1 : R') ⊗ₜ[R] b x = β (1 ⊗ₜ t x)⟩ := ModuleAnnihilators.lifts (β.restrictScalars R ∘ₗ TensorProduct.mk R R' _ 1 ∘ₗ t) (TensorProduct.mk R R' _ 1)
    fun _ => TensorProduct.mk_surjective _ _ _ su _
  obtain ⟨ν, hν⟩ : ∃ ν : Module.End R (Y.X j), ν = ((f.f j).hom ∘ₗ e - (Y.d (j - 1) j).hom ∘ₗ a - b ∘ₗ w) ∘ₗ s := ⟨_, rfl⟩
  have ra : LinearMap.range ν ≤ RingHom.ker φ • ⊤ := by
    rintro _ ⟨x, rfl⟩
    have : (1 : R') ⊗ₜ[R] ν x = 0 := by simp [hν, tmul_sub, z, ← ha, de, hb]
    have i : R' ≃ₐ[R] R ⧸ RingHom.ker φ := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R R') su).symm
    rw [← LinearMap.ker_tensorProductMk]
    simpa using congrArg (i.toLinearMap.rTensor _) this
  have po (k : ℕ) : LinearMap.range (ν ^ k) ≤ RingHom.ker φ ^ k • ⊤ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp, pow_succ, mul_smul]
      exact (Submodule.map_mono ih).trans (by rw [Submodule.map_smul'', Submodule.map_top]; exact smul_mono_right _ ra)
  have o : ν ^ m = 0 := by simpa [nil, LinearMap.range_eq_bot] using po m
  intro x c
  obtain ⟨y, k⟩ := rel_aeval .id ν f (fun x c => by
    obtain ⟨p, y, q⟩ := cy x c
    exact ⟨-(f.f _).hom y - a (s x), by simp [hν, p, q, ModuleAnnihilators.d_comm f]; abel⟩) (.X ^ m) x c
  rw [Polynomial.aeval_X_pow, Polynomial.aeval_X_pow, o] at k
  exact ⟨-y, by rw [map_neg]; exact neg_eq_of_add_eq_zero_left k.symm⟩

def Lies (φ : R →+* R') (a : L → End Y) (b : L → End Y') : Prop := ∃ e : (tens φ).cx.obj Y ≅ Y', ∀ l, (tens φ).cx.map (a l) ≫ e.hom = e.hom ≫ b l

theorem Lies.null {φ : R →+* R'} {a : L → End Y} {b : L → End Y'} (h : Lies φ a b) (f) : ev φ b f ∈ null Y' j ↔ NullAt (j - 1) j ((tens φ).cx.map (evA R a f)) := by
  obtain ⟨e, h⟩ := h
  generalize tens φ = C at *
  have : ev φ b f = e.inv ≫ C.cx.map (evA R a f) ≫ e.hom := RingHom.congr_fun (TowerConstituents.ext (f' := (ArtinAllFields.OperatorCalculus.Lift.map ⟨C, e⟩).comp (ev (.id R) a))
    (fun r => by
      rw [RingHom.comp_apply, ev_C, ev_C]
      change φ r • 𝟙 Y' = e.inv ≫ C.cx.map (r • 𝟙 Y) ≫ e.hom
      simp [C.coeffComplex_map_smul])
    fun l => by rw [RingHom.comp_apply, ev_X, ev_X]; exact e.eq_inv_comp.2 (h l).symm) f
  rw [this]
  exact ⟨fun k => by simpa using null_conj k e.hom e.inv, (null_conj · _ _)⟩

def Cuts (a : L → End Y) (j : ℤ) (θ : L → R) (I : Ideal (Pol R L)) (f : Pol R L) : Prop := ∀ q, evA R θ q = 0 → ∃ k ∈ I, evA R a (q * f - k) ∈ null Y j

theorem hAlg_ev {a : L → End Y} {b : L → End Z} {f : Y ⟶ Z} (h : ∀ l, ArtinAllFields.OperatorCalculus.Htpy (a l ≫ f) (f ≫ b l)) (q) :
    ∀ x, HomologicalComplex.homologyMap f j (hAlg j Y (evA R a q) x) = hAlg j Z (evA R b q) (HomologicalComplex.homologyMap f j x) := by
  induction q using ind with
  | C r => intro x; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | X l =>
    have := (h l).some.homologyMap_eq j
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at this
    rw [evalAlgHom_apply₃, evalAlgHom_apply₃, ev_X, ev_X]; exact fun x => congrArg (·.hom x) this
  | add _ _ a b => intro x; simp only [map_add, LinearMap.add_apply, a, b]
  | mul _ _ a b => intro x; simp only [map_mul, Module.End.mul_apply, a, b]

theorem exists_least {A : Type} [Ring A] [Algebra K A] (N : Ideal A) [N.IsTwoSided] [Module.Finite K (A ⧸ N)] (G : Submonoid A) :
    ∃ f ∈ G, ∀ (P : Ideal A) [P.IsTwoSided], N ≤ P → (∃ g ∈ G, g ∈ P) → f ∈ P := by
  have : IsArtinian A (A ⧸ N) := isArtinian_of_tower K inferInstance
  obtain ⟨Q, ⟨_, f, hf, m⟩, mi⟩ := exists_minimalFor_of_wellFoundedLT (fun P : Ideal A => P.IsTwoSided ∧ ∃ g ∈ G, g ∈ P) (Submodule.map N.mkQ)
    ⟨⊤, inferInstance, 1, G.one_mem, trivial⟩
  refine ⟨f, hf, fun P _ le ⟨g, hg, k⟩ => ?_⟩
  have := @mi (Q ⊓ P) ⟨⟨fun y m => ⟨Q.mul_mem_right y m.1, P.mul_mem_right y m.2⟩⟩, _, mul_mem hf hg, Q.mul_mem_right _ m, P.mul_mem_left _ k⟩ (Submodule.map_mono inf_le_left)
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ] at this
  exact sup_le le inf_le_right (this m)

theorem tri_kills {A B C : ArtinAllFields.OperatorCalculus.Cx R} {a : L → End A} {b : L → End B} {c : L → End C} (t : InductionComplexes.Tri a b c) {q n} (hq : hAlg j A (evA R a q) = 0)
    (hn : hAlg j C (evA R c n) = 0) : hAlg j B (evA R b (q * n)) = 0 := LinearMap.ext fun x => by
  obtain ⟨i, o, cm, ex⟩ := t
  obtain ⟨-, -, ex, -⟩ := ex j
  obtain ⟨y, hy⟩ := (ex (hAlg j B (evA R b n) x)).1 (by rw [hAlg_ev fun l => (cm l).2, hn]; rfl)
  rw [map_mul (evA R b), map_mul (hAlg j B), Module.End.mul_apply, ← hy, ← hAlg_ev fun l => (cm l).1, hq]; exact map_zero _

theorem meets [CharZero K] (N I : Ideal (Pol K L)) [N.IsTwoSided] [I.IsTwoSided] [Module.Finite K (_ ⧸ N)] (l : N ≤ I) (G : Submonoid (Pol K L))
    (h : ∀ M : GeometricPointModule K L, M.Simple → I ≤ M.ker → ∃ f ∈ G, f ∈ M.ker) : ∃ f ∈ G, f ∈ I := by
  have fin (P : Ideal (Pol K L)) [P.IsTwoSided] (l : N ≤ P) := CancellationLemmas₂.finite_quot (AlgHom.id K (Pol K L)) surjective_id (I := N) (J := P) l
  by_contra no
  have := fin I l
  obtain ⟨P, le, _, no, pr⟩ := ModuleAnnihilators.exists_prime I (fun P => ∃ f ∈ G, f ∈ P) (fun _ _ _ ⟨f, a, b⟩ ⟨g, c, d⟩ m => ⟨_, mul_mem a c, m _ b _ d⟩) no
  have := fin P (l.trans le)
  obtain ⟨M, s, rfl⟩ := exists_simple_module_ker_eq P pr fun n m => by_contra fun z => no ⟨1, G.one_mem, P.eq_top_iff_one.1 (P.eq_top_of_isUnit_mem m
    (by simpa only [map_natCast] using (Nat.cast_ne_zero.2 z : (n : K) ≠ 0).isUnit.map (algebraMap K (Pol K L))))⟩
  exact no (h M s le)

theorem exists_sum [CharZero K] {B : Type} [Ring B] [Algebra K B] [Module.Finite K B] (φ : Pol K L →ₐ[K] B) (G : Submonoid (Pol K L)) :
    ∃ f ∈ G, ∀ (I : Ideal (Pol K L)) [I.IsTwoSided], (∀ M : GeometricPointModule K L, M.Simple → I ≤ M.ker → (∀ f, φ f = 0 → f ∈ M.ker) → ∃ f ∈ G, f ∈ M.ker) → ∃ n, φ n = 0 ∧ f - n ∈ I := by
  obtain ⟨N, _, _, hN⟩ : ∃ N : Ideal (Pol K L), N.IsTwoSided ∧ Module.Finite K (_ ⧸ N) ∧ ∀ f, f ∈ N ↔ φ f = 0 :=
    ⟨RingHom.ker φ, inferInstance, .of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective _), fun _ => .rfl⟩
  obtain ⟨f, g, least⟩ := exists_least (K := K) N G
  refine ⟨f, g, fun I _ h => ?_⟩
  have : (N ⊔ I).IsTwoSided := ⟨fun y m => by
    obtain ⟨a, i, b, k, rfl⟩ := Submodule.mem_sup.1 m
    rw [add_mul]; exact Submodule.add_mem_sup (N.mul_mem_right _ i) (I.mul_mem_right _ k)⟩
  obtain ⟨n, hn, k, hk, rfl⟩ := Submodule.mem_sup.1 <| least (N ⊔ I) le_sup_left <| meets N _ le_sup_left G fun M s l =>
    h M s (le_sup_right.trans l) fun f z => l (Ideal.mem_sup_left ((hN f).2 z))
  exact ⟨n, (hN n).1 hn, by rwa [add_sub_cancel_left]⟩

theorem exists_cuts [CharZero K] {A B C : ArtinAllFields.OperatorCalculus.Cx K} {a : L → End A} {b : L → End B} {c : L → End C} (t : InductionComplexes.Tri a b c) {u} (pf : Sh.Perf u C) (ne : u ≠ 0)
    (bd : ∃ b, ∀ i > b, Subsingleton (C.X i)) {v : Vec A j} {θ} (hθ : ∀ q, coef v (evA K a q) = evA K θ q) (G : Submonoid (Pol K L)) :
    ∃ f ∈ G, ∀ (I : Ideal (Pol K L)) [I.IsTwoSided] (e), v.IsProj (evA K a e) → e - 1 ∈ I →
      (∀ M : GeometricPointModule K L, M.Simple → I ≤ M.ker → Purity₃.Sub ((tens M.g).cx.obj C) (fun l => (tens M.g).cx.map (c l)) M.ρ → ∃ f ∈ G, f ∈ M.ker) → Cuts b j θ I f := by
  have := (Sh.HomotopyMultiplicities.finite_homology pf.choose_spec ne j).1
  obtain ⟨f, g, H⟩ := exists_sum ((hAlg j C).comp (evA K c)) G
  refine ⟨f, g, fun I _ e pr one h q z => ?_⟩
  obtain ⟨n, hn, m⟩ := H I fun M s l k => h M s l ((sub_iff pf bd c s (by simpa)).2 fun f z => k f (hAlg_zero.2 (kills_iff.1 ((ne.isUnit.pow _).smul_eq_zero.1 (z j).choose_spec))))
  refine ⟨q * f - e * q * e * n, Ideal.Quotient.eq.1 ?_, ?_⟩
  · simp only [RingHom.map_mul, Ideal.Quotient.eq.2 one, Ideal.Quotient.eq.2 m, RingHom.map_one, one_mul, mul_one]
  rw [sub_sub_cancel]
  exact null_of_kills (hAlg_zero.1 (tri_kills t (hAlg_zero.2 (by rw [map_mul, map_mul]; exact ThetaCoefficients.bounds pr ((hθ q).trans z))) hn))

def form (c : Vec Y j) (a : L → End Y) : Pol R L →ₗ[R] R := coef c ∘ₗ (evA R a).toLinearMap

variable {B : ArtinAllFields.OperatorCalculus.Cx K} {b : L → End B} {θ : L → K} {s : U →+* K} {x : U →+* R} {E : Set (Pol U L)} {f : Pol U L} {u : R} {a : L → End Y} {c : Vec Y j}
  (h : Cuts b j θ (TwoSidedIdeal.span (mp s '' E)).asIdeal (mp s f)) (be : Betti u Y r) (un : IsUnit u) (rel : ∀ k ∈ E, mp x k ∈ ann (form c a))
include h be un rel

theorem Cuts.nil {φ : R →+* R'} (su : Surjective φ) {m : ℕ} (nil : RingHom.ker φ ^ m = ⊥) {ψ : K →+* R'} (e : ψ.comp s = φ.comp x) {a' : L → End Y'}
    (lb : Lies ψ b a') (la : Lies φ a a') {q} (z : ev φ (fun l => ψ (θ l)) q = 0) : (q * mp x f) ^ m ∈ ann (form c a) := by
  have eq (k) : ev ψ a' (mp s k) = ev φ a' (mp x k) := by rw [ev_mp, ev_mp, e]
  have up (y) : ∃ y', ev φ a' y' = ev ψ a' y := (mp_surj su (mp ψ y)).imp fun y' k => by
    simpa only [ev_mp, RingHom.id_comp] using congrArg (ev (.id R') a') k
  have lift {k} (m : k ∈ TwoSidedIdeal.span (mp s '' E)) : ∃ k' ∈ ann (form c a), ev φ a' k' = ev ψ a' k := by
    induction m using TwoSidedIdeal.span_induction with
    | mem _ m => obtain ⟨k, m, rfl⟩ := m; exact ⟨_, rel k m, (eq k).symm⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
    | add _ _ _ _ i k => obtain ⟨⟨_, i, i'⟩, _, k, k'⟩ := And.intro i k; exact ⟨_, add_mem i k, by rw [map_add, map_add, i', k']⟩
    | neg _ _ i => obtain ⟨_, i, i'⟩ := i; exact ⟨_, neg_mem i, by rw [map_neg, map_neg, i']⟩
    | left_absorb y _ _ i => obtain ⟨⟨_, i, i'⟩, y, k⟩ := And.intro i (up y); exact ⟨_, Ideal.mul_mem_left _ y i, by rw [map_mul, map_mul, i', k]⟩
    | right_absorb y _ _ i => obtain ⟨⟨_, i, i'⟩, y, k⟩ := And.intro i (up y); exact ⟨_, Ideal.mul_mem_right y _ i, by rw [map_mul, map_mul, i', k]⟩
  have this (q) : ∃ k ∈ ann (form c a), ev φ a' (q * mp x f - k) - ev φ (fun l => ψ (θ l)) q • ev φ a' (mp x f) ∈ null Y' j := by
    induction q using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ i k =>
      obtain ⟨⟨_, i, i'⟩, _, k, k'⟩ := And.intro i k
      exact ⟨_, add_mem i k, by convert add_mem i' k' using 1; simp only [add_mul, map_sub, map_add]; module⟩
    | single w t =>
      obtain ⟨k, m, n⟩ := h (.single w 1 - FreeMonoid.lift θ w • 1) (by rw [map_sub, map_smul, map_one, evalAlgHom_apply₃, ev_single]; simp)
      obtain ⟨k', m, o⟩ := lift (TwoSidedIdeal.mem_asIdeal.1 m)
      have : ψ (FreeMonoid.lift θ w) = FreeMonoid.lift (fun l => ψ (θ l)) w := FreeMonoid.hom_map_lift ψ.toMonoidHom θ w
      obtain ⟨α, β, n⟩ := n
      refine ⟨t • k', Submodule.smul_of_tower_mem _ _ m, ?_⟩
      convert Submodule.smul_mem _ (φ t) ((lb.null (j := j) _).2 ⟨(tens ψ).F.map α, (tens ψ).F.map β,
        (congrArg (tens ψ).F.map n).trans (by rw [Functor.map_add, Functor.map_comp, Functor.map_comp]; rfl)⟩) using 1
      simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, ev_smul, map_mul, ev_single, map_one, eq, o, this, smul_eq_mul]
      module
  obtain ⟨k, hk, n⟩ := this q
  rw [z, zero_smul, sub_zero, la.null] at n
  have : (q * mp x f - k) ^ m ∈ ann (form c a) := fun y y' => show coef c (evA R a _) = 0 by
    rw [map_mul (evA R a), map_mul (evA R a), map_pow]; exact kills_mem c (kills_pow be un su nil n) _ _
  rw [← Ideal.Quotient.eq_zero_iff_mem] at this hk ⊢
  rwa [map_pow, map_sub, hk, sub_zero, ← map_pow] at this

theorem Cuts.thin [IsLocalRing R] [IsArtinianRing R] {J : Ideal R} (le : J ≤ maximalIdeal R) {m : ℕ} (nil : J ^ m = ⊥) {ψ : K →+* R ⧸ J} (e : ψ.comp s = (Ideal.Quotient.mk J).comp x)
    (ov : ∀ (R' : Type) [CommRing R'] (ψ : K →+* R') (φ : R →+* R'), ψ.comp s = φ.comp x → ∃ (Y' : ArtinAllFields.OperatorCalculus.Cx R') (a' : L → End Y'), Lies ψ b a' ∧ Lies φ a a')
    (th : ∀ ψ : K →+* ResidueField R, ψ.comp s = (residue R).comp x → ∀ q, residue R (form c a q) = ev (residue R) (fun l => ψ (θ l)) q)
    {p} (pr : c.IsProj (evA R a p)) {t} (ht : ev s θ f = s t) (ut : IsUnit (x t)) : form c a (mp x (f ^ (m + 1))) - x (t ^ (m + 1)) ∈ maximalIdeal R ∧
    ∃ α β, ∀ y z, form c a (y * mp x (f ^ (m + 1)) * z) = form c a (y * α) * form c a (β * z) := by
  obtain ⟨ψ', e'⟩ : ∃ ψ : K →+* ResidueField R, ψ.comp s = (residue R).comp x :=
    ⟨(Ideal.Quotient.factor le).comp ψ, congrArg (Ideal.Quotient.factor le).comp e⟩
  have va {R' : Type} [CommRing R'] {ψ : K →+* R'} {φ : R →+* R'} (e : ψ.comp s = φ.comp x) : ev φ (fun l => ψ (θ l)) (mp x f) = φ (x t) := by
    rw [ev_mp, ← e]; exact (RingHom.congr_fun (ev_char (B := R') (s := s) (θ := θ) ψ) f).trans ((congrArg ψ ht).trans (RingHom.congr_fun e t))
  rw [map_pow]
  refine ⟨by rw [← residue_eq_zero_iff, map_sub, th _ e']; simp only [map_pow, va e', sub_self],
    rank_one _ (th _ e') (e := p) (fun y z => show coef c (evA R a _) = _ by rw [map_mul (evA R a), map_mul (evA R a)]; exact ThetaCoefficients.val_inner pr _ _) ut
      (by rw [va e']; exact (ut.map _).ne_zero) ?_ fun q z => ?_⟩
  · obtain ⟨_, _, lb, la⟩ := ov _ _ _ e
    exact h.nil be un rel Ideal.Quotient.mk_surjective (by simp [pow_succ, nil]) e lb la (by rw [map_sub, va e, ev_C]; exact sub_self _)
  · obtain ⟨_, _, lb, la⟩ := ov _ _ _ e'
    obtain ⟨k, n⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
    exact ⟨k, h.nil be un rel residue_surjective (by rwa [ker_residue]) e' lb la z⟩

end ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
