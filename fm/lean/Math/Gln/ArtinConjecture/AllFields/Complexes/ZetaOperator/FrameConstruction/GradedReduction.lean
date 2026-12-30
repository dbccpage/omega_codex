import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedSplitting
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch CyclicPatchedModules CategoryTheory
variable {A R R' M N P M' N' : Type} [CommRing A] [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N'] [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] [DifferentialGrading M'] [DifferentialGrading N'] {𝔟 𝔟' : Ideal A} {φ : A →+* R} {φ' : A →+* R'}
  {X Y Z : CyclicPatchedModules.Cx A} {n k e : ℤ}

variable (𝔟 φ X M) in
structure Red where
  ρ : ∀ i, X.X i →ₛₗ[φ] M
  dg : IsDifferentialGraded R M
  fg : 𝔟.FG
  proj : ∀ i, Module.Projective A (X.X i)
  mem : ∀ i x, ρ i x ∈ DifferentialGrading.X (-i)
  surj : ∀ i, ∀ y ∈ DifferentialGrading.X (-i), ∃ x, ρ i x = y
  ker : ∀ i x, ρ i x = 0 → x ∈ 𝔟 • (⊤ : Submodule A (X.X i))
  dif : ∀ i j, i + 1 = j → ∀ x, ρ j (dif X i j x) = (i.negOnePow : ℤ) • d (ρ i x)

def Rep (a : Red M 𝔟 φ X) (b : Red N 𝔟 φ Y) (n : ℤ) (F : CyclicPatchedModules.Mat X Y) (f : M → N) : Prop := ∀ i j, i + n = j → ∀ x, b.ρ j (F i j x) = f (a.ρ i x)

namespace Red
variable (a : Red M 𝔟 φ X) (b : Red N 𝔟 φ Y)

theorem exists_lift (f : M →ₗ[R] N) (i j) : ∃ F : X.X i →ₗ[A] Y.X j, ∀ x, b.ρ j (F x) = b.dg.part (-j) (f (a.ρ i x)) := by
  let := Module.compHom N φ
  have := a.proj i
  let g : Y.X j →ₗ[A] N := ⟨(b.ρ j).1, (b.ρ j).2⟩
  let k := (b.dg.part (-j) ∘ₗ f).comp (a.ρ i)
  obtain ⟨F, h⟩ := Module.projective_lifting_property g.rangeRestrict
    ((⟨k.1, k.2⟩ : X.X i →ₗ[A] N).codRestrict _ fun x => b.surj j _ (b.dg.part_mem _ _)) g.surjective_rangeRestrict
  exact ⟨F, fun x => congr(($h x).1)⟩

theorem exists_rep {f : M →ₗ[R] N} (hf : Deg e f) (n : ℤ) (h : e + n = 0 := by omega) : ∃ F, Rep a b n F f := by
  choose F hF using a.exists_lift b f
  exact ⟨F, fun i j k x => (hF i j x).trans (b.dg.part_self (by convert hf (a.mem i x) using 2; omega))⟩

include a in
theorem small {i j} (F : X.X i →ₗ[A] Y.X j) (h : ∀ x, b.ρ j (F x) = 0) : F ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j)) := by
  obtain ⟨s, hs⟩ := a.fg
  have := a.proj i
  let g : (A → Y.X j) →ₗ[A] Y.X j := ∑ c ∈ s, c • .proj c
  have le : 𝔟 • ⊤ ≤ LinearMap.range g := by
    rw [← hs, Submodule.span_smul_eq]
    exact Submodule.set_smul_le _ _ _ fun c y m _ => ⟨Pi.single c y, by simp [g, Pi.single_apply, Finset.mem_coe.1 m]⟩
  obtain ⟨G, hG⟩ := Module.projective_lifting_property g.rangeRestrict (F.codRestrict _ fun x => le (b.ker _ _ (h x))) g.surjective_rangeRestrict
  have : F = ∑ c ∈ s, c • (LinearMap.proj c ∘ₗ G) := LinearMap.ext fun x => by
    rw [← show g (G x) = F x from congr(($hG x).1)]; simp [g]
  rw [this]
  exact sum_mem fun c m => Submodule.smul_mem_smul (hs.le (Ideal.subset_span m)) trivial

theorem null {F : CyclicPatchedModules.Mat X Y} (h : ∀ i j, i + n = j → ∃ f g : M → N, Sim R f g ∧ ∀ x, b.ρ j (F i j x) = f (a.ρ i x) - g (a.ρ i x)) : Null 𝔟 n F := by
  intro i j k
  obtain ⟨f, g, ⟨H, hH⟩, h⟩ := h i j k
  choose G hG using a.exists_lift b H
  refine ⟨((j - 1).negOnePow : ℤ) • G _ _, (i.negOnePow : ℤ) • G _ _, a.small b _ fun x => ?_⟩
  have := b.dg.part_self (b.mem j (F i j x))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_zsmul, hG, b.dif (j - 1) j (by omega), a.dif _ _ rfl, smul_smul,
    Int.units_coe_mul_self, one_smul, b.dg.d_part, show -(j - 1) - 1 = -j by omega]
  rw [← this, h, hH, map_add]; abel
end Red

namespace Rep
variable {a : Red M 𝔟 φ X} {b : Red N 𝔟 φ Y} {c : Red P 𝔟 φ Z} {F F' : CyclicPatchedModules.Mat X Y} {G : CyclicPatchedModules.Mat Y Z} {f f' : M → N} {g : N → P} {u v : X ⟶ Y}

theorem mat_iff : Rep a b 0 (mat u) f ↔ ∀ i x, b.ρ i ((u.f i).hom x) = f (a.ρ i x) := by simp [Rep]

theorem comp (hg : Rep b c k G g) (hf : Rep a b n F f) : Rep a c (n + k) (G ∘[n] F) fun x => g (f x) :=
  fun i j h x => (hg _ j (by omega) _).trans (congrArg g (hf i _ rfl x))

theorem cast (h : Rep a b n F f) (k : ℤ) (e : n = k := by omega) : Rep a b k F f := e ▸ h
theorem congr (h : Rep a b n F f) (e : ∀ x, f x = f' x) : Rep a b n F f' := funext e ▸ h

theorem sub (h : Rep a b n F f) (h' : Rep a b n F' f') : Rep a b n (F - F') fun x => f x - f' x := fun i j e x => by simp [h i j e, h' i j e]
theorem zsmul (h : Rep a b n F f) (k : ℤ) : Rep a b n (k • F) fun x => k • f x := fun i j e x => (map_zsmul (b.ρ j) k _).trans (congrArg _ (h i j e x))
theorem smul (h : Rep a b n F f) (k : A) : Rep a b n (k • F) fun x => φ k • f x := fun i j e x => by simp [h i j e]
theorem sum {ι : Type} (s : Finset ι) {F : ι → CyclicPatchedModules.Mat X Y} {f : ι → M → N} (h : ∀ k, Rep a b n (F k) (f k)) :
    Rep a b n (∑ k ∈ s, F k) fun x => ∑ k ∈ s, f k x := fun i j e x => by simp [h _ i j e]

theorem id (a : Red M 𝔟 φ X) : Rep a a 0 (mat (𝟙 X)) fun x => x := mat_iff.2 fun _ _ => rfl
theorem seq {w : Y ⟶ Z} (hf : Rep a b 0 (mat u) f) (hg : Rep b c 0 (mat w) g) : Rep a c 0 (mat (u ≫ w)) fun x => g (f x) :=
  mat_iff.2 fun i x => (mat_iff.1 hg i _).trans (congrArg g (mat_iff.1 hf i x))
theorem hsmul (h : Rep a b 0 (mat u) f) (k : A) : Rep a b 0 (mat (k • u)) fun x => φ k • f x := mat_iff.2 fun i x => by simp [mat_iff.1 h]
theorem hsub (h : Rep a b 0 (mat u) f) (h' : Rep a b 0 (mat v) f') : Rep a b 0 (mat (u - v)) fun x => f x - f' x :=
  mat_iff.2 fun i x => by simp [mat_iff.1 h, mat_iff.1 h']

theorem word {r : ℕ} {κ : Cap r → CyclicPatchedModules.Mat X X} {cap : Cap r → Module.End R M} (h : ∀ c, Rep a a (capDeg c) (κ c) (cap c)) :
    ∀ η, Rep a a (CyclicPatchedModules.deg η) (CyclicPatchedModules.word κ η) (η.map cap).prod
  | [] => id a
  | c :: η => ((h c).comp (word h η)).cast _ (add_comm _ _)

theorem isChainMap_of_rep {f : M →ₗ[R] N} (h : Rep a b n F f) (hf : IsHom e f) : IsChainMapMod 𝔟 n F := fun i j k => a.small b _ fun x => by
  change b.ρ j (F _ j (CyclicPatchedModules.dif X i (i + 1) x) - (n.negOnePow : ℤ) • CyclicPatchedModules.dif Y _ j (F i (i + n) x)) = 0
  rw [map_sub, map_zsmul, h _ j (by omega), a.dif _ _ rfl, b.dif _ _ k, h _ _ rfl, hf.comm, map_zsmul, smul_smul, Int.negOnePow_add, Units.val_mul,
    mul_left_comm, Int.units_coe_mul_self, mul_one, sub_self]

theorem null (h : Rep a b n F f) (h' : Rep a b k F' f') (s : Sim R f f') (e₁ : n = e := by omega) (e₂ : k = e := by omega) : Null 𝔟 e (F - F') :=
  a.null b fun i j k => ⟨f, f', s, (h.cast e).sub (h'.cast e) i j k⟩

theorem null₀ (h : Rep a b n F f) (s : Sim R f fun _ => 0) (e₁ : n = e := by omega) : Null 𝔟 e F :=
  a.null b fun i j k => ⟨f, _, s, by simpa using h.cast e e₁ i j k⟩

theorem inter {u : X ⟶ X} {v : Y ⟶ Y} {x y} (h : Rep a b n F f) (hu : Rep a a 0 (mat u) x) (hv : Rep b b 0 (mat v) y)
    (s : Sim R (fun z => f (x z)) fun z => y (f z)) : CyclicPatchedModules.Inter 𝔟 n F u v := (h.comp hu).null (hv.comp h) s

theorem null_sum {ι : Type} {s : ℤ → Finset ι} {G : ι → CyclicPatchedModules.Mat X Y} {g : ι → M → N} (h : Rep a b 0 F f) (hg : ∀ k, Rep a b 0 (G k) (g k))
    (H : ∀ i, ∃ t : M → N, Sim R f t ∧ ∀ x ∈ DifferentialGrading.X (-i), t x = ∑ k ∈ s i, g k x) : Null 𝔟 0 (F - fun i => ∑ k ∈ s i, G k i) :=
  a.null b fun i j e => let ⟨t, s, k⟩ := H i; ⟨f, t, s, fun x => by simp [h i j e, hg _ i j e, k _ (a.mem i x)]⟩
end Rep

def Over (a : Red M 𝔟 φ X) (a' : Red M' 𝔟' φ' X) (f : M → M') : Prop := ∀ i x, a'.ρ i x = f (a.ρ i x)

theorem Rep.push {a : Red M 𝔟 φ X} {b : Red N 𝔟 φ Y} {a' : Red M' 𝔟' φ' X} {b' : Red N' 𝔟' φ' Y} {F f f' x y} (h : Rep a b n F f)
    (ha : Over a a' x) (hb : Over b b' y) (e : ∀ z, f' (x z) = y (f z)) : Rep a' b' n F f' := fun i j k z => by rw [hb, ha, e, h i j k]

section
variable {U V T : Type} [AddCommGroup U] [Module A U] [DifferentialGrading U] [AddCommGroup V] [Module A V] [DifferentialGrading V] [AddCommGroup T] [Module A T] [DifferentialGrading T]
  (a : Red U ⊥ (.id A) X) (b : Red V ⊥ (.id A) Y) (c : Red T ⊥ (.id A) Z)

theorem exists_self (h : IsDifferentialGraded A U) [Module.Projective A U] :
    ∃ a : Red U ⊥ (.id A) h.cx, ∀ f : Module.End A U, IsHom 0 f → Rep a a 0 (mat (h.toHom h f)) f := by
  have sq (i : ℤ) (x : U) : (i.negOnePow : ℤ) • (i.negOnePow : ℤ) • x = x := by rw [smul_smul, Int.units_coe_mul_self, one_smul]
  refine ⟨⟨fun i => ((i / 2).negOnePow : ℤ) • h.val i, h, Submodule.fg_bot, fun i => ?_, fun i x => zsmul_mem (h.val_mem x) _,
    fun i y m => ⟨⟨_, (DifferentialGrading.X (-i)).zsmul_mem m _⟩, sq _ y⟩, fun i x e => ?_, fun i j e x => ?_⟩, fun f hf => Rep.mat_iff.2 fun i x => ?_⟩
  · exact .of_split (h.val i) ((h.part (-i)).codRestrict (h.term i) (h.part_mem _)) (LinearMap.ext fun x => Subtype.ext (h.part_self x.2))
  · rw [show x = 0 from h.val_injective (by rw [← sq (i / 2) (h.val i x), ← LinearMap.smul_apply, e]; simp)]
    exact zero_mem _
  · simp only [LinearMap.smul_apply, CyclicPatchedModules.dif, h.val_d e, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [(Int.negOnePow_eq_iff (j / 2) (i + i / 2)).2 (Int.even_iff.2 (by omega))]
  · simp only [LinearMap.smul_apply, h.val_toHom h hf, map_zsmul]

theorem Red.inj (i) : Function.Injective (a.ρ i) := (injective_iff_map_eq_zero _).2 fun x h => by simpa using a.ker i x h

theorem Red.exists_over {f : U →ₛₗ[φ] M} (hf : IsHom 0 f) (q : IsQuo 𝔟 f) (dg : IsDifferentialGraded R M) (fg : 𝔟.FG) : ∃ a' : Red M 𝔟 φ X, Over a a' f := by
  refine ⟨⟨fun i => f.comp (a.ρ i), dg, fg, a.proj, fun i x => by simpa using hf.deg (a.mem i x), fun i y m => ?_, fun i x e => ?_,
    fun i j e x => by simp only [LinearMap.comp_apply, a.dif i j e, map_zsmul, hf.comm]⟩, fun _ _ => rfl⟩
  · obtain ⟨z, rfl⟩ := q.surj y
    obtain ⟨x, e⟩ := a.surj i _ (a.dg.part_mem _ z)
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, e, ← dg.part_self m]
    refine a.dg.induct (p := fun z => f (a.dg.part _ z) = dg.part _ (f z)) (fun n z m => ?_) (by simp +contextual) z
    rw [a.dg.part_apply _ m, dg.part_apply _ (hf.deg m), add_zero, apply_ite f, map_zero]
  · let r : U →ₗ[A] X.X i := (LinearEquiv.ofInjective _ (a.inj i)).symm.toLinearMap ∘ₗ (a.dg.part (-i)).codRestrict _ fun z => a.surj i _ (a.dg.part_mem _ z)
    rw [← show r (a.ρ i x) = x from a.inj i (by simp [r]; exact a.dg.part_self (a.mem i x))]
    exact Submodule.smul_top_le_comap_smul_top 𝔟 r (q.ker _ e)

theorem Red.exists_hom (f : U →ₗ[A] V) : ∃ u : X ⟶ Y, IsHom 0 f → Rep a b 0 (mat u) f := by
  by_cases hf : IsHom 0 f
  swap; exact ⟨0, (absurd · hf)⟩
  obtain ⟨F, h⟩ := a.exists_rep b hf.deg 0
  refine ⟨⟨fun i => ModuleCat.ofHom (F i i), fun i j e => ModuleCat.hom_ext (LinearMap.ext fun x => b.inj j ?_)⟩, fun _ => Rep.mat_iff.2 fun i => h i i (add_zero _)⟩
  change b.ρ j (CyclicPatchedModules.dif Y i j (F i i x)) = b.ρ j (F j j (CyclicPatchedModules.dif X i j x))
  rw [b.dif i j e, h i i (add_zero _), h j j (add_zero _), a.dif i j e, map_zsmul, hf.comm]

variable {a b c}
theorem Rep.ext {u v : X ⟶ Y} {f g} (h : Rep a b 0 (mat u) f) (k : Rep a b 0 (mat v) g) (e : ∀ x, f x = g x) : u = v := by
  ext i x
  exact b.inj i ((mat_iff.1 h i x).trans ((e _).trans (mat_iff.1 k i x).symm))

theorem Rep.isSplit [Module.Projective A T] {u : X ⟶ Y} {v : Y ⟶ Z} {f : U →ₗ[A] V} {g : V →ₗ[A] T} (h : Rep a b 0 (mat u) f) (k : Rep b c 0 (mat v) g)
    (hf : Deg 0 f) (hg : Deg 0 g) (inj : Function.Injective f) (ex : Function.Exact f g) (su : Function.Surjective g) : IsSplit u v := by
  obtain ⟨r, s, dr, ds, e₁, e₂, e₃⟩ := exists_split a.dg b.dg c.dg hf hg inj ex su
  obtain ⟨r', hr⟩ := b.exists_rep a dr 0
  obtain ⟨s', hs⟩ := c.exists_rep b ds 0
  refine ⟨(h.seq k).ext (g := fun _ => 0) (mat_iff.2 (by simp)) ex.apply_apply_eq_zero, fun i => ⟨ModuleCat.ofHom (r' i i), ModuleCat.ofHom (s' i i),
    ModuleCat.hom_ext (LinearMap.ext fun x => a.inj i ?_), ModuleCat.hom_ext (LinearMap.ext fun x => c.inj i ?_),
    ModuleCat.hom_ext (LinearMap.ext fun x => b.inj i ?_)⟩⟩ <;>
  simp [hr i i (add_zero _), hs i i (add_zero _), mat_iff.1 h, mat_iff.1 k, e₁, e₂, e₃]

theorem isDeriv {q : ℕ} {L : Type} [AddCommGroup L] [Module (Cyc R q) L] [DifferentialGrading L] {red : L → M} (hr : IsRed R q red)
    (div : ∀ y : L, per R q 0 • y = 0 → red y = 0) {Δ : A →+* Cyc R q} {F : U →ₛₗ[Δ] L} (hF : IsHom 0 F) {a' : Red M 𝔟 φ X}
    (ov : Over a a' fun x => red (F x)) (ke : ∀ x ∈ 𝔟, φ x = 0) {D : Derivation ℤ A (A ⧸ 𝔟)}
    (hD : ∀ x y, D x = Ideal.Quotient.mk 𝔟 y → ∃ t, Δ x = algebraMap R _ (φ x) + per R q 0 * t ∧ Cyc.aug R q t = φ y)
    {κ cap} (bo : IsIteratedBockstein R q red 1 cap) (rep : Rep a' a' 1 κ cap) : IsDeriv D κ := by
  obtain ⟨σ, dσ, s0, s1, hσ⟩ := bo
  let π : L →+ M := .mk' red hr.add
  have rs : ∀ x y, red (x - y) = red x - red y := π.map_sub
  have rz : ∀ (k : ℤ) x, red (k • x) = k • red x := map_zsmul π
  let C (i) (x y : X.X i) : Prop := ∃ l, F (a.ρ i x) = σ 0 (a'.ρ i x) + per R q 0 • l ∧ a'.ρ i y = red l
  have ex (i x) : ∃ y, C i x y := by
    obtain ⟨l, e⟩ := hr.ker (F (a.ρ i x) - σ 0 (a'.ρ i x)) (by rw [rs, sub_eq_zero]; exact ((congrFun s0 _).trans (ov i x)).symm)
    obtain ⟨y, k⟩ := a'.surj i (red (hr.up.part (-i) l)) (by simpa using hr.hom.deg (hr.up.part_mem (-i) l))
    refine ⟨y, _, ?_, k⟩
    rw [← map_smul, ← e, hr.up.part_self (sub_mem (by simpa using hF.deg (a.mem i x)) (by simpa using dσ 0 (a'.mem i x))), add_sub_cancel]
  have eq (i) (y z : X.X i) : Submodule.Quotient.mk (p := 𝔟 • (⊤ : Submodule A (X.X i))) y = Submodule.Quotient.mk z ↔ a'.ρ i y = a'.ρ i z := by
    rw [Submodule.Quotient.eq, ← sub_eq_zero, ← map_sub]
    exact ⟨fun m => (Submodule.smul_le (P := LinearMap.ker (a'.ρ i))).2 (fun r m x _ => by simp [ke r m]) m, a'.ker _ _⟩
  choose c l hl hc using ex
  have un (i x y) : C i x y → Submodule.Quotient.mk (p := 𝔟 • (⊤ : Submodule A (X.X i))) (c i x) = Submodule.Quotient.mk y := fun ⟨k, h, e⟩ => by
    rw [eq, hc, e, ← sub_eq_zero, ← rs]
    exact div _ (by rw [smul_sub, sub_eq_zero]; exact add_left_cancel ((hl i x).symm.trans h))
  refine ⟨fun i => .mk' (fun x => Submodule.Quotient.mk (c i x)) fun x y => un i _ (c i x + c i y) ⟨l i x + l i y, ?_, by simp [hc, hr.add]⟩,
    fun i s t x h => un i _ (s • c i x + t • x) ?_, fun i j x y e h => un _ _ _ ?_⟩
  · simp only [map_add, hl, smul_add]; abel
  · obtain ⟨z, h, k⟩ := hD s t h
    refine ⟨algebraMap R (Cyc R q) (φ s) • l i x + z • F (a.ρ i x), ?_, ?_⟩
    · simp only [map_smulₛₗ, RingHom.id_apply, hl, h]; module
    · simp only [map_add, map_smulₛₗ, hc, hr.add, hr.smul, k, ov i x, AlgHom.commutes, Algebra.algebraMap_self_apply]
  · have k : d (σ 0 (a'.ρ i x)) - σ 0 (d (a'.ρ i x)) = (i.negOnePow : ℤ) • per R q 0 • σ 1 (a'.ρ i x) := by
      have m := a'.mem i x
      rcases lt_or_ge (-i) 0 with ne | po
      · rw [a'.dg.neg _ ne, AddSubgroup.mem_bot] at m; simp [m]
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le po
        rw [← Int.negOnePow_neg, hn, Int.coe_negOnePow_natCast]; exact hσ 0 n _ (hn ▸ m)
    refine ⟨(i.negOnePow : ℤ) • d (l i x) + σ 1 (a'.ρ i x), ?_, ?_⟩
    · rw [a.dif i j e, a'.dif i j e, map_zsmul, map_zsmul, ← hF.comm, hl, map_add, hr.up.d_smul, eq_add_of_sub_eq k]
      rcases Int.units_eq_one_or i.negOnePow with s | s <;> rw [s] <;> push_cast <;> module
    · rw [map_add, a'.dif i j e, rep i j e, hr.add, rz, ← hr.hom.comm, ← hc, (eq i _ _).1 h, ← s1]; rfl
end

end ArtinAllFields.Zeta.FrameConstruction
