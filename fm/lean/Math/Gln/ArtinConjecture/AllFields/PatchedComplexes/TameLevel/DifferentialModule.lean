import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.KoszulTotalModule
import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.QuasiIsomorphism
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
namespace ArtinAllFields.Tm
open CategoryTheory CyclicPatchedModules
variable {R P P' ι M Q Y : Type} [CommRing R] [CommRing P] [CommRing P'] [Algebra R P] [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
  [AddCommGroup Q] [Module R Q] [Module P' Q] [AddCommGroup Y] [Module R Y] [Module.Projective R Y] {𝔟 : Ideal R}

abbrev Sm (𝔟 : Ideal R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M := 𝔟 • ⊤

theorem linearMap_apply_mem_idealSmulTop (f : M →ₗ[R] Q) {m} (h : m ∈ Sm 𝔟 M) : f m ∈ Sm 𝔟 Q := Submodule.smul_top_le_comap_smul_top 𝔟 f h

theorem lift_range (g : M →ₗ[R] Q) (f : Y →ₗ[R] Q) (h : ∀ y, ∃ m, g m = f y) : ∃ s : Y →ₗ[R] M, ∀ y, g (s y) = f y :=
  (Module.projective_lifting_property g.rangeRestrict (f.codRestrict _ h) g.surjective_rangeRestrict).imp fun _ e y =>
    congrArg Subtype.val (LinearMap.congr_fun e y)

theorem hom_mem_idealSmulTop_of_fg (fg : 𝔟.FG) {f : Y →ₗ[R] M} (h : ∀ y, f y ∈ Sm 𝔟 M) : f ∈ Sm 𝔟 _ := by
  obtain ⟨n, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have le : Sm (.span (.range b)) M ≤ LinearMap.range (∑ i, b i • .proj i : (Fin n → M) →ₗ[R] M) := Submodule.smul_le.2 fun r hr m _ => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
    exact ⟨(c · • m), by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  obtain ⟨s, e⟩ := lift_range _ f fun y => le (h y)
  rw [show f = ∑ i, b i • (LinearMap.proj i ∘ₗ s) by ext y; simp [← e]]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial

open scoped IsMulCommutative in
theorem exists_module (t : ι → Module.End R M) (h : ∀ i j, t i * t j = t j * t i) :
    ∃ _ : Module (MvPolynomial ι R) M, IsScalarTower R (MvPolynomial ι R) M ∧ ∀ i m, (.X i : MvPolynomial ι R) • m = t i m := by
  obtain ⟨ρ, e⟩ : ∃ ρ : MvPolynomial ι R →ₐ[R] Module.End R M, ∀ i, ρ (.X i) = t i := by
    have := Algebra.isMulCommutative_adjoin R (s := .range t) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
    exact ⟨(Algebra.adjoin R (.range t)).val.comp (MvPolynomial.aeval fun i => ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩
  let _ := Module.compHom M ρ.toRingHom
  exact ⟨‹_›, .of_algebraMap_smul fun r => LinearMap.congr_fun (ρ.commutes r), fun i => LinearMap.congr_fun (e i)⟩

variable (P) in
structure Tot (K : OperatorComplex R ι) (M : Type) [AddCommGroup M] [Module R M] [Module P M] where
  d : M →ₗ[P] M
  op : ι → M →ₗ[P] M
  inc : ∀ i, K.X.X i →ₗ[R] M
  pr : ∀ i, M →ₗ[R] K.X.X i
  dd : ∀ m, d (d m) = 0
  projIncl : ∀ i z, pr i (inc i z) = z
  d_inc : ∀ i z, d (inc i z) = inc (i + 1) (dif K.X i _ z)
  projDifferential₂ : ∀ i m, pr (i + 1) (d m) = dif K.X i _ (pr i m)
  op_inc : ∀ a i z, op a (inc i z) = inc i (((K.op a).f i).hom z)
  aux_operator_identity : ∀ a i m, pr i (op a m) = ((K.op a).f i).hom (pr i m)

def coneDifferential (d : M →ₗ[P] M) (t : P) : M × M →ₗ[P] M × M := (-d ∘ₗ .fst P M M).prod (t • .fst P M M + d ∘ₗ .snd P M M)

@[simp] theorem coneDifferential_apply (d : M →ₗ[P] M) (t m) : coneDifferential d t m = (-d m.1, t • m.1 + d m.2) := rfl

variable {K L : OperatorComplex R ι}

theorem cone_terms {a c} (h : OperatorComplex.IsCone a c K L) : ∃ E : ∀ i, (K.X.X (i + 1) × K.X.X i) ≃ₗ[R] L.X.X i,
    (∀ i z, dif L.X i (i + 1) (E i z) = E _ (-dif K.X _ _ z.1, ((K.op a).f _).hom z.1 - c • z.1 + dif K.X _ _ z.2)) ∧
    ∀ b i z, ((L.op b).f i).hom (E i z) = E i (((K.op b).f _).hom z.1, ((K.op b).f _).hom z.2) := by
  obtain ⟨t, f, l, (e : K.op a - c • 𝟙 _ = t), hf, hl, hd, sp⟩ := LevelRaising.cone_data (a := (a, c)) h
  have fd := f.comm
  simp only [HomologicalComplex.hom_ext_iff, HomologicalComplex.comp_f, ModuleCat.hom_ext_iff, LinearMap.ext_iff, ModuleCat.hom_comp, LinearMap.comp_apply] at hf hl hd sp fd
  choose p q s₁ s₂ s₃ s₄ s₅ using sp
  refine ⟨fun i => .ofLinear ((l i).hom.coprod (f.f i).hom) ((p i).hom.prod (q i).hom) (LinearMap.ext (s₅ i)) (LinearMap.ext fun z => by simp [s₁, s₂, s₃, s₄]),
    fun i z => ?_, by simp [hf, hl]⟩
  simp [dif, hd, fd, ← e]; abel

namespace Tot
variable (T : Tot P K M) (T' : Tot P' L Q)

theorem exists_cone {a c} {t : P} (h : ∀ m, T.op a m = (t + algebraMap R P c) • m) : ∃ (L : OperatorComplex R ι) (T' : Tot P L (M × M)), OperatorComplex.IsCone a c K L ∧
    T'.d = coneDifferential T.d t ∧ (∀ b, T'.op b = (T.op b).prodMap (T.op b)) ∧ ∀ i m, (T'.inc i (T'.pr i m)).2 = T.inc i (T.pr i m.2) := by
  have co (b) : (K.op a - c • 𝟙 _) ≫ K.op b = K.op b ≫ (K.op a - c • 𝟙 _) := by
    ext i z
    exact Function.LeftInverse.injective (T.projIncl i) (by simp [← T.op_inc, h])
  obtain ⟨L, cone⟩ : ∃ L, OperatorComplex.IsCone a c K L := ⟨⟨_, fun b => CochainComplex.mappingCone.map _ _ _ _ (co b)⟩, co, .refl _, by simp⟩
  obtain ⟨E, d, op⟩ := cone_terms cone
  replace h (m) : t • m = T.op a m - c • m := by simp [h, add_smul]
  exact ⟨L, ⟨coneDifferential T.d t, fun b => (T.op b).prodMap (T.op b), fun i => (T.inc _).prodMap (T.inc _) ∘ₗ (E i).symm.toLinearMap,
    fun i => (E i).toLinearMap ∘ₗ (T.pr _).prodMap (T.pr _), by simp [T.dd], by simp [T.projIncl],
    fun i => (E i).surjective.forall.2 (by simp [d, h, T.d_inc, T.op_inc]), by simp [d, h, T.projDifferential₂, T.aux_operator_identity],
    fun b i => (E i).surjective.forall.2 (by simp [op, T.op_inc]), by simp [op, T.aux_operator_identity]⟩, cone, rfl, fun _ => rfl, by simp⟩

def ent (f : M →ₗ[R] Q) : Mat K.X L.X := fun i j => T'.pr j ∘ₗ f ∘ₗ T.inc i

variable [Module.Projective R M] [fg : Fact 𝔟.FG]

include T in
theorem projective (i) : Module.Projective R (K.X.X i) := .of_split (T.inc i) (T.pr i) (LinearMap.ext (T.projIncl i))

variable {T T'} in
theorem isChainMapMod_entry {f : M →ₗ[R] Q} (h : ∀ m, f (T.d m) - T'.d (f m) ∈ Sm 𝔟 Q) : IsChainMapMod 𝔟 0 (T.ent T' f) := .of_entry fun i j e => by
  obtain rfl : i = j := by omega
  have := T.projective i
  exact hom_mem_idealSmulTop_of_fg fg.1 fun z => by simpa [ent, T.d_inc, T'.projDifferential₂] using linearMap_apply_mem_idealSmulTop (T'.pr (i + 1)) (h (T.inc i z))

theorem null {g : Mat K.X L.X} (h : M →ₗ[R] Q) (k : ∀ i z, g i i z - T'.pr i (T'.d (h (T.inc i z)) + h (T.d (T.inc i z))) ∈ Sm 𝔟 _) : Null 𝔟 0 g := by
  intro i j e
  obtain rfl : i = j := by omega
  have := T.projective i
  have d {j} (e : j + 1 = i) (m) : dif L.X j i (T'.pr j m) = T'.pr i (T'.d m) := by subst e; rw [T'.projDifferential₂]
  exact ⟨T.ent T' h _ _, T.ent T' h _ _, hom_mem_idealSmulTop_of_fg fg.1 fun z => by simpa [ent, T.d_inc, d, sub_sub] using k i z⟩

end ArtinAllFields.Tm.Tot
