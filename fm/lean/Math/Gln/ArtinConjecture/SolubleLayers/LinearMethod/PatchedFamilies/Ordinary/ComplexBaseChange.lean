import Mathlib
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
open CategoryTheory HomologicalComplex Polynomial
variable {Λ K M M' N : Type} [CommRing Λ] [CommRing K] {σ : Λ →+* K} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module K M']
  [AddCommGroup N] [Module K N]

def Free (q : M →ₛₗ[σ] M') : Prop := ∃ (ι : Type) (b : Module.Basis ι Λ M) (b' : Module.Basis ι K M'), ∀ x i, b'.repr (q x) i = σ (b.repr x i)

namespace Free
variable {q : M →ₛₗ[σ] M'} (h : Free q)
include h
theorem bases : ∃ (ι : Type) (b : Module.Basis ι Λ M) (b' : Module.Basis ι K M'), ∀ i, q (b i) = b' i := by
  classical
  obtain ⟨ι, b, b', e⟩ := h
  exact ⟨ι, b, b', fun i => b'.ext_elem fun j => by simp [e, Finsupp.single_apply]⟩

theorem ext {f g : M' →ₗ[K] N} (e : ∀ x, f (q x) = g (q x)) : f = g := let ⟨_, _, b, k⟩ := h.bases; b.ext fun i => k i ▸ e _

theorem lift (g : M →ₛₗ[σ] N) : ∃ f : M' →ₗ[K] N, ∀ x, f (q x) = g x := by
  obtain ⟨ι, b, b', e⟩ := h.bases
  exact ⟨b'.constr K (g ∘ b), LinearMap.congr_fun (b.ext (f₁ := (b'.constr K (g ∘ b)).comp q) (by simp [e]))⟩
end Free

abbrev ModuleCochainComplex₃ (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℕ
variable {X Y Z : ModuleCochainComplex₃ Λ} {X' Y' Z' : ModuleCochainComplex₃ K}

variable (σ X X') in
structure Ov where
  q : ∀ k, X.X k →ₛₗ[σ] X'.X k
  d' : ∀ k x, X'.d k (k + 1) (q k x) = q _ (X.d k (k + 1) x)

theorem Ov.d (a : Ov σ X X') (i j x) : X'.d i j (a.q i x) = a.q j (X.d i j x) := by
  by_cases h : i + 1 = j
  · subst h; exact a.d' i x
  · simp [X.shape i j h, X'.shape i j h]

variable {a : Ov σ X X'} {b : Ov σ Y Y'} {c : Ov σ Z Z'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

variable (a b f f') in
def Rel : Prop := ∀ k x, f'.f k (a.q k x) = b.q k (f.f k x)

theorem Rel.id : Rel a a (𝟙 _) (𝟙 _) := fun _ _ => rfl
theorem Rel.comp {g g'} (h : Rel a b f f') (e : Rel b c g g') : Rel a c (f ≫ g) (f' ≫ g') := fun k x => (congrArg (g'.f k) (h k x)).trans (e k _)

theorem exists_rel (fr : ∀ k, Free (a.q k)) (b : Ov σ Y Y') (f : X ⟶ Y) : ∃ f', Rel a b f f' := by
  choose F e using fun k => (fr k).lift ((b.q k).comp (f.f k).hom)
  refine ⟨⟨fun k => ModuleCat.ofHom (F k), fun i j _ => ModuleCat.hom_ext ((fr i).ext fun x => ?_)⟩, e⟩
  change Y'.d i j (F i _) = F j (X'.d i j _)
  rw [a.d, e, e]
  exact (b.d ..).trans (congrArg _ congr($(f.comm i j) x))

abbrev H (f' : X' ⟶ Y') (k : ℕ) : X'.homology k →ₗ[K] Y'.homology k := (homologyMap f' k).hom
theorem H_comp (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (k x) : H (f' ≫ g') k x = H g' k (H f' k x) := by simp [H, homologyMap_comp]
theorem H_id (k x) : H (𝟙 X') k x = x := by simp [H]

theorem Rel.homology (fr : ∀ k, Free (a.q k)) (hf : Rel a b f f') (hg : Rel a b g g') (h : Homotopy f g) (k x) : H f' k x = H g' k x := by
  choose F e using fun i j => (fr i).lift ((b.q j).comp (h.hom i j).hom)
  suffices Homotopy f' g' by rw [H, this.homologyMap_eq]
  refine ⟨fun i j => ModuleCat.ofHom (F i j), fun i j n => ModuleCat.hom_ext ((fr i).ext fun x => ?_), fun i => ModuleCat.hom_ext ((fr i).ext fun x => ?_)⟩
  · exact (e ..).trans (by simp [h.zero i j n])
  change f'.f i _ = F _ _ (X'.d _ _ _) + Y'.d _ _ (F _ _ _) + g'.f i _
  rw [hf, hg, a.d, e, e, h.comm i, LinearMap.comp_apply, LinearMap.comp_apply, b.d, ← map_add, ← map_add]; rfl

variable (X') in
def cls (k : ℕ) : Submodule K (X'.X k × X'.homology k) := LinearMap.range ((X'.iCycles k).hom.prod (X'.homologyπ k).hom)

theorem exists_cls {k} {x : X'.X k} (h : X'.d k (k + 1) x = 0) : ∃ ξ, (x, ξ) ∈ cls X' k :=
  ⟨_, X'.cyclesMk x (k + 1) (by simp) h, Prod.ext (X'.i_cyclesMk x (k + 1) (by simp) h) rfl⟩

theorem exists_cocycle {k} (ξ) : ∃ x, (x, ξ) ∈ cls X' k :=
  let ⟨z, e⟩ := (ModuleCat.epi_iff_surjective (X'.homologyπ k)).1 inferInstance ξ; ⟨_, z, Prod.ext rfl e⟩

theorem cls_map {k x ξ} (h : (x, ξ) ∈ cls X' k) (f' : X' ⟶ Y') : (f'.f k x, H f' k ξ) ∈ cls Y' k := by
  obtain ⟨z, ⟨⟩⟩ := h
  exact ⟨cyclesMap f' k z, Prod.ext congr($(cyclesMap_i f' k) z) congr($((homologyπ_naturality f' k).symm) z)⟩

theorem cls_zero {k x ξ} (h : (x, ξ) ∈ cls X' (k + 1)) : ξ = 0 ↔ ∃ y, x = X'.d k (k + 1) y := by
  obtain ⟨z, ⟨⟩⟩ := h
  have ex := (ShortComplex.exact_of_g_is_cokernel ⟨_, _, X'.toCycles_comp_homologyπ k (k + 1)⟩ (X'.homologyIsCokernel k (k + 1) (by simp))).moduleCat_range_eq_ker
  refine (SetLike.ext_iff.1 ex z).symm.trans (exists_congr fun y => ?_)
  rw [← X'.toCycles_i, eq_comm]
  exact ((ModuleCat.mono_iff_injective (X'.iCycles (k + 1))).1 inferInstance).eq_iff.symm

theorem cls_aeval {k x ξ} (h : (x, ξ) ∈ cls X' k) (t : X' ⟶ X') (P : K[X]) : (aeval (t.f k).hom P x, aeval (H t k) P ξ) ∈ cls X' k := by
  induction P using Polynomial.induction_on generalizing x ξ with
  | C a => simpa using Submodule.smul_mem _ a h
  | add P Q a b => simpa using add_mem (a h) (b h)
  | monomial n a ih => simpa [pow_succ] using ih (cls_map h t)

theorem map_gen {S : Module.End K M'} {T : Module.End K N} (I : M' →ₗ[K] N) (e : ∀ x, I (S x) = T (I x)) {a x} (h : x ∈ S.maxGenEigenspace a) :
    I x ∈ T.maxGenEigenspace a := by
  rw [Module.End.mem_maxGenEigenspace] at h ⊢
  refine h.imp fun n z => ?_
  simpa [z] using LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (f := I) (g := S - a • 1) (g₂ := T - a • 1) (by ext; simp [e]) n) x

section
variable {K : Type} [NormedField K] {σ : Λ →+* K} {X' : ModuleCochainComplex₃ K} {a : Ov σ X X'} (k : ℕ)

theorem finite_homology [Module.Finite K (X'.X k)] : Module.Finite K (X'.homology k) :=
  have := Module.Finite.of_injective _ ((ModuleCat.mono_iff_injective (X'.iCycles k)).1 inferInstance)
  .of_surjective _ ((ModuleCat.epi_iff_surjective (X'.homologyπ k)).1 inferInstance)

variable [IsUltrametricDist K] [Module.Finite Λ (X.X k)] (int : ∀ s, ‖σ s‖ ≤ 1) (fr : ∀ k, Free (a.q k))
include int fr

theorem eigen_le {t t'} (h : Rel a a t t') {z : K} {ξ} (ne : ξ ≠ 0) (e : H t' k ξ = z • ξ) : ‖z‖ ≤ 1 := by
  obtain ⟨P, mo, ch⟩ := LinearMap.exists_monic_and_aeval_eq_zero Λ (t.f k).hom
  have nat (P : Λ[X]) (x) : aeval (t'.f k).hom (P.map σ) (a.q k x) = a.q k (aeval (t.f k).hom P x) := by
    induction P using Polynomial.induction_on generalizing x with
    | C a => simp
    | add P Q a b => simp [a, b]
    | monomial n a ih => simpa [pow_succ, h k x] using ih (t.f k x)
  obtain ⟨x, m⟩ := exists_cocycle ξ
  obtain ⟨y, m⟩ := cls_aeval m t' (P.map σ)
  rw [(fr k).ext (f := aeval (t'.f k).hom (P.map σ)) (g := 0) (by simp [nat, ch]),
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, ne⟩] at m
  obtain rfl : y = 0 := (ModuleCat.mono_iff_injective (X'.iCycles k)).1 inferInstance (by simpa using congrArg Prod.fst m)
  have rt : P.eval₂ σ z = 0 := by simpa [ne, Polynomial.eval_map] using congrArg Prod.snd m.symm
  exact (Valuation.integer.integers (NormedField.valuation (K := K))).mem_of_integral
    ⟨P.map (σ.codRestrict (NormedField.valuation (K := K)).integer int), mo.map _, by rwa [eval₂_map]⟩

theorem units_top [IsAlgClosed K] [Module.Finite K (X'.X k)] (u : HomotopyEquiv X X) {u'} (h : Rel a a u.hom u') :
    ⨆ z : {z : K // ‖z‖ = 1}, Module.End.maxGenEigenspace (H u' k) z.1 = ⊤ := by
  have := finite_homology (X' := X') k
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (H u' k)]
  refine iSup_le fun z => (eq_or_ne (Module.End.maxGenEigenspace (H u' k) z) ⊥).elim (fun e => e.trans_le bot_le) fun ne => le_iSup_of_le ⟨z, ?_⟩ le_rfl
  obtain ⟨ξ, ev⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (Module.End.HasUnifEigenvalue.lt zero_lt_one ne)
  obtain ⟨v, hv⟩ := exists_rel fr a u.inv
  have e := (h.comp hv).homology fr .id u.homotopyHomInvId k ξ
  rw [H_comp, H_id, ev.apply_eq_smul, map_smul] at e
  have z0 := left_ne_zero_of_smul (e.trans_ne ev.2)
  refine (eigen_le k int fr h ev.2 ev.apply_eq_smul).antisymm ((inv_le_one₀ (norm_pos_iff.2 z0)).1 ?_)
  simpa using eigen_le k int fr hv ev.2 ((eq_inv_smul_iff₀ z0).2 e)
end

end ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
