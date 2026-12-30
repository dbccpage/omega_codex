import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Operators
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory IsLocalRing ArtinSoluble.CA ArtinAllFields.OperatorCalculus HomologicalComplex
variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y P : CyclicPatchedModules.Cx A} {I : Ideal A} {π : Y ⟶ P}

variable (I π) in
def eigs : Submonoid (End Y × A) where
  carrier := {m | ∀ i, RieszCalculus.HasRankModIdealHomotopy I 0 (m.1 ≫ π - m.2 • π) i}
  one_mem' _ := (RieszCalculus.HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (f := 0) .zero).of_eq (by change 0 = 𝟙 Y ≫ π - (1 : A) • π; simp)
  mul_mem' := fun {m m'} h h' i => (((h i).pre m'.1).add ((h' i).smul m.2)).of_eq <|
    (show ∀ (f g : Y ⟶ Y) (a b : A), g ≫ (f ≫ π - a • π) + a • (g ≫ π - b • π) = (g ≫ f) ≫ π - (a * b) • π by
      intros; simp [smul_sub, mul_smul]) m.1 m'.1 m.2 m'.2

theorem exactAt_iff_exact (P : CyclicPatchedModules.Cx A) (i : ℤ) : P.ExactAt i ↔ Function.Exact (P.d (i - 1) i).hom (P.d i (i + 1)).hom :=
  (P.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).trans (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

variable (ff : IsTermwiseFiniteFree P) (line : IsLine P ⊥ 0 I) (bd : ∀ i > 0, Subsingleton (P.X i))
include ff line bd

theorem exists_split : ∃ (v : P.X 0) (a : P.X 0 →ₗ[A] P.X (0 - 1)) (φ : P.X 0 →ₗ[A] A), (∀ y, (P.d (0 - 1) 0).hom (a y) + φ y • v = y) ∧
    φ v - 1 ∈ I ∧ ∀ y, φ ((P.d (0 - 1) 0).hom y) ∈ I := by
  obtain ⟨v, -, g, k⟩ := line.gen
  have := bd (0 + 1) (by simp)
  have := (ff 0).2
  simp only [boundary₂, Submodule.bot_smul, sup_bot_eq] at g k
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ((dif P (0 - 1) 0).coprod (.toSpanSingleton A _ v)) .id fun y => by
    obtain ⟨a, b, e⟩ := g y (by rw [cyc, Submodule.mem_comap, Subsingleton.elim (dif P 0 (0 + 1) y) 0]; exact zero_mem _)
    exact ⟨(b, a), eq_sub_iff_add_eq.1 e⟩
  have e (y) : dif P (0 - 1) 0 (s y).1 + (s y).2 • v = y := congr($hs y)
  refine ⟨v, .fst _ _ _ ∘ₗ s, .snd _ _ _ ∘ₗ s, e, (k _).1 ⟨-(s v).1, ?_⟩, fun y => (k _).1 ⟨y - (s (dif P _ 0 y)).1, ?_⟩⟩
  · rw [map_neg, eq_sub_of_add_eq (e v), sub_smul, one_smul, neg_sub]; rfl
  · rw [map_sub, eq_sub_of_add_eq (e _), sub_sub_cancel]; rfl

theorem oneModule_factor [IsCNL R] (fl : x.Flat) (π : Y ⟶ P) (k : P ⟶ Y) : OneModule x (End.of (π ≫ k)) 0 := by
  have rk {i r} (h : RankAt ((residue R).comp x) (𝟙 P) i r) : RankAt ((residue R).comp x) (End.of (π ≫ k) ^ 1 : End Y) i r :=
    (h.postcomp k).precomp π
  refine ⟨⟨riesz_of_rank fun i => ⟨1, ?_⟩, fun i hi => ⟨1, rk ?_⟩, 1, rk ?_⟩, fun m i hi => ?_⟩
  · obtain ⟨_, _⟩ := ff i
    exact (exists_rankAt _ i (𝟙 P)).imp fun _ => rk
  · have := bd i hi
    exact (RieszCalculus.HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (RieszCalculus.HasRankModuloIdeal.zero.of_eq (by ext; exact Subsingleton.elim _ _))).rankAt
  · obtain ⟨v, a, φ, e, -⟩ := exists_split ff line bd
    refine ⟨1, by simp, ModuleCat.ofHom a, 0, ModuleCat.ofHom (.pi fun _ => φ), ModuleCat.ofHom (.toSpanSingleton A _ v ∘ₗ .proj 0), ?_⟩
    convert Submodule.zero_mem _
    ext y
    change (1 : A) • y - (P.d (0 - 1) 0).hom (a y) - 0 - φ y • v = 0
    rw [one_smul, sub_zero, sub_sub, e, sub_self]
  have ex : Function.Exact (P.d (i - 1) i).hom (P.d i (i + 1)).hom := fun y => by
    refine ⟨fun h => ?_, fun ⟨b, e⟩ => e ▸ congr($(P.d_comp_d (i - 1) i (i + 1)).hom b)⟩
    rcases hi.lt_or_gt with l | l
    · simpa [boundary₂, dif] using line.below i l (x := y) (by simpa [cyc, dif] using h)
    · exact ⟨0, (bd i l).elim _ _⟩
  have := fun i => (ff i).1
  have := fun i => (ff i).2
  obtain ⟨e, -⟩ := OperatorSummand.same_coeff (Y := P) (tens x) (hat x) Empty.elim
  have z := (OperatorSummand.exactAt_of_equiv e ((exactAt_iff_exact _ i).2 (by
    let _ := x.toAlgebra; have : Module.Flat A R := fl; exact Module.Flat.lTensor_exact R ex))).isZero_homology
  obtain ⟨q, hq⟩ := m.inv
  have : q.hom = (m.ι ≫ (hat x).cx.map π) ≫ (hat x).cx.map k ≫ m.π := hq.trans congr(m.ι ≫ $((hat x).cx.map_comp π k) ≫ m.π)
  refine (exactAt_iff_isZero_homology _ _).2 (.of_mono_eq_zero (homologyMap q.hom i) ?_)
  rw [this, homologyMap_comp, z.eq_zero_of_tgt (homologyMap _ i), Limits.zero_comp]

theorem val_eigs (np : Subsingleton (Y.X (0 + 1))) {ι : P ⟶ Y} (hι : CyclicPatchedModules.Null ⊥ 0 (mat (ι ≫ π - 𝟙 P))) (le : I ≤ RingHom.ker x) {z f : End Y}
    {c a : A} (hz : (z, c) ∈ eigs I π) (u : IsUnit (x c)) (hf : (f, a) ∈ eigs I π) {r : R} (h : Val x z 0 f r) : r = x a := by
  obtain ⟨v, -, φ, -, hv, hd⟩ := exists_split ff line bd
  let _ := x.toAlgebra
  let ψ := Algebra.linearMap A R ∘ₗ φ
  have d0 (y) : ψ ((P.d (0 - 1) 0).hom y) = 0 := le (hd y)
  have key {X : CyclicPatchedModules.Cx A} (_ : Subsingleton (X.X (0 + 1))) {f g : X ⟶ P} (h : RieszCalculus.HasRankModIdealHomotopy I 0 (f - g) 0) (y) : ψ ((f.f 0).hom y) = ψ ((g.f 0).hom y) := by
    obtain ⟨a, b, s, t, m⟩ := (RieszCalculus.hasRankModIdealHomotopy_iff rfl rfl).1 h
    have : ψ ((f.f 0).hom y - (g.f 0).hom y - (P.d (0 - 1) 0).hom (a.hom y) - b.hom ((X.d 0 (0 + 1)).hom y) - t.hom (s.hom y)) = 0 :=
      le ((Ideal.mul_top I).le ((Mod.Sm.app m y).map φ))
    rw [Subsingleton.elim ((X.d 0 (0 + 1)).hom y) 0, Subsingleton.elim (α := Fin 0 → A) (s.hom y) 0] at this
    simpa only [map_sub, map_zero, sub_zero, d0, sub_eq_zero] using this
  let ε := (ψ ∘ₗ (π.f 0).hom).liftBaseChange R
  have one : ψ ((π.f 0).hom ((ι.f 0).hom v)) = 1 :=
    (key (bd _ (by simp)) ((vanishesMod_of_null hι 0).le bot_le) v).trans (((RingHom.sub_mem_ker_iff x).1 (le hv)).trans x.map_one)
  have ev {g : End Y} {b} (h : (g, b) ∈ eigs I π) : ε ((g.f 0).hom.baseChange R (1 ⊗ₜ (ι.f 0).hom v)) = x b :=
    (one_smul R _).trans ((key np (h 0) _).trans ((ψ.map_smul b _).trans (congr(x b * $one).trans (mul_one _))))
  have e0 (b) : ε ((Y.d (0 - 1) 0).hom.baseChange R b) = 0 := by
    suffices ε ∘ₗ (Y.d (0 - 1) 0).hom.baseChange R = 0 from congr($this b)
    ext y
    exact (one_smul R _).trans (congr(ψ ($(π.comm (0 - 1) 0).hom y)).symm.trans (d0 _))
  obtain ⟨n, h⟩ := h
  obtain ⟨b, e⟩ := h (1 ⊗ₜ (ι.f 0).hom v) (by rw [LinearMap.baseChange_tmul, Subsingleton.elim ((Y.d 0 (0 + 1)).hom _) 0, TensorProduct.tmul_zero])
  have := e0 b
  rw [e, map_sub, map_smul, ev (pair_mul (pair_mul (pair_pow hz n) hf) (pair_pow hz n)), ev (pair_mul (pair_pow hz n) (pair_pow hz n))] at this
  simp only [map_mul, map_pow, smul_eq_mul] at this
  exact ((u.pow n).mul (u.pow n)).mul_left_cancel (by linear_combination -this)

end ArtinAllFields.CyclicPatchedModules.Sd
