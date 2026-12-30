import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.UnderCategory
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Rigidity
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.KanExtension
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SpectraAxioms
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

namespace AdamsTower

lemma derivedComplex_isLE_zero (X : Cx p I) : ((cxD p I).obj X).IsLE 0 := by
  have : ((cochain p I).obj X).IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn =>
    (SphericalLifts.isZero_cochain X n).resolve_left fun ⟨k, (hk : -(k : ℤ) = n)⟩ => by omega
  exact inferInstanceAs ((DerivedCategory.Q.obj ((cochain p I).obj X)).IsLE 0)

lemma univ_one {S T : Cx p I} (s : GammaLift S) (a : S ⟶ T)
    (h : ∀ k, Function.Bijective fun φ : _ ⟶ (cxD p I).obj ((sh k).obj T) => (cxD p I).map a ≫ φ) : ∃ t : GammaLift T, GSph s t 0 a.fn := by
  have := derivedComplex_isLE_zero T
  have e (k : ℕ) := (exists_shIso p I k).choose T
  obtain ⟨Y, ε, hY⟩ := exists_under (s.iso.inv ≫ (cxD p I).map a) (fun n hn ψ => by
    lift n to ℕ using by omega
    obtain ⟨φ, hφ⟩ := (h n).2 (s.iso.hom ≫ ψ ≫ (e n).inv)
    beta_reduce at hφ
    exact ⟨φ ≫ (e n).hom, by simp [reassoc_of% hφ]⟩) (fun n hn φ hφ => by
    lift n to ℕ using by omega
    have : (cxD p I).map a ≫ φ = 0 := by simpa using hφ
    simpa using (h n).1 (a₁ := φ ≫ (e n).inv) (a₂ := 0) (by simp [reassoc_of% this]))
  refine ⟨.ofIso Y ε, ?_⟩
  rw [gammaSpherical_iff_spherical, GammaLift.ofIso_iso]
  rwa [Category.assoc] at hY

section
set_option backward.isDefEq.respectTransparency false
variable {X N : Cx p I} {B : Type} {o : B → I} {x : ∀ b, X.M (o b)} (hX : X.IsBasis o x) {e e' : ℤ}

lemma isNat_d (X : Cx p I) : IsNat (𝟭 I) X X (-1) fun _ x => d x :=
  ⟨fun _ => map_add d, fun i _ _ m => (X.isDG i).d_mem m, fun φ => (X.isHom φ).comm⟩

include hX
lemma exists_basis (i : I) : ∃ β : Module.Basis (Σ b, o b ⟶ i) (ZMod p) (X.M i), ∀ s, β s = X.map s.2 (x s.1) :=
  ⟨⟨(LinearEquiv.ofBijective _ (hX.basis i)).symm⟩, fun s => by simp⟩

lemma basis_ext {f g : ∀ i, X.M i → N.M i} (hf : IsNat (𝟭 I) X N e f) (hg : IsNat (𝟭 I) X N e' g) (h : ∀ b, f _ (x b) = g _ (x b)) (i y) :
    f i y = g i y := by
  obtain ⟨β, hβ⟩ := exists_basis hX i
  refine LinearMap.congr_fun (β.ext (f₁ := SphericalLifts.lm hf i) (f₂ := SphericalLifts.lm hg i) fun s => ?_) y
  rw [hβ]
  exact (hf.nat _ _).trans ((congrArg _ (h s.1)).trans (hg.nat _ _).symm)

lemma basis_desc (y : ∀ b, N.M (o b)) (hy : ∀ b, ∃ n, x b ∈ DifferentialGrading.X n ∧ y b ∈ DifferentialGrading.X (n + e)) :
    ∃ f : ∀ i, X.M i → N.M i, IsNat (𝟭 I) X N e f ∧ ∀ b, f _ (x b) = y b := by
  choose β hβ using exists_basis hX
  obtain ⟨f, hf⟩ : ∃ f : ∀ i, X.M i →ₗ[ZMod p] N.M i, ∀ i b (φ : o b ⟶ i), f i (X.map φ (x b)) = N.map φ (y b) :=
    ⟨fun i => (β i).constr ℕ fun s => N.map s.2 (y s.1), fun i b φ => by rw [← hβ i ⟨b, φ⟩, Module.Basis.constr_basis]⟩
  refine ⟨fun i => f i, ⟨fun i => (f i).map_add, fun i n z m => ?_, fun {i j} φ => ?_⟩, fun b => ?_⟩
  · have : f i ∘ₗ (X.isDG i).part n = (N.isDG i).part (n + e) ∘ₗ f i := (β i).ext fun s => by
      obtain ⟨k, a, b⟩ := hy s.1
      simp [hβ, hf, (X.isDG i).part_apply _ ((X.isHom s.2).deg a), (N.isDG i).part_apply _ ((N.isHom s.2).deg b), apply_ite (f i)]
    rw [← (X.isDG i).part_self m, ← LinearMap.comp_apply, this]
    exact (N.isDG i).part_mem _ _
  · exact LinearMap.congr_fun ((β i).ext (f₁ := f j ∘ₗ (X.map φ).toZModLinearMap p) (f₂ := (N.map φ).toZModLinearMap p ∘ₗ f i)
      fun s => by simp [hβ, hf, ← Cx.map_comp])
  · simpa [Cx.map_id] using hf _ b (𝟙 _)

variable {u : I ⥤ J} {Y Z : Cx p J} (g : X ⟶ Y.comap u) (hY : Y.IsBasis (fun b => u.obj (o b)) fun b => g.fn _ (x b))
include hY

lemma kan_nat {f : ∀ i, X.M i → Z.M (u.obj i)} (hf : IsNat (𝟭 I) X (Z.comap u) e f) :
    ∃ k : ∀ j, Y.M j → Z.M j, IsNat (𝟭 J) Y Z e k ∧ ∀ i y, k (u.obj i) (g.fn i y) = f i y := by
  obtain ⟨k, hk, h⟩ := basis_desc (N := Z) (e := e) hY (fun b => f _ (x b)) fun b =>
    (hX.deg b).imp fun n m => ⟨mem_cast (g.2.deg _ m) (add_zero n), hf.deg _ m⟩
  exact ⟨k, hk, basis_ext (e := e) hX (isNat_comap.2 ((isNat_comap.1 g.2.1).comp hk (zero_add e))) hf h⟩

lemma kan_hom (f : X ⟶ Z.comap u) : ∃ k : Y ⟶ Z, g ≫ (comapF p u).map k = f := by
  obtain ⟨k, hk, h⟩ := kan_nat hX g hY f.2.1
  refine ⟨⟨k, hk, basis_ext hY (SphericalLifts.nat_comp hk (isNat_d Z) rfl) (SphericalLifts.nat_comp (isNat_d Y) hk rfl) fun b => ?_⟩, complexHomMk_ext h⟩
  exact (congrArg d (h _ _)).trans ((f.2.comm _ _).trans ((h _ _).symm.trans (congrArg _ (g.2.comm _ _).symm)))

lemma kan_eq {k l : Y ⟶ Z} (h : (cxD p I).map (g ≫ (comapF p u).map k) = (cxD p I).map (g ≫ (comapF p u).map l)) :
    (cxD p J).map k = (cxD p J).map l := by
  obtain ⟨s, hs, e⟩ := null_of_complexToDerived_map_eq ⟨B, o, x, hX⟩ h
  obtain ⟨t, ht, h⟩ := kan_nat hX g hY hs
  refine complexToDerived_map_eq_of_null ⟨t, ht, basis_ext hY (isMap_diff k l).1
    ((SphericalLifts.nat_comp (n := 0) ht (isNat_d Z)).plus (SphericalLifts.nat_comp (isNat_d Y) ht)) fun b => (e _ (x b)).trans ?_⟩
  exact congrArg₂ (· + ·) (congrArg d (h _ _).symm) ((h _ _).symm.trans (congrArg _ (g.2.comm _ _).symm))
end

lemma good_of_rigid {u : I ⥤ J} {S : Cx p I} {T N : Cx p J} (a : S ⟶ T.comap u) (hS : S.Free) (h : Pat.Rigid u S T N a.fn) (k : ℕ) :
    (∀ ψ, ∃ g : T ⟶ (sh k).obj N, (cxD p I).map (a ≫ (comapF p u).map g) = ψ) ∧ ∀ g g' : T ⟶ (sh k).obj N,
      (cxD p I).map (a ≫ (comapF p u).map g) = (cxD p I).map (a ≫ (comapF p u).map g') → (cxD p J).map g = (cxD p J).map g' := by
  refine ⟨fun ψ => ?_, fun g g' e => ?_⟩
  · obtain ⟨f, rfl⟩ := complexToDerived_map_surjective hS ψ
    obtain ⟨g, hg, e⟩ := h.surj (-k) f.fn (isMap_comap.1 ((isMap_shift_right (Y := N.comap u) k (-k) 0).1 f.2))
    exact ⟨complexHomMk ((isMap_shift_right k (-k) 0).2 hg), Eq.symm (complexToDerived_map_eq_of_null ((null_shift_right (Y := N.comap u) k (-k) 0).2 (null_comap.2 e)))⟩
  · exact complexToDerived_map_eq_of_null ((null_shift_right k (-k) 0).2 (h.inj _ _ ((isMap_shift_right k (-k) 0).1 (isMap_diff g g'))
      (null_comap.1 ((null_shift_right (Y := N.comap u) k (-k) 0).1 (null_of_complexToDerived_map_eq hS e)))))

end AdamsTower
open AdamsTower

theorem GSph.univ {u : I ⥤ J}
    (kan : ∀ {X : Cx p I} {Y : Cx p J} (a : GammaLift X) {f} {B : Type} {o : B → I} {x}, IsMap u X Y 0 f → X.IsBasis o x →
      Y.IsBasis (fun b => u.obj (o b)) (fun b => f _ (x b)) → ∃ b : GammaLift Y, GSph a (b.comap u) 0 f)
    {S : Cx p I} {T : Cx p J} (s : GammaLift S) {a} (hS : S.Free) (hT : T.Free) (ha : IsMap u S T 0 a) (h : Pat.Rigid u S T T a) :
    ∃ t : GammaLift T, GSph s (t.comap u) 0 a := by
  obtain ⟨_, _, hK⟩ := hS.exists_kan u
  obtain ⟨R, Y, g, B, o, x, hg, hX, hY, -⟩ := hK.ex
  obtain ⟨r, hr⟩ := GSph.exists_source s R.isMap R.qis
  obtain ⟨y, hy⟩ := kan r hg hX hY
  obtain ⟨a, rfl⟩ : ∃ a' : S ⟶ T.comap u, a'.fn = a := ⟨complexHomMk (isMap_comap.2 ha), rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g' : R.P ⟶ Y.P.comap u, g'.fn = g := ⟨complexHomMk (isMap_comap.2 hg), rfl⟩
  let ε : R.P ⟶ S := complexHomMk R.isMap
  have : IsIso ((cxD p I).map ε) := (isIso_complexToDerived_map_iff ε).2 R.qis
  obtain ⟨b, hb⟩ := kan_hom hX g hY (ε ≫ a)
  have sq {N} (k : T ⟶ N) : (cxD p I).map (g ≫ (comapF p u).map (b ≫ k)) = (cxD p I).map ε ≫ (cxD p I).map (a ≫ (comapF p u).map k) := by
    rw [(comapF p u).map_comp, reassoc_of% hb, (cxD p I).map_comp]
  obtain ⟨t, ht⟩ := univ_one y b fun k => by
    obtain ⟨surj, inj⟩ := good_of_rigid a hS h k
    refine ⟨fun φ φ' e => ?_, fun ψ => ?_⟩
    · obtain ⟨f, rfl⟩ := complexToDerived_map_surjective hT φ
      obtain ⟨f', rfl⟩ := complexToDerived_map_surjective hT φ'
      simp only [← Functor.map_comp] at e
      refine inj _ _ ((cancel_epi ((cxD p I).map ε)).1 ?_)
      rw [← sq, ← sq, (cxD p I).map_comp, (cxD p I).map_comp, eq_comap e u]
    · obtain ⟨f, rfl⟩ := complexToDerived_map_surjective Y.free ψ
      obtain ⟨l, hl⟩ := surj (inv ((cxD p I).map ε) ≫ (cxD p I).map (g ≫ (comapF p u).map f))
      exact ⟨_, ((cxD p J).map_comp b l).symm.trans (kan_eq hX g hY (by rw [sq, hl, IsIso.hom_inv_id_assoc]))⟩
  have := gammaSpherical_comp g ((comapF p u).map b) hy (ht.comap u)
  rw [hb] at this
  exact ⟨t, .cancel_source hr R.qis a.2 this⟩

end ArtinAllFields.GammaSpaceModel
