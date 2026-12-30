import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FibreComplexes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open CategoryTheory HomologicalComplex TensorProduct ModuleAnnihilators
open ArtinAllFields.OperatorCalculus (tens)
variable {A B κ k L : Type} [CommRing A] [CommRing B] [Field κ] [Field k] {j : ℤ}

theorem homology_eq_zero {Y : ArtinAllFields.OperatorCalculus.Cx A} (T : Y ⟶ Y) : (homologyMap T j).hom = 0 ↔ ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, (Y.d (j - 1) j).hom y = (T.f j).hom x := by
  have a := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (Y.iCycles_d j (j + 1))) (Y.cyclesIsKernel j (j + 1) (by simp)))
  have b := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y.toCycles_comp_homologyπ (j - 1) j)) (Y.homologyIsCokernel (j - 1) j (by simp)))
  have key (z) : (homologyMap T j).hom ((Y.homologyπ j).hom z) = 0 ↔ ∃ y, (Y.d (j - 1) j).hom y = (T.f j).hom ((Y.iCycles j).hom z) :=
    (congr($(homologyπ_naturality T j).hom z)).congr_left.trans <| (b _).trans <| exists_congr fun y =>
      ((ModuleCat.mono_iff_injective (Y.iCycles j)).1 inferInstance).eq_iff.symm.trans (Eq.congr congr($(Y.toCycles_i (j - 1) j).hom y) congr($(cyclesMap_i T j).hom z))
  refine ⟨fun h x z => ?_, fun h => LinearMap.ext (((ModuleCat.epi_iff_surjective (Y.homologyπ j)).1 inferInstance).forall.2 fun z => (key z).2 (h _ ((a _).2 ⟨z, rfl⟩)))⟩
  obtain ⟨c, rfl⟩ := (a x).1 z
  exact (key c).1 congr($h _)

theorem sum_eq_zero {Y : ArtinAllFields.OperatorCalculus.Cx k} (s : Finset L) (c : L → k) (T : L → (Y ⟶ Y)) : ∑ m ∈ s, c m • (homologyMap (T m) j).hom = 0 ↔
    ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, (Y.d (j - 1) j).hom y = ∑ m ∈ s, c m • ((T m).f j).hom x := by
  have e (x) : ((∑ m ∈ s, c m • T m).f j).hom x = ∑ m ∈ s, c m • ((T m).f j).hom x := map_sum (AddMonoidHom.mk' (fun T : Y ⟶ Y => (T.f j).hom x) fun _ _ => rfl) _ _
  simp only [← e, ← homology_eq_zero]
  exact ((map_sum (MC.GeneralisedEigenspace₂.hm (Y := Y) j) _ _).trans (Finset.sum_congr rfl fun m _ => map_smul (MC.GeneralisedEigenspace₂.hm (Y := Y) j) (c m) (T m))).symm.congr_left

theorem descend {X Y Z : ModuleCat.{0} A} [Algebra A κ] [Algebra A k] [Algebra κ k] [IsScalarTower A κ k] (d : X →ₗ[A] Y) (d' : Y →ₗ[A] Z) (T : L → Y →ₗ[A] Y) (s : Finset L) (c : L → k)
    (l : k →ₗ[κ] κ) (h : ∀ x, d'.baseChange k x = 0 → ∃ y, d.baseChange k y = ∑ m ∈ s, c m • (T m).baseChange k x) (x) (z : d'.baseChange κ x = 0) :
    ∃ y, d.baseChange κ y = ∑ m ∈ s, l (c m) • (T m).baseChange κ x := by
  have co {R R' : Type} [Field R] [Field R'] [Algebra A R] [Algebra A R'] (i : R →ₗ[A] R') {X Y : ModuleCat.{0} A} (d : X →ₗ[A] Y) (x) :
      d.baseChange R' (i.rTensor X x) = i.rTensor Y (d.baseChange R x) := x.inductionOn (by simp) fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨y, e⟩ := h (((Algebra.linearMap κ k).restrictScalars A).rTensor _ x) (by rw [co, z, map_zero])
  refine ⟨(l.restrictScalars A).rTensor _ y, ?_⟩
  rw [co, e, map_sum]
  have q (a b) : l (a * algebraMap κ k b) = l a * b := by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact Finset.sum_congr rfl fun m _ => x.inductionOn (by simp [smul_tmul', q]) fun _ _ a b => by simp only [map_add, smul_add, a, b]

theorem evalAt_word {P H : Type*} [Ring H] [Algebra A H] (φ : B →+* A) (t : P → H) (τ : L → P) (b m) :
    EdgeLemmas.evalAt φ t (algebraMap B _ b * FreeMonoid.lift (fun l => FreeAlgebra.ι B (τ l)) m) = φ b • FreeMonoid.lift (fun l => t (τ l)) m := by
  rw [map_mul, Algebra.smul_def]
  let := Algebra.compHom H φ
  exact congrArg₂ _ ((FreeAlgebra.lift B t).commutes b) ((FreeMonoid.hom_map_lift (EdgeLemmas.evalAt φ t).toMonoidHom _ m).trans (congrArg (FreeMonoid.lift · m) (funext fun l => FreeAlgebra.lift_ι_apply t _)))

variable [IsAlgClosed k] [CharZero k]

abbrev line (g : A →+* k) (θ : L → k) : GeometricPointModule A L := ⟨k, k, g, fun l => θ l • 1⟩
theorem line_simple (g : A →+* k) (θ : L → k) : (line g θ).Simple := top_unique fun (f : Module.End k k) _ => by
  rw [show f = f 1 • 1 from LinearMap.ext_ring (by simp)]; exact Subalgebra.smul_mem _ (one_mem _) _

theorem sub_of_rel {P : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx A} (T : P → (Y ⟶ Y)) (f : A →+* B) (g : B →+* k) (θ : P → k) (τ : L → P)
    (h : ∀ (κ : Type) [Field κ] (r : B →+* κ), RingHom.ker r = RingHom.ker g → ∀ w, Sh.OperatorProjectors.act r (fun a => Sh.OperatorProjectors.hm (r.comp f) j (T a)) w = 0 → EdgeLemmas.evalAt g θ w = 0)
    (fin : Module.Finite k (((tens (g.comp f)).cx.obj Y).homology j)) : Sub (V := k) _ (fun l => (tens (g.comp f)).cx.map (T (τ l))) fun l => θ (τ l) • 1 := by
  obtain ⟨κ, _, _, r, rfl, fr⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra κ k) (r : B →+* κ), (algebraMap κ k).comp r = g ∧
      ∀ (s : Finset (FreeMonoid L)) (c : _ → κ), ∃ d ≠ 0, ∀ m ∈ s, ∃ b, r b = d * c m := by
    have := RingHom.ker_isPrime g
    refine ⟨FractionRing (B ⧸ RingHom.ker g), inferInstance, (IsFractionRing.lift g.kerLift_injective).toAlgebra, gen _, RingHom.ext fun _ => IsFractionRing.lift_algebraMap g.kerLift_injective _, fun s c => ?_⟩
    obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (B ⧸ RingHom.ker g)) s c
    refine ⟨_, (IsLocalization.map_units _ d).ne_zero, fun m e => ?_⟩
    obtain ⟨⟨b⟩, e⟩ := h m e
    exact ⟨b, e.trans (Algebra.smul_def ..)⟩
  replace h := h κ r (RingHom.ker_comp_of_injective _ (RingHom.injective _)).symm
  let W := FreeMonoid.lift (M := End Y) fun l => T (τ l)
  have eW {R : Type} [CommRing R] (φ : A →+* R) (m) : (tens φ).cx.map (W m) = FreeMonoid.lift (M := End _) (fun l => (tens φ).cx.map (T (τ l))) m := FreeMonoid.hom_map_lift ((tens φ).cx.mapEnd Y) _ m
  refine sub_of (M := line (.id k) fun l => θ (τ l)) (line_simple ..) j fin fun (F : Pol k L) z => ?_
  obtain ⟨s, c, e⟩ : ∃ (s : Finset _) (c : _ → k), ∀ {E : Type} [Ring E] [Algebra k E] (ρ : L → E), evA k ρ F = ∑ m ∈ s, c m • FreeMonoid.lift ρ m :=
    ⟨F.coeff.support, F.coeff, fun _ => MonoidAlgebra.lift_apply ..⟩
  replace z : ∑ m ∈ s, c m • (homologyMap ((tens (((algebraMap κ k).comp r).comp f)).cx.map (W m)) j).hom = 0 := by
    refine Eq.trans (Eq.symm ?_) z
    rw [e, map_sum]; exact Finset.sum_congr rfl fun m _ => by rw [map_smul, eW]; rfl
  have key (l : k →ₗ[κ] κ) : ∑ m ∈ s, l (c m) • FreeMonoid.lift (fun l => θ (τ l)) m = 0 := by
    have z : ∑ m ∈ s, l (c m) • (homologyMap ((tens (r.comp f)).cx.map (W m)) j).hom = 0 := by
      let := (r.comp f).toAlgebra
      let := (((algebraMap κ k).comp r).comp f).toAlgebra
      have : IsScalarTower A κ k := .of_algebraMap_eq' rfl
      rw [sum_eq_zero] at z ⊢
      exact descend (Y.d (j - 1) j).hom (Y.d j (j + 1)).hom (fun m => ((W m).f j).hom) s c l z
    obtain ⟨d, ne, fr⟩ := fr s (l ∘ c)
    choose! b fr using fr
    refine (smul_eq_zero_iff_right ne).1 (Eq.trans ?_ (h (∑ m ∈ s, algebraMap B _ (b m) * FreeMonoid.lift (fun l => FreeAlgebra.ι B (τ l)) m) (Eq.trans ?_ (Finset.smul_sum.symm.trans (smul_eq_zero_of_right d z)))))
    all_goals rw [map_sum]; (try rw [Finset.smul_sum]); refine Finset.sum_congr rfl fun m e => ?_
    · rw [evalAt_word, RingHom.comp_apply, fr m e, ← mul_smul]; exact Algebra.smul_def ..
    · refine (evalAt_word ..).trans ?_
      refine ((congrArg (· • _) (fr m e)).trans (mul_smul ..)).trans (congrArg (d • l (c m) • ·) (.trans ?_ (congrArg (MC.GeneralisedEigenspace₂.hm j (Y := (tens (r.comp f)).cx.obj Y)) (eW (r.comp f) m)).symm))
      exact (FreeMonoid.hom_map_lift (MC.GeneralisedEigenspace₂.hm j (Y := (tens (r.comp f)).cx.obj Y)).toMonoidHom (fun l => (tens (r.comp f)).cx.map (T (τ l))) m).symm
  have : ∑ m ∈ s, c m ⊗ₜ[κ] FreeMonoid.lift (fun l => θ (τ l)) m = 0 :=
    (equivFinsuppOfBasisLeft (Module.Free.chooseBasis κ k)).injective (Finsupp.ext fun i => by simpa using key ((Module.Free.chooseBasis κ k).coord i))
  have := congrArg (fun x => Algebra.ofId k (Module.End k k) (LinearMap.mul' κ k x)) this
  simp only [map_sum, map_zero] at this
  refine (congrArg _ ((e _).trans (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) this))).trans (map_zero _)
  rw [LinearMap.mul'_apply, ← smul_eq_mul, map_smul]
  exact congrArg _ (FreeMonoid.hom_map_lift (Algebra.ofId k (Module.End k k)).toMonoidHom (fun l => θ (τ l)) m).symm

theorem sub_conj {Y Z : ArtinAllFields.OperatorCalculus.Cx k} {a : L → (Y ⟶ Y)} {ρ : L → Module.End k k} (e : Y ≅ Z) : Sub Y a ρ → Sub Z (fun l => e.inv ≫ a l ≫ e.hom) ρ := by
  rintro ⟨j, N, π, su, h⟩
  refine ⟨j, N.comap (homologyMap e.inv j).hom, π ∘ₗ (homologyMap e.inv j).hom, ?_, fun l x m => ?_⟩
  · rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective (by exact (homologyMapIso e.symm j).toLinearEquiv.surjective)]
  have : homologyMap (e.inv ≫ a l ≫ e.hom) j ≫ homologyMap e.inv j = homologyMap e.inv j ≫ homologyMap (a l) j := by simp [← homologyMap_comp]
  have : (homologyMap e.inv j).hom ((homologyMap (e.inv ≫ a l ≫ e.hom) j).hom x) = _ := congr(($this).hom x)
  rw [Submodule.mem_comap, LinearMap.comp_apply, this]; exact h l _ m

open Limits in
theorem subKer_nat {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} {G} {f : A →+* k} (e : F ⋙ (tens f).cx ≅ G) {X Y : 𝒞} (r : X ⟶ Y) (T : L → (X ⟶ X))
    (sp : CyclicPatchedModules.IsSplit (kernel.ι (F.map r)) (F.map r)) {t : L → _} (c : ∀ l, t l ≫ kernel.ι (F.map r) = kernel.ι (F.map r) ≫ F.map (T l)) {ρ : L → Module.End k k}
    (h : Sub _ (fun l => (tens f).cx.map (t l)) ρ) : SubKer (G.map r) (fun l => G.map (T l)) ρ := by
  have ex := (FaceLemmas.FibreComplexes.shortExact_tens f (F.map r) fun i => let ⟨_, s, _, e, _⟩ := sp.2 i; ⟨⟨s, e⟩⟩).fIsKernel
  obtain ⟨i, hi⟩ : ∃ i : (tens f).cx.obj (kernel (F.map r)) ≅ kernel ((tens f).cx.map (F.map r)), i.hom ≫ kernel.ι _ = (tens f).cx.map (kernel.ι _) :=
    ⟨_, ex.conePointUniqueUpToIso_hom_comp (limit.isLimit _) .zero⟩
  obtain ⟨a, na⟩ : ∃ a : ∀ X, (tens f).cx.obj (F.obj X) ≅ G.obj X, ∀ {X Y} (r : X ⟶ Y), (tens f).cx.map (F.map r) ≫ (a Y).hom = (a X).hom ≫ G.map r := ⟨e.app, fun r => e.hom.naturality r⟩
  obtain ⟨i, hi⟩ : ∃ i : (tens f).cx.obj (kernel (F.map r)) ≅ kernel (G.map r), i.hom ≫ kernel.ι _ = (tens f).cx.map (kernel.ι _) ≫ (a X).hom :=
    ⟨i ≪≫ kernel.mapIso _ _ (a X) (a Y) (na r), by simp [← hi]⟩
  refine ⟨_, fun l => ?_, sub_conj i h⟩
  rw [Category.assoc, Iso.inv_comp_eq, Category.assoc, hi, reassoc_of% hi, ← Functor.map_comp_assoc, c, Functor.map_comp_assoc, na]

variable {p N m m' : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (𝔫 : Sh.Num D.K) {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

open Limits in
theorem subKer_point {x : Sh.StageRingProduct R →+* A} {y : Sh.Datum N (Sh.StageRingProduct R) S} {𝒜 𝒜'} (f : A →+* k) (T : L → 𝔫.Ops N S R) (sp : CyclicPatchedModules.IsSplit (kernel.ι (𝔫.ordinaryRestriction x y 𝒜 𝒜')) (𝔫.ordinaryRestriction x y 𝒜 𝒜')) {t}
    (c : Sh.Carries (kernel.ι (𝔫.ordinaryRestriction x y 𝒜 𝒜')) t fun T => 𝔫.patchedOperatorEnd x _ T y) {ρ : L → Module.End k k} (h : Sub _ (fun l => (tens f).cx.map (t (T l))) ρ) :
    SubKer (𝔫.ordinaryRestriction (f.comp x) y 𝒜 𝒜') (fun l => 𝔫.patchedOperatorEnd _ _ (T l) _) ρ := by
  delta Sh.Num.ordinaryRestriction Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex at *
  exact subKer_nat (Sh.nonempty_patF_comp_tens_iso x f).some _ _ sp (fun l => c (T l)) h

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
