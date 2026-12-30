import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.CrossTerms
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Watts
open CategoryTheory Limits Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable (R : Type) [CommRing R]

theorem finite_H [Finite R] (i : ℕ) (X : GammaSet₂) (h : ∀ K, Finite (X.obj K)) : Finite ((H R i).obj (disc.obj X)) :=
  @Finite.of_equiv _ _ (finite_T (isZero_T_sigmaCorepresentable R) i ((freeM R).obj X) fun _ => inferInstance)
    ((torIso R i).app X).symm.toLinearEquiv.toEquiv

lemma exists_witness_aux {V W : Type} [AddCommGroup V] [AddCommGroup W] (f g : V →+ W) :
    ∃ s : ∀ K : FinPt, (K →₀ V) →+ (K.wedge K →₀ W),
      (∀ K L (u : K ⟶ L) x, s L (push V u x) = push W (wedgeSelfMap u) (s K x)) ∧
      (∀ K x, push W (fold K) (s K x) = Finsupp.mapRange.addMonoidHom (f + g) x) ∧
      (∀ (K : FinPt) x, push W (K.prl K) (s K x) = Finsupp.mapRange.addMonoidHom f x) ∧
      ∀ (K : FinPt) x, push W (K.prr K) (s K x) = Finsupp.mapRange.addMonoidHom g x := by
  obtain ⟨s, hs⟩ : ∃ s : ∀ K : FinPt, (K →₀ V) →+ (K.wedge K →₀ W),
      ∀ K k v, s K (.single k v) = Finsupp.single (Sum.inl k) (f v) + Finsupp.single (Sum.inr k) (g v) :=
    ⟨fun K => Finsupp.liftAddHom fun k => (Finsupp.singleAddHom (Sum.inl k)).comp f + (Finsupp.singleAddHom (Sum.inr k)).comp g,
      fun _ _ _ => Finsupp.liftAddHom_apply_single _ _ _⟩
  refine ⟨s, fun K L u x => ?_, fun K x => ?_, fun K x => ?_, fun K x => ?_⟩ <;>
    refine Finsupp.induction_linear x (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) fun k v => ?_
  · cases h : u.fn k <;> simp [hs, wedgeSelfMap, h, push_single (K := K.wedge K)]
  · simp [hs, fold, push_single (K := K.wedge K)]
  · simp [hs, FinPt.prl, push_single (K := K.wedge K)]
  · simp [hs, FinPt.prr, push_single (K := K.wedge K)]

lemma exists_witness (S : Type) [CommRing S] {V W : ModuleCat.{0} S} (f g : V ⟶ W) :
    ∃ s : ∀ K : FinPt, ((em S).obj V).obj K → ((em S).obj W).obj (K.wedge K),
      (∀ K L (u : K ⟶ L) x, s L (((em S).obj V).map u x) = ((em S).obj W).map (wedgeSelfMap u) (s K x)) ∧
      (∀ K x, ((em S).obj W).map (fold K) (s K x) = ((em S).map (f + g)).app K x) ∧
      (∀ (K : FinPt) x, ((em S).obj W).map (K.prl K) (s K x) = ((em S).map f).app K x) ∧
      ∀ (K : FinPt) x, ((em S).obj W).map (K.prr K) (s K x) = ((em S).map g).app K x := by
  obtain ⟨s, h⟩ := exists_witness_aux f.hom.toAddMonoidHom g.hom.toAddMonoidHom
  exact ⟨fun K => s K, h⟩

theorem additive_H_em (S : Type) [CommRing S] (i : ℕ) : (em S ⋙ disc ⋙ H R i).Additive := by
  refine ⟨fun {V W f g} => ?_⟩
  obtain ⟨s, a1, a2, a3, a4⟩ := exists_witness S f g
  exact H_add R i s a1 a2 a3 a4

lemma T_eventually (i : ℕ) {X : GammaSet₂} {J : Type} (l : Filter J) (π : J → (X ⟶ X)) (h : ∀ K x, ∀ᶠ j in l, (π j).app K x = x) (x) :
    ∀ᶠ j in l, (T R i).map ((freeM R).map (π j)) x = x := by
  have h1 (K x) : ∀ᶠ j in l, ((freeM R).map (π j)).app K x = x := by
    induction x using freeModule_induction_on with
    | zero => simp
    | of x => filter_upwards [h K x] with j e; rw [freeGammaModule_app_generator, e]
    | add x y hx hy => filter_upwards [hx, hy] with j e e'; rw [map_add, e, e']
    | smul r x hx => filter_upwards [hx] with j e; rw [map_smul, e]
  have h2 (n x) : ∀ᶠ j in l, barModuleMap ((freeM R).map (π j)) n x = x := by
    induction x using gen_ind with
    | zero => simp
    | of σ v => filter_upwards [Filter.eventually_all.2 fun k => h1 _ (v k)] with j e; simp only [barMap_gen, e]
    | add x y hx hy => filter_upwards [hx, hy] with j e e'; rw [map_add, e, e']
  have h3 (C : ChainComplex (ModuleCat.{0} R) ℕ) (φ : J → (C ⟶ C)) (h : ∀ x, ∀ᶠ j in l, (φ j).f i x = x) (x) :
      ∀ᶠ j in l, HomologicalComplex.homologyMap (φ j) i x = x := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance x
    filter_upwards [h (C.iCycles i z)] with j e
    refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (φ j) i) z).trans (congrArg (C.homologyπ i) ?_)
    exact (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance
      ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (φ j) i) z).trans e)
  exact h3 _ (fun j => (cx R).map ((freeM R).map (π j))) (h2 _) x

open scoped Classical in
lemma exists_form [∀ K : FinPt, Fintype K] (M : GammaModule R) (ev : ∀ K : FinPt, K → M.obj K →ₗ[R] R)
    (h : ∀ K L (f : K ⟶ L) l, ev L l ∘ₗ (M.map f).hom = ∑ k with f.fn k = some l, ev K k) :
    ∃ u : (T R 0).obj M →ₗ[R] R, ∀ x, u (c1 M x) = ev _ default x := by
  obtain ⟨P, hP⟩ : ∃ P : ∀ K : FinPt, (K → M.obj K) →ₗ[R] R, ∀ K v, P K v = ∑ k, ev K k (v k) :=
    ⟨fun K => ∑ k, ev K k ∘ₗ LinearMap.proj k, by simp⟩
  have key {K L} (f : K ⟶ L) (a b) (ha : a = 𝟙 L) (hb : b = 𝟙 K) (v) : P L (bimap M f a v) = P K (bimap M b f v) := by
    have h' (l x) : ev L l (M.map f x) = ∑ k with f.fn k = some l, ev K k x := by simpa using LinearMap.congr_fun (h K L f l) x
    simp only [ha, hb, hP, bimap_apply, FinPt.id_fn, Option.elim_some, h', Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases f.fn k <;> simp
  let Q (σ : GammaChain (op (.mk 0))) : (σ.tgt → M.obj σ.src) →ₗ[R] R := P σ.src
  obtain ⟨u, hu⟩ := exists_desc M (V := .of R R) (genLift Q) <| gen_ext fun σ v => by
    simp only [LinearMap.comp_apply, face_gen, genLift_gen]
    exact key (K := σ.src) (L := σ.tgt) _ _ _ (σ.fn.map_id _) (σ.fn.map_id _) v
  exact ⟨u.hom, fun x => (hu _).trans ((genLift_gen Q _ _).trans ((hP (Gam.ι.obj g1) fun _ => x).trans (Fintype.sum_unique _)))⟩

theorem exists_steenrod (p : ℕ) [Fact p.Prime] (i : ℕ) : ∃ a : ℕ, (i = 0 → a = 1) ∧
    Nonempty (em (ZMod p) ⋙ disc ⋙ H (ZMod p) i ≅ ∐ fun _ : Fin a => 𝟭 (ModuleCat.{0} (ZMod p))) := by
  suffices ∀ (k : Type) [Field k] [Finite k], (∀ c : k, ∃ n : ℕ, n = c) → ∃ a : ℕ, (i = 0 → a = 1) ∧
    Nonempty (em k ⋙ disc ⋙ H k i ≅ ∐ fun _ : Fin a => 𝟭 (ModuleCat.{0} k)) from this _ ZMod.natCast_zmod_surjective
  intro k _ _ hk
  let F := em k ⋙ freeM k ⋙ T k i
  let e : em k ⋙ disc ⋙ H k i ≅ F := Functor.isoWhiskerLeft _ (torIso k i)
  have := additive_H_em k k i
  have : F.Additive := Functor.additive_of_iso e
  have : F.Linear k := ⟨fun f c => by obtain ⟨n, rfl⟩ := hk c; rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, F.map_nsmul]⟩
  let X := (em k).obj (.of k k)
  have : ∀ K, Finite (X.obj K) := fun K => Finite.of_equiv (K → k) Finsupp.equivFunOnFinite.symm
  have : Finite (F.obj (.of k k)) := finite_T (isZero_T_sigmaCorepresentable k) i ((freeM k).obj X) fun _ => inferInstance
  obtain ⟨e'⟩ := iso_sum F (Module.finBasis k (F.obj (.of k k))) fun V J l π h =>
    T_eventually k i l (fun j => (em k).map (π j)) fun K (v : K →₀ V) =>
      (Filter.eventually_all.2 fun a => h (v a)).mono fun j e => Finsupp.ext e
  refine ⟨_, ?_, ⟨e ≪≫ e'⟩⟩
  rintro rfl
  classical
  have : ∀ K : FinPt, Fintype K := fun K => .ofFinite K
  let co (K : FinPt) (a : K) (v : X.obj K) : k := DFunLike.coe (F := K →₀ k) v a
  have hp {K L : FinPt} (f : K ⟶ L) (l : L) (v : K →₀ k) : push k f v l = ∑ a with f.fn a = some l, v a := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw, Finset.sum_add_distrib]
    | single a c => cases h : f.fn a <;> simp [Finsupp.single_apply, h]
  obtain ⟨u, hu⟩ := exists_form k ((freeM k).obj X) (fun K a => freeModuleLift (co K a)) fun K L f l => freeModule_hom_ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, freeGammaModule_map_generator, freeModuleLift_generator]
    exact hp f l v
  let o : X.obj (Gam.ι.obj g1) := Finsupp.single default (1 : k)
  have ho : co _ default o = 1 := Finsupp.single_eq_same
  refine finrank_eq_one (M := (T k 0).obj ((freeM k).obj X)) (c1 _ (fm k o)) (fun h => ?_) fun w => ?_
  · have := hu (fm k o)
    rw [h, map_zero, freeModuleLift_generator, ho] at this
    exact zero_ne_one this
  · obtain ⟨w, rfl⟩ := c1_surjective _ w
    rw [← Submodule.mem_span_singleton, ← Submodule.mem_comap]
    induction w using freeModule_induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Submodule.smul_mem _ _ hx
    | of v =>
      refine Submodule.mem_comap.2 (Submodule.mem_span_singleton.2 ⟨co _ default v, (assemble_self F _ _).symm.trans ?_⟩)
      refine (map_c1 ((freeM k).map ((em k).map (ray (V := .of k k) (co _ default v)))) _).trans (congrArg _ ?_)
      rw [freeGammaModule_app_generator]
      exact congrArg _ (Finsupp.unique_ext (show co _ default o * co _ default v = co _ default v by rw [ho, one_mul]))

end ArtinAllFields.GammaSpaceModel.Cross
