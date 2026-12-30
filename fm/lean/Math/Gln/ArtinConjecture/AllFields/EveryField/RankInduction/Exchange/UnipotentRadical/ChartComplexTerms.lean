import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.GradedMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StandardResolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory MonoidalCategory Sh Function Topology
variable {R G ι : Type} [CommRing R] [Group G] [TopologicalSpace G]

section
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {I : Ideal R} {g : M →ₗ[R] N}

theorem Red.kills (h : Red I g) : ∀ r ∈ I, ∀ y : N, r • y = 0 := fun r m => h.surj.forall.2 fun x =>
  (g.map_smul r x).symm.trans (h.ker.ge (Submodule.smul_mem_smul m trivial))

theorem Red.of (surj : Surjective g) (kills : ∀ r ∈ I, ∀ y : N, r • y = 0) (ker : ∀ x, g x = 0 → x ∈ I • (⊤ : Submodule R M)) : Red I g :=
  ⟨surj, le_antisymm ker (Submodule.smul_le.2 fun r m x _ => (g.map_smul r x).trans (kills r m _))⟩

theorem small (g : M →ₗ[R] N) {x} (h : x ∈ I • (⊤ : Submodule R M)) : g x ∈ I • (⊤ : Submodule R N) := Submodule.smul_top_le_comap_smul_top I g h
end

def IsTermwiseSmooth (V : RepCochainComplex R G) : Prop := ∀ a, IsSmoothRep (V.X a)

structure Plain (F : RepCochainComplex R G ⥤ ModuleCat.{0} R) : Prop where
  contr : ∀ ⦃U V W⦄ (f : U ⟶ V) (g : V ⟶ W), IsTermwiseSmooth U → IsTermwiseSmooth V → IsTermwiseSmooth W → (∀ a, Contr (f.f a).hom.toLinearMap (g.f a).hom.toLinearMap) → Contr (F.map f).hom (F.map g).hom
  red : ∀ ⦃V W I⦄ (g : V ⟶ W), IsTermwiseSmooth V → (∀ a, Red I (g.f a).hom.toLinearMap) → Red I (F.map g).hom

theorem isSm_of_surjective {V W : Rep.{0} R G} (g : V ⟶ W) (h : IsSmoothRep V) (s : Surjective g.hom) : IsSmoothRep W := s.forall.2 fun x =>
  (h x).mono fun _ e => by rw [← Rep.hom_comm_apply, e]

theorem Plain.sum {F : RepCochainComplex R G ⥤ ModuleCat.{0} R} {E : ι → RepCochainComplex R G ⥤ ModuleCat.{0} R} (h : ∀ j, Plain (E j)) (a : ∀ j V, F.obj V →ₗ[R] (E j).obj V)
    (b : ∀ j V, IsTermwiseSmooth V → (E j).obj V →ₗ[R] F.obj V) (na : ∀ j V W (f : V ⟶ W) x, a j W ((F.map f).hom x) = ((E j).map f).hom (a j V x))
    (nb : ∀ j V W v w (f : V ⟶ W) x, (F.map f).hom (b j V v x) = b j W w (((E j).map f).hom x))
    (gen : ∀ V v x, x ∈ AddSubmonoid.closure {x | ∃ j, b j V v (a j V x) = x ∧ ∀ k ≠ j, a k V x = 0}) : Plain F := by
  have ind : ∀ V v (P : Submodule R (F.obj V)), (∀ j x, b j V v (a j V x) = x → (∀ k ≠ j, a k V x = 0) → x ∈ P) → ∀ x, x ∈ P :=
    fun V v P k x => (AddSubmonoid.closure_le (S := P.toAddSubmonoid)).2 (by rintro x ⟨j, e, z⟩; exact k j x e z) (gen V v x)
  have fin : ∀ V, IsTermwiseSmooth V → ∀ x, ∀ᶠ j in .cofinite, a j V x = 0 := fun V v x => by
    induction gen V v x using AddSubmonoid.closure_induction with
    | mem x h => obtain ⟨j, -, z⟩ := h; exact (Filter.eventually_cofinite_ne j).mono z
    | zero => simp
    | add x y _ _ h k => exact (h.and k).mono fun j e => by simp [e.1, e.2]
  have glue : ∀ V, IsTermwiseSmooth V → ∀ U (s : ∀ j, (E j).obj V →ₗ[R] F.obj U), ∃ S : F.obj V →ₗ[R] F.obj U, (∀ x, S x = ∑ᶠ j, s j (a j V x)) ∧
      ∀ j x, (∀ k ≠ j, a k V x = 0) → S x = s j (a j V x) := fun V v U s => by
    have f : ∀ x, (support fun j => s j (a j V x)).Finite := fun x => Filter.eventually_cofinite.1 ((fin V v x).mono fun j e => by simp [e])
    exact ⟨⟨⟨fun x => ∑ᶠ j, s j (a j V x), fun x y => by simp only [map_add, finsum_add_distrib (f x) (f y)]⟩,
      fun r x => by simp [smul_finsum' r (f x)]⟩, fun _ => rfl, fun j x z => finsum_eq_single (fun j => s j (a j V x)) j fun k n => by simp [z k n]⟩
  refine ⟨fun U V W f g u v w c => ?_, fun V W I g v r => ?_⟩
  · choose s t e using fun j => (h j).contr f g u v w c
    obtain ⟨S, -, hS⟩ := glue V v U fun j => b j U u ∘ₗ s j
    obtain ⟨T, -, hT⟩ := glue W w V fun j => b j V v ∘ₗ t j
    refine ⟨S, T, ind V v (LinearMap.eqLocus ((F.map f).hom ∘ₗ S + T ∘ₗ (F.map g).hom) LinearMap.id) fun j x k z => ?_⟩
    show (F.map f).hom (S x) + T ((F.map g).hom x) = x
    rw [hS j x z, hT j _ fun k n => by rw [na, z k n, map_zero], LinearMap.comp_apply, LinearMap.comp_apply, nb j U V u v, na, ← map_add, e, k]
  · have w : IsTermwiseSmooth W := fun a => isSm_of_surjective _ (v a) (r a).surj
    have rj := fun j => (h j).red g v r
    refine .of (ind W w (LinearMap.range (F.map g).hom) fun j x k _ => ?_) (fun c m => ind W w (Submodule.torsionBy R _ c) fun j x k _ => ?_) fun x z => ?_
    · obtain ⟨y, e⟩ := (rj j).surj (a j W x)
      exact ⟨b j V v y, by rw [nb j V W v w, e, k]⟩
    · rw [Submodule.mem_torsionBy_iff, ← k, ← map_smul, (rj j).kills c m, map_zero]
    · obtain ⟨S, e, hS⟩ := glue V v V (b · V v)
      rw [← show S x = x from ind V v (LinearMap.eqLocus S LinearMap.id) (fun j x k z => (hS j x z).trans k) x, e]
      exact finsum_induction (· ∈ I • (⊤ : Submodule R (F.obj V))) (zero_mem _) (fun _ _ => add_mem) fun j =>
        small _ ((rj j).ker.le (by rw [LinearMap.mem_ker, ← na, z, map_zero]))

theorem Plain.retract {F E : RepCochainComplex R G ⥤ ModuleCat.{0} R} (h : Plain E) (a : ∀ V, F.obj V →ₗ[R] E.obj V)
    (b : ∀ V, IsTermwiseSmooth V → E.obj V →ₗ[R] F.obj V) (na : ∀ V W (f : V ⟶ W) x, a W ((F.map f).hom x) = (E.map f).hom (a V x))
    (nb : ∀ V W v w (f : V ⟶ W) x, (F.map f).hom (b V v x) = b W w ((E.map f).hom x)) (e : ∀ V v x, b V v (a V x) = x) : Plain F :=
  .sum (ι := Unit) (fun _ => h) (fun _ => a) (fun _ => b) (fun _ => na) (fun _ => nb) fun V v x => AddSubmonoid.subset_closure ⟨(), e V v x, by simp⟩

@[reducible] def bare : Rep.{0} R G ⥤ ModuleCat.{0} R := ⟨fun V => .of R V, fun f => ModuleCat.ofHom f.hom.toLinearMap, fun _ => rfl, fun _ _ => rfl⟩

structure PlainR (F : RepCochainComplex R G ⥤ Rep.{0} R G) : Prop where
  plain : Plain (F ⋙ bare)
  sm : ∀ V, IsTermwiseSmooth V → IsSmoothRep (F.obj V)

open HomologicalComplex (eval)

theorem plainR_tensor {C : Rep.{0} R G} (h : IsSmoothRep C) (n : ℤ) : PlainR (eval _ _ n ⋙ tensorRight C) := by
  refine ⟨⟨fun U V W f g _ _ _ c => ?_, fun V W I g _ r => ?_⟩, fun V v x => ?_⟩
  · show Contr ((f.f n).hom.toLinearMap.rTensor C) ((g.f n).hom.toLinearMap.rTensor C)
    obtain ⟨s, t, e⟩ := c n
    refine ⟨s.rTensor C, t.rTensor C, fun x => ?_⟩
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.add_apply, ← LinearMap.rTensor_add,
      show (f.f n).hom.toLinearMap ∘ₗ s + t ∘ₗ (g.f n).hom.toLinearMap = .id from LinearMap.ext e, LinearMap.rTensor_id_apply]
  · show Red I ((g.f n).hom.toLinearMap.rTensor C)
    refine .of (LinearMap.rTensor_surjective _ (r n).surj) (fun c m y => ?_) fun x z => ?_
    · induction y with
      | zero => simp
      | tmul x y => rw [TensorProduct.smul_tmul', (r n).kills c m, TensorProduct.zero_tmul]
      | add x y a b => rw [smul_add, a, b, add_zero]
    · obtain ⟨y, rfl⟩ := (rTensor_exact C (LinearMap.exact_subtype_ker_map _) (r n).surj x).1 z
      clear z
      induction y with
      | zero => simp
      | tmul x y => exact small ((TensorProduct.mk R (V.X n) C).flip y) ((r n).ker.le x.2)
      | add x y a b => rw [map_add]; exact add_mem a b
  · revert x
    show ∀ x : TensorProduct R (V.X n) C, ∀ᶠ g in 𝓝 1, TensorProduct.map ((V.X n).ρ g) (C.ρ g) x = x
    intro x
    induction x with
    | zero => simp
    | tmul x y => filter_upwards [v n x, h y] with g a b; rw [TensorProduct.map_tmul, a, b]
    | add x y a b => filter_upwards [a, b] with g a b; rw [map_add, a, b]

theorem PlainR.biprod {F E E' : RepCochainComplex R G ⥤ Rep.{0} R G} (h : PlainR E) (h' : PlainR E') (a : F ⟶ E) (a' : F ⟶ E') (b : E ⟶ F) (b' : E' ⟶ F)
    (e : ∀ V, a.app V ≫ b.app V + a'.app V ≫ b'.app V = 𝟙 _ ∧ b.app V ≫ a'.app V = 0 ∧ b'.app V ≫ a.app V = 0) : PlainR F := by
  have e0 : ∀ V x, (b.app V).hom ((a.app V).hom x) + (b'.app V).hom ((a'.app V).hom x) = x := fun V x => congr($((e V).1).hom x)
  have e1 : ∀ V x, (a'.app V).hom ((b.app V).hom x) = 0 := fun V x => congr($((e V).2.1).hom x)
  have e2 : ∀ V x, (a.app V).hom ((b'.app V).hom x) = 0 := fun V x => congr($((e V).2.2).hom x)
  let A : ∀ j, F ⟶ cond j E E' := fun | true => a | false => a'
  let B : ∀ j, cond j E E' ⟶ F := fun | true => b | false => b'
  refine ⟨.sum (E := fun j => cond j E E' ⋙ bare) (Bool.forall_bool.2 ⟨h'.1, h.1⟩) (fun j V => ((A j).app V).hom.toLinearMap)
    (fun j V _ => ((B j).app V).hom.toLinearMap) (fun j V W f x => congr($((A j).naturality f).hom x))
    (fun j V W _ _ f x => congr($((B j).naturality f).hom x).symm) fun V _ (x : F.obj V) => ?_, fun V v x => ?_⟩ <;> rw [← e0 V x]
  · have k := e0 V ((b.app V).hom ((a.app V).hom x))
    have k' := e0 V ((b'.app V).hom ((a'.app V).hom x))
    simp only [e1, e2, map_zero, add_zero, zero_add] at k k'
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨true, k, fun | false, _ => e1 V _⟩) (AddSubmonoid.subset_closure ⟨false, k', fun | true, _ => e2 V _⟩)
  · filter_upwards [h.sm V v ((a.app V).hom x), h'.sm V v ((a'.app V).hom x)] with g k k'
    rw [map_add, ← Rep.hom_comm_apply, k, ← Rep.hom_comm_apply, k']

open CochainComplex CochainComplex.mappingCone in
theorem plainR_cone (Z : RepCochainComplex R G ⥤ Kos ι (Rep.{0} R G)) (k : ι) (h : ∀ n, PlainR (Z ⋙ under ⋙ eval _ _ n)) (n) :
    PlainR ((Z ⋙ Kos.cone k) ⋙ under ⋙ eval _ _ n) := by
  have nat : ∀ {A B : RepCochainComplex R G} {u : A ⟶ A} {v : B ⟶ B} {f : A ⟶ B} (c : u ≫ f = f ≫ v),
      (map u v f f c).f n ≫ (fst v).1.v n _ rfl = (fst u).1.v n _ rfl ≫ f.f _ ∧
      (map u v f f c).f n ≫ (snd v).v n n (add_zero n) = (snd u).v n n (add_zero n) ≫ f.f _ ∧
      f.f (n + 1) ≫ (inl v).v _ n (by omega) = (inl u).v _ n (by omega) ≫ (map u v f f c).f n ∧ f.f n ≫ (inr v).f n = (inr u).f n ≫ (map u v f f c).f n :=
    fun {A B u v f} c => by simp [ext_from_iff u (n + 1) n rfl, mappingCone.map]
  exact (h (n + 1)).biprod (h n) ⟨fun V => (fst ((Z.obj V).U k)).1.v n _ rfl, fun _ _ f => (nat ((Z.map f).2 k)).1⟩
    ⟨fun V => (snd ((Z.obj V).U k)).v n n (add_zero n), fun _ _ f => (nat ((Z.map f).2 k)).2.1⟩
    ⟨fun V => (inl ((Z.obj V).U k)).v (n + 1) n (by omega), fun _ _ f => (nat ((Z.map f).2 k)).2.2.1⟩
    ⟨fun V => (inr ((Z.obj V).U k)).f n, fun _ _ f => (nat ((Z.map f).2 k)).2.2.2⟩
    fun V => ⟨id_X ((Z.obj V).U k) n _ rfl, inl_v_snd_v ((Z.obj V).U k) (n + 1) n (by omega), inr_f_fst_v ((Z.obj V).U k) n _ rfl⟩

theorem plainR_kos [Fintype ι] (Z : RepCochainComplex R G ⥤ Kos ι (Rep.{0} R G)) (h : ∀ n, PlainR (Z ⋙ under ⋙ eval _ _ n)) : ∀ n, PlainR ((Z ⋙ kos) ⋙ eval _ _ n) := by
  suffices ∀ l n, PlainR ((Z ⋙ Kos.cones l) ⋙ under ⋙ eval _ _ n) from this Finset.univ.toList
  intro l
  induction l with
  | nil => exact h
  | cons k l ih => exact plainR_cone _ k ih

theorem plain_tot (Ψ : RepCochainComplex R G ⥤ RepCochainComplex R G) (Φ : Rep.{0} R G ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (h : ∀ a b, Plain ((Ψ ⋙ eval _ _ a) ⋙ Φ ⋙ eval _ _ b)) (n : ℤ) :
    Plain ((Ψ ⋙ tot Φ) ⋙ eval _ _ n) := by
  have : ∀ (V : RepCochainComplex R G) (j : ℤ), ∃ q : ((tot Φ).obj V).X n ⟶ (Φ.obj (V.X j)).X (n - j), totOf Φ V j _ n ≫ q = 𝟙 _ ∧ ∀ k ≠ j, totOf Φ V k (n - k) n ≫ q = 0 :=
    fun V j => ⟨totDesc Φ n fun a b => if e : a = j ∧ b = n - j then eqToHom (by rw [e.1, e.2]) else 0, by rw [totOf_desc (by omega)]; simp,
      fun k ne => by rw [totOf_desc (by omega)]; simp [ne]⟩
  choose q same other using this
  have nat : ∀ {V W} (f : V ⟶ W) j, ((tot Φ).map f).f n ≫ q W j = q V j ≫ (Φ.map (f.f j)).f _ := fun f j => tot_ext fun a b e => by
    obtain rfl : b = n - a := by omega
    rw [totOf_map_assoc, ← Category.assoc _ (q _ j)]
    obtain rfl | ne := eq_or_ne a j
    · simp [same]
    · simp [other _ _ _ ne]
  refine .sum (fun j => h j (n - j)) (fun j V => (q (Ψ.obj V) j).hom) (fun j V _ => (totOf Φ (Ψ.obj V) j _ n).hom)
    (fun j V W f x => congr($(nat (Ψ.map f) j).hom x)) (fun j V W _ _ f x => congr($(totOf_map (Φ := Φ) (a := j) (b := n - j) (n := n) (Ψ.map f)).hom x))
    fun V _ (x : ((tot Φ).obj (Ψ.obj V)).X n) => ?_
  induction x using tot_induction with
  | add _ _ a b => exact AddSubmonoid.add_mem _ a b
  | of a b e y =>
    obtain rfl : b = n - a := by omega
    exact AddSubmonoid.subset_closure ⟨a, congrArg (totOf Φ (Ψ.obj V) a _ n).hom congr($(same (Ψ.obj V) a).hom y), fun k ne => congr($(other (Ψ.obj V) k a ne.symm).hom y)⟩
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
