import Gln.GaussianModel.Cohomology.Window.Sheaf
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Main
import Gln.GaussianModel.Cohomology.Rank.Uniqueness

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
open Submodule (mem_span_singleton)
variable {k : Type} [Field k] {T X Y Z : Variety k} {B B' B'' E S N Λ m n : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring B''] [Algebra k B''] [Ring E] [Algebra k E]
  [Ring Λ] [Algebra k Λ] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Fintype m] [Fintype n] {W : Window X B} {W' : Window Y B'} {W'' : Window Z B''} {W''' : Window T E}
  {ρ σ : B →ₐ[k] S} {t s : S}

@[simp] theorem WindowAlgebraModule.val_actSub_self (U : Submodule S S) (h) (b) (u : U) : ((self ρ).actSub U h b u : S) = u * ρ b := rfl

theorem Test.Pure.inf {d : Test B} {T : B} (h : d.Pure k (.of fun _ _ : Unit => T)) {V : WindowAlgebraModule k Λ B} {U U'} (l : U ≤ U') {s : V.Stable U} {s' : V.Stable U'}
    (r : d.Regular (V.sub U s)) (r' : d.Regular (V.sub U' s')) : U'.map (V.act T) ⊓ U = U.map (V.act T) := by
  refine le_antisymm ?_ (le_inf (Submodule.map_mono l) (Submodule.map_le_iff_le_comap.2 (s T)))
  rintro _ ⟨⟨v, a, rfl⟩, b⟩
  obtain ⟨w, e⟩ := h (f := Submodule.inclusion l) (U := V.sub U s) (V := V.sub U' s') (fun _ _ => rfl) (Submodule.inclusion_injective l) r r' (fun _ => ⟨v, a⟩) (fun _ => ⟨_, b⟩)
    fun _ => by ext; simp [WindowAlgebraModule.mat_apply]
  exact ⟨_, (w ()).2, by simpa [WindowAlgebraModule.mat_apply] using congr(($e ()).1)⟩

theorem Window.regular_prod {ρ : B ⊗[k] B' →ₐ[k] S} : (W.prod W').Regular ρ t ↔ W.Regular (ρ.comp includeLeft) t ∧ W'.Regular (ρ.comp includeRight) t :=
  ⟨fun h => ⟨⟨fun _ => h.1 _, (Test.regular_prod.1 h.2).1⟩, fun _ => h.1 _, (Test.regular_prod.1 h.2).2⟩, fun ⟨h, h'⟩ =>
    ⟨fun b => b.inductionOn (fun a b => by simpa [← map_mul] using (h.1 a).mul_right (h'.1 b)) (by simp +contextual), Test.regular_prod.2 ⟨h.2, h'.2⟩⟩⟩

theorem Window.Regular.idempotent (h : W.Regular ρ t) {e : S} (i : e * e = e) (c : ∀ b, Commute e (ρ b)) (c' : Commute e t) : W.Regular ρ (e * t) := by
  refine ⟨fun b => (c b).mul_left (h.1 b), h.2.retract (f := Submodule.inclusion (Submodule.span_singleton_smul_le S e t))
    (g := (LinearMap.mulRight S e).restrict fun v hv => ?_) (fun _ _ => rfl) (fun b v => Subtype.ext ((c b).right_comm v.1).symm) fun v => ?_⟩
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 hv
    exact mem_span_singleton.2 ⟨r, by simp [c'.eq, mul_assoc]⟩
  · obtain ⟨r, q⟩ := mem_span_singleton.1 v.2
    exact Subtype.ext (show v.1 * e = v by simp [← q, c'.eq, mul_assoc, i])

variable [Norm S] [Neumann S] [Norm N] [Neumann N]

theorem WindowAlgebraModule.linearMapRealRank_ideal (h) (a : Matrix m n B) : linearMapRealRank ((ideal ρ t h).mat a) = mrank (t • a.map ρ) := by
  let p : S →ₗ[S] S ∙ t := .toSpanSingleton S _ ⟨t, Submodule.mem_span_singleton_self t⟩
  have : Surjective p := fun v => (mem_span_singleton.1 v.2).imp fun _ => Subtype.ext
  refine (lrank_eq_realDim (((ideal ρ t h).mat a).rangeRestrict ∘ₗ p.compLeft m) ((S ∙ t).subtype.compLeft n ∘ₗ Submodule.subtype _)
    ((LinearMap.surjective_rangeRestrict _).comp this.comp_left) (Subtype.val_injective.comp_left.comp Subtype.val_injective) fun v => ?_).symm
  ext j
  refine (val_mat ..).trans ?_
  simp [mat_apply, p, Matrix.vecMul, dotProduct, mul_assoc]

theorem WindowAlgebraModule.exists_ideal (V : WindowAlgebraModule k S B) [Module.Finite S V] [Module.Projective S V] (l : rdim S V ≤ 1) (ε : B →ₐ[k] k) :
    ∃ (ρ : B →ₐ[k] S) (t : S) (h : ∀ b, Commute t (ρ b)), t * t = t ∧ ∃ f, (WindowAlgebraModule.ideal ρ t h).IsHom V f ∧ Bijective f := by
  obtain ⟨i, inj⟩ := exists_injective_of_realDim_le (R := S) (M := V) (N := S) (by simpa)
  obtain ⟨p, e⟩ := exists_leftInverse i inj
  have e (v) : p (i v) = v := congr($e v)
  have mi (s v) : s * i v = i (s • v) := (i.map_smul s v).symm
  have mp (s t : S) : s • p t = p (s * t) := (p.map_smul s t).symm
  obtain ⟨f, hf⟩ : ∃ f : B →ₗ[k] S, ∀ s b, s * f b = i (V.act b (p s)) + ε b • (s - i (p s)) :=
    ⟨i.restrictScalars k ∘ₗ V.act.flip (p 1) + ε.toLinearMap.smulRight (1 - i (p 1)), fun s b => by simp [mul_add, mul_sub, mi, ← (V.act b).map_smul, mp, -map_smul]⟩
  have c (b) : Commute (i (p 1)) (f b) := by rw [Commute, SemiconjBy, mi, mp, mul_one, hf, ← one_mul (f b), hf]; simp [e]
  have mul (a b) : f (a * b) = f a * f b := by rw [← one_mul (f (a * b)), ← one_mul (f a), hf, hf, hf]; simp [e, V.act_mul, mul_smul, smul_comm (ε a)]
  have mem (v) : i v ∈ S ∙ i (p 1) := mem_span_singleton.2 ⟨i v, by rw [smul_eq_mul, mi, mp, mul_one, e]⟩
  refine ⟨.ofLinearMap f (by simpa using hf 1 1) mul, i (p 1), c, by rw [mi, mp, mul_one, e], p ∘ₗ (S ∙ i (p 1)).subtype, fun b (v : S ∙ i (p 1)) => show p (v.1 * f b) = V.act b (p v) by simp [hf, e],
    LeftInverse.injective (g := fun v => ⟨i v, mem v⟩) fun (v : S ∙ i (p 1)) => ?_, fun v => ⟨⟨i v, mem v⟩, e v⟩⟩
  · obtain ⟨r, q⟩ := mem_span_singleton.1 v.2
    exact Subtype.ext (show i (p v) = v by rw [← q, map_smul, map_smul, e])

namespace Window

theorem regular_iff : W.Regular ρ t ↔ (∀ b, Commute t (ρ b)) ∧ 2 * mrank (t • W.test.mat.map ρ) = Fintype.card W.test.idx * ‖t‖ := by
  have e (h) : W.test.Regular (.ideal ρ t h) ↔ 2 * mrank (t • W.test.mat.map ρ) = Fintype.card W.test.idx * ‖t‖ := by
    rw [Test.regular_iff_exact, exact_iff_linearMapRealRank, WindowAlgebraModule.linearMapRealRank_ideal, two_mul, and_iff_right (LinearMap.ext W.test.mat_mat)]; simp
  exact ⟨fun h => ⟨h.1, (e _).1 h.2⟩, fun h => ⟨h.1, (e _).2 h.2⟩⟩

@[simp] theorem regular_map (φ : S →ₐ[k] N) : W.Regular (φ.comp ρ) (φ t) ↔ W.Regular ρ t := by
  rw [regular_iff, regular_iff, show φ t • W.test.mat.map (φ.comp ρ) = (t • W.test.mat.map ρ).map φ by ext; simp, mrank_map, Neumann.norm_map]
  simp [commute_map_iff (Neumann.injective φ)]

variable [T.Projective] [X.Projective] [Y.Projective] [Z.Projective]

variable (W) in
theorem exists_norm_cl_le : ∃ C ≥ (0 : ℝ), ∀ (S : Type) [Ring S] [Algebra k S] [Norm S] [Neumann S] (ρ : B →ₐ[k] S) (t : S), W.Regular ρ t → ‖W.cl ρ t‖ ≤ C * ‖t‖ :=
  W.exists_norm_clMod_le.imp fun _ => .imp_right fun b S _ _ _ _ ρ t h => by simpa [cl_def _ h.1] using b S _ h.2

theorem Regular.congr (h : W.Regular ρ t) (c : ∀ b, Commute s (σ b)) (u : S) (e : ∀ b, t * ρ b * u = t * u * σ b) (m : t * u ∈ S ∙ s) (r : ‖t * u‖ = ‖t‖) (r' : ‖s‖ = ‖t‖) :
    W.Regular σ s ∧ W.cl σ s = W.cl ρ t := by
  have q : (S ∙ t).map (.mulRight S u) = S ∙ s := by
    rw [Submodule.map_span, Set.image_singleton]; exact eq_of_le_of_realDim_le ((Submodule.span_singleton_le_iff_mem ..).2 m) (by simp [r, r'])
  let f : (S ∙ t) →ₗ[S] S ∙ s := (LinearMap.mulRight S u).restrict (Submodule.map_le_iff_le_comap.1 q.le)
  have o : Surjective f := fun v => let ⟨w, a, b⟩ := q.ge v.2; ⟨⟨w, a⟩, Subtype.ext b⟩
  have b : Bijective f := ⟨injective_iff_linearMapRealRank.2 (by simp [linearMapRealRank_of_surjective o, r']), o⟩
  have hom : (WindowAlgebraModule.ideal ρ t h.1).IsHom (.ideal σ s c) f := fun b v => by
    obtain ⟨r, q⟩ := mem_span_singleton.1 v.2
    exact Subtype.ext (show v.1 * ρ b * u = v * u * σ b by simpa [← q, mul_assoc] using congr(r * $(e b)))
  exact ⟨⟨c, (Test.regular_congr hom b).1 h.2⟩, by rw [cl_def _ c, cl_def _ h.1, clMod_congr hom b]⟩

theorem regular_sum {ι : Type} [Fintype ι] {e : ι → S} (o : CompleteOrthogonalIdempotents e) (c : ∀ i, Commute (e i) t) (h : ∀ i, W.Regular ρ (e i * t)) :
    W.Regular ρ t ∧ W.cl ρ t = ∑ i, W.cl ρ (e i * t) := by
  classical
  have sum : ∑ i, e i * t = t := by rw [← Finset.sum_mul, o.complete, one_mul]
  have comm (b) : Commute t (ρ b) := sum ▸ .sum_left _ _ _ fun i _ => (h i).1 b
  let f : (∀ i, S ∙ (e i * t)) →ₗ[S] S ∙ t := ∑ i, Submodule.inclusion (Submodule.span_singleton_smul_le S (e i) t) ∘ₗ .proj i
  have val (v) : (f v).1 = ∑ i, (v i).1 := by simp [f]
  have hom : (WindowAlgebraModule.pi fun i => .ideal ρ _ (h i).1).IsHom (.ideal ρ t comm) f := fun b v =>
    Subtype.ext ((val _).trans ((Finset.sum_mul _ (fun i => (v i).1) (ρ b)).symm.trans (congrArg (· * ρ b) (val v).symm)))
  have inv (v i) : (f v).1 * e i = v i := by
    choose r q using fun i => mem_span_singleton.1 (v i).2
    simp [val, ← q, Finset.sum_mul, (c _).eq, mul_assoc, o.mul_eq]
  have b : Bijective f := ⟨fun v w q => by ext i; rw [← inv, q, inv], fun v => let ⟨r, q⟩ := mem_span_singleton.1 v.2
    ⟨fun i => ⟨_, mem_span_singleton.2 ⟨r, rfl⟩⟩, by ext; rw [val, ← Finset.smul_sum, sum, q]⟩⟩
  exact ⟨⟨comm, (Test.regular_congr hom b).1 (.pi fun i => (h i).2)⟩, by
    rw [cl_def _ comm, ← clMod_congr hom b, clMod_pi fun i => (h i).2]; exact Finset.sum_congr rfl fun i _ => (cl_def ..).symm⟩

theorem Regular.swap {ρ : B ⊗[k] B' →ₐ[k] S} (h : (W.prod W').Regular ρ t) {σ : B' ⊗[k] B →ₐ[k] S} (e : ∀ b b', σ (b' ⊗ₜ b) = ρ (b ⊗ₜ b')) :
    (W'.prod W).Regular σ t ∧ (W'.prod W).cl σ t = ClassSpace.pull ((Y.snd X).pair (Y.fst X)) ((W.prod W').cl ρ t) := by
  obtain rfl : σ = ρ.comp (Algebra.TensorProduct.comm k B' B) := Algebra.TensorProduct.ext' fun _ _ => e ..
  refine ⟨regular_prod.2 (regular_prod.1 h).symm, ?_⟩
  rw [cl_def _ h.1, cl_def _ (ρ := ρ.comp _) fun _ => h.1 _, ← ClassSpace.push_eq_pull (f := (X.snd Y).pair (X.fst Y)) (by simp) (by simp)]
  exact clMod_equiv (W := W'.prod W) h.2 _ _ ((Y.snd X).pair (Y.fst X)) (by simp) (.prodComm ..) (fun _ => mul_comm ..) (fun _ => by dsimp only [Equiv.prodComm_apply, Prod.swap]; product_degrees) fun _ => FormMatrixWithCoefficients.slice_swap ..

theorem clMod_assoc {V : WindowAlgebraModule k S (B ⊗[k] (B' ⊗[k] B''))} [Module.Finite S V] [Module.Projective S V] (h : (W.prod (W'.prod W'')).test.Regular V) :
    ((W.prod W').prod W'').clMod (V.comap (Algebra.TensorProduct.assoc k k k B B' B'')) =
      ClassSpace.pull (((X.fst Y).comp ((X.prod Y).fst Z)).pair ((X.snd Y).prodMap (.id Z))) ((W.prod (W'.prod W'')).clMod V) := by
  let p := ((Map.id X).prodMap (Y.fst Z)).pair ((Y.snd Z).comp (X.snd _))
  let q := ((X.fst Y).comp ((X.prod Y).fst Z)).pair ((X.snd Y).prodMap (.id Z))
  have pq : p.comp q = .id _ := by simp [p, q]
  have qp : q.comp p = .id _ := by simp [p, q]
  have deg (a b c) : (a, b, c) = p.deg ((a, b), c) := by simp only [p, Map.prodMap]; product_degrees
  rw [← ClassSpace.push_eq_pull pq qp]
  refine clMod_equiv h _ p q qp (.prodAssoc ..) (fun _ => (mul_assoc ..).symm) (fun _ => deg ..) fun _ =>
    FormMatrixWithCoefficients.slice_equiv _ _ _ _ p q pq qp (.prodAssoc ..) (.symm (.prodAssoc ..)) (fun _ _ => .prodAssoc ..) (fun _ => deg ..) (fun _ _ _ => ?_) fun _ _ _ => rfl
  change outer _ (outer _ _) = p.ring (outer (outer _ _) _)
  dsimp only [p]; outer_forms; rfl

theorem Regular.assoc {ρ : B ⊗[k] (B' ⊗[k] B'') →ₐ[k] S} (h : (W.prod (W'.prod W'')).Regular ρ t) {σ : (B ⊗[k] B') ⊗[k] B'' →ₐ[k] S}
    (e : ∀ a b c, σ ((a ⊗ₜ b) ⊗ₜ c) = ρ (a ⊗ₜ (b ⊗ₜ c))) : ((W.prod W').prod W'').Regular σ t ∧
      ((W.prod W').prod W'').cl σ t = ClassSpace.pull (((X.fst Y).comp ((X.prod Y).fst Z)).pair ((X.snd Y).prodMap (.id Z))) ((W.prod (W'.prod W'')).cl ρ t) := by
  obtain rfl : σ = ρ.comp (Algebra.TensorProduct.assoc k k k B B' B'') := AlgHom.toLinearMap_injective (ext_threefold e)
  have ⟨a, b⟩ := regular_prod.1 h
  refine ⟨regular_prod.2 ⟨regular_prod.2 ⟨a, (regular_prod.1 b).1⟩, (regular_prod.1 b).2⟩, ?_⟩
  rw [cl_def _ h.1, cl_def _ (ρ := ρ.comp _) fun _ => h.1 _]
  rw [← clMod_assoc (V := .ideal ρ t h.1) h.2]
  exact clMod_congr (f := LinearMap.id (M := S ∙ t)) (fun _ _ => rfl) bijective_id

set_option maxHeartbeats 800000 in
theorem Regular.shuffle {ρ : (B ⊗[k] B') ⊗[k] (B'' ⊗[k] E) →ₐ[k] S}
    (h : ((W.prod W').prod (W''.prod W''')).Regular ρ t) {σ : (B ⊗[k] B'') ⊗[k] (B' ⊗[k] E) →ₐ[k] S} (e : ∀ a b c d, σ ((a ⊗ₜ c) ⊗ₜ (b ⊗ₜ d)) = ρ ((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d))) :
    ((W.prod W'').prod (W'.prod W''')).Regular σ t ∧ ((W.prod W'').prod (W'.prod W''')).cl σ t =
      ClassSpace.pull (((X.fst Z).prodMap (Y.fst T)).pair ((X.snd Z).prodMap (Y.snd T))) (((W.prod W').prod (W''.prod W''')).cl ρ t) := by
  let φ := (Algebra.TensorProduct.tensorTensorTensorComm k k k k B B'' B' E).toAlgHom
  obtain rfl : σ = ρ.comp φ := AlgHom.toLinearMap_injective (ext_fourfold' fun _ _ _ _ => e ..)
  have ⟨⟨a, b⟩, c, d⟩ := (regular_prod.1 h).imp regular_prod.1 regular_prod.1
  refine ⟨regular_prod.2 ⟨regular_prod.2 ⟨a, c⟩, regular_prod.2 ⟨b, d⟩⟩, ?_⟩
  let p := ((X.fst Y).prodMap (Z.fst T)).pair ((X.snd Y).prodMap (Z.snd T))
  let q := ((X.fst Z).prodMap (Y.fst T)).pair ((X.snd Z).prodMap (Y.snd T))
  have pq : p.comp q = .id _ := by simp [p, q]
  have qp : q.comp p = .id _ := by simp [p, q]
  have deg (a b c d) : ((a, b), c, d) = p.deg ((a, c), b, d) := by simp only [p, Map.prodMap]; product_degrees
  rw [cl_def _ h.1, cl_def _ (ρ := ρ.comp _) fun _ => h.1 _, ← ClassSpace.push_eq_pull pq qp]
  refine clMod_equiv (W := (W.prod W'').prod (W'.prod W''')) h.2 φ p q qp (.prodProdProdComm ..) (fun _ => mul_mul_mul_comm ..) (fun _ => deg ..) fun _ =>
    FormMatrixWithCoefficients.slice_equiv _ _ _ _ p q pq qp (.prodProdProdComm ..) (.prodProdProdComm ..) (fun _ _ => .prodProdProdComm ..)
      (fun _ => deg ..) (fun _ _ _ => ?_) fun _ _ _ => rfl
  change outer (outer _ _) (outer _ _) = p.ring (outer (outer _ _) (outer _ _))
  dsimp only [p]; outer_forms; rfl

end Window
end GaussianCohomology
