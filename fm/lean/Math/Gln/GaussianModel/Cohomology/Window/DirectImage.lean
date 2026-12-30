import Gln.GaussianModel.Cohomology.Window.GradedPart
import Gln.GaussianModel.Cohomology.Motive.ProductMaps
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
open RamanujanBound RamanujanBound.Variety Function TensorProduct
variable {k : Type} [Field k] {X Y Z : Variety k} {Λ B B' : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

namespace GaussianCohomology.Window

def Slice (p : Map Z Y) (g : Z.G) (N : Y.Rep Λ) (M : Z.Rep Λ) : Prop :=
  ∃ f : N →ₛₗ[p.ring] M, (∀ r n, f (N.act r n) = M.act r (f n)) ∧ ∀ y, Set.BijOn f (N.deg y) (M.deg (p.deg y + g))

abbrev pullSystem {σ : Type} (p : Map Z Y) (S : Y.System σ) : Z.System σ :=
  ⟨p.deg S.deg, p.ring ∘ S.val, fun s => p.map_mem (S.mem s), p.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono S.irr_le).trans <| by
    rw [Set.range_comp, ← Ideal.map_span]; exact Ideal.map_radical_le _⟩

variable {p : Map Z Y} {g : Z.G} {N : Y.Rep Λ} {M : Z.Rep Λ}

theorem Slice.comp {q : Map X Z} {L : X.Rep Λ} (h : Slice p g N M) (h' : Slice q 0 M L) : Slice (p.comp q) (q.deg g) N L := by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨f', a', b'⟩ := h'
  exact ⟨⟨⟨f' ∘ f, by simp⟩, by simp⟩, by simp [a, a'], fun y => by simpa using (b' _).comp (b y)⟩

theorem Slice.koszulExact (h : Slice p g N M) {σ : Type} [LinearOrder σ] {S : Y.System σ} {i y} (e : N.KoszulExact S.form i y) :
    M.KoszulExact (pullSystem p S).form i (p.deg y + g) := fun c hc z => by
  obtain ⟨f, -, b⟩ := h
  choose n m q using fun T => (b (y + ∑ j ∈ T, (S.form j).deg)).surjOn (M.mem_of_eq (hc.mem T) (by simp; abel))
  have d (n T) : f (Koszul.d S.val n T) = Koszul.d (pullSystem p S).val (fun T => f (n T)) T := by simp [Koszul.d_apply]
  have hn : N.Cochain S.form i y n := ⟨m, fun T h => (b _).injOn (m T) (zero_mem _) (by simp [q, hc.zero T h])⟩
  obtain ⟨w, hw⟩ := e n hn <| funext fun T => (b _).injOn (hn.d.mem T) (zero_mem _) ((d n T).trans (by simpa [q, comp_def] using congrFun z T))
  exact ⟨_, funext fun T => (d w T).symm.trans ((congrArg f (congrFun hw T)).trans (q T))⟩

end Window

namespace FormMatrixWithCoefficients
open Window

theorem slice (u : FormMatrixWithCoefficients Y B) (U : WindowAlgebraModule k Λ B) (p : Map Z Y) (g : Z.G) (M : Z.Rep Λ) {T : Type} [AddCommGroup T] (e : M →+ T) (he : Injective e)
    (Ψ : (u.tgt → Y.A ⊗[k] U) →+ T) (inj : Injective Ψ) (G : u.src → U → M) (eq : ∀ i (a : Y.A) w, Ψ (a • u.gen U i w) = e (p.ring a • G i w))
    (act : ∀ r i w, G i (r • w) = M.act r (G i w)) (mem : ∀ i w, G i w ∈ M.deg (g - p.deg (u.ds i)))
    (span : ∀ y (A : AddSubmonoid M), (∀ i, ∀ a ∈ Y.deg (y + u.ds i), ∀ w, p.ring a • G i w ∈ A) → ∀ m ∈ M.deg (p.deg y + g), m ∈ A) : Slice p g (u.rep U) M := by
  have ex (x : u.rep U) : ∃ m, e m = Ψ x.1 := induction x ⟨0, by simp⟩ (fun _ _ ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by simp [a, b]⟩) fun i a w => ⟨_, (eq i a w).symm⟩
  choose f hf using ex
  let F : u.rep U →+ M := .mk' f fun _ _ => he (by simp [hf])
  have v (i a w) : F (a • u.elt U i w) = p.ring a • G i w := he ((hf _).trans (eq ..))
  have i : Injective F := fun x y q => Subtype.ext (inj (by rw [← hf, ← hf]; exact congrArg e q))
  clear_value F
  refine ⟨⟨F, fun b x => ?_⟩, fun r x => ?_, fun y => ⟨fun x hx => ?_, i.injOn,
    span y (((u.rep U).deg y).toAddSubmonoid.map F) fun i a ha w => ⟨_, u.smul_element_mem_deg U ha w, v ..⟩⟩⟩
  · change F _ = _ • F x
    exact induction x (by simp) (fun _ _ a b => by simp only [smul_add, map_add, a, b]) fun i a w => by rw [smul_smul, v, v, map_mul, mul_smul]
  · change F _ = M.act r (F x)
    exact induction x (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b]) fun i a w => by rw [map_smul, act_element_eq_element_smul, v, v, act, map_smul]
  · change F x ∈ M.deg _
    exact deg_induction hx (by simp) (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun i a ha w => by
      rw [v]; exact M.smul_mem' (p.map_mem ha) (mem i w) (by simp)

theorem slice_equiv (u : FormMatrixWithCoefficients Y B) (u' : FormMatrixWithCoefficients Z B') (V : WindowAlgebraModule k Λ B') (φ : B →ₐ[k] B') (p : Map Z Y) [p.Linear] (q : Map Y Z) (pq : p.comp q = .id Y) (qp : q.comp p = .id Z)
    (es : u.src ≃ u'.src) (et : u'.tgt ≃ u.tgt) (ep : ∀ i j, u.terms i (et j) ≃ u'.terms (es i) j) (deg : ∀ i, u'.ds (es i) = p.deg (u.ds i))
    (form : ∀ i j t, u'.form _ _ (ep i j t) = p.ring (u.form _ _ t)) (coef : ∀ i j t, u'.coef _ _ (ep i j t) = φ (u.coef _ _ t)) :
    Slice p 0 (u.rep (V.comap φ)) (u'.rep V) := by
  have i : Injective (p.alg.toLinearMap.rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (LeftInverse.injective (g := q.ring) fun a => congr(($pq).ring a))
  refine u.slice (V.comap φ) p 0 (u'.rep V) (u'.lin V).range.subtype.toAddMonoidHom Subtype.val_injective
    (.mk' (fun x j => p.alg.toLinearMap.rTensor V (x (et j))) fun _ _ => by ext; simp) (fun x y e => funext (et.surjective.forall.2 fun j => i (congrFun e j)))
    (fun i => u'.elt V (es i)) (fun i a w => funext fun j => ?_) (fun _ _ _ => (u'.act_element_eq_element_smul ..).symm)
    (fun i w => one_smul Z.A (u'.elt V _ w) ▸ u'.smul_element_mem_deg V (a := 1) (by simpa [deg] using Z.one_mem) w) fun y A h m hm =>
      deg_induction hm A.zero_mem (fun _ _ => add_mem) (es.surjective.forall.2 fun i a ha w => ?_)
  · change _ = p.ring a • u'.gen V _ w j
    simp [gen_apply, ← (ep i j).sum_comp, form, coef, Finset.smul_sum, smul_tmul']
  · rw [deg, add_zero, ← map_add] at ha
    exact (show p.ring (q.ring a) = a from congr(($qp).ring a)) ▸ h i (q.ring a) (Y.O.mem_of_eq (q.map_mem ha) congr(($pq).deg _)) w

variable (u : FormMatrixWithCoefficients X B) (u' : FormMatrixWithCoefficients Y B') (V : WindowAlgebraModule k Λ (B ⊗[k] B'))

theorem slice_swap : Slice ((X.snd Y).pair (X.fst Y)) 0 ((u'.prod u).rep (V.comap (Algebra.TensorProduct.comm k B' B))) ((u.prod u').rep V) :=
  slice_equiv _ _ V _ _ ((Y.snd X).pair (Y.fst X)) (by simp) (by simp) (.prodComm ..) (.prodComm ..) (fun _ _ => .prodComm ..) (fun _ => Prod.ext (zero_add _).symm (add_zero _).symm)
    (fun _ _ t => ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)).symm) fun _ _ _ => rfl

theorem lTensor_injective {ι U : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [AddCommGroup U] [Module k U] (f : ∀ i, U →ₗ[k] M i)
    (h : Injective (LinearMap.pi f)) {x y : Y.A ⊗[k] U} (e : ∀ i, (f i).lTensor _ x = (f i).lTensor _ y) : x = y := by
  classical
  have q (x : Y.A ⊗[k] U) (i) : piRight k k Y.A M ((LinearMap.pi f).lTensor _ x) i = (f i).lTensor _ x :=
    x.inductionOn (by simp) fun _ _ a b => by simp only [map_add, Pi.add_apply, a, b]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ h ((piRight k k Y.A M).injective (funext fun i => by rw [q, q, e]))

theorem slice_snd (β : Bases X) (g : X.G) : Slice (X.snd Y) (g, 0) (u'.rep (V.image (u.part β g))) ((u.prod u').rep V) := by
  let U := V.image (u.part β g)
  let ι (j) : U →ₗ[k] X.A ⊗[k] V := β.elt (g + u.dt j) ∘ₗ .funLeft k V (fun t => ⟨j, t⟩) ∘ₗ (V.left.mat (u.part β g)).range.subtype.restrictScalars k
  let μ : Y.A ⊗[k] (X.A ⊗[k] V) ≃ₗ[k] (X.A ⊗[k] Y.A) ⊗[k] V := leftComm .. ≪≫ₗ (TensorProduct.assoc ..).symm
  let H (i') : (u.tgt → X.A ⊗[k] V) →+ u.tgt × u'.tgt → (X.prod Y).A ⊗[k] V :=
    .mk' (fun x j => ∑ p, μ (u'.form i' j.2 p ⊗ₜ ((V.right.act (u'.coef i' j.2 p)).restrictScalars k).baseChange X.A (x j.1))) fun _ _ => by
      ext; simp [tmul_add, Finset.sum_add_distrib]
  have mul (a : X.A) (b : Y.A) : (X.snd Y).ring b * (X.fst Y).ring a = a ⊗ₜ b := (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)
  have Hg (i' i) (a : X.A) (v) : H i' (a • u.gen V.left i v) = (X.fst Y).ring a • (u.prod u').gen V (i, i') v := by
    ext j
    rw [Pi.smul_apply, ring_fst, gen_prod, Finset.sum_comm]
    simp [H, gen_apply, Finset.smul_sum, smul_tmul', tmul_sum, μ, WindowAlgebraModule.act_tmul']
  have ex (i') (x : (u.rep V.left).Part g) : ∃ m ∈ ((u.prod u').rep V).deg (g, -u'.ds i'), m.1 = H i' x.1.1 ∧ ∀ r, (((u.prod u').rep V).act r m).1 = H i' ((u.rep V.left).act r x.1).1 := by
    refine deg_induction x.2 ⟨0, zero_mem _, by simp⟩ (fun _ _ ⟨m, a, b, c⟩ ⟨n, a', b', c'⟩ => ⟨m + n, add_mem a a', by
      simp only [map_add, Submodule.coe_add, b, b', c, c', implies_true, and_self]⟩) fun i a ha v =>
      ⟨(X.fst Y).ring a • (u.prod u').elt V (i, i') v, smul_element_mem_deg _ _ ((X.prod Y).O.mem_of_eq ((X.fst Y).map_mem ha) (by product_degrees)) _, (Hg ..).symm, fun r => ?_⟩
    rw [map_smul, map_smul, act_element_eq_element_smul, act_element_eq_element_smul]; exact (Hg ..).symm
  choose G mem val act using ex
  let e := u.partEquiv β V.left g
  refine u'.slice U _ _ ((u.prod u').rep V) ((u.prod u').lin V).range.subtype.toAddMonoidHom Subtype.val_injective
    (.mk' (fun x j => μ ((ι j.1).lTensor _ (x j.2))) fun _ _ => by ext; simp) (fun x y q => funext fun j' => ?_) (fun i w => G i (e w)) (fun i a w => funext fun j => ?_)
    (fun r i w => Subtype.ext (by rw [act, val, e.map_smul]; rfl)) (fun i w => Mod.mem_of_eq _ (mem i _) (by product_degrees)) fun y A h m hm =>
      deg_induction hm A.zero_mem (fun _ _ => add_mem) fun i (a : X.A ⊗[k] Y.A) ha v => ?_
  · refine lTensor_injective ι (fun v w q => ?_) fun j => μ.injective (congrFun q (j, j'))
    exact Subtype.ext (funext fun j => congrFun (β.basis_element_injective _ (congrFun q j.1)) j.2)
  · change _ = (X.snd Y).ring a • (G i (e w)).1 j
    rw [val]
    change μ ((ι j.1).lTensor _ (a • u'.gen U i w j.2)) = _ • ∑ p, _
    rw [gen_apply, Finset.smul_sum, Finset.smul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [val_partEquiv, β.baseChange_element]
    have m (b) (x : X.A ⊗[k] V) : μ ((a * b) ⊗ₜ x) = (X.snd Y).ring a • (show (X.prod Y).A ⊗[k] V from μ (b ⊗ₜ x)) :=
      x.inductionOn (fun c v => congrArg (· ⊗ₜ[k] v) ((outer_mul 1 c a b).trans (by rw [one_mul]; rfl)).symm) fun _ _ p q => by
        simp only [tmul_add, map_add, p, q]; exact (smul_add ..).symm
    exact m ..
  · refine prod_induction ha (fun a ha b hb => ?_) fun a b p q => add_smul (R := (X.prod Y).A) a b ((u.prod u').elt V i v) ▸ add_mem p q
    convert h i.2 b (Y.O.mem_of_eq hb (by product_degrees)) (e.symm ⟨_, u.smul_element_mem_deg V.left (i := i.1) (X.O.mem_of_eq ha (by product_degrees)) v⟩) using 1
    refine Subtype.ext ?_
    rw [e.apply_symm_apply, Submodule.coe_smul, Submodule.coe_smul, val, ← mul, mul_smul]
    exact congrArg _ (Hg ..).symm

theorem slice_fst (β : Bases Y) (g : Y.G) :
    Slice (X.fst Y) (0, g) (u.rep ((V.comap (Algebra.TensorProduct.comm k B' B)).image (u'.part β g))) ((u.prod u').rep V) := by
  convert (slice_snd u' u _ β g).comp (slice_swap u u' V) using 1
  exacts [by simp, Prod.ext (zero_add _).symm (add_zero _).symm]

end FormMatrixWithCoefficients
end GaussianCohomology
