import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.FunctorialComplexes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {r : ℕ}

section Transfer
variable {M M' T T' : Cx A} {𝔟 : Ideal A}

theorem AdditiveChainMapModIdeal.H_comm {N N' : Cx A} {𝔠 : Ideal A} (F : AdditiveChainMapModIdeal M N 𝔟 𝔠) (F' : AdditiveChainMapModIdeal M' N' 𝔟 𝔠) (a : AdditiveChainMapModIdeal M M' 𝔟 𝔟) (b : AdditiveChainMapModIdeal N N' 𝔠 𝔠)
    (h : ∀ n x, b.f n (F.f n x) = F'.f n (a.f n x)) (n : ℤ) (c : ArtinAllFieldsProofs.KoszulConeDescent.H M 𝔟 n) : b.H n (F.H n c) = F'.H n (a.H n c) := by
  obtain ⟨x, hx, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]; exact cls_congr _ (h n x)

theorem good_transfer {z : AdditiveChainMapModIdeal M M 𝔟 𝔟} {z' : AdditiveChainMapModIdeal M' M' 𝔟 𝔟} {ε : AdditiveChainMapModIdeal T T 𝔟 𝔟} {ε' : AdditiveChainMapModIdeal T' T' 𝔟 𝔟} {Θ : AdditiveChainMapModIdeal M T 𝔟 𝔟}
    {Θ' : AdditiveChainMapModIdeal M' T' 𝔟 𝔟} (F : AdditiveChainMapModIdeal M M' 𝔟 𝔟) (G : AdditiveChainMapModIdeal T T' 𝔟 𝔟) (hz : ∀ n x, F.f n (z.f n x) = z'.f n (F.f n x))
    (hε : ∀ n x, G.f n (ε.f n x) = ε'.f n (G.f n x)) (hΘ : ∀ n x, G.f n (Θ.f n x) = Θ'.f n (F.f n x)) (n : ℤ)
    (bF : Function.Bijective (F.H n)) (bG : Function.Bijective (G.H n)) (h : Good z ε Θ n) : Good z' ε' Θ' n := by
  have iz : Inter (F.H n) (z.eH n) (z'.eH n) := fun c => AdditiveChainMapModIdeal.H_comm z z' F F (fun n x => hz n x) n c
  have iε : Inter (G.H n) (ε.eH n) (ε'.eH n) := fun c => AdditiveChainMapModIdeal.H_comm ε ε' G G (fun n x => hε n x) n c
  have iΘ : ∀ c, G.H n (Θ.H n c) = Θ'.H n (F.H n c) := fun c => AdditiveChainMapModIdeal.H_comm Θ Θ' F G (fun n x => hΘ n x) n c
  exact ⟨nil_transfer bF.2 iz h.1, nil_transfer bG.2 iε h.2.1, surj_transfer bG.2 iz iε iΘ h.2.2.1,
    inj_transfer bF bG.1 iz iε iΘ h.2.2.2⟩
end Transfer

structure RedMap {P Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (ϖ : A) (F : P →ₗ[A] Q) : Prop where
  surj : Function.Surjective F
  ker : ∀ v, F v = 0 → ∃ w, v = ϖ • w

theorem RedMap.refl {P Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] {ϖ : A} {F : P →ₗ[A] Q} (h : RedMap ϖ F)
    (v : P) (hv : F v ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A Q)) : v ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A P) := by
  rw [mem_pow_iff] at hv ⊢
  obtain ⟨m', hm'⟩ := hv
  obtain ⟨m, rfl⟩ := h.surj m'
  obtain ⟨w, hw⟩ := h.ker (v - ϖ • m) (by rw [map_sub, map_smul, ← hm', pow_one, sub_self])
  exact ⟨m + w, by rw [pow_one, smul_add, ← hw]; abel⟩

theorem RedMap.prod {P Q P' Q' : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [AddCommGroup P'] [Module A P']
    [AddCommGroup Q'] [Module A Q'] {ϖ : A} {F : P →ₗ[A] Q} {F' : P' →ₗ[A] Q'} (h : RedMap ϖ F) (h' : RedMap ϖ F') :
    RedMap ϖ (F.prodMap F') := by
  refine ⟨fun q => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha⟩ := h.surj q.1; obtain ⟨b, hb⟩ := h'.surj q.2; exact ⟨(a, b), Prod.ext ha hb⟩
  · obtain ⟨w, hw⟩ := h.ker v.1 (congrArg Prod.fst hv); obtain ⟨w', hw'⟩ := h'.ker v.2 (congrArg Prod.snd hv)
    exact ⟨(w, w'), Prod.ext hw hw'⟩

theorem RedMap.pi {ι : Type} {P Q : ι → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, Module A (Q i)] {ϖ : A} {F : ∀ i, P i →ₗ[A] Q i} (h : ∀ i, RedMap ϖ (F i)) : RedMap ϖ (LinearMap.pi fun i => F i ∘ₗ LinearMap.proj i) := by
  refine ⟨fun q => ?_, fun v hv => ?_⟩
  · choose a ha using fun i => (h i).surj (q i); exact ⟨a, funext ha⟩
  · choose w hw using fun i => (h i).ker (v i) (congrFun hv i); exact ⟨w, funext hw⟩

namespace FunctorialDescentData
variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok)

abbrev zA (j : ℕ) (V : 𝒞) : AdditiveChainMapModIdeal (Y.ConeFunctor.obj V) (Y.ConeFunctor.obj V) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom ((Y.zConeNatTrans h).app V) _
abbrev εA (j : ℕ) (V : 𝒞) : AdditiveChainMapModIdeal (Y.KoszulTensorFunctor.obj V) (Y.KoszulTensorFunctor.obj V) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
  koszulTensorEnd (Y.ε V) (fun J => (h.epsilon_isChain_linear V J).1) Y.ϖ (fun J => (h.epsilon_isChain_linear V J).2) (h.ε_kos V) j
abbrev ΘA (j : ℕ) (V : 𝒞) : AdditiveChainMapModIdeal (Y.ConeFunctor.obj V) (Y.KoszulTensorFunctor.obj V) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom ((Y.ΘN h).app V) _

def G (j : ℕ) (V : 𝒞) (n : ℤ) : Prop := Good (Y.zA h j V) (Y.εA h j V) (Y.ΘA h j V) n

theorem G_basic (V : 𝒞) (split : IsSplit (Y.incl.app V) (Y.proj.app V)) (cut : (Y.bd V).Cut) (n : ℤ) : Y.G h 1 V n :=
  (Y.bd V).good_basic (Y.bd_ok_of_ok h V) split cut n

def Red {V V' : 𝒞} (f : V ⟶ V') : Prop :=
  ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ i, Function.Surjective ((Φ.map f).f i).hom ∧ ∀ v, ((Φ.map f).f i).hom v = 0 → ∃ w, v = Y.ϖ • w

variable {Y}
theorem Red.red {V V' : 𝒞} {f : V ⟶ V'} (hf : Y.Red f) {Φ : 𝒞 ⥤ Cx A} (hΦ : Φ ∈ [Y.E, Y.B, Y.W, Y.X]) (i : ℤ) :
    RedMap Y.ϖ ((Φ.map f).f i).hom := ⟨(hf Φ hΦ i).1, (hf Φ hΦ i).2⟩

theorem Red.cone {V V' : 𝒞} {f : V ⟶ V'} (hf : Y.Red f) (n : ℤ) : RedMap Y.ϖ ((Y.ConeFunctor.map f).f n).hom := by
  have hB := hf.red (Φ := Y.B) (by simp); have hW := hf.red (Φ := Y.W) (by simp)
  refine ⟨fun q => ?_, fun v hv => ?_⟩
  · choose a ha using fun (m : {m : ℤ // m = n + 1}) => (hB m.1).surj (q.1 m)
    obtain ⟨b, hb⟩ := (hW n).surj q.2
    exact ⟨((a, b) : ConeTerm₂ _ _ n), Prod.ext (funext ha) hb⟩
  · choose a ha using fun (m : {m : ℤ // m = n + 1}) => (hB m.1).ker (v.1 m) (congrFun (congrArg Prod.fst hv) m)
    obtain ⟨b, hb⟩ := (hW n).ker v.2 (congrArg Prod.snd hv)
    exact ⟨((a, b) : ConeTerm₂ _ _ n), Prod.ext (funext ha) hb⟩

theorem Red.kos {V V' : 𝒞} {f : V ⟶ V'} (hf : Y.Red f) (n : ℤ) : RedMap Y.ϖ ((Y.KoszulTensorFunctor.map f).f n).hom := by
  have hE := hf.red (Φ := Y.E) (by simp)
  refine ⟨fun q => ?_, fun v hv => ?_⟩
  · choose a ha using fun J (m : {m : ℤ // m = n + 1 + Y.g + J.card}) => (hE m.1).surj (q J m)
    exact ⟨(a : KX r _ Y.g n), funext fun J => funext fun m => ha J m⟩
  · choose a ha using fun J (m : {m : ℤ // m = n + 1 + Y.g + J.card}) => (hE m.1).ker (v J m) (congrFun (congrFun hv J) m)
    exact ⟨(a : KX r _ Y.g n), funext fun J => funext fun m => ha J m⟩

theorem G_red {V V' : 𝒞} {f : V ⟶ V'} (hf : Y.Red f) (n : ℤ) (hG : Y.G h 1 V n) : Y.G h 1 V' n := by
  refine good_transfer (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map f) _) (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map f) _) (fun n x => ?_) (fun n x => ?_) (fun n x => ?_) n
    (H_bij _ (fun n => (hf.cone n).surj) (fun n x hx => (hf.cone n).refl x hx) n)
    (H_bij _ (fun n => (hf.kos n).surj) (fun n x hx => (hf.kos n).refl x hx) n) hG
  · exact (congr(((($((Y.zConeNatTrans h).naturality f)).f n).hom x))).symm
  · funext J m
    exact (h.ε_nat V V' f J m.1 (x J m)).symm
  · exact (congr(((($((Y.ΘN h).naturality f)).f n).hom x))).symm
end FunctorialDescentData

section Triv
variable {M T : Cx A} {𝔟 : Ideal A}

theorem H_subsingleton {n : ℤ} (h : Subsingleton (M.X n)) : Subsingleton (H M 𝔟 n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  exact cls_congr _ (Subsingleton.elim x y)

theorem good_triv {z : AdditiveChainMapModIdeal M M 𝔟 𝔟} {ε : AdditiveChainMapModIdeal T T 𝔟 𝔟} {Θ : AdditiveChainMapModIdeal M T 𝔟 𝔟} {n : ℤ} (hM : Subsingleton (H M 𝔟 n))
    (hT : Subsingleton (H T 𝔟 n)) : Good z ε Θ n := by
  refine ⟨fun x => ?_, fun x => ?_, fun v => ⟨0, ?_, ?_⟩, fun x _ _ => Subsingleton.elim _ _⟩
  · rw [Subsingleton.elim x 0]; exact IsKilledByPower.zero _
  · rw [Subsingleton.elim x 0]; exact IsKilledByPower.zero _
  · exact IsKilledByPower.zero _
  · rw [Subsingleton.elim (Θ.H n 0 - v) 0]; exact IsKilledByPower.zero _
end Triv

section Split
variable {B B' B'' W W' W'' : Cx A}

def shiftFamilyMap (f : ∀ m, B.X m →ₗ[A] B'.X m) (n : ℤ) : ShiftedTerm B n →ₗ[A] ShiftedTerm B' n where
  toFun c m := f m.1 (c m)
  map_add' c c' := by funext m; simp
  map_smul' a c := by funext m; simp

theorem isSplit_cone {i'' : B'' ⟶ W''} {i' : B' ⟶ W'} {i : B ⟶ W} {ab : B'' ⟶ B'} {aw : W'' ⟶ W'} {bb : B' ⟶ B} {bw : W' ⟶ W}
    (ha : i'' ≫ aw = ab ≫ i') (hb : i' ≫ bw = bb ≫ i) (sB : IsSplit ab bb) (sW : IsSplit aw bw) :
    IsSplit (coneMap ab aw ha) (coneMap bb bw hb) := by
  choose rB sB' hB₁ hB₂ hB₃ using sB.2
  choose rW sW' hW₁ hW₂ hW₃ using sW.2
  refine ⟨?_, fun n => ⟨ModuleCat.ofHom ((shiftFamilyMap (fun m => (rB m).hom) n).prodMap (rW n).hom),
    ModuleCat.ofHom ((shiftFamilyMap (fun m => (sB' m).hom) n).prodMap (sW' n).hom), ?_, ?_, ?_⟩⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show (bb.f m.1).hom ((ab.f m.1).hom (c.1 m)) = 0
      exact congr((($(sB.1)).f m.1).hom (c.1 m))
    · show (bw.f n).hom ((aw.f n).hom c.2) = 0
      exact congr((($(sW.1)).f n).hom c.2)
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · exact congr(($(hB₁ m.1)).hom (c.1 m))
    · exact congr(($(hW₁ n)).hom c.2)
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · exact congr(($(hB₂ m.1)).hom (c.1 m))
    · exact congr(($(hW₂ n)).hom c.2)
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · exact congr(($(hB₃ m.1)).hom (c.1 m))
    · exact congr(($(hW₃ n)).hom c.2)

def koszulFamilyMap {E E' : Cx A} {g : ℤ} (f : ∀ m, E.X m →ₗ[A] E'.X m) (n : ℤ) : KX r E g n →ₗ[A] KX r E' g n where
  toFun v J m := f m.1 (v J m)
  map_add' v v' := by funext J m; simp
  map_smul' a v := by funext J m; simp

theorem isSplit_kos {E E' E'' : Cx A} {g : ℤ} {t : Fin r → A} {ae : E'' ⟶ E'} {be : E' ⟶ E} (sE : IsSplit ae be) :
    IsSplit (kosMap (g := g) (t := t) ae) (kosMap be) := by
  choose rE sE' hE₁ hE₂ hE₃ using sE.2
  refine ⟨?_, fun n => ⟨ModuleCat.ofHom (koszulFamilyMap (fun m => (rE m).hom) n), ModuleCat.ofHom (koszulFamilyMap (fun m => (sE' m).hom) n), ?_, ?_, ?_⟩⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ g n) => funext fun J => funext fun m => ?_)
    show (be.f m.1).hom ((ae.f m.1).hom (v J m)) = 0
    exact congr((($(sE.1)).f m.1).hom (v J m))
  · exact ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ g n) => funext fun J => funext fun m => congr(($(hE₁ m.1)).hom (v J m)))
  · exact ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ g n) => funext fun J => funext fun m => congr(($(hE₂ m.1)).hom (v J m)))
  · exact ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ g n) => funext fun J => funext fun m => congr(($(hE₃ m.1)).hom (v J m)))
end Split

namespace FunctorialDescentData
variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok)

section Ladder
variable {V'' V' V : 𝒞} {a : V'' ⟶ V'} {b : V' ⟶ V}

theorem splitC (hs : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) : IsSplit (Y.ConeFunctor.map a) (Y.ConeFunctor.map b) :=
  isSplit_cone (Y.incl.naturality a).symm (Y.incl.naturality b).symm (hs Y.B (by simp)) (hs Y.W (by simp))
theorem splitT (hs : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) : IsSplit (Y.KoszulTensorFunctor.map a) (Y.KoszulTensorFunctor.map b) :=
  isSplit_kos (hs Y.E (by simp))

variable (a b) in
def eC (j : ℕ) : ShortExactHom (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map b) (Ideal.span {Y.ϖ} ^ j))
    (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map b) (Ideal.span {Y.ϖ} ^ j)) :=
  ⟨Y.zA h j V'', Y.zA h j V', Y.zA h j V, fun n x => congr((($((Y.zConeNatTrans h).naturality a)).f n).hom x),
    fun n x => congr((($((Y.zConeNatTrans h).naturality b)).f n).hom x)⟩

variable (a b) in
def eT (j : ℕ) : ShortExactHom (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map b) (Ideal.span {Y.ϖ} ^ j))
    (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map b) (Ideal.span {Y.ϖ} ^ j)) :=
  ⟨Y.εA h j V'', Y.εA h j V', Y.εA h j V, fun n x => funext fun J => funext fun m => h.ε_nat V'' V' a J m.1 (x J m),
    fun n x => funext fun J => funext fun m => h.ε_nat V' V b J m.1 (x J m)⟩

variable (a b) in
def eΘ (j : ℕ) : ShortExactHom (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map b) (Ideal.span {Y.ϖ} ^ j))
    (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map a) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map b) (Ideal.span {Y.ϖ} ^ j)) :=
  ⟨Y.ΘA h j V'', Y.ΘA h j V', Y.ΘA h j V, fun n x => congr((($((Y.ΘN h).naturality a)).f n).hom x),
    fun n x => congr((($((Y.ΘN h).naturality b)).f n).hom x)⟩

theorem nilpotent_and_surjective_two_of_three (hs : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) (n : ℤ) (G' : ∀ m, Y.G h 1 V' m)
    (G'' : Y.G h 1 V'' (n + 1)) :
    Nil ((Y.zA h 1 V).eH n) ∧ Nil ((Y.εA h 1 V).eH n) ∧ Surj ((Y.zA h 1 V).eH n) ((Y.εA h 1 V).eH n) ((Y.ΘA h 1 V).H n) := by
  have sC := isShortExactModIdeal_split (Y.splitC hs) (Ideal.span {Y.ϖ} ^ 1)
  have sT := isShortExactModIdeal_split (Y.splitT hs) (Ideal.span {Y.ϖ} ^ 1)
  have hS := side_valid sC (Y.eC h a b 1)
  have hU := side_valid sT (Y.eT h a b 1)
  have hB := bridge_ok_of_shortExact sC sT (Y.eC h a b 1) (Y.eT h a b 1) (Y.eΘ h a b 1)
  have nz : Nil ((Y.zA h 1 V).eH n) := nil_third hS n (G' n).1 G''.1
  have ne : Nil ((Y.εA h 1 V).eH n) := nil_third hU n (G' n).2.1 G''.2.1
  exact ⟨nz, ne, surj_third hS hU hB n nz ne (G' n).2.2.1 G''.2.2.1 (G' (n + 1)).2.2.2⟩

theorem third_inj (hs : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) (n : ℤ) (G' : ∀ m, Y.G h 1 V' m)
    (G'' : Y.G h 1 V'' (n + 1)) (s'' : Surj ((Y.zA h 1 V'').eH n) ((Y.εA h 1 V'').eH n) ((Y.ΘA h 1 V'').H n)) :
    Inj ((Y.zA h 1 V).eH n) ((Y.εA h 1 V).eH n) ((Y.ΘA h 1 V).H n) := by
  have sC := isShortExactModIdeal_split (Y.splitC hs) (Ideal.span {Y.ϖ} ^ 1)
  have sT := isShortExactModIdeal_split (Y.splitT hs) (Ideal.span {Y.ϖ} ^ 1)
  have hS := side_valid sC (Y.eC h a b 1)
  have hU := side_valid sT (Y.eT h a b 1)
  have hB := bridge_ok_of_shortExact sC sT (Y.eC h a b 1) (Y.eT h a b 1) (Y.eΘ h a b 1)
  exact inj_third hS hU hB n (G' n).1 (G' n).2.1 G''.2.2.2 s'' (G' n).2.2.2
end Ladder
end FunctorialDescentData

namespace FunctorialDescentData
variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok)

include h in
theorem sub_C {V : 𝒞} {n : ℤ} (hn : 1 ≤ n) : Subsingleton ((Y.ConeFunctor.obj V).X n) := by
  have hB : ∀ m : {m : ℤ // m = n + 1}, Subsingleton ((Y.B.obj V).X m.1) := fun m => h.above Y.B (by simp) V m.1 (by rw [m.2]; omega)
  have hW : Subsingleton ((Y.W.obj V).X n) := h.above Y.W (by simp) V n (by omega)
  exact ⟨fun x y => Prod.ext (funext fun m => (hB m).elim _ _) (hW.elim _ _)⟩

include h in
theorem sub_T {V : 𝒞} {n : ℤ} (hn : 1 ≤ n + 1 + Y.g) : Subsingleton ((Y.KoszulTensorFunctor.obj V).X n) := by
  have hE : ∀ (J : Finset (Fin r)) (m : {m : ℤ // m = n + 1 + Y.g + J.card}), Subsingleton ((Y.E.obj V).X m.1) := fun J m =>
    h.above Y.E (by simp) V m.1 (by rw [m.2]; have := J.card.cast_nonneg (α := ℤ); omega)
  exact ⟨fun x y => funext fun J => funext fun m => (hE J m).elim _ _⟩

theorem G_triv (j : ℕ) (V : 𝒞) {n : ℤ} (hn : 1 ≤ n) (hn' : 1 ≤ n + 1 + Y.g) : Y.G h j V n :=
  good_triv (H_subsingleton (Y.sub_C h hn)) (H_subsingleton (Y.sub_T h hn'))

def ReducesVia (V₀ V' : 𝒞) : Prop := IsSplit (Y.incl.app V₀) (Y.proj.app V₀) ∧ ∃ f : V₀ ⟶ V', Y.Red f

theorem Q_good (𝒬 : Set 𝒞)
    (res : ∀ V ∈ 𝒬, ∃ V'' ∈ 𝒬, ∃ V' ∈ 𝒬, ∃ (a : V'' ⟶ V') (b : V' ⟶ V), (∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) ∧
      ∃ V₀, Y.ReducesVia V₀ V' ∧ (Y.bd V₀).Cut) :
    ∀ V ∈ 𝒬, ∀ n, Y.G h 1 V n := by
  set N : ℤ := max 1 (-Y.g)
  have step : ∀ n, (∀ V ∈ 𝒬, Y.G h 1 V (n + 1)) → ∀ V ∈ 𝒬, Y.G h 1 V n := by
    intro n IH
    have ns : ∀ V ∈ 𝒬, Nil ((Y.zA h 1 V).eH n) ∧ Nil ((Y.εA h 1 V).eH n) ∧
        Surj ((Y.zA h 1 V).eH n) ((Y.εA h 1 V).eH n) ((Y.ΘA h 1 V).H n) := by
      intro V hV
      obtain ⟨V'', hV'', V', -, a, b, hs, V₀, ⟨sp₀, f, hf⟩, cut⟩ := res V hV
      exact Y.nilpotent_and_surjective_two_of_three h hs n (fun m => Y.G_red h hf m (Y.G_basic h V₀ sp₀ cut m)) (IH V'' hV'')
    intro V hV
    obtain ⟨V'', hV'', V', -, a, b, hs, V₀, ⟨sp₀, f, hf⟩, cut⟩ := res V hV
    exact ⟨(ns V hV).1, (ns V hV).2.1, (ns V hV).2.2,
      Y.third_inj h hs n (fun m => Y.G_red h hf m (Y.G_basic h V₀ sp₀ cut m)) (IH V'' hV'') (ns V'' hV'').2.2⟩
  have down : ∀ k : ℕ, ∀ V ∈ 𝒬, Y.G h 1 V (N - k) := by
    intro k
    induction k with
    | zero => intro V _; exact Y.G_triv h 1 V (by simp [N]) (by simp only [N, Nat.cast_zero, sub_zero]; omega)
    | succ k ih => exact step _ (by intro V hV; convert ih V hV using 2; push_cast; ring)
  intro V hV n
  by_cases hn : N ≤ n
  · exact Y.G_triv h 1 V (by omega) (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = N - k := ⟨(N - n).toNat, by omega⟩
    rw [hk]; exact down k V hV
end FunctorialDescentData

theorem pow_succ_le1 (ϖ : A) (j : ℕ) : Ideal.span {ϖ} ^ (j + 1) ≤ Ideal.span {ϖ} ^ 1 := by rw [pow_one]; exact pow_succ_le ϖ j

theorem isShortExactModIdeal_pow1 (M : Cx A) (ϖ : A) (j : ℕ) (reg : ∀ n, IsSMulRegular (M.X n) ϖ) :
    IsShortExactModIdeal (mulMap M ϖ j) (idMap M (pow_succ_le1 ϖ j)) where
  gf n x := (mem_pow_iff ϖ 1 _).2 ⟨x, by simp⟩
  surj n z := ⟨z, by simp⟩
  exact n y hy := by
    obtain ⟨m, rfl⟩ := (mem_pow_iff ϖ 1 y).1 hy
    exact ⟨m, by simp⟩
  inj n x hx := (isShortExactModIdeal_pow M ϖ j reg).inj n x hx

namespace FunctorialDescentData
variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok)

theorem reg_C {V : 𝒞} (reg : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ i, IsSMulRegular ((Φ.obj V).X i) Y.ϖ) (n : ℤ) :
    IsSMulRegular ((Y.ConeFunctor.obj V).X n) Y.ϖ := fun x y e => by
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  exact Prod.ext (funext fun m => reg Y.B (by simp) m.1 (congrFun e1 m)) (reg Y.W (by simp) n e2)

theorem reg_T {V : 𝒞} (reg : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ i, IsSMulRegular ((Φ.obj V).X i) Y.ϖ) (n : ℤ) :
    IsSMulRegular ((Y.KoszulTensorFunctor.obj V).X n) Y.ϖ := fun x y e =>
  funext fun J => funext fun m => reg Y.E (by simp) m.1 (congrFun (congrFun e J) m)

section Pow
variable (V : 𝒞) (j : ℕ)

def coneShortExactEndo : ShortExactHom (mulMap (Y.ConeFunctor.obj V) Y.ϖ j) (idMap (Y.ConeFunctor.obj V) (pow_succ_le1 Y.ϖ j)) (mulMap (Y.ConeFunctor.obj V) Y.ϖ j)
    (idMap (Y.ConeFunctor.obj V) (pow_succ_le1 Y.ϖ j)) :=
  ⟨Y.zA h j V, Y.zA h (j + 1) V, Y.zA h 1 V, fun n x => LinearMap.map_smul (((Y.zConeNatTrans h).app V).f n).hom Y.ϖ x, fun _ _ => rfl⟩

def pT : ShortExactHom (mulMap (Y.KoszulTensorFunctor.obj V) Y.ϖ j) (idMap (Y.KoszulTensorFunctor.obj V) (pow_succ_le1 Y.ϖ j)) (mulMap (Y.KoszulTensorFunctor.obj V) Y.ϖ j)
    (idMap (Y.KoszulTensorFunctor.obj V) (pow_succ_le1 Y.ϖ j)) :=
  ⟨Y.εA h j V, Y.εA h (j + 1) V, Y.εA h 1 V, fun n x => funext fun J => funext fun m => (h.epsilon_isChain_linear V J).2 m.1 (x J m),
    fun _ _ => rfl⟩

def pΘ : ShortExactHom (mulMap (Y.ConeFunctor.obj V) Y.ϖ j) (idMap (Y.ConeFunctor.obj V) (pow_succ_le1 Y.ϖ j)) (mulMap (Y.KoszulTensorFunctor.obj V) Y.ϖ j)
    (idMap (Y.KoszulTensorFunctor.obj V) (pow_succ_le1 Y.ϖ j)) :=
  ⟨Y.ΘA h j V, Y.ΘA h (j + 1) V, Y.ΘA h 1 V, fun n x => LinearMap.map_smul (((Y.ΘN h).app V).f n).hom Y.ϖ x, fun _ _ => rfl⟩

theorem G_succ (reg : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ i, IsSMulRegular ((Φ.obj V).X i) Y.ϖ) (Gj : ∀ n, Y.G h j V n)
    (G1 : ∀ n, Y.G h 1 V n) : ∀ n, Y.G h (j + 1) V n := by
  have sC := isShortExactModIdeal_pow1 (Y.ConeFunctor.obj V) Y.ϖ j (Y.reg_C reg)
  have sT := isShortExactModIdeal_pow1 (Y.KoszulTensorFunctor.obj V) Y.ϖ j (Y.reg_T reg)
  have hS := side_valid sC (Y.coneShortExactEndo h V j)
  have hU := side_valid sT (Y.pT h V j)
  have hB := bridge_ok_of_shortExact sC sT (Y.coneShortExactEndo h V j) (Y.pT h V j) (Y.pΘ h V j)
  have nz : ∀ n, Nil ((Y.zA h (j + 1) V).eH n) := fun n => nil_mid hS n (Gj n).1 (G1 n).1
  have ne : ∀ n, Nil ((Y.εA h (j + 1) V).eH n) := fun n => nil_mid hU n (Gj n).2.1 (G1 n).2.1
  intro n
  refine ⟨nz n, ne n, surj_mid hS hU hB n (nz n) (ne n) (G1 n).2.2.1 (Gj (n + 1)).2.2.2 (Gj n).2.2.1, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  exact inj_mid hS hU hB m (Gj (m + 1)).1 (Gj (m + 1)).2.1 (G1 (m + 1)).2.2.2 (G1 m).2.2.1 (Gj (m + 1)).2.2.2

theorem G_all (reg : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ i, IsSMulRegular ((Φ.obj V).X i) Y.ϖ) (G1 : ∀ n, Y.G h 1 V n) :
    ∀ j, 1 ≤ j → ∀ n, Y.G h j V n := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact G1
    · exact Y.G_succ h V j reg (ih hj') G1
end Pow
end FunctorialDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
