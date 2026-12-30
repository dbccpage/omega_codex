import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartTwist
open CategoryTheory MonoidalCategory An.KosBC CochainComplex
variable {R G H ι : Type} [CommRing R] [Group G] [Group H] {θ θ' θ'' : G →* Rˣ}

structure TwistedIso (θ : G →* Rˣ) (V V' : Rep.{0} R G) where
  e : V ≃ₗ[R] V'
  eqv : ∀ g v, e (V.ρ g v) = (θ g : R) • V'.ρ g (e v)

structure TwistedComplexIso (θ : G →* Rˣ) (V V' : RepCochainComplex R G) where
  t : ∀ i, TwistedIso θ (V.X i) (V'.X i)
  d : ∀ i j v, (t j).e ((V.d i j).hom v) = (V'.d i j).hom ((t i).e v)

variable {V V' U U' : Rep.{0} R G} {A A' : RepCochainComplex R G}

def TwistedIso.IntertwinesUpToScalar (a : TwistedIso θ V V') (c : R) (f : V ⟶ V) (f' : V' ⟶ V') : Prop := ∀ v, a.e (f.hom v) = c • f'.hom (a.e v)

theorem TwistedIso.IntertwinesUpToScalar.sub {a : TwistedIso θ V V'} {c s s' : R} {f f'} (h : a.IntertwinesUpToScalar c f f') (e : s = c * s') : a.IntertwinesUpToScalar c (f - s • 𝟙 _) (f' - s' • 𝟙 _) := fun v => by
  change a.e (f.hom v - s • v) = c • (f'.hom (a.e v) - s' • a.e v)
  rw [map_sub, map_smul, h, e, smul_sub, mul_smul]

def TwistedIso.symm (a : TwistedIso θ V V') : TwistedIso θ⁻¹ V' V := ⟨a.e.symm, fun g v => a.e.injective (by simp [a.eqv, smul_smul])⟩

theorem tensor_ind {P : ↥(V ⊗ U) → Prop} (of : ∀ v u, P (v ⊗ₜ u)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  TensorProduct.induction_on x (TensorProduct.zero_tmul (R := R) V (0 : U) ▸ of 0 0) of add

def TwistedIso.tensor (a : TwistedIso θ V V') (b : TwistedIso θ' U U') (e : ∀ g, θ g * θ' g = θ'' g) : TwistedIso θ'' (V ⊗ U) (V' ⊗ U') :=
  ⟨TensorProduct.congr a.e b.e, fun g => tensor_ind (fun v u => by
    change a.e (V.ρ g v) ⊗ₜ[R] b.e (U.ρ g u) = (θ'' g : R) • (V'.ρ g (a.e v) ⊗ₜ[R] U'.ρ g (b.e u))
    rw [a.eqv, b.eqv, TensorProduct.smul_tmul_smul, ← e]; rfl) fun x y h k => by simp only [map_add, smul_add, h, k]⟩

theorem TwistedIso.IntertwinesUpToScalar.tensor (a : TwistedIso θ V V') {b : TwistedIso θ' U U'} (e : ∀ g, θ g * θ' g = θ'' g) {c f f'} (h : b.IntertwinesUpToScalar c f f') : (a.tensor b e).IntertwinesUpToScalar c (V ◁ f) (V' ◁ f') :=
  tensor_ind (fun v u => (congrArg (a.e v ⊗ₜ[R] ·) (h u)).trans (TensorProduct.tmul_smul ..)) fun x y h k => by simp only [map_add, smul_add, h, k]

def TwistedComplexIso.tensor (a : TwistedComplexIso θ A A') (b : TwistedIso θ' U U') (e : ∀ g, θ g * θ' g = θ'' g) : TwistedComplexIso θ'' ((onComplexes (tensorRight U)).obj A) ((onComplexes (tensorRight U')).obj A') :=
  ⟨fun i => (a.t i).tensor b e, fun i j =>
    show ∀ x, ((a.t j).tensor b e).e ((A.d i j ▷ U).hom x) = (A'.d i j ▷ U').hom (((a.t i).tensor b e).e x) from
    tensor_ind (fun v u => congrArg (· ⊗ₜ[R] b.e u) (a.d i j v)) fun x y h k => by simp only [map_add, h, k]⟩

def TwistedIso.single (a : TwistedIso θ V V') : TwistedComplexIso θ (one.obj V) (one.obj V') := ⟨fun i => if h : i = 0 then by subst h; exact a else
  have := subsingleton V h
  have := subsingleton V' h
  ⟨.ofSubsingleton _ _, fun _ _ => Subsingleton.elim _ _⟩, fun _ _ _ => map_zero _⟩

set_option maxHeartbeats 400000 in
theorem TwistedComplexIso.cone (a : TwistedComplexIso θ A A') {f : A ⟶ A} {f' : A' ⟶ A'} {c : Rˣ} (h : ∀ i, (a.t i).IntertwinesUpToScalar c (f.f i) (f'.f i)) :
    ∃ b : TwistedComplexIso θ (mappingCone f) (mappingCone f'), ∀ i x, (b.t i).e (E f i x) = E f' i (c.1 • (a.t _).e x.1, (a.t _).e x.2) := by
  have (i : ℤ) : ∃ η : (mappingCone f).X i ≃ₗ[R] (mappingCone f').X i, ∀ x, η (E f i x) = E f' i (c.1 • (a.t _).e x.1, (a.t _).e x.2) :=
    ⟨(E f i).symm ≪≫ₗ (((a.t _).e ≪≫ₗ .smulOfUnit c).prodCongr (a.t _).e ≪≫ₗ E f' i), fun x => by rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl⟩
  choose η e using this
  refine ⟨⟨fun i => ⟨η i, fun g => (E f i).surjective.forall.2 fun x => ?_⟩, fun i j => ?_⟩, e⟩
  · rw [ρ_E, e, e, ρ_E, ← (E f' i).map_smul]
    simp only [TwistedIso.eqv, Prod.smul_mk, LinearMap.map_smul, smul_comm c.1 (θ g).1]
  obtain rfl | n := eq_or_ne (i + 1) j
  · exact (E f i).surjective.forall.2 fun x => by simp only [d_E, e, map_neg, map_add, a.d, h _ _, map_smul, smul_neg]
  · rw [(mappingCone f).shape i j n, (mappingCone f').shape i j n]; exact fun _ => map_zero _

theorem TwistedComplexIso.kos [Fintype ι] {Y Y' : Kos ι (Rep.{0} R G)} (a : TwistedComplexIso θ Y.C Y'.C) (c : ι → Rˣ) (h : ∀ k i, (a.t i).IntertwinesUpToScalar (c k) ((Y.U k).f i) ((Y'.U k).f i)) :
    Nonempty (TwistedComplexIso θ (kos.obj Y) (kos.obj Y')) := by
  let P (Y Y' : Kos ι (Rep.{0} R G)) := ∃ a : TwistedComplexIso θ Y.C Y'.C, ∀ k i, (a.t i).IntertwinesUpToScalar (c k) ((Y.U k).f i) ((Y'.U k).f i)
  have step (k Y Y') : P Y Y' → P ((Kos.cone k).obj Y) ((Kos.cone k).obj Y') := fun ⟨a, h⟩ => by
    obtain ⟨b, e⟩ := a.cone (h k)
    have (l : ι) (i : ℤ) : (b.t i).IntertwinesUpToScalar (c l) ((mappingCone.map _ _ _ _ (Y.comm k l)).f i) ((mappingCone.map _ _ _ _ (Y'.comm k l)).f i) :=
      (E _ i).surjective.forall.2 fun x => by rw [map_E, e, e, map_E, ← (E _ i).map_smul]; simp only [h l _ _, Prod.smul_mk, map_smul (Rep.Hom.hom _), smul_comm (c k).1 (c l).1]
    exact ⟨b, this⟩
  exact Exists.nonempty (List.rec (motive := fun l => P ((Kos.cones l).obj Y) ((Kos.cones l).obj Y')) ⟨a, h⟩ (fun k _ => step k _ _) _)

theorem TwistedIso.gen_le (a : TwistedIso θ V V') {B B'} (h : ∀ x ∈ B, ∃ y ∈ B', ∃ c : R, a.e x = c • y) : gen V B ≤ (gen V' B').comap a.e.toLinearMap := Submodule.span_le.2 <| by
  rintro _ ⟨_, ⟨g, rfl⟩, x, m, rfl⟩
  obtain ⟨y, n, c, e⟩ := h x m
  change a.e _ ∈ gen V' B'
  rw [a.eqv, e, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨g, y, n, rfl⟩)))

def TwistedIso.Match (a : TwistedIso θ V V') (B : Set V) (B' : Set V') : Prop := (∀ x ∈ B, ∃ y ∈ B', ∃ c : R, a.e x = c • y) ∧ ∀ y ∈ B', ∃ x ∈ B, ∃ c : R, a.e.symm y = c • x

section
variable {a : TwistedIso θ V V'}
theorem TwistedIso.IntertwinesUpToScalar.range {c : Rˣ} {f f'} (h : a.IntertwinesUpToScalar c f f') : a.Match (.range f.hom) (.range f'.hom) :=
  ⟨Set.forall_mem_range.2 fun v => ⟨_, ⟨_, rfl⟩, _, h v⟩,
    Set.forall_mem_range.2 fun v => ⟨_, ⟨a.e.symm v, rfl⟩, c⁻¹.val, a.e.injective (by simp [h _, smul_smul])⟩⟩
theorem TwistedIso.Match.iUnion {ι : Sort*} {B : ι → _} {B' : ι → _} (h : ∀ i, a.Match (B i) (B' i)) : a.Match (⋃ i, B i) (⋃ i, B' i) :=
  ⟨fun x m => (Set.mem_iUnion.1 m).elim fun i m => ((h i).1 x m).imp fun _ => .imp_left (Set.mem_iUnion_of_mem i),
    fun x m => (Set.mem_iUnion.1 m).elim fun i m => ((h i).2 x m).imp fun _ => .imp_left (Set.mem_iUnion_of_mem i)⟩
theorem TwistedIso.Match.union {B B' C C'} (h : a.Match B B') (k : a.Match C C') : a.Match (B ∪ C) (B' ∪ C') := by
  rw [Set.union_eq_iUnion, Set.union_eq_iUnion]; exact .iUnion (Bool.rec k h)

theorem TwistedIso.Match.quo {B B'} (h : a.Match B B') : ∃ b : TwistedIso θ (quo V B) (quo V' B'), ∀ x, b.e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a.e x) :=
  ⟨⟨Submodule.Quotient.equiv _ _ a.e (le_antisymm (Submodule.map_le_iff_le_comap.2 (a.gen_le h.1)) fun y m => ⟨_, a.symm.gen_le h.2 m, a.e.apply_symm_apply y⟩),
    fun g => (Submodule.Quotient.mk_surjective _).forall.2 fun v => congrArg Submodule.Quotient.mk (a.eqv g v)⟩, fun _ => rfl⟩

open Polynomial in
theorem TwistedIso.IntertwinesUpToScalar.chart {c t : R} {x d : End V} {x' d' : End V'} (hx : a.IntertwinesUpToScalar c x x') (hd : a.IntertwinesUpToScalar t d d') {η η' : R[X]}
    (e : (1 + η).comp (C c * (X + 1) - 1) = C t * (1 + η')) : a.IntertwinesUpToScalar t (d - 1 - aeval (x - 1) η :) (d' - 1 - aeval (x' - 1) η' :) := by
  let B : Subalgebra R (End V × End V') :=
    { carrier := {f | ∀ v, a.e (f.1.hom v) = f.2.hom (a.e v)}
      mul_mem' := fun {f g} h k v => (h (g.1.hom v)).trans (congrArg f.2.hom (k v))
      add_mem' := fun {f g} h k v => (a.e.map_add (f.1.hom v) (g.1.hom v)).trans (congrArg₂ (· + ·) (h v) (k v))
      algebraMap_mem' := a.e.map_smul }
  have mem {c} {f : End V} {f' : End V'} : a.IntertwinesUpToScalar c f f' ↔ (f, c • f') ∈ B := .rfl
  clear_value B
  refine mem.2 ?_
  have m := B.sub_mem (mem.1 hx) B.one_mem
  rw [← Prod.mk_one_one, Prod.mk_sub_mk] at m
  have := B.sub_mem (mem.1 hd) (Algebra.adjoin_singleton_le m (aeval_mem_adjoin_singleton R _ (p := 1 + η)))
  replace e : aeval (c • x' - 1) (1 + η) = t • (1 + aeval (x' - 1) η') := by
    simpa only [aeval_comp, map_sub, map_mul, map_add, map_one, aeval_X, aeval_C, sub_add_cancel, ← Algebra.smul_def] using congrArg (aeval (x' - 1)) e
  rwa [aeval_prod_apply, Prod.mk_sub_mk, e, ← smul_sub, map_add, map_one, ← sub_sub, ← sub_sub] at this
end

theorem exists_perm {J : Subgroup G} (h : J ≤ θ.ker) : ∃ a : TwistedIso θ (perm R J) (perm R J), ∀ g, a.IntertwinesUpToScalar (θ g) (lin _ _ (Loc.hk R J J g)) (lin _ _ (Loc.hk R J J g)) := by
  have out (x : G) : θ (x : G ⧸ J).out = θ x := (QuotientGroup.mk_out_eq_mul J x).elim fun j e => by rw [e, map_mul, h j.2, mul_one]
  let b : Module.Basis (G ⧸ J) R (G ⧸ J →₀ R) := Finsupp.basisSingleOne
  obtain ⟨e, he⟩ : ∃ e : (G ⧸ J →₀ R) ≃ₗ[R] G ⧸ J →₀ R, ∀ x : G, e (.single x 1) = (θ x : R) • .single x 1 :=
    ⟨b.equiv (b.unitsSMul (θ ·.out)) (.refl _), fun x => (b.equiv_apply (x : G ⧸ J) _ _).trans (by rw [Equiv.refl_apply, b.unitsSMul_apply, out]; rfl)⟩
  have ext {c : R} (f : Module.End R (G ⧸ J →₀ R)) (k : ∀ x : G, e (f (.single x 1)) = (c * θ x) • f (.single x 1)) : ∀ v, e (f v) = c • f (e v) :=
    LinearMap.congr_fun (b.ext (f₁ := e ∘ₗ f) (f₂ := c • f ∘ₗ e.toLinearMap) (QuotientGroup.forall_mk.2 fun x =>
      (k x).trans (by rw [mul_smul, ← f.map_smul, ← he]; rfl)))
  refine ⟨⟨e, fun g => ext (Finsupp.lmapDomain R R (g • ·)) fun x => by simpa using he (g * x)⟩, fun g v => ?_⟩
  unfold lin; split_ifs with k
  · rw [k.choose_spec]
    refine ext _ (fun x => ?_) v
    rw [Loc.hk, Finsupp.linearCombination_single, one_smul]
    refine finsum_mem_induction (fun v => e v = (θ g * θ x : R) • v) (by simp) (by simp +contextual) ?_
    rintro _ ⟨j, rfl⟩
    refine (he ((x : G ⧸ J).out * (j * g))).trans ?_
    rw [map_mul, map_mul, out, h j.2, one_mul, mul_comm]; rfl
  · exact e.map_zero.trans (smul_zero _).symm

variable [TopologicalSpace G] {𝔅 𝔅' : Set (G × H × R)} {W W' : Rep.{0} R H}

theorem ind_mem (sm : IsLocallyConstant θ) (w : W →ₗ[R] W') (ξ : G →* Rˣ) (h : ∀ g k (r : R), (g, k, ξ g * r) ∈ 𝔅 ↔ (g, k, r) ∈ 𝔅')
    (hw : ∀ b ∈ 𝔅', ∀ v, (ξ b.1 : R) • w (W.ρ b.2.1 v) = (θ b.1 : R) • W'.ρ b.2.1 (w v)) {f} (m : f ∈ indSub 𝔅 W) :
    (fun a => (θ a : R) • w (f a)) ∈ indSub 𝔅' W' := by
  obtain ⟨a, c, C, k, e⟩ := m
  refine ⟨fun b m g => ?_, ?_, C, k, fun g n => ?_⟩ <;> beta_reduce
  · rw [← a _ ((h b.1 b.2.1 b.2.2).2 m) g]
    simp only [map_smul, map_mul, Units.val_mul]
    linear_combination (norm := module) -((θ g * b.2.2 : R) • hw b m (f (g * b.1)))
  · filter_upwards [c, sm.eventually_eq 1] with x c d g
    rw [c, map_mul, d, map_one, one_mul]
  · rw [e g fun b m => n (b.1, b.2.1, (ξ b.1)⁻¹ * b.2.2) ((h _ _ _).1 (by simpa)), map_zero, smul_zero]

variable [IsTopologicalGroup G] (sm : IsLocallyConstant θ) (h : ∀ g k (r : R), (g, k, θ g * r) ∈ 𝔅 ↔ (g, k, r) ∈ 𝔅')

def inducedTwistIso (W : Rep.{0} R H) : TwistedIso θ ((ind 𝔅).obj W) ((ind 𝔅').obj W) where
  e :=
  { toFun f := ⟨fun a => θ a • f.1 a, ind_mem sm .id θ h (fun _ _ _ => rfl) f.2⟩
    invFun f := ⟨fun a => (θ a)⁻¹ • f.1 a, ind_mem (θ := θ⁻¹) (sm.comp (·⁻¹)) .id θ⁻¹ (fun _ _ _ => by simp [← h]) (fun _ _ _ => rfl) f.2⟩
    map_add' f g := Subtype.ext (funext fun a => smul_add (θ a) (f.1 a) (g.1 a))
    map_smul' r f := Subtype.ext (funext fun a => smul_comm (θ a) r (f.1 a))
    left_inv f := Subtype.ext (funext fun a => inv_smul_smul (θ a) (f.1 a))
    right_inv f := Subtype.ext (funext fun a => smul_inv_smul (θ a) (f.1 a)) }
  eqv g f := Subtype.ext (funext fun a => show θ a • f.1 (g⁻¹ * a) = θ g • θ (g⁻¹ * a) • f.1 (g⁻¹ * a) by simp [smul_smul])

def inducedComplexTwist (π : RepCochainComplex R H) : TwistedComplexIso θ ((onComplexes (ind 𝔅)).obj π) ((onComplexes (ind 𝔅')).obj π) :=
  ⟨fun _ => inducedTwistIso sm h _, fun i j f => Subtype.ext (funext fun a => (map_smul (π.d i j).hom (θ a : R) (f.1 a)).symm)⟩

end ArtinAllFields.EF.Sh.ChartTwist
