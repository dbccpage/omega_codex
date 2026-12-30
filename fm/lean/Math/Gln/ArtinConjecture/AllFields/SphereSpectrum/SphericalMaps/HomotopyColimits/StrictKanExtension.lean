import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeDiagramCells
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct Classical DirectSum
namespace ArtinAllFields.SphereSpectrum.HomotopyColimitChains
open Ch
variable {p : ℕ} [Fact p.Prime] {I J C M N : Type} [SmallCategory I] [SmallCategory J] [SmallCategory C] {u : I ⥤ J} {P : Cx p I} {Q Z : Cx p J}
  {g : ∀ i, P.M i → Q.M (u.obj i)} {e : ℤ} [AddCommGroup M] [Module (ZMod p) M] [DifferentialGrading M] [AddCommGroup N] [Module (ZMod p) N]

theorem constr {B : Type} {o : B → I} {x} (h : P.IsBasis o x) (i) (y : (Σ b, o b ⟶ i) → N) :
    ∃ H : P.M i →ₗ[ZMod p] N, ∀ b φ, H (P.map φ (x b)) = y ⟨b, φ⟩ := by
  let e := LinearEquiv.ofBijective _ (h.basis i)
  refine ⟨Finsupp.linearCombination _ y ∘ₗ e.symm.toLinearMap, fun b φ => ?_⟩
  rw [show P.map φ (x b) = e (.single ⟨b, φ⟩ 1) by simp [e]]; simp

variable (u P Q g) in
structure Strict : Prop extends IsMap u P Q 0 g where
  ex : ∃ (B : Type) (o : B → I) (x : _), P.IsBasis o x ∧ Q.IsBasis (fun b => u.obj (o b)) fun b => g _ (x b)

theorem exists_strict (fr : P.Free) (u : I ⥤ J) : ∃ Q g, Strict u P Q g := by
  obtain ⟨B, o, x, h⟩ := fr
  choose n hn using FreeDiagramCells.exists_deg h
  obtain ⟨G, nat, hG⟩ := FreeDiagramCells.extend h ((FreeDiagramCells.fr p fun b => u.obj (o b)).comap u) fun b => .single ⟨b, 𝟙 _⟩ 1
  have deg i m : ∀ z ∈ DifferentialGrading.X m, G i z ∈ FreeDiagramCells.gr p (fun b => u.obj (o b)) n _ m :=
    FreeDiagramCells.induct_deg h hn (by simp) (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun b φ e => by
      rw [nat, hG]; exact FreeDiagramCells.map_gr _ (FreeDiagramCells.single_mem e)
  have comm i : ∀ z, FreeDiagramCells.lin (FreeDiagramCells.fr p fun b => u.obj (o b)) (fun b => G _ (d (x b))) _ (G i z) = G i (d z) :=
    FreeDiagramCells.induct h (by simp) (by simp +contextual) fun b φ => by simp [P.d_map, nat, hG]
  refine ⟨FreeDiagramCells.cx (n := n) (fun b => G _ (d (x b))) fun b => ⟨deg _ _ _ ((P.isDG _).d_mem (hn b)), by rw [comm, (P.isDG _).dd, map_zero]⟩,
    fun i => G i, ⟨⟨fun i => map_add _, fun i m => by rw [add_zero]; exact deg i m, nat _ _⟩, comm⟩, B, o, x, h, ?_⟩
  simp only [hG]
  exact FreeDiagramCells.isBasis _ _

namespace Strict
variable (s : Strict u P Q g)
include s

theorem free : Q.Free := let ⟨_, _, _, _, h⟩ := s.ex; ⟨_, _, _, h⟩

theorem ind {j} {T : Q.M j → Prop} (zero : T 0) (add : ∀ y z, T y → T z → T (y + z)) (of : ∀ i φ x, T (Q.map φ (g i x))) : ∀ y, T y :=
  let ⟨_, _, _, _, h⟩ := s.ex; FreeDiagramCells.induct h zero add fun _ _ => of _ _ _

theorem exists_nat {f} (m : IsNat u P Z e f) : ∃ k : ∀ j, Q.M j →ₗ[ZMod p] Z.M j, (∀ j, Deg e (k j)) ∧
    (∀ i j (φ : i ⟶ j) z, k j (Q.map φ z) = Z.map φ (k i z)) ∧ ∀ i x, k _ (g i x) = f i x := by
  obtain ⟨B, o, x, h, h'⟩ := s.ex
  choose n hn using FreeDiagramCells.exists_deg h
  obtain ⟨k, nat, hk⟩ := FreeDiagramCells.extend h' (FreeDiagramCells.dg Z) fun b => f _ (x b)
  refine ⟨k, fun j r => FreeDiagramCells.induct_deg h' (n := n) (fun b => FreeDiagramCells.mem_cast (s.deg _ (hn b))) (by simp)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun b φ e => ?_, nat,
    fun i => FreeDiagramCells.induct h (by simp [s.map_zero, m.map_zero]) (by simp +contextual [s.add, m.add]) fun b φ => by simp [s.nat, m.nat, nat, hk]⟩
  rw [nat, hk, ← e]; exact FreeDiagramCells.map_mem Z φ (m.deg _ (hn b))

theorem exists_map {f} (m : IsMap u P Z e f) : ∃ k : ∀ j, Q.M j → Z.M j, IsMap (𝟭 J) Q Z e k ∧ ∀ i x, k _ (g i x) = f i x :=
  let ⟨k, deg, nat, h⟩ := s.exists_nat m.1
  ⟨fun j => k j, ⟨⟨fun _ => map_add _, deg, nat _ _⟩, fun j => s.ind (T := fun x => d (k j x) = k j (d x)) (by simp) (by simp +contextual) fun i φ x => by
    simp [Cx.d_map, nat, h, s.comm, m.comm]⟩, h⟩

theorem null {k : ∀ j, Q.M j → Z.M j} (m : IsMap (𝟭 J) Q Z e k) : Null u P Z e (fun i x => k _ (g i x)) → Null (𝟭 J) Q Z e k := fun ⟨_, a, b⟩ =>
  let ⟨H, deg, nat, h⟩ := s.exists_nat a
  ⟨fun j => H j, ⟨fun _ => map_add _, deg, nat _ _⟩, fun j => s.ind (T := fun x => k j x = d (H j x) + H j (d x)) (by simp [m.map_zero])
    (fun y z a b => by simp only [m.add, a, b, map_add]; abel) fun i φ x => by simp [Cx.d_map, nat, h, s.comm, show k j (Q.map φ (g i x)) = Z.map φ (k _ (g i x)) from m.nat _ _, b]⟩

end Strict

structure IsCover (X : Cx p C) (γ : ∀ c, X.M c →ₗ[ZMod p] M) : Prop where
  nat : ∀ {c c'} (θ : c ⟶ c') x, γ c' (X.map θ x) = γ c x
  comm : ∀ c x, d (γ c x) = γ c (d x)
  ind {T : M → Prop} : T 0 → (∀ y z, T y → T z → T (y + z)) → (∀ c x, T (γ c x)) → ∀ y, T y

structure IsColim (X : Cx p C) (γ : ∀ c, X.M c →ₗ[ZMod p] M) : Prop extends IsCover X γ where
  desc {N : Type} [AddCommGroup N] [Module (ZMod p) N] (l : ∀ c, X.M c →ₗ[ZMod p] N) : (∀ c c' (θ : c ⟶ c') x, l c' (X.map θ x) = l c x) →
    ∃ μ : M →ₗ[ZMod p] N, ∀ c x, μ (γ c x) = l c x

def IsHocolim (X : Cx p C) (f : ∀ c, X.M c →ₗ[ZMod p] M) : Prop :=
  ∀ (R : X.Res) (N : Type) [AddCommGroup N] [Module (ZMod p) N] [DifferentialGrading N] γ (h : N →ₗ[ZMod p] M), IsColim R.P γ → IsHom 0 h →
    (∀ c x, h (γ c x) = f c (R.ε c x)) → IsQuasiIsomorphism h

theorem IsColim.cycle {X : Cx p C} {γ : ∀ c, X.M c →ₗ[ZMod p] M} (h : IsColim X γ) {k : ∀ c, X.M c → X.M c} (n : Null (𝟭 C) X X 0 fun c x => x - k c x)
    (μ : M →ₗ[ZMod p] M) (e : ∀ c x, μ (γ c x) = γ c (k c x)) {y} (z : d y = 0) : ∃ w, y - μ y = d w := by
  obtain ⟨H, m, a⟩ := n
  obtain ⟨ν, hν : ∀ c x, ν (γ c x) = γ c (H c x)⟩ := h.desc (fun c => γ c ∘ₗ m.lm c) fun c c' θ x => (congrArg (γ c') (m.nat θ x)).trans (h.nat θ _)
  have : ∀ y, y - μ y = d (ν y) + ν (d y) := h.ind (by simp) (fun y z a b => by simp only [map_add]; linear_combination (norm := abel) a + b)
    fun c x => by simpa [e, hν, h.comm] using congrArg (γ c) (a c x)
  exact ⟨ν y, by simp [this, z]⟩

theorem IsColim.ho {X : Cx p C} {f : ∀ c, X.M c →ₗ[ZMod p] M} (hf : IsColim X f) (fr : X.Free) : IsHocolim X f := by
  intro R N _ _ _ γ h hγ hh e
  obtain ⟨σ, m, n⟩ := fr.exists_lift (u := 𝟭 C) (e := 0) R.isMap R.qis (.id X)
  have n' := R.free.null_of_comp (n := 0) R.isMap R.qis ((IsMap.id R.P).sub (R.isMap.comp m))
    ((R.isMap.comp_null n).congr fun c x => (R.isMap.map_sub _ _ _).symm)
  obtain ⟨ν, hν : ∀ c x, ν (f c x) = γ c (σ c x)⟩ := hf.desc (fun c => γ c ∘ₗ m.lm c) fun c c' θ x => (congrArg (γ c') (m.nat θ x)).trans (hγ.nat θ _)
  have comm : ∀ y, d (ν y) = ν (d y) := hf.ind (by simp) (by simp +contextual) fun c x => by
    rw [hf.comm, hν, hν, hγ.comm]; exact congrArg (γ c) (m.comm c x)
  refine ⟨fun x y z k => ?_, fun y z => ?_⟩
  · obtain ⟨w, a⟩ := hγ.cycle n' (ν ∘ₗ h) (by simp [e, hν]) z
    exact ⟨w + ν y, by simp [← a, comm, k]⟩
  · obtain ⟨w, a⟩ := hf.cycle n (h ∘ₗ ν) (by simp [e, hν]) z
    exact ⟨ν y, -w, by simp [comm, z], by simp [← a]⟩

theorem free_of {X : Cx p C} (hM : IsDifferentialGraded (ZMod p) M) {B : Type} {o : B → C} (s : ∀ b, M →ₗ[ZMod p] X.M (o b)) (deg : ∀ b, ∃ n, Deg n (s b))
    (proj : ∀ c (t : Σ b, o b ⟶ c), ∃ π : X.M c →ₗ[ZMod p] M, ∀ b φ m, π (X.map φ (s b m)) = if ⟨b, φ⟩ = t then m else 0)
    (span : ∀ c (S : Submodule (ZMod p) (X.M c)), (∀ b φ m, X.map φ (s b m) ∈ S) → ∀ x, x ∈ S) : X.Free := by
  obtain ⟨ι, e, he⟩ : ∃ (ι : Type) (e : Module.Basis ι (ZMod p) M), ∀ i, ∃ n, e i ∈ DifferentialGrading.X n :=
    have : DirectSum.IsInternal hM.piece := hM.internal
    ⟨_, this.collectedBasis fun n => .ofVectorSpace _ _, fun i => ⟨_, this.collectedBasis_mem _ i⟩⟩
  refine ⟨B × ι, fun b => o b.1, fun b => s b.1 (e b.2), fun b => let ⟨_, a⟩ := deg b.1; let ⟨_, b⟩ := he b.2; ⟨_, a b⟩, fun c => ⟨?_, ?_⟩⟩
  · choose π hπ using proj c
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun t : Σ b : B × ι, o b.1 ⟶ c => e.coord t.1.2 ∘ₗ π ⟨t.1.1, t.2⟩) ?_ (by simp [hπ])
    rintro ⟨⟨b, i⟩, φ⟩ ⟨⟨b', i'⟩, φ'⟩ ne
    simp only [LinearMap.comp_apply, hπ]
    split_ifs with k
    · cases k
      simp [show i ≠ i' by rintro rfl; exact ne rfl]
    · exact map_zero _
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Submodule.eq_top_iff']
    refine span c _ fun b φ m => ?_
    rw [← e.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    exact sum_mem fun i _ => by rw [map_smul, ZMod.map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(b, i), φ⟩, rfl⟩)

variable (C u) in
structure Fib (j : J) where
  w : C ⥤ I
  α : ∀ c, u.obj (w.obj c) ≅ j
  nat : ∀ {c c'} (θ : c ⟶ c'), u.map (w.map θ) ≫ (α c').hom = (α c).hom
  univ : ∀ i (φ : u.obj i ⟶ j), ∃ (c : C) (η : i ⟶ w.obj c), u.map η ≫ (α c).hom = φ ∧
    ∀ k (θ : i ⟶ w.obj k), u.map θ ≫ (α k).hom = φ → ∃! g, η ≫ w.map g = θ

namespace Fib
variable {j : J} (F : Fib C u j)

def leg (m : IsMap u P Q 0 g) (c : C) : P.M (F.w.obj c) →ₗ[ZMod p] Q.M j := (Q.map (F.α c).hom).toZModLinearMap p ∘ₗ m.lm _

theorem leg_apply (m : IsMap u P Q 0 g) (c x) : F.leg m c x = Q.map (F.α c).hom (g _ x) := rfl

theorem isCover (m : IsMap u P Q 0 g) (ind : ∀ {T : Q.M j → Prop}, T 0 → (∀ y z, T y → T z → T (y + z)) → (∀ c x, T (F.leg m c x)) → ∀ y, T y) :
    IsCover (P.comap F.w) (F.leg m) :=
  ⟨fun θ x => by simp [leg_apply, m.nat, ← Q.map_comp, F.nat], fun c x => by simp [leg_apply, Q.d_map, m.comm], ind⟩

theorem strict (s : Strict u P Q g) : (P.comap F.w).Free ∧ IsColim (P.comap F.w) (F.leg s.1) := by
  obtain ⟨B, o, x, h, h'⟩ := s.ex
  choose c η e un using fun t : Σ b, u.obj (o b) ⟶ j => F.univ _ t.2
  have bs : (P.comap F.w).IsBasis c fun t => P.map (η t) (x t.1) := by
    refine ⟨fun t => (h.deg t.1).imp fun _ => FreeDiagramCells.map_mem _ _, fun k => ?_⟩
    have ov t (θ : c t ⟶ k) : u.map (η t ≫ F.w.map θ) ≫ (F.α k).hom = t.2 := by simp [F.nat, e]
    let r (t : Σ t, c t ⟶ k) : Σ b, o b ⟶ F.w.obj k := ⟨t.1.1, η t.1 ≫ F.w.map t.2⟩
    have inj : Injective r := by
      rintro ⟨t, θ⟩ ⟨t', θ'⟩ a
      obtain rfl : t = t' := by
        simpa only [r, ov] using congrArg (fun t : Σ b, o b ⟶ F.w.obj k => (⟨t.1, u.map t.2 ≫ (F.α k).hom⟩ : Σ b, u.obj (o b) ⟶ j)) a
      exact congrArg _ ((un t k _ (ov t θ')).unique (eq_of_heq (Sigma.mk.inj a).2) rfl)
    have su : Surjective r := fun t => let ⟨θ, a, _⟩ := un ⟨t.1, u.map t.2 ≫ (F.α k).hom⟩ k t.2 rfl; ⟨⟨_, θ⟩, Sigma.ext rfl (heq_of_eq a)⟩
    convert (h.basis _).comp ⟨Finsupp.mapDomain_injective inj, Finsupp.mapDomain_surjective su⟩
    funext z
    simp [Finsupp.linearCombination_mapDomain, comp_def, r, P.map_comp]
  have val t : F.leg s.1 _ (P.map (η t) (x t.1)) = Q.map t.2 (g _ (x t.1)) := by rw [leg_apply, s.nat, ← Q.map_comp, e]
  have cv := F.isCover s.1 fun {T} z a k => FreeDiagramCells.induct h' z a fun b φ => val ⟨b, φ⟩ ▸ k _ _
  refine ⟨⟨_, _, _, bs⟩, cv, fun l nat => (constr h' j fun t => l _ (P.map (η t) (x t.1))).imp fun μ a k =>
    FreeDiagramCells.induct bs (by simp) (by simp +contextual) fun t θ => ?_⟩
  rw [nat, cv.nat, val, a]

theorem tensor (s : Strict u P Q g) {G} (m : IsMap u (P.tensor (Z.comap u)) (Q.tensor Z) 0 G) (e : ∀ i x z, G i (x ⊗ₜ z) = g i x ⊗ₜ z) :
    IsHocolim ((P.tensor (Z.comap u)).comap F.w) (F.leg m) := by
  obtain ⟨⟨B, o, x, h⟩, co⟩ := F.strict s
  obtain ⟨E, hE⟩ : ∃ E : ∀ c, Z.M j ≃ₗ[ZMod p] Z.M (u.obj (F.w.obj c)), ∀ c z, E c z = Z.map (F.α c).inv z :=
    ⟨fun c => ⟨(Z.map (F.α c).inv).toZModLinearMap p, Z.map (F.α c).hom, fun z => by simp [← Z.map_comp, Z.map_id],
      fun z => by simp [← Z.map_comp, Z.map_id]⟩, fun _ _ => rfl⟩
  have mp {c c'} (θ : c ⟶ c') x z : ((P.tensor (Z.comap u)).comap F.w).map θ (x ⊗ₜ E c z) = (P.comap F.w).map θ x ⊗ₜ E c' z := by
    simp [hE, ← Z.map_comp, (Iso.eq_comp_inv _).2 (F.nat θ)]
  have val c x z : F.leg m c (x ⊗ₜ E c z) = F.leg s.1 c x ⊗ₜ z := by rw [leg_apply]; simp [leg_apply, e, hE, ← Z.map_comp, Z.map_id]
  refine IsColim.ho ⟨F.isCover m fun {T} z a k y => ?_, fun l nat => ?_⟩
    (free_of (Z.isDG j) (o := o) (fun b => TensorProduct.mk _ _ _ (x b) ∘ₗ (E _).1) (fun b => (h.deg b).imp fun n a r z k => ?_) (fun c t => ?_)
      fun c S k y => ?_)
  · exact y.induction_on z (fun y w => co.ind (T := fun y => T (y ⊗ₜ w)) (by simpa) (fun _ _ => by rw [TensorProduct.add_tmul]; exact a _ _)
      (fun c x => val c x w ▸ k _ _) y) a
  · obtain ⟨μ, a⟩ := co.desc (fun c => (TensorProduct.curry (l c)).compl₂ (E c).1) fun c c' θ x => LinearMap.ext fun z =>
      (congrArg (l c') (mp θ x z)).symm.trans (nat _ _ _ _)
    exact ⟨TensorProduct.lift μ, fun c y => y.inductionOn (fun x => (E c).surjective.forall.2 fun z => by
      rw [val, TensorProduct.lift.tmul, a]; rfl) (by simp +contextual)⟩
  · exact KunnethModels.tmul_mem a (show E _ z ∈ DifferentialGrading.X r from hE _ z ▸ FreeDiagramCells.map_mem _ _ k) (add_comm _ _)
  · obtain ⟨π, a⟩ := constr h c fun t' => if t' = t then (E c).symm.1 else 0
    refine ⟨TensorProduct.lift π, fun b φ z => (congrArg _ (mp φ (x b) z)).trans ?_⟩
    rw [TensorProduct.lift.tmul, a]; split_ifs <;> simp
  · exact y.induction_on (zero_mem _) (fun y => (E c).surjective.forall.2 fun z => FreeDiagramCells.induct h (Q := fun y => y ⊗ₜ E c z ∈ S) (by simp)
      (fun _ _ => by rw [TensorProduct.add_tmul]; exact add_mem) (fun b φ => mp φ (x b) z ▸ k b φ z) y) fun _ _ => add_mem

end Fib
end ArtinAllFields.SphereSpectrum.HomotopyColimitChains
