import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.TorIndependence
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LiftDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function
namespace ArtinAllFields.SphereSpectrum.Pat.Der
open Ch

section
variable {Λ A M M' Z Z' : Type} [CommRing Λ] [CommRing A] {φ : Λ →+* A} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
  [AddCommGroup Z] [Module A Z] [AddCommGroup Z'] [Module A Z']

theorem dual_exact (δ : M →ₗ[Λ] M) (C : ℤ → Submodule Λ M) (ind : ∀ n, Indep φ (C n)) (dd : ∀ x, δ (δ x) = 0) (neg : ∀ n ≤ -2, ∀ x ∈ C n, x = 0)
    (deg : ∀ n, ∀ x ∈ C (n + 1), δ x ∈ C n) (ex : ∀ n, ∀ x ∈ C n, δ x = 0 → ∃ y ∈ C (n + 1), δ y = x)
    (N : ModuleCat.{0} A) (hN : Module.Injective A N) (g : M →ₛₗ[φ] N) (cl : ∀ x, g (δ x) = 0) (n : ℤ) :
    ∃ μ : C n →ₛₗ[φ] N, ∀ x (m : x ∈ C (n + 1)), μ ⟨δ x, deg n x m⟩ = g x := by
  let K (n : ℤ) := C n ⊓ δ.ker
  have s (n : ℤ) : IsShortExactModules (Submodule.inclusion (p := K (n + 1)) inf_le_left) (δ.restrict (p := C (n + 1)) (q := K n) fun x m => ⟨deg n x m, dd x⟩) :=
    ⟨Submodule.inclusion_injective _, fun x => let ⟨y, a, b⟩ := ex n x x.2.1 x.2.2; ⟨⟨y, a⟩, Subtype.ext b⟩,
      fun y => ⟨fun h => ⟨⟨y, y.2, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact Subtype.ext x.2.2⟩⟩
  have k0 (n : ℤ) (h : n ≤ -2) : Indep φ (K n) := (ind 0).retract 0 0 fun x => Subtype.ext (neg n h x x.2.1).symm
  have k (n : ℤ) : Indep φ (K n) := (le_total n (-2)).elim (k0 n) fun h => by
    induction n, h using Int.le_induction with
    | base => exact k0 _ le_rfl
    | succ n _ ih => exact (s n).left (ind _) ih
  obtain ⟨G, a⟩ := (s n).desc (g.domRestrict _) fun x => by obtain ⟨y, -, e⟩ := ex _ x x.2.1 x.2.2; exact (congrArg g e.symm).trans (cl y)
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨μ, b⟩ := ((s n).van_zero (ind _)).1 (k n 0) N hN G
  exact ⟨μ, fun x m => Eq.trans (by rw [← b]; rfl) (a ⟨x, m⟩)⟩

variable [DifferentialGrading M] [DifferentialGrading M'] [DifferentialGrading Z] [DifferentialGrading Z']

variable (M φ) in
def Pieces : Prop := ∀ n, ∃ (V : ModuleCat.{0} Λ) (a : M →ₗ[Λ] V) (b : V →ₗ[Λ] M), Indep φ V ∧ ∀ x ∈ DifferentialGrading.X n, b (a x) = x

theorem Indep.pieces (h : Indep φ M) : Pieces M φ := fun _ => ⟨.of Λ M, .id, .id, h, fun _ _ => rfl⟩

theorem Pieces.indep (h : Pieces M φ) (k : IsDifferentialGraded Λ M) (n) : Indep φ (k.piece n) :=
  let ⟨_, a, b, h, e⟩ := h n
  h.retract (a.domRestrict _) ((k.part n).codRestrict (k.piece n) (k.part_mem n) ∘ₗ b) fun x =>
    Subtype.ext ((congrArg (k.part n) (e x x.2)).trans (k.part_self x.2))

theorem quasiIso_of_isBase (h : IsDifferentialGraded Λ M) (h' : IsDifferentialGraded Λ M') (k : IsDifferentialGraded A Z) (k' : IsDifferentialGraded A Z') (i : Pieces M φ) (i' : Pieces M' φ) {g : M →ₗ[Λ] M'} {G : Z →ₗ[A] Z'}
    (hg : IsHom 0 g) (hG : IsHom 0 G) (q : IsQuasiIsomorphism g) {f : M →ₛₗ[φ] Z} {f' : M' →ₛₗ[φ] Z'} (b : IsBase f) (b' : IsBase f') (c : ∀ x, d (f x) = f (d x))
    (c' : ∀ x, d (f' x) = f' (d x)) (e : ∀ x, G (f x) = f' (g x)) : IsQuasiIsomorphism G := by
  let δ : M × M' →ₗ[Λ] M × M' := ⟨(IsQuasiIsomorphism.cone g).toAddHom, by simp [IsQuasiIsomorphism.cone, h.d_smul, h'.d_smul, smul_sub]⟩
  let Δ : Z × Z' →ₗ[A] Z × Z' := ⟨(IsQuasiIsomorphism.cone G).toAddHom, by simp [IsQuasiIsomorphism.cone, k.d_smul, k'.d_smul, smul_sub]⟩
  have eδ (z) : δ z = (d z.1, g z.1 - d z.2) := rfl
  have eΔ (z) : Δ z = (d z.1, G z.1 - d z.2) := rfl
  let F : M × M' →ₛₗ[φ] Z × Z' := ⟨⟨fun x => (f x.1, f' x.2), by simp⟩, by simp⟩
  have cF (x) : F (δ x) = Δ (F x) := by simp [F, eδ, eΔ, c, c', e]
  obtain ⟨N, j, hN, inj⟩ := exists_injective A (_ ⧸ Δ.range)
  obtain ⟨l, hl⟩ : ∃ l : Z × Z' →ₗ[A] N, ∀ z, l z = 0 ↔ ∃ w, Δ w = z :=
    ⟨j ∘ₗ Δ.range.mkQ, fun z => (map_eq_zero_iff j inj).trans (Submodule.Quotient.mk_eq_zero _)⟩
  let C (n : ℤ) := (h.piece n).prod (h'.piece (n + 1))
  let pr (n : ℤ) := ((h.part n).prodMap (h'.part (n + 1))).codRestrict (C n) fun _ => ⟨h.part_mem _ _, h'.part_mem _ _⟩
  have deg (n) (x) (m : x ∈ C (n + 1)) : δ x ∈ C n :=
    ⟨FreeDiagramCells.mem_cast (h.d_mem m.1), (DifferentialGrading.X _).sub_mem (FreeDiagramCells.mem_cast (hg.deg m.1)) (FreeDiagramCells.mem_cast (h'.d_mem m.2))⟩
  choose μ hμ using dual_exact δ C (fun n => ((i.indep h n).prod (i'.indep h' (n + 1))).retract
      ⟨⟨fun x => (⟨_, x.2.1⟩, ⟨_, x.2.2⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩ ⟨⟨fun x => ⟨(x.1, x.2), x.1.2, x.2.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ => rfl)
    (by simp [eδ, h.dd, h'.dd, hg.comm]) (fun n l x m => Prod.ext ((h.neg n (by omega)).le m.1) ((h'.neg (n + 1) (by omega)).le m.2)) deg
    (fun n x m z => by
      obtain ⟨y, rfl⟩ : ∃ y, δ y = x := (IsQuasiIsomorphism.iff_cone hg).1 q x z
      refine ⟨_, (pr _ y).2, Prod.ext (Eq.trans ?_ (h.part_self m.1)) (Eq.trans ?_ (h'.part_self m.2))⟩ <;>
        simp [eδ, pr, IsDifferentialGraded.d_part, hg.deg.map_part h h'])
    N hN (l.comp F) fun x => (hl _).2 ⟨_, (cF x).symm⟩
  let _ := Module.compHom N φ
  let ν (n : ℤ) : C n →ₗ[Λ] N := ⟨(μ n).toAddHom, (μ n).map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_glue fun n => ν n ∘ₗ pr n ∘ₗ .inl _ _ _
  obtain ⟨u', hu'⟩ := h'.exists_glue fun n => ν (n - 1) ∘ₗ pr _ ∘ₗ .inr _ _ _
  obtain ⟨U, hU⟩ := b.lift (W := N) ⟨u.toAddHom, u.map_smul⟩
  obtain ⟨U', hU'⟩ := b'.lift (W := N) ⟨u'.toAddHom, u'.map_smul⟩
  let S := l.eqLocus (U.coprod U' ∘ₗ Δ)
  have key (n x) (m : x ∈ C (n + 1)) : F x ∈ S := by
    have m' := deg n x m
    have a := hu' _ _ m'.2
    rw [add_sub_cancel_right] at a
    change _ = U.coprod U' (Δ _)
    rw [← cF]
    refine (hμ n x m).symm.trans (Eq.trans ?_ (congrArg₂ (· + ·) ((hU _).trans (hu _ _ m'.1)) ((hU' _).trans a)).symm)
    exact (congrArg (μ n) (Subtype.ext (by simp [pr, h.part_self m'.1, h'.part_self m'.2]))).trans ((μ n).map_add (pr n ((δ x).1, 0)) (pr n (0, (δ x).2)))
  refine (IsQuasiIsomorphism.iff_cone hG).2 fun z (cl : Δ z = 0) => (hl z).1 ?_
  have a := b.span (S.comap (.inl _ _ _)) (h.induct (fun n x m => by simpa [F] using key (n - 1) (x, 0) ⟨FreeDiagramCells.mem_cast m, zero_mem _⟩)
    fun _ _ a b => by rw [map_add]; exact add_mem a b) z.1
  have a' := b'.span (S.comap (.inr _ _ _)) (h'.induct (fun n x m => by simpa [F] using key (n - 2) (0, x) ⟨zero_mem _, FreeDiagramCells.mem_cast m⟩)
    fun _ _ a b => by rw [map_add]; exact add_mem a b) z.2
  simpa [S, cl] using S.add_mem a a'

theorem exists_unit (φ : Λ →+* A) (M : DGModule Λ) : ∃ f : M →ₛₗ[φ] Patched (φ.comp (Pi.evalRingHom (fun _ => Λ) ())) fun _ => M, IsBase f ∧
    ∀ n, ∀ x ∈ DifferentialGrading.X n, f x = pat.mk _ (fun _ => M) n fun _ => x := by
  let ξ := φ.comp (Pi.evalRingHom (fun _ => Λ) ())
  let _ := Module.compHom (Patched ξ fun _ => M) φ
  obtain ⟨f, e⟩ := M.isDG.exists_glue (N := Patched ξ fun _ => M) fun n =>
    ⟨⟨fun x => pat.mk ξ _ n fun _ => x, fun x y => map_add _ (fun _ => x) fun _ => y⟩, fun a x => (pat.mk ξ _ n).map_smulₛₗ (fun _ => a) fun _ => x⟩
  refine ⟨⟨f.toAddHom, f.map_smul⟩, ⟨fun g => ⟨pat.lift fun _ => ⟨⟨fun x => g (x ()), by simp⟩, by simp⟩, ?_⟩, fun S h => ?_⟩, e⟩
  · exact M.isDG.induct (fun n x m => (congrArg _ (e n x m)).trans (pat.lift_mk _ fun _ => m)) fun _ _ a b => by simp only [map_add, a, b]
  · exact pat.induct (fun n c x m => S.smul_mem c (Set.mem_of_eq_of_mem (e n _ (m ())).symm (h _))) fun _ _ => S.add_mem
end

open CategoryTheory
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

structure Refl (C : Cx p J → Prop) (u : I ⥤ J) (S : Cx p I) (Y : Cx p J) (e : ∀ i, S.M i → Y.M (u.obj i)) where
  Z : Cx p J
  η : ∀ i, S.M i → Z.M (u.obj i)
  ε : ∀ j, Z.M j → Y.M j
  mem : C Z
  isMap : IsMap u S Z 0 η
  isNat : IsNat (𝟭 J) Z Y 0 ε
  comp : ∀ i x, ε _ (η i x) = e i x
  qis : IsMap (𝟭 J) Z Y 0 ε → ∀ j, IsQuasiIsomorphism (ε j)
  lift : ∀ {N}, C N → ∀ {n h}, IsNat u S N n h → ∃ g : ∀ j, Z.M j → N.M j, IsNat (𝟭 J) Z N n g ∧ ∀ i x, g _ (η i x) = h i x
  ext : ∀ {N : Cx p J} {n} {g g' : ∀ j, Z.M j → N.M j}, IsNat (𝟭 J) Z N n g → IsNat (𝟭 J) Z N n g' → (∀ i x, g _ (η i x) = g' _ (η i x)) → ∀ j x, g j x = g' j x

theorem isNat_d (X : Cx p J) : IsNat (𝟭 J) X X (-1) fun _ x => d x := ⟨fun _ => map_add _, fun j _ _ => (X.isDG j).d_mem, X.d_map⟩

namespace Refl
variable {C : Cx p J → Prop} {u : I ⥤ J} {S : Cx p I} {Y N : Cx p J} {e : ∀ i, S.M i → Y.M (u.obj i)} (r : Refl C u S Y e) {n : ℤ} {g : ∀ j, r.Z.M j → N.M j}

theorem map_of {h} (k : IsNat (𝟭 J) r.Z N n g) (m : IsMap u S N n h) (c : ∀ i x, g _ (r.η i x) = h i x) : IsMap (𝟭 J) r.Z N n g :=
  ⟨k, r.ext (n := n - 1) (g := fun j x => d (g j x)) (g' := fun j x => g j (d x)) (k.comp (isNat_d N)) ((isNat_d _).comp k)
    (by simp [r.isMap.comm, c, m.comm])⟩

theorem null_of (c : C N) (k : IsNat (𝟭 J) r.Z N n g) : Null u S N n (fun i x => g _ (r.η i x)) → Null (𝟭 J) r.Z N n g := fun ⟨h, a, b⟩ =>
  let ⟨H, a, e⟩ := r.lift c a
  ⟨H, a, r.ext (g' := fun j x => d (H j x) + H j (d x)) k ((a.comp (n := n) (isNat_d N)).plus ((isNat_d _).comp a)) (by simpa [r.isMap.comm, e] using b)⟩

theorem univ {X : Cx p I} {f} (m : IsMap u X Y 0 f) (R : X.Res) (T : Y.Res) (r : Refl C u R.P Y fun i x => f i (R.ε i x))
    (t : Refl C (𝟭 J) T.P Y T.ε) (c : C N) (cY : C Y) : Univ u X Y N f := by
  have me : IsMap u R.P Y 0 fun i x => f i (R.ε i x) := R.isMap.comp m
  have mr := r.map_of r.isNat me r.comp
  have mt := t.map_of t.isNat T.isMap t.comp
  obtain ⟨a, ma, (na : Null u R.P Y 0 fun i x => f i (R.ε i x) - T.ε _ (a i x))⟩ := R.free.exists_lift (u := u) (e := 0) T.isMap T.qis me
  obtain ⟨(b : ∀ j, T.P.M j → r.Z.M j), mb, (nb : Null (𝟭 J) T.P Y 0 fun j x => T.ε j x - r.ε j (b j x))⟩ :=
    T.free.exists_lift (u := 𝟭 J) (e := 0) mr (r.qis mr) T.isMap
  refine ⟨R, T, a, ma, na, fun n h mh => ?_, fun n g mg ng => ?_⟩
  · obtain ⟨H, k, e⟩ := r.lift c mh.1
    replace k := r.map_of k mh e
    have := R.free.null_of_comp mr (r.qis mr) (r.isMap.sub (ma.comp mb)) (n := 0)
      ((na.plus (ma.comp_null nb)).congr (by simp [mr.map_sub, r.comp]))
    exact ⟨_, mb.comp k, (this.comp (n := n) k).congr (by simp [k.map_sub, e])⟩
  · obtain ⟨G, k, e⟩ := t.lift c mg.1
    replace k := t.map_of k mg e
    obtain ⟨a', k', e'⟩ := r.lift t.mem (n := 0) (h := fun i x => t.η _ (a i x)) (ma.comp t.isMap).1
    replace k' := r.map_of k' (ma.comp t.isMap) e'
    replace e : ∀ j x, G j (t.η j x) = g j x := e
    have tc : ∀ j x, t.ε j (t.η j x) = T.ε j x := t.comp
    have n1 := r.null_of c (n := n) (g := fun j x => G j (a' j x)) (k'.comp k).1 (ng.congr (by simp [e, e']))
    have n2 := r.null_of cY (n := 0) (g := fun j x => r.ε j x - t.ε j (a' j x)) (mr.sub (k'.comp mt)).1 (na.congr (by simp [e', r.comp, tc]))
    have := T.free.null_of_comp mt (t.qis mt) (t.isMap.sub (mb.comp k')) (n := 0)
      ((nb.plus (mb.comp_null n2)).congr (by simp [mt.map_sub, tc]))
    exact ((this.comp (n := n) k).plus (mb.comp_null n1)).congr (by simp [k.map_sub, e])

end Refl

variable {B B' A : Type} [CommMonoid B] [CommMonoid B'] [CommRing A] {X : Cx p (J × SingleObj B)} {γ : B →* A} {i j : J}

variable (X j) in
abbrev At : Type := X.M (j, .star B)

variable (X) in
def mv (φ : i ⟶ j) : At X i →+ At X j := X.map (i := (i, .star B)) (j := (j, .star B)) (φ, (1 : B))

variable (X j) in
def ac (b : B) : At X j →+ At X j := act X (j, .star B) b

theorem map_map (φ : i ⟶ j) {k} (ψ : j ⟶ k) (a b : B) (x : At X i) :
    X.map (i := (j, .star B)) (j := (k, .star B)) (ψ, a) (X.map (i := (i, .star B)) (j := (j, .star B)) (φ, b) x) =
      X.map (i := (i, .star B)) (j := (k, .star B)) (φ ≫ ψ, a * b) x := (X.map_comp ..).symm

theorem map_eq (φ : i ⟶ j) (b : B) (x) : X.map (i := (i, .star B)) (j := (j, .star B)) (φ, b) x = ac X j b (mv X φ x) := ((map_map ..).trans (by simp)).symm
theorem mv_ac (φ : i ⟶ j) (b : B) (x) : mv X φ (ac X i b x) = ac X j b (mv X φ x) := (map_map ..).trans ((map_map ..).trans (by simp)).symm
theorem ac_mul (a b : B) (x) : ac X j (a * b) x = ac X j a (ac X j b x) := ((map_map ..).trans (by simp [ac])).symm

variable (X γ) in
def IsLin : Prop := ∀ j, ∃ _ : Module A (At X j), ∀ b x, ac X j b x = γ b • x

variable (X) in
theorem isLinear_basisElement : IsLin X (el p) := fun j =>
  let ρ : Representation (ZMod p) B (At X j) := ⟨⟨fun b => (ac X j b).toZModLinearMap p, LinearMap.ext (X.map_id _)⟩, fun a b => LinearMap.ext (ac_mul a b)⟩
  ⟨.compHom _ ρ.asAlgebraHom.toRingHom, fun b => LinearMap.congr_fun (ρ.asAlgebraHom_of b).symm⟩

variable (γ) in
def Spans : Prop := ∀ Q : A → Prop, Q 0 → (∀ x y, Q x → Q y → Q (x + y)) → (∀ b, Q (γ b)) → ∀ a, Q a

theorem spans_basisElement : Spans (el p (B := B)) := fun _ => el_additive_induction

theorem Spans.surj {R : Type} [CommRing R] (s : Spans γ) (φ : R →+* A) (h : ∀ b, γ b ∈ φ.range) : Surjective φ :=
  s (· ∈ φ.range) (zero_mem _) (fun _ _ => add_mem) h

theorem Spans.isLin (s : Spans γ) (h : Scalar γ X) : IsLin X γ := fun j => by
  let ρ : Representation ℤ B (At X j) := ⟨⟨fun b => (ac X j b).toIntLinearMap, LinearMap.ext (X.map_id _)⟩, fun a b => LinearMap.ext (ac_mul a b)⟩
  obtain ⟨F, e⟩ : ∃ F : A →+* Module.End ℤ (At X j), ∀ c, F (MonoidAlgebra.lift ℤ A B γ c) = ρ.asAlgebraHom c :=
    ⟨_, RingHom.liftOfSurjective_comp_apply _ (s.surj (MonoidAlgebra.lift ℤ A B γ).toRingHom fun b => ⟨.single b 1, by simp⟩)
      ⟨ρ.asAlgebraHom.toRingHom, fun c z => LinearMap.ext fun x => by
        simpa [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, ρ, ac] using h c.coeff ((MonoidAlgebra.lift_apply ..).symm.trans z) _ x⟩⟩
  exact ⟨.compHom _ F, fun b => LinearMap.congr_fun (f := ρ b) (g := F (γ b)) (by simpa using (e (.single b 1)).symm)⟩

theorem Spans.isDifferentialGraded_of_spans (s : Spans γ) [Module A (At X j)] (h : ∀ b x, ac X j b x = γ b • x) : IsDifferentialGraded A (At X j) :=
  have k := X.isDG (j, .star B)
  have := s (fun a => IsHom 0 fun x : At X j => a • x) (by simpa using IsHom.zero) (fun _ _ a b => by simpa only [add_smul] using a.add b)
    fun b => by simp only [← h]; exact X.isHom _
  ⟨fun a => (this a).comm, fun a _ _ m => FreeDiagramCells.mem_cast ((this a).deg m), k.dd, k.d_mem, k.internal, k.neg⟩

abbrev Spans.spanLinearComplexDiagram (s : Spans γ) [∀ j, Module A (At X j)] (h : ∀ j b x, ac X j b x = γ b • x) : LinearComplexDiagram A J where
  obj j := .of (s.isDifferentialGraded_of_spans (h j))
  map φ := ⟨(mv X φ).toAddHom, s _ (by simp) (by simp +contextual [add_smul]) (by simp [← h, mv_ac])⟩
  isHom _ := X.isHom _
  map_id _ := X.map_id _
  map_comp _ _ _ := ((map_map (X := X) ..).trans (by simp [mv])).symm

theorem projective_of_free (fr : X.Free) [Module (ZModMonoidAlgebra p B) (At X j)] (h : ∀ b x, ac X j b x = el p b • x) : Module.Projective (ZModMonoidAlgebra p B) (At X j) := by
  obtain ⟨Z, o, x, bas⟩ := fr
  let y (z) (φ : (o z).1 ⟶ j) : At X j := mv X φ (x z)
  have ey (z) (φ : o z ⟶ (j, .star B)) : X.map φ (x z) = ac X j φ.2 (y z φ.1) := map_eq φ.1 φ.2 (x z)
  obtain ⟨s, e⟩ : ∃ s : At X j →+ At X j →₀ ZModMonoidAlgebra p B, ∀ z φ b, s (ac X j b (y z φ)) = .single (y z φ) (el p b) := by
    obtain ⟨r, e⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (bas.basis (j, .star B)).1)
    refine ⟨(Finsupp.linearCombination (ZMod p) (fun s : Σ z, o z ⟶ (j, .star B) => Finsupp.single (y s.1 s.2.1) (el p (B := B) s.2.2)) ∘ₗ r).toAddMonoidHom,
      fun z φ b => ?_⟩
    have := LinearMap.congr_fun e (.single ⟨z, φ, b⟩ 1)
    simp [ey] at this
    simp [this]
  refine .of_split (semi (.id (ZModMonoidAlgebra p B)) s fun b => ?_) (Finsupp.linearCombination _ id) (LinearMap.ext ?_) <;>
    refine FreeDiagramCells.induct bas (by simp) (by simp +contextual) fun z φ => ?_
  · simp [ey, ← h, ← ac_mul, e]
  · simp [ey, ← h, e]

variable [Algebra (ZMod p) A] {v : B →* B'} {γ : B' →* A} {Y : Cx p (J × SingleObj B')} {f : ∀ i, X.M i → Y.M ((sc J v).obj i)}

variable (X v γ Y f) in
def IsDer : Prop := ∀ j, ∃ (_ : Module (ZModMonoidAlgebra p B) (At X j)) (_ : Module A (At Y j)) (F : At X j →ₛₗ[al p (γ.comp v)] At Y j),
  (∀ b x, ac X j b x = el p b • x) ∧ (∀ b x, ac Y j b x = γ b • x) ∧ (∀ x, f (j, .star B) x = F x) ∧ IsBase F ∧ Pieces (At X j) (al p (γ.comp v))

theorem exists_baseChange_diagram {Λ : Type} [CommRing Λ] (φ : Λ →+* A) (S : LinearComplexDiagram Λ J) : ∃ (Z : LinearComplexDiagram A J) (η : ∀ j, S.obj j →ₛₗ[φ] Z.obj j),
    (∀ j, IsBase (η j)) ∧ (∀ j, IsHom 0 (η j)) ∧ ∀ i j (ψ : i ⟶ j) x, η j (S.map ψ x) = Z.map ψ (η i x) := by
  choose η b e using fun j => exists_unit φ (S.obj j)
  refine ⟨.pat _ fun _ => S, η, b, fun j => ⟨fun n x m => ?_, (S.obj j).isDG.induct (fun n x m => ?_) (by simp +contextual)⟩,
    fun i j ψ => (S.obj i).isDG.induct (fun n x m => ?_) (by simp +contextual)⟩ <;> rw [e _ n x m]
  · exact FreeDiagramCells.mem_cast (pat.mk_mem n _)
  · rw [e _ _ _ ((S.obj j).isDG.d_mem m)]; exact pat.d_mk fun _ => m
  · rw [e _ _ _ ((S.isHom ψ).deg m)]; exact (pat.map_mk _ _ fun _ => m).symm

theorem IsDer.refl (h : IsDer X v γ Y f) (s : Spans γ) (m : IsMap (sc J v) X Y 0 f) (R : X.Res) :
    Nonempty (Refl (IsLin · γ) (sc J v) R.P Y fun i x => f i (R.ε i x)) := by
  choose _ hS using isLinear_basisElement R.P
  obtain ⟨Z, η, b, hom, nat⟩ := exists_baseChange_diagram (al p (γ.comp v)) (spans_basisElement.spanLinearComplexDiagram hS)
  replace nat : ∀ i j (ψ : i ⟶ j) x, η j (mv R.P ψ x) = Z.map ψ (η i x) := nat
  have key (N : Cx p (J × SingleObj B')) [∀ j, Module A (At N j)] (hN : ∀ j b x, ac N j b x = γ b • x) {n h} (k : IsNat (sc J v) R.P N n h) :
      ∃ g : ∀ j, Z.obj j →ₗ[A] At N j, IsNat (𝟭 _) (Z.cx p γ) N n (fun j => g j.1) ∧ ∀ j x, g j (η j x) = h (j, .star B) x := by
    let H (j : J) : At R.P j →+ At N j := .mk' (h (j, .star B)) (k.add _)
    have hn {i j} (ψ : i ⟶ j) (b : B) (x) : H j (R.P.map (i := (i, .star B)) (j := (j, .star B)) (ψ, b) x) =
      N.map (i := (i, .star B')) (j := (j, .star B')) (ψ, v b) (H i x) := k.nat _ x
    choose g e using fun j => (b j).lift (semi _ (H j) fun b x => by rw [← hS, al_el_eq_apply]; exact (hn _ _ _).trans (hN ..))
    replace e : ∀ j x, g j (η j x) = H j x := e
    refine ⟨g, ⟨fun j => (g j.1).map_add, fun ⟨j, _⟩ => fun r (x : Z.obj j) mx => ?_, fun {i j} ψ x => ?_⟩, e⟩
    · have := (b j).ext (((s.isDifferentialGraded_of_spans (hN j)).piece (r + n)).mkQ ∘ₗ g j ∘ₗ (Z.obj j).isDG.part r) 0 ((R.P.isDG _).induct (fun t x mx => by
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        rw [LinearMap.comp_apply, (Z.obj j).isDG.part_apply r ((hom j).deg mx)]
        split_ifs
        · rw [e]; exact FreeDiagramCells.mem_cast (k.deg _ mx)
        · simp) fun _ _ a b => by simp only [map_add, a, b]) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, (Z.obj j).isDG.part_self mx] at this
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    · refine ((g j.1).map_smul _ _).trans (.trans (congrArg _ ?_) ((map_eq (X := N) ψ.1 ψ.2 _).trans (hN ..)).symm)
      refine (b i.1).ext (g j.1 ∘ₗ Z.map ψ.1) ((s.spanLinearComplexDiagram hN).map ψ.1 ∘ₗ g i.1) (fun x => ?_) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← nat, e, e, mv, hn, v.map_one]; rfl
  choose _ _ F hX hY eF bF pc using h
  obtain ⟨ε, k, e⟩ := key Y hY (n := 0) (h := fun i x => f i (R.ε i x)) (R.isMap.comp m).1
  refine ⟨Z.cx p γ, fun j => η j.1, fun j => ε j.1, fun j => ⟨(Z.obj j).mod, Z.action_complex_eq_smul p γ (j, .star B')⟩,
    ⟨⟨fun j => (η j.1).map_add, fun j => (hom j.1).deg, fun {i j} ψ x => ?_⟩, fun j => (hom j.1).comm⟩, k, fun j => e j.1,
    fun mε ⟨j, _⟩ => ?_, fun {N} c n h k => ?_, fun {N n g g'} k k' e j x => ?_⟩
  · refine (congrArg (η j.1) (map_eq (X := R.P) ψ.1 ψ.2 x)).trans ?_
    rw [hS, LinearMap.map_smulₛₗ, nat, al_el_eq_apply]; rfl
  · have := projective_of_free R.free (hS j)
    exact quasiIso_of_isBase (spans_basisElement.isDifferentialGraded_of_spans (hS j)) (spans_basisElement.isDifferentialGraded_of_spans (hX j)) (Z.obj j).isDG (s.isDifferentialGraded_of_spans (hY j)) Indep.projective.pieces (pc j)
      (g := semi (.id (ZModMonoidAlgebra p B)) (.mk' (R.ε (j, .star B)) (R.isMap.add _)) fun b x => by rw [← hS]; exact (R.isMap.nat _ x).trans (hX j b _)) (G := ε j)
      (R.isMap.isHom _) (mε.isHom (j, .star B')) (R.qis _) (b j) (bF j) (hom j).comm (fun x => by rw [← eF, ← eF]; exact m.comm _ x)
      fun x => (e j x).trans (eF ..)
  · choose _ hN using c
    obtain ⟨g, k, e⟩ := key N hN k
    exact ⟨_, k, fun j => e j.1⟩
  · let S : AddSubmonoid (Z.obj j.1) := (AddMonoidHom.mk' (g j) (k.add j)).eqLocusM (.mk' (g' j) (k'.add j))
    refine (b j.1).span ⟨S, fun a x (h : g j x = g' j x) => s (· • x ∈ S) (by simp) (fun _ _ => by rw [add_smul]; exact S.add_mem) (fun b => ?_) a⟩
      (e (j.1, .star B)) x
    change g j _ = g' j _
    rw [← Z.action_complex_eq_smul p γ j, k.nat, k'.nat, h]

theorem IsDer.univ (h : IsDer X v γ Y f) (s : Spans γ) (m : IsMap (sc J v) X Y 0 f) (k : IsDer Y (.id _) γ Y fun _ x => x) {N} (c : IsLin N γ) :
    Univ (sc J v) X Y N f :=
  Refl.univ m X.res Y.res (h.refl s m _).some (k.refl s (IsMap.id Y) _).some c fun j => let ⟨_, i, _, _, e, _⟩ := h j; ⟨i, e⟩

end ArtinAllFields.SphereSpectrum.Pat.Der
