import Gln.GaussianModel.Cohomology.Lifting.Sections.Corank
import Gln.GaussianModel.Cohomology.Lifting.Product

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Sections
variable {k R R' S S' N N' ι κ : Type} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Ring R'] [Algebra k R'] [Ring S'] [Algebra k S']
  [Ring N'] [Algebra k N'] [Fintype ι] [Fintype κ] {X V : Variety k} (Q : Pairing k S R N) (E : X.Rep R) (g' g : X.G) (d : Matrix κ ι (X.A ⊗[k] S))

abbrev SectionsCokernel := (ι → Up Q E g) ⧸ (Sections.act Q E g' g d).range

theorem _root_.GaussianCohomology.IsInduced.pow {A B : Type} [AddCommGroup A] [Module N A] [AddCommGroup B] [Module N' B] {φ : N →+* N'} {j : A →ₛₗ[φ] B} (h : IsInduced j) (ι : Type) [Finite ι] :
    IsInduced (⟨⟨fun x i => j (x i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ : (ι → A) →ₛₗ[φ] ι → B) := .pi (fun _ => h) fun _ _ => rfl

theorem nonempty_projection (f : Map V X) [f.Linear] (M : X.Rep S) (E : V.Rep R) (a : V.G) :
    Nonempty ((Q.product M ((E.twist a).push f)).Part 0 ≃ₗ[N] (Q.product (M.pull f) E).Part a) := by
  let F := E.twist a
  let T := (f.pull M.toMod).tensor F.toMod
  have deg : T.deg (f.deg 0) = ((M.pull f).outer E).deg a := le_antisymm
    (Submodule.span_mono fun _ ⟨b, c, m, p, n, q, e, w⟩ => ⟨b, c + a, m, p, n, q, by rw [← add_assoc, e, map_zero, zero_add], w⟩)
    (Submodule.span_mono fun _ ⟨b, c, m, p, n, q, e, w⟩ => ⟨b, c - a, m, p, n, show n ∈ E.deg _ by rwa [sub_add_cancel], by rw [← e, map_zero]; abel, w⟩)
  let p : M ⊗[X.A] f.push F.toMod →+ f.Pull M ⊗[V.A] E := (f.fromPush T).toAddMonoidHom.comp (f.projection F.toMod M.toMod).hom.toAddMonoidHom
  have val (m x) : p (m ⊗ₜ x) = f.toPull M m ⊗ₜ f.fromPush F.toMod x := f.fromPush_projection ..
  have act (r : S ⊗[k] R) (z : M ⊗[X.A] f.push F.toMod) : p (M.actOuter (F.push f) r z) = (M.pull f).actOuter E r (p z) := by
    refine r.inductionOn (fun s r => z.inductionOn (fun m x => ?_) fun _ _ a b => by simp only [map_add, a, b]) fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]
    rw [Rep.actOuter_tmul, Rep.actOuter_tmul, val]
    exact (val ..).trans (congrArg _ (F.fromPush_act f r x))
  let l : (M.outer (F.push f)).Part 0 →ₗ[S ⊗[k] R] ((M.pull f).outer E).Part a :=
    ⟨⟨fun z => ⟨p z.1, deg.le (f.fromPush_mem ((f.projection F.toMod M.toMod).map_mem z.2))⟩, fun _ _ => Rep.Part.ext (p.map_add ..)⟩, fun _ _ => Rep.Part.ext (act ..)⟩
  have b := f.projection_bijective F.toMod M.toMod
  refine ⟨((Rep.isMap _ _).induced 0).equiv.symm ≪≫ₗ Balanced.congr _ (.ofBijective l ⟨fun x y e => ?_, fun y => ?_⟩) ≪≫ₗ ((Rep.isMap _ _).induced a).equiv⟩
  · exact Rep.Part.ext (b.1 (f.push_eq ((f.projection ..).map_mem x.2) ((f.projection ..).map_mem y.2) congr(($e).1)))
  obtain ⟨x, m, e⟩ := Mod.exists_preimage (f.projection F.toMod M.toMod) (f.toPush_mem T (g := 0) ⟨y.1, deg.ge y.2⟩) (b.2 _)
  exact ⟨⟨x, m⟩, Rep.Part.ext ((congrArg (f.fromPush T) e).trans (f.fromPush_toPush ..))⟩

variable {E g' g d}

theorem nonempty_product_part_equiv_cokernel {M : X.Rep S} {x δ} {mem : ∀ j i, d j i ∈ X.O.timesDeg S δ} (h : Presents M x (.ofRows g d mem)) (e : δ + g' = g) {F : X.Rep R} (u : E ⟶ F)
    (b : Bijective (u.part g)) (s : Surjective (u.part g')) : Nonempty ((Q.product M E).Part 0 ≃ₗ[N] SectionsCokernel Q F g' g d) := by
  obtain ⟨π, onto, ker⟩ := exists_cokernel Q h e E
  refine ⟨(π.quotKerEquivOfSurjective onto).symm ≪≫ₗ Submodule.Quotient.equiv _ _ (.piCongrRight fun _ => Balanced.congr _ (.ofBijective _ b)) ?_⟩
  change π.ker.map (up ι Q g u) = _
  rw [ker, ← LinearMap.range_comp, ← act_up, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (up_surjective s))]

theorem nonempty_induced (Q' : Pairing k S' R' N') (ρ : S →ₐ[k] S') {j : R →ₐ[k] R'} (φ : N →+* N') (left : ∀ s, φ (Q.left s) = Q'.left (ρ s))
    (right : ∀ r, φ (Q.right r) = Q'.right (j r)) {E' : X.Rep R'} {u} (c : Rep.IsMap j E E' u) :
    Nonempty (SectionsCokernel Q' E' g' g (d.map (Arrow.of (.id X) ρ).ring) ≃ₗ[N'] Induced φ (SectionsCokernel Q E g' g d)) := by
  classical
  have ex a : ∃ w : Up Q E a →ₛₗ[φ] Up Q' E' a, IsInduced w ∧ ∀ m, w (toUp Q E a m) = toUp Q' E' a (u m) := by
    have := RingHomCompTriple.mk (σ₁₂ := (Q.right : R →+* N)) (σ₂₃ := φ) rfl
    have := RingHomCompTriple.mk (σ₁₂ := (j : R →+* R')) (σ₂₃ := (Q'.right : R' →+* N')) (σ₁₃ := φ.comp Q.right) (RingHom.ext right).symm
    have p := (isInduced_of (Q.right : R →+* N) (E.Part a)).comp (isInduced_of φ _) (χ := φ.comp Q.right) (c := (Induced.of φ).comp (Induced.of _)) (fun _ => rfl) fun _ => rfl
    have q := (c.induced a).comp (isInduced_of (Q'.right : R' →+* N') _) (χ := φ.comp Q.right) (c := (Induced.of _).comp (c.part a)) right fun _ => rfl
    refine ⟨(p.equiv.symm ≪≫ₗ q.equiv).toLinearMap.comp (Induced.of φ), (isInduced_of φ _).congr (.refl ..) (p.equiv.symm ≪≫ₗ q.equiv) fun _ => rfl, fun m => ?_⟩
    exact (congrArg q.equiv (p.equiv.symm_apply_eq.2 (p.equiv_of (E.component a m)).symm)).trans
      ((q.equiv_of _).trans (congrArg (Induced.of _) (Rep.Part.ext (Mod.proj_hom u a m).symm)))
  choose w ind val using ex
  have mul (z m) : w g (Sections.mul Q E g z m) = Sections.mul Q' E' g ((Arrow.of (.id X) ρ).ring z) (u m) := z.inductionOn (by simp [left, val]) (by simp +contextual)
  have a := (ind g').pow κ
  have b := (ind g).pow ι
  have e := a.right_exact (f' := Sections.act Q' E' g' g (d.map (Arrow.of (.id X) ρ).ring)) b (isInduced_of φ _) (fun x => ?_) (b.map_apply _)
    (LinearMap.exact_map_mkQ_range (Sections.act Q E g' g d)) (Submodule.mkQ_surjective _)
  · exact ⟨e.linearEquivOfSurjective (b.surjective (isInduced_of φ _) (b.map_apply _) (Submodule.mkQ_surjective _))⟩
  refine Up.induction x (by simp only [map_zero]) (fun _ _ p q => by simp only [map_add, p, q]) (fun _ _ p => by simp only [map_smulₛₗ, RingHom.id_apply, p]) fun i m h => ?_
  rw [act_single i h]
  refine .trans (congrArg _ (funext fun l => ?_)) ((act_single i (u.map_mem h)).trans (funext fun l => (mul ..).symm))
  exact (Pi.apply_single (fun _ => w g') (fun _ => map_zero _) i _ l).trans (by rw [val])

end GaussianCohomology.Lift
