import Gln.GaussianModel.Cohomology.Window.Ray.Geometric
import Gln.GaussianModel.Cohomology.Window.Ray.Kernel
import Gln.GaussianModel.Cohomology.Window.Resolution

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory Filter Scalars
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {σ : Type} {S : X.System σ} {n : ℕ}

namespace Ray

def terms (d : Test (Alg S n)) : Set (ClassSpace (X.prod X) k) :=
  {x | ∃ (u : FormMatrixWithCoefficients X (Alg S n)) (κ : LineBundleSumMap _ _ _) (g : X.G), u.IsKernel d ∧ (chart S n).Lifts u κ ∧ κ.Tame S.deg ∧ ClassSpace.twist ((X.snd X).deg g) κ.cls = x}

theorem line_mem (d : Test (Alg S n)) {t : ℤ} (l : t ∈ Set.Ioc 0 (n : ℤ)) (g : X.G) : ClassSpace.twist (X := X.prod X) (t • S.deg, g) 1 ∈ terms d := by
  let a : (X.prod X).G := (t • S.deg, 0)
  let κ : LineBundleSumMap (X.prod X) Unit Unit := ⟨fun _ => a, fun _ => a, .of fun _ _ => 1, fun _ _ => (sub_self a).symm ▸ (X.prod X).one_mem⟩
  have iso {Z : Variety k} (q : Map Z (X.prod X)) (M : Z.Mod) : ∃ f : (κ.map q).image M ⟶ M.twist (q.deg a), Bijective f.hom :=
    ⟨Mod.incl .. ≫ Mod.piProj (fun _ : Unit => M.twist (q.deg a)) (), fun _ _ e => Subtype.ext (funext fun _ => e), fun m =>
      ⟨⟨_, fun _ => m, rfl⟩, (rows_apply (M := M) (κ.mat.map q.ring) (fun _ => m) ()).trans (by simp [κ])⟩⟩
  refine ⟨line S n t, κ, g, isKernel_line d t, ⟨fun _ => ⟨t, l⟩, fun _ => ⟨t, l⟩, fun _ _ _ => ⟨1, 0, MvPolynomial.isHomogeneous_one .., add_zero t⟩, fun _ => rfl,
    fun _ _ _ => by simpa using X.one_mem, by simp, fun _ _ => by simp; rfl⟩, ⟨fun P _ _ => ⟨1, P.one_notMem, κ.mat, by ext; simp [κ, Matrix.mul_apply]⟩,
    1, fun _ => t, fun _ => 0, fun _ => l.1, fun Z _ q M y h => let ⟨f, b⟩ := iso q M; (Mod.good_congr f b).2 (Mod.good_twist.2 (h 0))⟩, ?_⟩
  obtain ⟨f, b⟩ := iso (.id _) (X.prod X).O
  rw [show κ.cls = _ from ClassSpace.ord_of_isoOn f (.of_bijective b), ← ClassSpace.twist_ord, ClassSpace.twist_twist, ClassSpace.ord_O]
  exact congrArg (ClassSpace.twist · 1) (by dsimp only [a]; product_degrees)

theorem syzygy_mem [Fintype σ] [LinearOrder σ] (C : RayCplx S) : ∀ᶠ t : ℤ in atTop, ∀ᶠ n in atTop, ∀ d : Test (Alg S n), Tests d →
    ClassSpace.twist (X := X.prod X) (t • S.deg, -(t • S.deg)) (C.d 0 0).cls ∈ terms d := by
  have β : Bases X := Classical.arbitrary _
  obtain ⟨r, cd⟩ := (X.prod X).exists_H_eq_zero
  obtain ⟨r', cd'⟩ := ((X.prod X).prod (X.prod X)).exists_H_eq_zero
  filter_upwards [C.eventually_isKernel β, eventually_gt_atTop (-C.a (r + r' + 2))] with t h low
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + C.a 0)] with n h high d T
  have pos (j) (l : j ≤ r + r' + 2) : 0 < t + C.a j := by have := C.anti.antitone l; omega
  have p := C.pos 0
  have val (i) := C.spans.aeval_poly p (β.mem _ i)
  have deg (j) : (X.fst X).deg (t • S.deg) + C.deg j = ((t + C.a j) • S.deg, C.a j • S.deg) := by rw [C.deg_eq]; product_degrees
  refine ⟨C.kernel β n t 0, C.d 0 ((X.fst X).deg (t • S.deg)), -(t • S.deg), h d T,
    ⟨fun _ => ⟨t + C.a (0 + 1), pos _ (by omega), by omega⟩, fun _ => ⟨t + C.a 0, pos _ (by omega), high⟩,
      fun _ _ i => ⟨C.spans.poly (C.a 0 - C.a (0 + 1)) (β.vec _ i), _, C.spans.homog .., by dsimp only; omega⟩, fun _ => deg _, fun _ _ i => ?_, fun _ _ _ => rfl, fun p q => ?_⟩,
    ⟨C.split _ _, r + r' + 3, fun j => t + C.a j, fun j => C.a j • S.deg, fun j => pos j (by omega), fun Z c q M y G =>
      (C.good (c (r + r') (fun M _ _ i l => cd M i (by omega)) fun M _ _ i l => cd' M i (by omega)) q M _ y fun j l => by rw [deg]; exact G ⟨j, by omega⟩).1⟩, ?_⟩
  · dsimp only; rw [val]; exact X.O.mem_of_eq (β.mem _ i) (by module)
  · exact (C.sum_second β 0 p q).symm.trans (Finset.sum_congr rfl fun i _ => congrArg (outer · _) (val i).symm)
  have : (C.d 0 ((X.fst X).deg (t • S.deg))).cls = ClassSpace.twist ((X.fst X).deg (t • S.deg)) (C.d 0 0).cls :=
    .trans (ClassSpace.ord_congr (Mod.isoOf _ (((C.d 0 0).image (X.prod X).O).twist ((X.fst X).deg (t • S.deg))) (.refl _ _) fun g m hm =>
      Mod.mem_pi.2 fun i => (X.prod X).O.mem_of_eq (Mod.mem_pi.1 hm i) (by dsimp only; abel))) (ClassSpace.twist_ord ..).symm
  rw [this, ClassSpace.twist_twist]
  exact congrArg (ClassSpace.twist · _) (by product_degrees)

theorem eventually_geometric [Fintype σ] [LinearOrder σ] [X.IsSmooth] (H : Spans S) :
    ∀ᶠ n in atTop, ∃ W : Window X (Alg S n), Tests W.test ∧ W.Geometric (chart S n) S.deg := by
  let A : Submodule ℤ (ClassSpace (X.prod X) k) :=
    { carrier := {x | ∀ᶠ t : ℤ in atTop, ∀ᶠ n in atTop, ∀ d : Test (Alg S n), Tests d → ClassSpace.twist (X := X.prod X) (t • S.deg, -(t • S.deg)) x ∈ Submodule.span ℤ (terms d)}
      zero_mem' := .of_forall fun _ => .of_forall fun _ _ _ => by rw [map_zero]; exact zero_mem _
      add_mem' a b := (Eventually.and a b).mono fun _ e => (e.1.and e.2).mono fun _ e d T => by rw [map_add]; exact add_mem (e.1 d T) (e.2 d T)
      smul_mem' c _ a := Eventually.mono a fun _ e => e.mono fun _ e d T => by rw [map_zsmul]; exact zsmul_mem (e d T) c }
  have ord {N : (X.prod X).Mod} (c : (X.prod X).Coherent N) : ClassSpace.ord k N ∈ A := by
    obtain ⟨N, _, f, e⟩ := c.exists_finite
    obtain ⟨C, a, mono, deg, q⟩ := exists_cplx k (H.1.polarises.prod H.1.polarises) ((generated_system S).prod (generated_system S)) N 0
    rw [pow_zero, one_smul, ClassSpace.ord_of_isoOn f e] at q
    refine (A.sub_mem_iff_left ?_).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_) q)
    · exact (syzygy_mem ⟨C, H, fun j => -a j, fun _ _ l => by simpa using mono l, fun j => by rw [deg]; product_degrees⟩).mono fun _ e =>
        e.mono fun _ e d T => Submodule.subset_span (e d T)
    · refine (eventually_gt_atTop (m : ℤ)).mono fun t l => (tendsto_natCast_atTop_atTop.eventually_ge_atTop t).mono fun n l' d _ => Submodule.subset_span ?_
      rw [ClassSpace.twist_twist]
      exact (congrArg (ClassSpace.twist · 1 ∈ terms d) (by product_degrees)).mp (line_mem d (t := t - m) ⟨by omega, by omega⟩ (-((t + m) • S.deg)))
  have : ClassSpace.push ((Map.id X).pair (.id X)) 1 ∈ A := by
    rw [← ClassSpace.ord_O, ClassSpace.push_ord _ .of_finite]
    exact finsum_induction (· ∈ A) A.zero_mem (fun _ _ => A.add_mem) fun i => zsmul_mem (ord (by apply Coherent.push_H; exact .of_finite)) _
  obtain ⟨t, h⟩ := Eventually.exists this
  refine h.mono fun n h => ?_
  obtain ⟨d, T⟩ := exists_test S n
  have h := h d T
  rw [← ClassSpace.push_twist, show ((Map.id X).pair (.id X)).deg _ = 0 from add_neg_cancel _, ClassSpace.twist_zero] at h
  obtain ⟨N, w, x, e⟩ := Submodule.mem_span_set'.1 h
  choose u κ g ker L tame q using fun i => (x i).2
  exact ⟨⟨d, Fin N, w, g, u, ker⟩, T, κ, L, tame, (Finset.sum_congr rfl fun i _ => congrArg _ (q i)).trans e⟩

end Ray
end GaussianCohomology.Window
