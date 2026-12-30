import Gln.GaussianModel.Cohomology.Window.Defs
import Gln.GaussianModel.Cohomology.Window.DirectImage

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter
variable {k : Type} [Field k] {X Y : Variety k} {B B' : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

namespace FormMatrixWithCoefficients
variable {u : FormMatrixWithCoefficients X B} {u' : FormMatrixWithCoefficients Y B'} {d : Test B} {d' : Test B'} {β : Bases X} {β' : Bases Y} {g h : X.G} {g' h' : Y.G}
open Window

theorem good_prod (hh : X.Polarises h) (hg : X.Generated h) (hh' : Y.Polarises h') (hg' : Y.Generated h') {Λ : Type} [Ring Λ] [Algebra k Λ]
    (f : ∀ n : ℕ, d.Pure k (u.part β (g + n • h))) (G : ∀ (n : ℕ) (U : WindowAlgebraModule k Λ B), d.Regular U → (u.rep U).Good (g + n • h))
    (f' : ∀ n : ℕ, u'.Fine d' β' (g' + n • h')) {V : WindowAlgebraModule k Λ (B ⊗[k] B')} (r : (d.prod k d').Regular V) : ((u.prod u').rep V).Good (g, g') := by
  obtain ⟨r, r'⟩ := Test.regular_prod.1 r
  obtain ⟨n, S, rfl⟩ := hg.exists_fin
  obtain ⟨n', S', rfl⟩ := hg'.exists_fin
  let T (a : Bool) : (X.prod Y).System (Fin (a.rec n n')) := a.rec (pullSystem (X.fst Y) S) (pullSystem (X.snd Y) S')
  refine (Mod.good_iff_koszulExact T (by convert hh.prod hh'; rw [Fintype.sum_bool]; simp only [T]; product_degrees) (R := .range fun n : ℕ × ℕ => (g + n.1 • S.deg, g' + n.2 • S'.deg)) ?_).2 ?_ _ ⟨0, by simp⟩
    <;> rintro _ ⟨⟨i, j⟩, rfl⟩ (_ | _)
  · exact ⟨(i + 1, j), by simp only [T]; product_degrees⟩
  · exact ⟨(i, j + 1), by simp only [T]; product_degrees⟩
  · intro p
    have q := (f' j).resolved.flat.pure.regular_image (d' := d) (V := V.comap (Algebra.TensorProduct.comm k B' B)) r' r
    exact (congrArg _ (by product_degrees)).mp ((slice_fst u u' V β' _).koszulExact ((Mod.regular_iff S hh).1 (fun n => G n _ q) i p))
  · intro p
    have q := (f i).regular_image r r'
    exact (congrArg _ (by product_degrees)).mp ((slice_snd u u' V β _).koszulExact ((Mod.regular_iff S' hh').1 (fun n => (f' n).good q) j p))

theorem fine_prod (hh : X.Polarises h) (hg : X.Generated h) (hh' : Y.Polarises h') (hg' : Y.Generated h') (f : ∀ n : ℕ, u.Fine d β (g + n • h))
    (f' : ∀ n : ℕ, u'.Fine d' β' (g' + n • h')) : (u.prod u').Fine (d.prod k d') (β.prod β') (g, g') :=
  ⟨resolved_prod (Fine.resolved (by simpa using f 0)) (Fine.resolved (by simpa using f' 0)), fun _ _ _ _ =>
    good_prod hh hg hh' hg' (fun n => (f n).resolved.flat.pure) (fun n _ r => (f n).good r) f'⟩

theorem eventually_ray {P : X.G → Prop} (e : ∀ᶠ n : ℕ in atTop, P (g + n • h)) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, P (g + n • h + m • h) :=
  (eventually_forall_ge_atTop.2 e).mono fun n e m => by simpa [add_smul, add_assoc] using e (n + m)

theorem IsKernel.prod (h : u.IsKernel d) (h' : u'.IsKernel d') : (u.prod u').IsKernel (d.prod k d') := by
  obtain ⟨β, h, a, b, f⟩ := h
  obtain ⟨β', h', a', b', f'⟩ := h'
  refine ⟨β.prod β', (h, h'), a.prod a', b.prod b', fun g => ((eventually_ray (P := u.Fine d β) (f g.1)).and (eventually_ray (P := u'.Fine d' β') (f' g.2))).mono fun _ e => ?_⟩
  exact (congrArg _ (by product_degrees)).mp (fine_prod a b a' b' e.1 e.2)

theorem rep_map {Λ : Type} [Ring Λ] [Algebra k Λ] (u : FormMatrixWithCoefficients X B) (φ : B →ₐ[k] B') (V : WindowAlgebraModule k Λ B') : (u.map φ).rep V = u.rep (V.comap φ) := rfl

theorem part_map (φ : B →ₐ[k] B') : (u.map φ).part β g = (u.part β g).map φ :=
  Matrix.ext fun _ _ => ((map_sum φ ..).trans (Finset.sum_congr rfl fun _ _ => map_smul φ ..)).symm

theorem IsKernel.map (h : u.IsKernel d) {φ : B →ₐ[k] B'} (r : d.Respects d' φ) : (u.map φ).IsKernel d' := by
  obtain ⟨β, h, a, b, f⟩ := h
  refine ⟨β, h, a, b, fun g => (f g).mono fun _ f => ⟨?_, fun _ _ _ V q => ?_⟩⟩
  · rw [part_map]; exact Test.Resolved.map f.resolved r
  · rw [rep_map]; exact f.good (r q)

end FormMatrixWithCoefficients

abbrev Window.prod (W : Window X B) (W' : Window Y B') : Window (X.prod Y) (B ⊗[k] B') where
  test := W.test.prod k W'.test
  terms := W.terms × W'.terms
  weight j := W.weight j.1 * W'.weight j.2
  twist j := (W.twist j.1, W'.twist j.2)
  kernel j := (W.kernel j.1).prod (W'.kernel j.2)
  isKernel j := (W.isKernel j.1).prod (W'.isKernel j.2)

end GaussianCohomology
