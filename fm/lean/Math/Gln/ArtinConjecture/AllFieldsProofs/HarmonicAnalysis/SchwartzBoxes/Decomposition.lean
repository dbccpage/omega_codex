import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.BoxDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.FourierVariablePoint
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz
open scoped Classical

namespace ArtinAllFieldsLemmas.SchwartzBoxDecomposition
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n]

theorem box_eq {x y : n → ArtinSoluble.Z.K.Af k} {m : k} (h : y ∈ ArtinSoluble.Z.K.box Set.univ x m) :
    ArtinSoluble.Z.K.box Set.univ y m = ArtinSoluble.Z.K.box Set.univ x m := by
  ext z
  rw [← sub_mem_box (y := z) (x := y), ← sub_mem_box (y := z) (x := x)]
  have h' : y - x ∈ boxGrp n Set.univ m := sub_mem_box.2 h
  show z - y ∈ boxGrp n Set.univ m ↔ z - x ∈ boxGrp n Set.univ m
  rw [show z - x = (z - y) + (y - x) by abel, add_mem_cancel_right h']

omit [Fintype n] in
theorem box_mono (x : n → ArtinSoluble.Z.K.Af k) {a M : ℕ} (d : a ∣ M) :
    ArtinSoluble.Z.K.box Set.univ x (M : k) ⊆ ArtinSoluble.Z.K.box Set.univ x (a : k) := fun y h i w hw =>
  (h i w hw).trans (by simpa using v_dvd (w := w) (Nat.cast_dvd_cast (α := 𝓞 k) d))

theorem decomp (f : (n → ArtinSoluble.Z.K.Af k) → ℂ) (lc : IsLocallyConstant f) (c : IsCompact (Function.support f)) :
    ∃ M : ℕ, M ≠ 0 ∧ ∃ t : Finset (n → ArtinSoluble.Z.K.Af k),
      (∀ x ∈ t, ArtinSoluble.Z.K.box Set.univ x (M : k) ⊆ Function.support f) ∧
      ∀ y, f y = ∑ x ∈ t, f x * (ArtinSoluble.Z.K.box Set.univ x (M : k)).indicator 1 y := by
  have loc : ∀ x, ∃ a : ℕ, a ≠ 0 ∧ ArtinSoluble.Z.K.box Set.univ x (a : k) ⊆ f ⁻¹' {f x} := fun x =>
    (hasBasis_box x).mem_iff.1 ((lc.isOpen_fiber (f x)).mem_nhds rfl)
  choose a ha sub using loc
  have op : ∀ (x : n → ArtinSoluble.Z.K.Af k) (b : ℕ), b ≠ 0 → IsOpen (ArtinSoluble.Z.K.box Set.univ x (b : k)) :=
    fun x b hb => (isClopen_box _ x (Nat.cast_ne_zero.2 hb)).2
  obtain ⟨s, hs⟩ := c.elim_finite_subcover (fun x => ArtinSoluble.Z.K.box Set.univ x (a x : k)) (fun x => op x _ (ha x))
    (fun x _ => mem_iUnion.2 ⟨x, mem_box_self _ _⟩)
  let M := ∏ x ∈ s, a x
  have M0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => ha x
  have const : ∀ y ∈ Function.support f, ∀ z ∈ ArtinSoluble.Z.K.box Set.univ y (M : k), f z = f y := fun y hy z hz => by
    obtain ⟨x, hxs, hyx⟩ : ∃ x ∈ s, y ∈ ArtinSoluble.Z.K.box Set.univ x (a x : k) := by simpa using hs hy
    have hz' : z ∈ ArtinSoluble.Z.K.box Set.univ x (a x : k) :=
      box_eq hyx ▸ box_mono y (Finset.dvd_prod_of_mem a hxs) hz
    exact (sub x hz').trans (sub x hyx).symm
  obtain ⟨r, hr, hcov⟩ := c.elim_finite_subcover_image (b := Function.support f)
    (c := fun x => ArtinSoluble.Z.K.box Set.univ x (M : k)) (fun x _ => op x _ M0)
    (fun x hx => mem_biUnion hx (mem_box_self _ _))
  let F : Finset (Set (n → ArtinSoluble.Z.K.Af k)) := hcov.1.toFinset.image fun x => ArtinSoluble.Z.K.box Set.univ x (M : k)
  have rep : ∀ b ∈ F, ∃ x ∈ Function.support f, ArtinSoluble.Z.K.box Set.univ x (M : k) = b := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨x, hr ((Set.Finite.mem_toFinset _).1 hx), rfl⟩
  choose g gs gb using rep
  refine ⟨M, M0, F.attach.image (fun b => g b.1 b.2), fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    exact fun z hz => by
      rw [Function.mem_support, const _ (gs _ b.2) z hz]
      exact gs _ b.2
  · rw [Finset.sum_image fun b _ b' _ e => Subtype.ext (by rw [← gb _ b.2, ← gb _ b'.2, e])]
    by_cases hy : y ∈ Function.support f
    · obtain ⟨x, hx, hyx⟩ : ∃ x ∈ r, y ∈ ArtinSoluble.Z.K.box Set.univ x (M : k) := by simpa using hcov.2 hy
      have bF : ArtinSoluble.Z.K.box Set.univ x (M : k) ∈ F :=
        Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset _).2 hx, rfl⟩
      rw [Finset.sum_eq_single ⟨_, bF⟩]
      · rw [gb _ bF, Set.indicator_of_mem hyx]
        simp only [Pi.one_apply, mul_one]
        exact const _ (gs _ bF) y (by rw [gb _ bF]; exact hyx)
      · intro b _ ne
        rw [gb _ b.2, Set.indicator_of_notMem, mul_zero]
        intro hb
        apply ne
        apply Subtype.ext
        show b.1 = ArtinSoluble.Z.K.box Set.univ x (M : k)
        rw [← gb _ b.2] at hb ⊢
        rw [← box_eq hb, ← box_eq hyx]
      · simp
    · rw [Function.notMem_support.1 hy]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      rw [Set.indicator_of_notMem, mul_zero]
      intro hb
      exact hy (by rw [Function.mem_support, const _ (gs _ b.2) y hb]; exact gs _ b.2)

end ArtinAllFieldsLemmas.SchwartzBoxDecomposition

open ArtinAllFieldsLemmas.SchwartzBoxDecomposition in
theorem ArtinAllFieldsProofs.Z.X.headBoxes_holds : ArtinAllFieldsProofs.Z.X.HeadBoxes := by
  unfold ArtinAllFieldsProofs.Z.X.HeadBoxes
  intro p _ ι E _ _ ιE _ X _ K _ _ _ n _ _ B a a' G eV eΓ hG h hh hS
  have hp : IsHomeomorph (B.pt (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE)) := (ArtinAllFieldsProofs.Z.X.headPt_holds E K n 1 B (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE)).1
  let e := hp.homeomorph
  have lc : IsLocallyConstant (h ∘ e) := hh.1.comp_continuous e.continuous
  have cs : IsCompact (Function.support (h ∘ e)) :=
    (hh.2.comp_homeomorph e).of_isClosed_subset (lc.isOpen_fiber 0).isClosed_compl subset_closure
  obtain ⟨M, M0, t, sub, eq⟩ := decomp (h ∘ e) lc cs
  let i := t.equivFin
  refine ⟨t.card, fun j => h (e (i.symm j).1), fun j => (i.symm j).1, fun _ => M, fun j => ⟨M0, fun z hz => ?_⟩, ?_⟩
  · exact (hG.supp z).2 (hS _ (sub _ (i.symm j).2 hz))
  · funext y
    obtain ⟨x, rfl⟩ := hp.surjective y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp i.symm (fun s : t => h (e s.1) * (B.pt (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) '' ArtinSoluble.Z.K.box Set.univ s.1 (M : E)).indicator 1 (B.pt (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) x))]
    refine (eq x).trans ((Finset.sum_coe_sort t _).symm.trans (Finset.sum_congr rfl fun s _ => ?_))
    refine congrArg (h (e s.1) * ·) ?_
    simp [Set.indicator_apply, hp.injective.mem_set_image]
