import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.TowerPrinciple
import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.TangentVectors
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module NonSpan
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F}

namespace NonSpan
variable {S T : F.Lev} {s : Finset F.G}

variable (n b S) in
def vec (g : F.G) (q : Fin (n + 1) × Fin (n + 1)) : Y n b S := ((upt n b S).x g).y q.1 q.2
def rk {k : Type} [Field k] (P : GPt F n k) : ℕ := finrank k (Submodule.span k (Set.range fun g (q : _ × _) => (P.x g).y q.1 q.2))
theorem rk_le {k : Type} [Field k] (P : GPt F n k) : rk P ≤ (n + 1) * (n + 1) := (Submodule.finrank_le _).trans (by simp)
theorem rk_pt (z : Point (Y n b S)) : rk z.pt = finrank z.k (spanAt (vec n b S) z) := rfl
theorem rk_at (l : S ≤ T) (z : Point (Y n b S)) : rk (z.at l).pt = rk z.pt := congrArg (rk (k := z.k)) (z.pt_at l)

theorem cuts_rk {y z : Point (Y n b S)} (hp : (p : Y n b S) ∈ y.ker) (le : y.ker ≤ z.ker) (h : rk y.pt ≤ rk z.pt) :
    Cuts (Der z.f y.ker) (fun d => ∀ g, ((upt n b S).x g).y.map d ∈ Submodule.span z.k (Set.range fun g => (z.pt.x g).y)) ((n + 1) ^ 4) := by
  rw [rk_pt, rk_pt] at h
  refine ((spanAt_le (vec n b S) le).2 h (finite_Der (le hp) _)).mono (fun d _ h g => ?_) (le_of_eq (by simp; ring))
  let L : (Fin (n + 1) × Fin (n + 1) → z.k) →ₗ[z.k] Mat n z.k := ⟨⟨fun x => .of fun i l => x (i, l), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := Submodule.apply_mem_span_image_of_mem_span L (h g)
  rw [← Set.range_comp] at this
  exact this

variable (n b S) in
theorem exists_equations_card_le (hs : s.card ≤ 2) : ∃ e : Finset (Y n b S), e.card ≤ 2 * (n + 1) ^ 2 ∧ (∀ a ∈ e, a ∈ maximalIdeal _) ∧
    ∀ z : Point (Y n b S), (∀ a ∈ e, a ∈ z.ker) ↔ ∀ g ∈ s, (z.pt.x g).y = 1 := by
  classical
  refine ⟨Finset.image₂ (fun g q => vec n b S g q - (1 : Mat n _) q.1 q.2) s .univ,
    (Finset.card_image₂_le ..).trans (Nat.mul_le_mul hs (by simp [sq])),
    Finset.forall_mem_image₂.2 fun g _ q _ => (isLocPt_universalPoint n b S).mem (.y g q.1 q.2), fun z => ?_⟩
  rw [Finset.forall_mem_image₂]
  simp [vec, Point.pt, ← Matrix.ext_iff, Matrix.one_apply, sub_eq_zero]

theorem flag_ne (z : Point (Y n b S)) (v w : F.Prime) (hw : Wild w) (mv : v.place ∈ b.A) (mw : w.place ∉ b.A) (i l : Fin (n + 1))
    (o : Out (up w) i l) (adj : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : z.pt.k v i l ≠ z.pt.k w i l := by
  have il : i ≠ l := by omega
  have a : (upt n b S).k v i l ∈ maximalIdeal _ := by simpa [GPt.coord, Frame.o, il, mv] using (isLocPt_universalPoint n b S).mem (.k v i l)
  have c : (upt n b S).k w i l - 1 ∈ maximalIdeal _ := by
    simpa [GPt.coord, Frame.o, hw, mw, o, adj] using (isLocPt_universalPoint n b S).mem (.k w i l)
  intro e
  have : (upt n b S).k v i l - (upt n b S).k w i l ∈ z.ker := by rw [Point.mem_ker, map_sub, sub_eq_zero]; exact e
  simpa using sub_mem (sub_mem a (le_maximalIdeal_of_isPrime _ this)) c

theorem isCont_at (l : S ≤ T) (z : Point (Y n b S)) (p0 : (p : z.k) = 0) {d a} (hd : d ∈ Der (z.f.comp (lower n b l)) a)
    (x : F.G → Y n b T) (e : IsCont (Y n b T) x) : IsCont (Y n b S) fun g => d (x g) := by
  let _ := (lower n b l).toAlgebra
  let _ := (z.f.comp (lower n b l)).toAlgebra
  have : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq' rfl
  exact (isCont_der (p := p) (A := Y n b T) (R := z.k) (p0 ▸ .zero) hd e).extend (IsCont.jacobson_le (lower n b l))

theorem step (h : F.IsBase (n + 1) b.A) (hs : Gens b.ψ s) (z : Point (Y n b S)) (h0 : I0 n b S ≤ z.ker) (s1 : ∀ g ∈ s, (z.pt.x g).y = 1)
    (ns : ¬ z.pt.Spans) : ∀ᶠ T in big F, ∀ (l : S ≤ T) (y : Point (Y n b T)), y.ker ≤ (z.at l).ker → I0 n b T ≤ y.ker → rk y.pt ≤ rk z.pt →
      y.dim + (F.d / 4 + 20 + n + 2 * (n + 1) ^ 2) ≤ expectedDimension n T := by
  have p0 : (p : z.k) = 0 := by simpa using h0 p_mem_I0
  refine (eventually_tangent h z.isPt p0 (I0_le_iff.1 h0).2 hs s1 ns (flag_ne z)).mono fun T H l y le c m => ?_
  have fd := finite_Der (le (c p_mem_I0)) (y.ker : Set (Y n b T))
  have d1 := Point.dim_le_tangentDim (c p_mem_I0) le
  have C := cuts_rk (c p_mem_I0) le (m.trans (rk_at l z).ge)
  rw [z.pt_at] at C
  have C' := C.trans fun W lW fW dm => H l _ (upt n b T) (z.f.comp (lower n b l)) (isLocPt_universalPoint n b T).toIsPt (z.pt_at l) W
    (fun d m => ⟨(lW m).1, (lW m).2.1, fun x e => (lW m).2.2 x (c (Ideal.subset_span (.inr e)))⟩) fW (fun d m => isCont_at l z p0 (lW m)) dm
  have d2 := C'.le fun d m e => (Y.der_ext (p0 ▸ .zero) (z.f.comp (lower n b l))).le ⟨m.1, m.2.1, Set.forall_mem_range.2 e.2⟩
  generalize F.d / 4 = e at d2
  unfold Point.tangentDim at d1
  zify at d1 ⊢; linarith only [d1, d2]

end NonSpan

theorem eventually_spans (h : F.IsBase (n + 1) b.A) : ∀ᶠ T in big F, ∀ z : Point (Y n b T), I0 n b T ≤ z.ker →
    ¬ z.pt.Spans → z.dim + (F.d / 4 + 20 + n) ≤ expectedDimension n T := by
  obtain ⟨s, hs⟩ := b.level.elim fun _ => exists_gens
  refine (principle (R := Y n b) (lower n b) (expectedDimension n) (wildLev F) (fun S z => I0 n b S ≤ z.ker ∧ (∀ g ∈ s, (z.pt.x g).y = 1) ∧ ¬ z.pt.Spans)
    (fun S z => (n + 1) * (n + 1) - rk z.pt) (F.d / 4 + 20 + n + 2 * (n + 1) ^ 2)
    (fun S T l _ d => ⟨lower_surjective l, exists_ker_lower l d⟩) (fun S _ _ => ?_) (fun S T l _ _ z y le a => ?_)
    (.of_forall fun S _ z a _ => ?_)).mono fun T H y h0 ns => ?_
  · obtain ⟨e, -, -, he⟩ := exists_equations_card_le n b S hs.1
    obtain ⟨J, hJ⟩ := openOn_spans (n := n) (b := b) (S := S)
    refine ⟨I0 n b S ⊔ (.span e ⊔ J), fun z => ?_⟩
    rw [sup_le_iff, sup_le_iff]
    exact and_congr .rfl (and_congr (Ideal.span_le.trans (he z)).symm (hJ z bot_le).not_left)
  · obtain ⟨e, -, -, he⟩ := exists_equations_card_le n b T hs.1
    have : (∀ g ∈ s, ((z.at l).pt.x g).y = 1) ∧ ¬ (z.at l).pt.Spans :=
      ⟨(he _).1 fun x m => le ((he y).2 a.2.1 x m), fun c => a.2.2 (openOn_spans.of_le bot_le le c)⟩
    rw [z.pt_at] at this
    refine ⟨⟨(I0_le_at l).1 (a.1.trans le), this⟩, Nat.sub_le_sub_left ?_ _⟩
    rw [← rk_at l z, rk_pt, rk_pt]; exact (spanAt_le _ le).1
  · refine (step h hs z a.1 a.2.1 a.2.2).mono fun T H l y le c m => ?_
    have := rk_le y.pt
    have := H l y le c.1 (by omega)
    omega
  · obtain ⟨e, card, mem, he⟩ := exists_equations_card_le n b T hs.1
    obtain ⟨z, le, a, d⟩ := y.exists_cut e mem
    have := H (wildLev_le T) z ⟨h0.trans le, (he z).1 a, fun c => ns (openOn_spans.of_le bot_le le c)⟩
    omega

end ArtinAllFields.Gal
