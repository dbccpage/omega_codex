import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeRoots.RootLocusDimension
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeRoots.TameRelation
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

open ArtinAllFields.Gal.Count

variable {z : Point (Y n b S)} {J : Finset F.Prime}

theorem root_pos (α : Root F n) : pos (ArtinAllFields.Gal.up α.v) α.k = pos (ArtinAllFields.Gal.up α.v) α.i + 1 := by
  have := α.j.2
  cases e : ArtinAllFields.Gal.up α.v <;> simp [pos, Root.i, Root.k, e] <;> omega

theorem only_root {v : F.Prime} {α : Root F n} (hα : v = α.v) (ho : z.pt.OnlyRel α.v α.i α.k) (hv : Wild v)
    (a c : Fin (n + 1)) (hac : pos (ArtinAllFields.Gal.up v) a < pos (ArtinAllFields.Gal.up v) c)
    (e : ∀ g : Dec v, z.pt.δ v a ↑g = z.pt.δ v c ↑g) : a = α.i ∧ c = α.k := by
  subst hα
  have hr : z.pt.Rel α.v (rootVec a c) := fun g hg _ => by
    rw [prod_rootVec _ (fun i => δ_ne_zero hv ⟨g, hg⟩ i), e ⟨g, hg⟩, div_self (δ_ne_zero hv ⟨g, hg⟩ c)]
  obtain ⟨m, hm⟩ := (ho _).1 hr
  have hne : a ≠ c := by rintro rfl; omega
  have hik := root_pos α
  have ha := congrFun hm a
  have hc := congrFun hm c
  simp only [rootVec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hne, hne.symm, if_true, if_false] at ha hc
  by_cases a1 : a = α.i <;> by_cases a2 : a = α.k <;> by_cases c1 : c = α.i <;> by_cases c2 : c = α.k <;>
    simp [a1, a2, c1, c2] at ha hc ⊢ <;> first | omega | (subst a2 c1; omega)

theorem distinct_of_indep {v : F.Prime} (hv : Wild v) (hi : z.pt.Indep v) : z.pt.Distinct v := by
  intro i l hne
  by_contra hc
  push Not at hc
  have e := hi (rootVec i l) fun g hg _ => by
    rw [prod_rootVec _ (fun i => δ_ne_zero hv ⟨g, hg⟩ i), hc g hg, div_self (δ_ne_zero hv ⟨g, hg⟩ l)]
  simpa [rootVec, Pi.single_apply, hne] using congrFun e i

theorem wild_isLocTan (hp : (p : Y n b S) ∈ z.ker) (hT : ∀ j, (upt n b S).t j ∈ z.ker) {v : F.Prime} (hv : Wild v)
    {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)} (hd : x.1 ∈ Der z.f z.ker) (hm : x.2 v ∈ tri n z.k (ArtinAllFields.Gal.up v)) :
    IsLocTan z v fun g : Dec v => tan z v x ↑g := by
  have hd0 : x.1 ∈ Der z.f (∅ : Set (Y n b S)) := ⟨hd.1, hd.2.1, by simp⟩
  have hdT : ∀ j, x.1 ((upt n b S).t j) = 0 := fun j => hd.2.2 _ (hT j)
  have htri (g : Dec v) : tan z v x ↑g ∈ tri n z.k (ArtinAllFields.Gal.up v) := by
    have hy := pt_tri (z := z) hv g.2
    rw [tan_apply]
    refine Submodule.sub_mem _ (fun i l h => ?_)
      (Submodule.sub_mem _ (triangularAlgebraMul_mem_triangular _ hm hy).1 (triangularAlgebraMul_mem_triangular _ hy hm).1)
    rw [Matrix.map_apply, isFlagged_universalPoint.tri v hv g g.2 i l h, der_zero hd.1]
  refine ⟨htri, fun g g' => ?_, fun i l => (tan_cont hp hd0 v i l).comp continuous_subtype_val, fun g hg i => ?_⟩
  · show tan z v x ↑(g * g') = _
    rw [Subgroup.coe_mul, tan_mul hd0 hdT, triangularAlgebraMul_eq_mul_of_triangular _ (htri g) (pt_tri hv g'.2), triangularAlgebraMul_eq_mul_of_triangular _ (pt_tri hv g.2) (htri g')]
  · show tan z v x ↑g i i = 0
    have e : ((upt n b S).loc v g).y i i = 1 := (isFlagged_universalPoint.tors v hv g hg).1 i
    rw [tan_apply, Matrix.sub_apply, Matrix.map_apply, e, der_one hd.2.1, algebraCommutator, Matrix.sub_apply,
      (triangularAlgebraMul_mem_triangular _ hm (pt_tri hv g.2)).2, (triangularAlgebraMul_mem_triangular _ (pt_tri hv g.2) hm).2]
    ring

theorem root_tan (α : Root F n) (hα : (upt n b S).rootIdeal α ≤ z.ker)
    {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)} (hd : x.1 ∈ Der z.f z.ker)
    (hm : x.2 α.v ∈ tri n z.k (ArtinAllFields.Gal.up α.v)) :
    (∀ g : Dec α.v, ↑g ∈ Tors α.v → tan z α.v x ↑g α.i α.k = 0) ∧
      ∀ g : Dec α.v, tan z α.v x ↑g α.i α.i = tan z α.v x ↑g α.k α.k := by
  have hk := root_pos α
  constructor
  · intro g hg
    have hy := pt_tri (z := z) α.wild g.2
    have h1 : ((upt n b S).loc α.v g).y α.i α.k ∈ z.ker :=
      hα (Ideal.subset_span (Or.inr ⟨g, hg, rfl⟩))
    have hz : (z.pt.loc α.v g).y α.i α.k = 0 := by rw [pt_loc_y]; exact h1
    have hd1 : (z.pt.loc α.v g).y α.i α.i = 1 := (z.isPt.tors α.v α.wild g hg).1 _
    have hd2 : (z.pt.loc α.v g).y α.k α.k = 1 := (z.isPt.tors α.v α.wild g hg).1 _
    rw [tan_apply, Matrix.sub_apply, Matrix.map_apply, hd.2.2 _ h1, algebraCommutator, triangularAlgebraMul_eq_mul_of_triangular _ hm hy, triangularAlgebraMul_eq_mul_of_triangular _ hy hm,
      comm_next hm hy hk, hz, hd1, hd2]
    ring
  · intro g
    have hy := pt_tri (z := z) α.wild g.2
    have h1 : (upt n b S).δ α.v α.i g - (upt n b S).δ α.v α.k g ∈ z.ker :=
      hα (Ideal.subset_span (Or.inl ⟨g, g.2, rfl⟩))
    have h2 : x.1 (((upt n b S).loc α.v g).y α.i α.i) = x.1 (((upt n b S).loc α.v g).y α.k α.k) := by
      have := hd.2.2 _ h1
      rw [der_sub hd.1, sub_eq_zero] at this
      exact this
    simp only [tan_apply, algebraCommutator, Matrix.sub_apply, Matrix.map_apply, h2, (triangularAlgebraMul_mem_triangular _ hm hy).2, (triangularAlgebraMul_mem_triangular _ hy hm).2]
    ring

theorem deep_root (ok : Ok n b S) (h : IsFree J z) (h0 : I0 n b S ≤ z.ker) (α : Root F n)
    (hα : (upt n b S).rootIdeal α ≤ z.ker) (hz : expectedDimension n S ≤ z.dim + (α.v.place.locDeg F.G + 1)) :
    ∀ w ∈ J, w ≠ α.v → z.pt.Indep w := by
  classical
  intro w₀ hw₀ hne
  by_contra hI
  obtain ⟨-, ho, hind, -⟩ := IsFree.root ok (h.anti ok.deep (Finset.empty_subset J)) α hα (by omega)
  have hw : ¬ Wild w₀ := fun e => hI (hind w₀ e hne)
  obtain ⟨hp, ht⟩ := I0_le_iff.1 h0
  have hT : ∀ j, (upt n b S).t j ∈ z.ker := fun j => congrFun ht j
  have hmem : ∀ v : F.Prime, v ∈ (wildLev F).primes ↔ Wild v := fun v => by rw [Fld.Lev.mem_primes]; rfl
  have hdeep : ∀ w ∈ J, ¬ Wild w → Deep w := fun w hJ hnw => by
    have : w.place ∈ S := (Fld.Lev.mem_primes S).1 (h.subset hJ)
    exact (ok.deep _ this).resolve_left hnw
  set W := (wildLev F).primes
  set Jt := J.filter fun w => ¬ Wild w with hJt
  let mm : (∀ v : W, tri n z.k (ArtinAllFields.Gal.up v.1)) × (Jt → Mat n z.k) →ₗ[z.k] (F.Prime → Mat n z.k) :=
    { toFun := fun q v => if hv : v ∈ W then (q.1 ⟨v, hv⟩).1 else if hj : v ∈ Jt then q.2 ⟨v, hj⟩ else 0
      map_add' := fun q q' => funext fun v => by simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r q => funext fun v => by simp only [Pi.smul_apply]; split_ifs <;> simp }
  let Φ : (Der z.f (z.ker : Set (Y n b S))) × ((∀ v : W, tri n z.k (ArtinAllFields.Gal.up v.1)) × (Jt → Mat n z.k)) →ₗ[z.k]
      (Y n b S → z.k) × (F.Prime → Mat n z.k) :=
    LinearMap.prodMap (Submodule.subtype _) mm
  have hΦd (x) : (Φ x).1 ∈ Der z.f z.ker := x.1.2
  have hΦtri (x) (v) (hv : Wild v) : (Φ x).2 v ∈ tri n z.k (ArtinAllFields.Gal.up v) := by
    show mm x.2 v ∈ _
    simp only [mm, LinearMap.coe_mk, AddHom.coe_mk, dif_pos ((hmem v).2 hv)]
    exact (x.2.1 ⟨v, (hmem v).2 hv⟩).2
  have hΦinj (x) (e : Φ x = 0) : x = 0 := by
    obtain ⟨d, q, q'⟩ := x
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e1' : d = 0 := Subtype.ext e1
    have e3 : q = 0 := funext fun v => Subtype.ext (by
      have := congrFun e2 v.1
      simpa [Φ, mm, v.2] using this)
    have e4 : q' = 0 := funext fun v => by
      have := congrFun e2 v.1
      have nW : v.1 ∉ W := fun hh => (Finset.mem_filter.1 v.2).2 ((hmem _).1 hh)
      simpa [Φ, mm, v.2, nW] using this
    rw [e1', e3, e4]; rfl
  let H (v : F.Prime) := (LinearMap.funLeft z.k (Mat n z.k) (Subtype.val : Dec v → F.G)).comp ((tan z v).comp Φ)
  have hW : ∀ v ∈ W, Cut z.k (fun _ => True) (fun x => H v x = 0)
      ((v.place.locDeg F.G + 1 : ℕ) * ((β n : ℤ) - if v = α.v then 1 else 0)) := by
    intro v hvW
    have hv := (hmem v).1 hvW
    have hlt (x) : IsLocTan z v (H v x) := wild_isLocTan hp hT hv (hΦd x) (hΦtri x v hv)
    by_cases e : v = α.v
    · subst e
      obtain ⟨B⟩ := nonempty_locBasis ok.base.f1 hv
      rw [if_pos rfl]
      refine ((cut_root hp hv B (fun e => ?_) (only_root rfl ho hv)).comap (H α.v)).imp le_rfl
        fun x hi _ => hi ⟨hlt x, root_tan α hα (hΦd x) (hΦtri x _ hv)⟩
      have := root_pos α
      rw [e] at this
      omega
    · obtain ⟨s, hs, hH⟩ := exists_locCoords ok hp hv (distinct_of_indep hv (hind v hv e))
      rw [if_neg e, sub_zero]
      refine cut_of s (fun a => (LinearMap.proj a.2.2).comp ((LinearMap.proj a.2.1).comp ((LinearMap.proj a.1).comp (H v)))) ?_
        fun x _ h0' => hH _ (hlt x) fun a ha => h0' a ha
      have hb := two_β n
      have : s.card ≤ (v.place.locDeg F.G + 1) * β n := by nlinarith
      exact_mod_cast this
  let T (w : F.Prime) := (tan z w).comp Φ
  have hJw : ∀ w ∈ Jt, Cut z.k (fun _ => True) (fun x => ∀ g ∈ Dec w, T w x g = 0 ∧ ∀ i, (Φ x).1 ((upt n b S).η w i) = 0)
      (((n + 1) * (n + 1) + (n + 1) : ℕ) - if w = w₀ then 1 else 0) := by
    intro w hwJ
    obtain ⟨hJ, hnw⟩ := Finset.mem_filter.1 hwJ
    let ev : Fin (n + 1) × Fin (n + 1) ⊕ Fin (n + 1) → Dual z.k _ := Sum.elim
      (fun a => (LinearMap.proj a.2).comp ((LinearMap.proj a.1).comp ((LinearMap.proj (frob w)).comp (T w))))
      (fun i => (LinearMap.proj ((upt n b S).η w i)).comp ((LinearMap.fst z.k _ _).comp Φ))
    have fin (x) (h1 : ∀ a c, T w x (frob w) a c = 0) (h2 : ∀ i, (Φ x).1 ((upt n b S).η w i) = 0) :
        ∀ g ∈ Dec w, T w x g = 0 ∧ ∀ i, (Φ x).1 ((upt n b S).η w i) = 0 := fun g hg =>
      ⟨tame_vanish hp ⟨(hΦd x).1, (hΦd x).2.1, by simp⟩ (fun j => (hΦd x).2.2 _ (hT j)) hnw (hdeep w hJ hnw) h2
        (Matrix.ext h1) g hg, h2⟩
    by_cases e : w = w₀
    · subst e
      obtain ⟨j, hj⟩ := cut_rel hp ht hnw (hdeep w hJ hnw) hI
      rw [if_pos rfl]
      refine cut_of (Finset.univ.erase (Sum.inl (j, j))) ev ?_ fun x _ h0' => ?_
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      · refine fin x (fun a c => ?_) fun i => h0' (Sum.inr i) (by simp)
        by_cases hac : a = j ∧ c = j
        · obtain ⟨rfl, rfl⟩ := hac
          exact hj (Φ x) (hΦd x) fun i hi => h0' (Sum.inl (i, i)) (by simp [hi])
        · exact h0' (Sum.inl (a, c)) (by simpa using hac)
    · rw [if_neg e, sub_zero]
      exact cut_of Finset.univ ev (by simp) fun x _ h0' =>
        fin x (fun a c => h0' (Sum.inl (a, c)) (Finset.mem_univ _)) fun i => h0' (Sum.inr i) (Finset.mem_univ _)
  have : FiniteDimensional z.k ((upt n b S).fib z.f J) := finite_fib hp J
  have cA := Cut.all W hW
  have cB := Cut.all Jt hJw
  have cC : Cut z.k (fun x => Φ x ∈ (upt n b S).fib z.f J) (fun x => x = 0) (finrank z.k ((upt n b S).fib z.f J)) :=
    ((cut_sub ((upt n b S).fib z.f J)).comap Φ).imp le_rfl fun x hi hx => hΦinj x (hi hx)
  obtain ⟨sA, hsA, hA⟩ := cA
  obtain ⟨sB, hsB, hB⟩ := cB
  obtain ⟨sC, hsC, hC⟩ := cC
  have tot : Cut z.k (fun x : (Der z.f (z.ker : Set (Y n b S))) × ((∀ v : W, tri n z.k (ArtinAllFields.Gal.up v.1)) × (Jt → Mat n z.k)) => True)
      (· = 0) ((∑ v ∈ W, ((v.place.locDeg F.G + 1 : ℕ) : ℤ) * ((β n : ℤ) - if v = α.v then 1 else 0)) +
        (∑ w ∈ Jt, ((((n + 1) * (n + 1) + (n + 1) : ℕ) : ℤ) - if w = w₀ then 1 else 0)) + finrank z.k ((upt n b S).fib z.f J)) := by
    refine ⟨sA ∪ sB ∪ sC, ?_, fun x _ e => ?_⟩
    · have := Finset.card_union_le (sA ∪ sB) sC
      have := Finset.card_union_le sA sB
      omega
    simp only [Finset.forall_mem_union] at e
    have eW := fun v hv => hA x trivial e.1.1 v hv trivial
    have eJ := fun w hw => hB x trivial e.1.2 w hw trivial
    refine hC x ⟨⟨(hΦd x).1, (hΦd x).2.1, ?_⟩, fun v hv => hΦtri x v hv, fun v hnv hvJ => ?_, fun v hvJ i => ?_,
      fun v hv g hg i l => ?_⟩ e.2
    · rintro _ ⟨j, rfl⟩; exact (hΦd x).2.2 _ (hT j)
    · show mm x.2 v = 0
      simp [mm, hmem, hnv, hJt, hvJ]
    · by_cases hv : Wild v
      · have e0 : (upt n b S).η v = 0 := (isLocPt_universalPoint n b S).toIsPt.η_zero v fun e => (Deep.not_wild e.1) hv
        rw [e0]; exact der_zero (hΦd x).1
      · exact (eJ v (Finset.mem_filter.2 ⟨hvJ, hv⟩) _ (frob_mem v)).2 i
    · have e0 : tan z v (Φ x) g = 0 := by
        by_cases hw' : Wild v
        · exact congrFun (eW v ((hmem v).2 hw')) ⟨g, hg⟩
        · exact (eJ v (Finset.mem_filter.2 ⟨hv.resolve_left hw', hw'⟩) g hg).1
      rw [tan_apply, sub_eq_zero, pt_loc_y, pt_t] at e0
      exact congrFun (congrFun e0 i) l
  obtain ⟨hfin, hle⟩ := tot.finrank_le
  have : FiniteDimensional z.k (Der z.f (z.ker : Set (Y n b S))) := finite_Der hp _
  have hd : finrank z.k (Der z.f (z.ker : Set (Y n b S))) = z.dim := Point.tangentDim_ker hp
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, hd] at hle
  simp only [finrank_tri, Module.finrank_matrix, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    Fintype.card_fin, Module.finrank_self, mul_one] at hle
  have sW : ∑ v ∈ W, ((v.place.locDeg F.G + 1 : ℕ) : ℤ) * ((β n : ℤ) - if v = α.v then 1 else 0)
      = ((2 * F.d + W.card : ℕ) : ℤ) * β n - (α.v.place.locDeg F.G + 1 : ℕ) := by
    have h2 : ∑ v ∈ W, v.place.locDeg F.G = 2 * F.d := by
      rw [← Finset.sum_fiberwise W ArtinAllFields.Gal.up fun v => v.place.locDeg F.G, Fintype.sum_bool, sum_locDeg, sum_locDeg, two_mul]
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', (hmem α.v).2 α.wild, if_true,
      ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h2]
  have sJ : ∑ w ∈ Jt, ((((n + 1) * (n + 1) + (n + 1) : ℕ) : ℤ) - if w = w₀ then 1 else 0)
      = (Jt.card : ℤ) * ((n + 1) * (n + 1) + (n + 1) : ℕ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_filter.2 ⟨hw₀, hw⟩), Finset.sum_const, nsmul_eq_mul]
  rw [sW, sJ] at hle
  have hJc : tamePrimeCount J = Jt.card := rfl
  have hfree := h.le
  rw [hJc] at hfree
  have hb := two_β n
  zify at hfree hb hz hle ⊢
  nlinarith

end ArtinAllFieldsProofs.YDeep2
