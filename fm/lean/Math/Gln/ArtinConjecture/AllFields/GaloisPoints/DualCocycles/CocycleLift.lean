import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.PoitouTate
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module MatrixVectorAlgebra TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {R : Type} [CommRing R]

theorem exists_flag {s} {k : Mat n R} (h : IsUni (!s) k) (M : MatrixVectorAlgebra n R) (W : Prop) : ∃ (k' : Mat n (DualNumber R)) (m : MatrixVectorAlgebra n R),
    IsUni (!s) k' ∧ (∀ i l, (k' i l).fst = k i l) ∧ (¬ W → k' = k.map inl) ∧ (W → m.y ∈ tri n R s) ∧
    ∀ x, fli k' * du x (M * x - x * M) * fl k' = du (fli k * x * fl k) (m * (fli k * x * fl k) - fli k * x * fl k * m) := by
  obtain ⟨a, a1, a2, a3, a4⟩ : ∃ a ∈ tri n R (!s), (∀ i, a i i = 0) ∧ (¬ W → a = 0) ∧ (W → (fli k * (M * fl k)).y - a ∈ tri n R s) := by
    by_cases w : W
    · refine ⟨.of fun i l => if Out s i l then (fli k * (M * fl k)).y i l else 0, fun i l o => if_neg ?_, by simp [Out], absurd w,
        fun _ i l o => by simp [o]⟩
      cases s <;> exact lt_asymm o
    · exact ⟨0, by simp [w]⟩
  obtain ⟨t, d⟩ := triangularAlgebraMul_mem_triangular 0 h.1 a1
  have u : IsUni (!s) (du (fl k) (fl (triangularAlgebraMul 0 k a))).y := ⟨fun i l o => by simp [fl, h.1 i l o, t i l o], fun i => by simp [fl, d, a2, h.2]⟩
  refine ⟨_, fli k * (M * fl k - fl (triangularAlgebraMul 0 k a)), u, by simp [fl], fun w => by ext1; simp [a3 w, fl], fun w => ?_, fun x => ?_⟩
  · rw [mul_sub, sub_y, show (fli k * fl (triangularAlgebraMul 0 k a)).y = a from (congrArg MatrixVectorAlgebra.y ((flagInv_mul_flag h).2.2 (fl a)).1 :)]
    exact a4 w
  rw [dualNumber_conj_flag h u (κ := fl (triangularAlgebraMul 0 k a)) (M := M) (m := fli k * (M * fl k - fl (triangularAlgebraMul 0 k a))) (MatrixVectorAlgebra.ext rfl (by simp [fl]))
    (by simp [flagInv_mul_flag h, mul_assoc]), sub_self, mul_zero, zero_mul, add_zero]

variable {z : Point (Y n b S)}

theorem exists_der (l : S ≤ T) {P : GPt F n (DualNumber z.k)} (h : IsPt b T (Y n b S) P) (e : P.map fst = z.pt) (t : P.t = 0) :
    ∃ φ : Y n b T →+* DualNumber z.k, (upt n b T).map φ = P ∧
      (fun a => snd (φ a)) ∈ Der (z.f.comp (lower n b l)) (Set.range (upt n b T).t) := by
  letI := (lower n b l).toAlgebra
  letI := (z.f.comp (lower n b l)).toAlgebra
  have : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq' rfl
  have h' : IsPt b T (Y n b T) P := { h with
    cont_y := fun i k => (isCont_surj (lower_surjective l)).2 (h.cont_y i k)
    cont_e := fun j => (isCont_surj (lower_surjective l)).2 (h.cont_e j) }
  have mem (x : DualNumber z.k) (a : Y n b T) :
      x - algebraMap _ _ a ∈ RingHom.ker (fstHom z.k z.k z.k) ↔ x.fst = z.f.comp (lower n b l) a := RingHom.sub_mem_ker_iff _
  obtain ⟨φ, a, c⟩ := Y.exists_lift h' (N := RingHom.ker (fstHom z.k z.k z.k))
    (fun x (hx : x.fst = 0) => isNilpotent_iff_isNilpotent_fst.2 (hx ▸ .zero))
    fun c => by rw [mem, ← GPt.coord_map P fst, e, ← universalPoint_map_comp_lower l, GPt.coord_map]
  simp only [mem] at c
  refine ⟨φ, a, by simp, fun _ _ => by simp [c, mul_comm], ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [← a] at t
  exact congrArg snd (congrFun t j)

theorem exists_fib (h0 : I0 n b S ≤ z.ker) (l : S ≤ T) {H} (h : IsTan (Y n b S) T (rep h0) H) (η : F.Prime → Fin (n + 1) → z.k)
    (hη : ∀ w, ¬ (Deep w ∧ w ∈ T.primes ∧ w ∉ S.primes) → η w = 0)
    (hM : ∀ v ∈ S.primes, ∃ M, ∀ g ∈ Dec v, H g = M * rep h0 g - rep h0 g * M)
    (hτ : ∀ w, Deep w → w ∉ S.primes → (H (tau w)).y = (poly (η w) (rep h0 (frob w ^ b.deg w))).y) :
    ∃ d ∈ (upt n b T).fib (z.f.comp (lower n b l)) S.primes,
      (∀ g, ((upt n b T).x g).y.map d.1 = (H g).y) ∧ ∀ w i, d.1 ((upt n b T).η w i) = η w i := by
  have hP := z.isPt
  have t := t_zero h0
  choose! M hM using hM
  choose k m uni k0 k1 mt hk using fun v => exists_flag (hP.uni v) (M v) (Wild v)
  let P : GPt F n (DualNumber z.k) := ⟨0, fun g => toEl (du (rep h0 g) (H g)), k, fun w i => inl (z.pt.η w i) + inr (η w i)⟩
  have loc (v) (hv : v ∈ S.primes) (g) (hg : g ∈ Dec v) : ∃ L : MatrixVectorAlgebra n z.k, (z.pt.loc v g).y = L.y ∧ (Wild v → g ∈ Tors v → ∀ j, L.u j = 0) ∧
      P.loc v g = toEl (du L (m v * L - L * m v)) :=
    ⟨_, congrArg El.y (loc_eq hP.1 t v g), loc_u hP.1 t, (uconj_toEl_eq_toEl_conj (k v) _).trans (by rw [hM v hv g hg, hk]; rfl)⟩
  have cd {f f' : F.G → z.k} (a : IsCont (Y n b S) f) (c : IsCont (Y n b S) f') :
      IsCont (Y n b S) fun g => (inl (f g) + inr (f' g) : DualNumber z.k) :=
    (a.map (inlAlgHom (Y n b S) z.k z.k).toLinearMap).add (c.map ((inrHom z.k z.k).restrictScalars _))
  have cx := isCont_iff_components.1 (rep_cont h0)
  have cH := isCont_iff_components.1 h.cont
  have pt : IsPt b T (Y n b S) P := by
    refine ⟨⟨?_, fun g g' => ?_, fun i l => cd (cx.1 i l) (cH.1 i l),
      fun j => (cd (cx.2 j) (cH.2 j)).mul (IsCont.prod _ fun i _ => cd (cx.1 i i) (cH.1 i i)), fun g a => ?_, uni, fun v a => ?_,
      fun v a g hg => ?_, fun v a g hg => ?_⟩, fun w d => ?_, fun w a => ?_⟩
    · simp [P, show H 1 = 0 by simpa using h.mul 1 1, dualElement_one_zero]
    · simp only [P, ← toEl_mul_eq_gmul, dualElement_mul, h.mul, map_mul]
    · simp [P, h.unr g a, rep_unr h0 g (inertiaOff_anti l a), dualElement_one_zero]
    · exact (k1 v a).trans (hP.k_tame v a ▸ Matrix.map_one inl rfl rfl)
    · obtain ⟨L, e, -, e'⟩ := loc v (a.mem S) g hg
      have tr : L.y ∈ tri n z.k (up v) := e ▸ hP.tri v a g hg
      intro i l o
      simp [e', tr i l o, (triangularAlgebraMul_mem_triangular 0 tr (mt v a)).1 i l o, (triangularAlgebraMul_mem_triangular 0 (mt v a) tr).1 i l o]
    · obtain ⟨L, e, u, e'⟩ := loc v (a.mem S) g hg.1
      have d := (hP.tors v a g hg).1
      simp only [GPt.δ, e, e'] at d ⊢
      refine ⟨by simp [triangularAlgebraMul_zero_apply_diag, d], funext fun j => ?_⟩
      rw [toEl_e, du_u_eq_inl_add_inr, u a hg, commutator_u_eq_zero (mt v a) (e ▸ hP.tri v a g hg.1)]; simp
    · simp only [P, toEl_y]
      rw [← poly_y, ← sub_eq_iff_eq_add', ← one_y, ← sub_y, du_sub_one_eq]
      by_cases a : w ∈ S.primes
      · simp only [hη w fun c => c.2.2 a, Pi.zero_apply, inr_zero, add_zero]
        rw [hM w a _ (tau_mem d.not_wild), hM w a _ (pow_mem (frob_mem w) _), poly_inl]
        ext1
        simp [poly_y, -map_pow, hP.chart w d, t, orderMul_add, add_orderMul]
      · simp only [hP.η_zero w fun c => a (S.mem_primes.2 c.2), Pi.zero_apply, inl_zero, zero_add]
        rw [poly_inr, rep_unr h0 _ (tau_off d a), sub_self]
        ext1
        rw [dualElement_y, dualElement_y, hτ w d a]
    · ext1
      simp [P, hP.η_zero w fun c => a ⟨c.1, l c.2⟩, hη w fun c => a ⟨c.1, T.mem_primes.1 c.2.1⟩]
  obtain ⟨φ, e, der⟩ := exists_der l pt (GPt.ext t.symm (funext fun g => (toEl_map_comm (fstHom z.k z.k z.k).toRingHom _).symm.trans
    ((congrArg toEl (du_map_fst ..)).trans (toEl_alg_eq_x hP.1 t g))) (funext fun v => Matrix.ext (k0 v)) (by ext; simp [P])) rfl
  have eη (w i) : snd (φ ((upt n b T).η w i)) = η w i := by simpa [P] using congrArg (fun P : GPt F n _ => snd (P.η w i)) e
  refine ⟨(fun a => snd (φ a), fun v => if v ∈ S.primes then (m v).y else 0), ⟨der, fun v a => by simpa [a.mem S] using mt v a, fun v _ a => if_neg a,
    fun v a i => (eη v i).trans (congrFun (hη v fun c => c.2.2 a) i), fun v a g hg i j => ?_⟩, fun g => ?_, eη⟩
  · replace a : v ∈ S.primes := a.elim (·.mem S) id
    obtain ⟨L, e1, -, e2⟩ := loc v a g hg
    rw [← universalPoint_map_comp_lower l] at e1 t
    rw [GPt.loc_map, El.map_y] at e1
    rw [← e, GPt.loc_map] at e2
    rw [e1, show z.f.comp (lower n b l) ∘ (upt n b T).t = 0 from t]
    simpa [a, algebraCommutator] using congrArg (fun x : El n _ => snd (x.y i j)) e2
  · ext i j
    simpa [P] using congrArg (fun P : GPt F n _ => snd ((P.x g).y i j)) e

end ArtinAllFields.Gal.Det
