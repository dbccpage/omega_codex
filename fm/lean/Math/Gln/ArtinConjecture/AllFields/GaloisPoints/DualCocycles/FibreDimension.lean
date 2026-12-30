import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.PoitouTate
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module MatrixVectorAlgebra TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {R R' : Type} [CommRing R] [CommRing R']

def dualNumberHom₂ {f : R →+* R'} {s d} (h : d ∈ Der f s) : R →+* DualNumber R' :=
  .mk' ⟨⟨fun a => inl (f a) + inr (d a), by simp [show d 1 = 0 by simpa using h.2.1 1 1]⟩, fun a c => by ext <;> simp [h.2.1, mul_comm]⟩
    fun a c => by ext <;> simp [h.1]
theorem dualNumberHom_apply {f : R →+* R'} {s d} (h : d ∈ Der f s) (a) : dualNumberHom₂ h a = inl (f a) + inr (d a) := rfl
theorem map_dualNumberHom {f : R →+* R'} {s d} (h : d ∈ Der f s) (a : MatrixVectorAlgebra n R) : a.map (dualNumberHom₂ h) = du (a.map f) (a.map d) := rfl
def dmap (a : MatrixVectorAlgebra n R) : (R → R') →ₗ[R'] MatrixVectorAlgebra n R' := ⟨⟨fun d => a.map d, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem isPt_map (φ : Y n b T →+* R) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra A R), IsPt b T A ((upt n b T).map φ) :=
  letI := φ.toAlgebra
  ⟨Y n b T, _, _, (isLocPt_universalPoint n b T).toIsPt.map (.id _) le_rfl φ fun _ => rfl⟩

variable {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker) {l : S ≤ T}

section
variable {d : Y n b T → z.k} (hd : d ∈ Der (z.f.comp (lower n b l)) (Set.range (upt n b T).t))
include hd
theorem alg_map_dualNumberHom (g) : alg ((upt n b T).map (dualNumberHom₂ hd)) g = du (rep h0 g) ((alg (upt n b T) g).map d) := by
  rw [alg_map, map_dualNumberHom, ← alg_map, universalPoint_map_comp_lower]; rfl
theorem fl_map_dualNumberHom (v) : fl (((upt n b T).map (dualNumberHom₂ hd)).k v) = du (fl (z.pt.k v)) ((fl ((upt n b T).k v)).map d) := by
  rw [← universalPoint_map_comp_lower l, GPt.map_k, GPt.map_k, flag_map₂, flag_map₂, map_dualNumberHom]

theorem flag_zero {v} {m : MatrixVectorAlgebra n z.k} (hm : Wild v → m.y ∈ tri n z.k (up v))
    (e : ((fl ((upt n b T).k v)).map d + fl (z.pt.k v) * m) * fli (z.pt.k v) = 0) : m = 0 ∧ ((upt n b T).k v).map d = 0 := by
  have u := z.isPt.uni v
  have U := (isLocPt_universalPoint n b T).uni v
  have d0 : d 0 = 0 := by simpa using hd.1 0 0
  have d1 : d 1 = 0 := by simpa using hd.2.1 1 1
  replace e : (fl ((upt n b T).k v)).map d = -(fl (z.pt.k v) * m) := by
    simpa [mul_assoc, flagInv_mul_flag u, eq_neg_iff_add_eq_zero] using congrArg (· * fl (z.pt.k v)) e
  have e' : m = -(fli (z.pt.k v) * (fl ((upt n b T).k v)).map d) := by simp [e, flagInv_mul_flag u]
  suffices h : ((upt n b T).k v).map d = 0 by simp [e', h, show (fl ((upt n b T).k v)).map d = 0 from MatrixVectorAlgebra.ext h fun _ => d0]
  by_cases w : Wild v
  swap; · ext i j; simp [(isLocPt_universalPoint n b T).k_tame v w, Matrix.one_apply, apply_ite d, d0, d1]
  suffices m.y = 0 by simpa [fl, this] using congrArg MatrixVectorAlgebra.y e
  obtain ⟨t, dg⟩ := triangularAlgebraMul_mem_triangular 0 (u.uinv 0).1.1 (y := ((upt n b T).k v).map d) fun i j o => by simp [U.1 i j o, d0]
  ext i j
  obtain o | rfl | o : Out (up v) i j ∨ i = j ∨ Out (!up v) i j := by cases up v <;> simp [Out] <;> omega
  · exact hm w i j o
  · simp [e', fl, fli, dg, U.2, d1]
  · simp [e', fl, fli, t i j o]

include h0
theorem t_map_dualNumberHom_eq_zero : ((upt n b T).map (dualNumberHom₂ hd)).t = 0 := funext fun j => by
  simp [dualNumberHom_apply, hd.2.2 _ ⟨j, rfl⟩, show z.f ((upt n b S).t j) = 0 from congrFun (t_zero h0) j]

theorem isTan_der : IsTan (Y n b S) T (rep h0) fun g => (alg (upt n b T) g).map d := by
  obtain ⟨A, _, _, h⟩ := isPt_map (dualNumberHom₂ hd)
  refine ⟨fun g g' => ?_, ?_, fun g a => ?_⟩
  · simpa [alg_map_dualNumberHom h0, dualElement_mul] using congrArg (MatrixVectorAlgebra.map snd) (alg_mul h.1 (t_map_dualNumberHom_eq_zero h0 hd) g g')
  · letI := (lower n b l).toAlgebra
    letI := (z.f.comp (lower n b l)).toAlgebra
    have : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq' rfl
    have c {f : F.G → Y n b T} (a : IsCont (Y n b T) f) : IsCont (Y n b S) fun g => d (f g) :=
      (isCont_surj (lower_surjective l)).1 (isCont_der (p := p) (p_zero h0 ▸ .zero) hd a)
    have a := isCont_iff_components.1 (alg_cont (isLocPt_universalPoint n b T).1.1)
    exact isCont_iff_components.2 ⟨fun i j => c (a.1 i j), fun j => c (a.2 j)⟩
  · simpa [alg_map_dualNumberHom h0] using congrArg (MatrixVectorAlgebra.map snd) ((alg_one (h.unr g a)).trans dualElement_one_zero.symm)

theorem chart_der {w} (hw : Fresh w S) :
    ((alg (upt n b T) (tau w)).map d).y = (poly (fun i => d ((upt n b T).η w i)) (rep h0 (frob w ^ b.deg w))).y := by
  obtain ⟨A, _, _, h⟩ := isPt_map (dualNumberHom₂ hd)
  have e := h.chart w hw.deep
  have y (P : GPt F n (DualNumber z.k)) (g) : (P.x g).y = (alg P g).y := rfl
  rw [y, y, ← one_y] at e
  have η := z.isPt.η_zero w fun a => hw.notMem (S.mem_primes.2 a.2)
  rw [← universalPoint_map_comp_lower l] at η
  have : ((upt n b T).map (dualNumberHom₂ hd)).η w = fun i => inr (d ((upt n b T).η w i)) := funext fun i => by
    simp [dualNumberHom_apply, show z.f (lower n b l ((upt n b T).η w i)) = 0 from congrFun η i]
  rw [t_map_dualNumberHom_eq_zero h0, ← poly_y, alg_map_dualNumberHom h0, alg_map_dualNumberHom h0, this, poly_inr, ← dualElement_one_zero] at e
  ext i j
  simpa using congrArg snd (congrFun₂ e i j)

theorem der_zero (hx : ∀ g, (alg (upt n b T) g).map d = 0) (hk : ∀ v, ((upt n b T).k v).map d = 0)
    (hη : ∀ w ∈ T.primes, ∀ i, d ((upt n b T).η w i) = 0) : d = 0 := by
  refine (Y.der_ext (p_zero h0 ▸ .zero) (z.f.comp (lower n b l))).le ⟨hd.1, hd.2.1, ?_⟩
  rintro _ ⟨j | ⟨g, i, j⟩ | ⟨g, j⟩ | ⟨v, i, j⟩ | ⟨w, i⟩, rfl⟩
  · exact hd.2.2 _ ⟨j, rfl⟩
  · exact congrFun₂ (congrArg MatrixVectorAlgebra.y (hx g)) i j
  · obtain ⟨A, _, _, h⟩ := isPt_map (dualNumberHom₂ hd)
    have := toEl_alg_eq_x h.1 (t_map_dualNumberHom_eq_zero h0 hd) g
    rw [alg_map_dualNumberHom h0, hx, show du (rep h0 g) 0 = (rep h0 g).map (inlHom z.k z.k) by ext <;> simp, toEl_map_comm] at this
    simpa [dualNumberHom_apply, GPt.coord] using congrArg (fun x : El n _ => snd (x.e j)) this.symm
  · exact congrFun₂ (hk v) i j
  by_cases a : w ∈ T.primes
  · exact hη w a i
  · simpa [GPt.coord, (isLocPt_universalPoint n b T).η_zero w fun c => a (T.mem_primes.2 c.2)] using hd.1 0 0
end

theorem fib_local {d} (hd : d ∈ (upt n b T).fib (z.f.comp (lower n b l)) S.primes) {v} (hv : v ∈ S.primes) {m M : MatrixVectorAlgebra n z.k} (hm : d.2 v = m.y)
    (hM : M = ((fl ((upt n b T).k v)).map d.1 + fl (z.pt.k v) * m) * fli (z.pt.k v)) {g} (hg : g ∈ Dec v) {C}
    (hC : (alg (upt n b T) g).map d.1 - (M * rep h0 g - rep h0 g * M) = C) : C.y = 0 ∧ (Wild v → g ∈ Tors v → C = 0) := by
  obtain ⟨A, _, _, h⟩ := isPt_map (dualNumberHom₂ hd.1)
  have t := t_zero h0
  have u := z.isPt.uni v
  have e := dualNumber_conj_flag u (h.uni v) (fl_map_dualNumberHom hd.1 v) hM (rep h0 g) ((alg (upt n b T) g).map d.1)
  rw [← alg_map_dualNumberHom h0 hd.1, hC, rep_apply] at e
  have e1 := congrArg El.y (loc_eq z.isPt.1 t v g)
  rw [show C = fl (z.pt.k v) * (fli (z.pt.k v) * C * fl (z.pt.k v)) * fli (z.pt.k v) by simp [mul_assoc, flagInv_mul_flag u]]
  generalize fli (z.pt.k v) * C * fl (z.pt.k v) = c at e
  generalize fli (z.pt.k v) * alg z.pt g * fl (z.pt.k v) = L at e e1
  have y : c.y = 0 := by
    have e2 := loc_eq h.1 (t_map_dualNumberHom_eq_zero h0 hd.1) v g
    rw [← universalPoint_map_comp_lower l] at e1 t
    rw [GPt.loc_map, El.map_y] at e1
    rw [e, GPt.loc_map] at e2
    ext i j
    have := hd.2.2.2.2 v (.inr hv) g hg i j
    rw [e1, show z.f.comp (lower n b l) ∘ (upt n b T).t = 0 from t, hm] at this
    simpa [dualNumberHom_apply, this, algebraCommutator] using congrArg (fun x : El n _ => snd (x.y i j)) e2
  refine ⟨by simp [y], fun w a => ?_⟩
  suffices c = 0 by simp [this]
  refine MatrixVectorAlgebra.ext y fun j => ?_
  have := loc_u h.1 (t_map_dualNumberHom_eq_zero h0 hd.1) w a j
  rw [e, du_u_eq_inl_add_inr, add_u, Pi.add_apply, commutator_u_eq_zero (hm ▸ hd.2.1 v w) (by simpa [e1] using z.isPt.tri v w g hg)] at this
  simpa using congrArg snd this

theorem IsTan.exists_inner {A B : Type} [CommRing A] [IsCNL A] [Ring B] [Algebra A B] {X : F.G →* B} {H} (h : IsTan A T X H) (c : IsCont A X) (M : B) :
    ∃ K : Subgroup F.G, IsClosed (K : Set F.G) ∧ ∀ g, g ∈ K ↔ H g - (M * X g - X g * M) = 0 := by
  let C g := H g - (M * X g - X g * M)
  have m (g g') : C (g * g') = C g * X g' + X g * C g' := by simp only [C, h.mul, map_mul]; noncomm_ring
  have o : C 1 = 0 := by simpa using m 1 1
  exact ⟨⟨⟨⟨{g | C g = 0}, fun {g g'} (a : C g = 0) (c : C g' = 0) => by simp [m, a, c]⟩, o⟩,
    fun {g} (a : C g = 0) => by simpa [a, o, X_inv'] using congrArg (X g⁻¹ * ·) (m g g⁻¹).symm⟩,
    (h.cont.sub (((IsCont.const M).mul c).sub (c.mul (.const M)))).isClosed_zero, fun _ => .rfl⟩

theorem finrank_fib (ok : Ok n b S) (l : S ≤ T) (hT : ∀ w ∈ T.primes \ S.primes, z.pt.Good w S) (a : Adj (Y n b S) z.k S (rep h0))
    {V : Type} [AddCommGroup V] [Module z.k V] [FiniteDimensional z.k V] (d : V →ₗ[z.k] (Y n b T → z.k) × (F.Prime → Mat n z.k))
    (c : V →ₗ[z.k] S.primes → Fin n → z.k) (hd : ∀ x, d x ∈ (upt n b T).fib (z.f.comp (lower n b l)) S.primes)
    (inj : ∀ x, d x = 0 → c x = 0 → x = 0) :
    ∃ N : Submodule z.k a.Z, (∀ y ∈ N, ∀ w ∈ T.primes \ S.primes, ∀ (ζ : MatrixVectorAlgebra n z.k) (r : z.k), ζ.y = r • 1 → a.D (frob w) y ζ = 0) ∧
      finrank z.k V + F.d * ((n + 1) ^ 2 + n) ≤
        finrank z.k N + (T.primes \ S.primes).card * (n + 1 + n) + (2 * F.d + tamePrimeCount S.primes + S.primes.card) * n := by
  obtain ⟨H, hH⟩ : ∃ H : V →ₗ[z.k] F.G → MatrixVectorAlgebra n z.k, ∀ x, H x = fun g => (alg (upt n b T) g).map (d x).1 :=
    ⟨.pi fun g => dmap (alg (upt n b T) g) ∘ₗ .fst _ _ _ ∘ₗ d, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : S.primes → V →ₗ[z.k] MatrixVectorAlgebra n z.k, ∀ v x,
      M v x = ((fl ((upt n b T).k v)).map (d x).1 + fl (z.pt.k v) * .mk ((d x).2 v) (c x v)) * fli (z.pt.k v) :=
    ⟨fun v => .mulRight z.k (fli (z.pt.k v)) ∘ₗ (dmap (fl ((upt n b T).k v)) ∘ₗ .fst _ _ _ ∘ₗ d +
      .mulLeft z.k (fl (z.pt.k v)) ∘ₗ MatrixVectorAlgebra.equiv.toLinearMap ∘ₗ .prod (.proj v.1 ∘ₗ .snd _ _ _ ∘ₗ d) (.proj v ∘ₗ c)), fun _ _ => rfl⟩
  choose m γ hm gen using fun v : S.primes => exists_gens (v := v.1) (ok.deep _ (S.mem_primes.1 v.2))
  obtain ⟨C, hC⟩ : ∃ C : V →ₗ[z.k] (Σ v, Fin (m v)) → Fin n → z.k, ∀ x v i,
      C x ⟨v, i⟩ = (H x (γ v i) - (M v x * rep h0 (γ v i) - rep h0 (γ v i) * M v x)).u :=
    ⟨.pi fun i => uL ∘ₗ (.proj (γ i.1 i.2).1 ∘ₗ H - (.mulRight z.k (rep h0 (γ i.1 i.2)) - .mulLeft z.k (rep h0 (γ i.1 i.2))) ∘ₗ M i.1),
      fun _ _ _ => rfl⟩
  have tan (x) : IsTan (Y n b S) T (rep h0) (H x) := hH x ▸ isTan_der h0 (hd x).1
  obtain ⟨μ, hμ⟩ : ∃ μ : F.Prime → (Fin (n + 1) → z.k) × (Fin n → z.k) →ₗ[z.k] MatrixVectorAlgebra n z.k, ∀ w u,
      μ w u = .mk (poly u.1 (rep h0 (frob w ^ b.deg w))).y u.2 :=
    ⟨fun w => MatrixVectorAlgebra.equiv.toLinearMap ∘ₗ .prodMap (yL ∘ₗ Fintype.linearCombination z.k fun i => (rep h0 (frob w ^ b.deg w) - 1) ^ i.1) .id,
      fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : F.Prime → V →ₗ[z.k] (Fin (n + 1) → z.k) × (Fin n → z.k), ∀ w x,
      L w x = (fun i => (d x).1 ((upt n b T).η w i), (H x (tau w)).u) :=
    ⟨fun w => .prod (.pi fun i => .proj ((upt n b T).η w i) ∘ₗ .fst _ _ _ ∘ₗ d) (uL ∘ₗ .proj (tau w) ∘ₗ H), fun _ _ => rfl⟩
  have h1 (x) (hx : C x = 0) (v : S.primes) (g) (hg : g ∈ Dec v.1) : H x g = M v x * rep h0 g - rep h0 g * M v x := by
    obtain ⟨K, cl, hK⟩ := (tan x).exists_inner (rep_cont h0) (M v x)
    have (g) (hg : g ∈ Dec v.1) := fib_local h0 (hd x) v.2 (mk_y _ _).symm (hM v x) hg
      (C := H x g - (M v x * rep h0 g - rep h0 g * M v x)) (by rw [hH])
    exact sub_eq_zero.1 <| (hK g).1 <| gen v K cl ok.base.f1
      (fun i => (hK _).2 (MatrixVectorAlgebra.ext (this _ (γ v i).2).1 fun j => by rw [← hC, hx]; rfl)) (fun w g a => (hK g).2 ((this g a.1).2 w a)) hg
  have h2 (x w) (hw : w ∈ T.primes \ S.primes) : H x (tau w) = μ w (L w x) := by
    rw [hμ, hL, hH]; exact MatrixVectorAlgebra.ext (chart_der h0 (hd x).1 (hT w hw).1) fun _ => rfl
  have h3 (x) (e1 : H x = 0) (e2 : ∀ v, M v x = 0) (e3 : ∀ w ∈ T.primes \ S.primes, L w x = 0) : x = 0 := by
    obtain ⟨d1, d2, d3, d4, -⟩ := hd x
    have f (v : S.primes) := flag_zero d1 (m := .mk ((d x).2 v) (c x v)) (d2 v) ((hM v x).symm.trans (e2 v))
    refine inj x (Prod.ext (der_zero h0 d1 (congrFun ((hH x).symm.trans e1)) (fun v => ?_) fun v hv => ?_) (funext fun v => ?_))
      (funext fun v => congrArg MatrixVectorAlgebra.u (f v).1) <;> by_cases s : v ∈ S.primes
    · exact (f ⟨v, s⟩).2
    · ext i j
      rw [(isLocPt_universalPoint n b T).k_tame v fun w => s (w.mem S), Matrix.map_apply, Matrix.one_apply]
      split_ifs
      · simpa using d1.2.1 1 1
      · simpa using d1.1 0 0
    · exact d4 v s
    · exact congrFun (congrArg Prod.fst ((hL v x).symm.trans (e3 v (Finset.mem_sdiff.2 ⟨hv, s⟩))))
    · exact congrArg MatrixVectorAlgebra.y (f ⟨v, s⟩).1
    · exact d3 v (fun w => s (w.mem S)) s
  obtain ⟨N, hN, le⟩ := a.count (rep_cont h0) (rep_unr h0) l (fun w h => (hT w h).1) μ (H ∘ₗ (LinearMap.ker C).subtype)
    (fun v => M v ∘ₗ (LinearMap.ker C).subtype) (fun v => L v ∘ₗ (LinearMap.ker C).subtype) (fun x => tan x) (fun x => h1 x x.2)
    (fun x => h2 x) fun x e1 e2 e3 => Subtype.ext (h3 x e1 e2 e3)
  refine ⟨N, fun y hy w hw ζ r e => ?_, ?_⟩
  · obtain ⟨η, h⟩ := good_poly h0 (hT w hw) r
    refine hN y hy w hw (η, (rep h0 (frob w) * ζ).u) ζ ?_
    rw [hμ, h]; exact MatrixVectorAlgebra.ext (by simp [e, orderMul_smul]) fun _ => rfl
  have := finrank_le_ker C ⊤ fun _ => trivial
  have s : ∑ v, m v = 2 * F.d + tamePrimeCount S.primes + S.primes.card := by
    rw [← sum_gens, ← Finset.sum_coe_sort S.primes]; simp only [hm, Finset.sum_add_distrib]; simp
  simp only [finrank_top, finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, s,
    smul_eq_mul, mul_one] at this
  rw [MatrixVectorAlgebra.finrank_eq, finrank_prod, finrank_fin_fun, finrank_fin_fun] at le
  omega

end ArtinAllFields.Gal.Det
