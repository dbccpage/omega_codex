import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.SubalgebraDeformations
import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.SumOverHalves
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open ArtinSoluble ArtinSoluble.CA Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}
  {A k R : Type} [CommRing A] [Field k] [Algebra A k] [CommRing R]

def dpow {B : Type} [Ring B] (a z : B) : ℕ → B
  | 0 => 0
  | i + 1 => dpow a z i * a + a ^ i * z
theorem dpow_inner {B : Type} [Ring B] (a z : B) (i) : dpow (a - 1) (z * a - a * z) i = z * (a - 1) ^ i - (a - 1) ^ i * z := by
  induction i with
  | zero => simp [dpow]
  | succ i ih => rw [dpow, ih, pow_succ]; generalize (a - 1) ^ i = c; noncomm_ring

def ev (d : R → k) (y : Mat n R) : O n k := Ot.of 0 (y.map d)
omit [CommRing R] in
theorem ent_ev (d : R → k) (y : Mat n R) (i l) : ent (ev d y) i l = d (y i l) := rfl

section Leibniz
variable {f : R →+* k} {t : Fin n → R} {d : R → k} (ht : f ∘ t = 0) (hd : d ∈ Der f (Set.range t))

theorem ev_one : ev f (1 : Mat n R) = 1 := by simp [ev]
include ht in
theorem ev_orderMul (x y) : ev f (triangularAlgebraMul t x y) = ev f x * ev f y := by rw [ev, map_orderMul, ht]; rfl

def derivationConstants : Subring R :=
  { (AddMonoidHom.mk' d hd.1).ker with
    one_mem' := by simpa using hd.2.1 1 1
    mul_mem' := fun {a b} (x : d a = 0) (y : d b = 0) => show d _ = 0 by simp [hd.2.1, x, y] }

include hd
theorem d_zero : d 0 = 0 := (derivationConstants hd).zero_mem
theorem d_sub (a b) : d (a - b) = d a - d b := map_sub (AddMonoidHom.mk' d hd.1) a b
theorem d_sum {I : Type} (s : Finset I) (a : I → R) : d (∑ i ∈ s, a i) = ∑ i ∈ s, d (a i) := map_sum (AddMonoidHom.mk' d hd.1) ..
theorem d_one (i l) : d ((1 : Mat n R) i l) = 0 := by
  rw [Matrix.one_apply]; split_ifs; exacts [(derivationConstants hd).one_mem, d_zero hd]
theorem der_one : ev d (1 : Mat n R) = 0 := Matrix.ext (d_one hd)

theorem d_defect {x y : Mat n R} (hx : ev d x = 0) (hy : ev d y = 0) (j) : d (defect t j x y) = 0 ∧ d (minor t j x) = 0 := by
  let t' (j) : derivationConstants hd := ⟨t j, hd.2.2 _ ⟨j, rfl⟩⟩
  let l {x : Mat n R} (hx : ev d x = 0) : Mat n (derivationConstants hd) := .of fun i l => ⟨x i l, congrFun₂ hx i l⟩
  exact ⟨(congrArg d (map_defect t' (derivationConstants hd).subtype j (l hx) (l hy))).symm.trans (defect t' j (l hx) (l hy)).2,
    (congrArg d (map_minor t' (derivationConstants hd).subtype j (l hx))).symm.trans (minor t' j (l hx)).2⟩

include ht
theorem derivation_triangularAlgebraMul (x y) : ev d (triangularAlgebraMul t x y) = ev d x * ev f y + ev f x * ev d y := by
  have (i m l : Fin (n + 1)) : d (cst t i m l) = 0 := (derivationConstants hd).prod_mem fun j _ => by split_ifs; exacts [hd.2.2 _ ⟨j, rfl⟩, one_mem _]
  simp only [ev, ← Ot.of_algebraMul, ← map_add]
  congr 1; ext i l
  simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, d_sum hd, hd.2.1, this, map_mul, map_cst, ht, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem der_orderPolyShift (η y) : ev d (1 + orderPolyShift t η y) =
    ∑ i, d (η i) • (ev f y - 1) ^ i.1 + ∑ i, f (η i) • dpow (ev f y - 1) (ev d y) i.1 := by
  have h1 (y i) : ev f (opow t y i) = ev f y ^ i := by rw [ev, map_opow, ht]; rfl
  have h2 (y i) : ev d (opow t y i) = dpow (ev f y) (ev d y) i := by
    induction i with
    | zero => rw [opow_zero, der_one hd]; rfl
    | succ i ih => rw [opow_succ, derivation_triangularAlgebraMul ht hd, ih, h1]; rfl
  rw [show ev f y - 1 = ev f (y - 1) by simp [ev, Matrix.map_sub],
    show ev d y = ev d (y - 1) from ent.injective (by ext; simp [ent_ev, d_sub hd, d_one hd])]
  apply ent.injective; ext i l
  simp only [← h1, ← h2, map_add, map_sum, map_smul, ent_ev, orderPolyShift, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    hd.1, d_one hd, d_sum hd, hd.2.1, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end Leibniz

theorem slack {X Y d m n ν q : ℕ} (a1 : 25 * X + 12 * d ≤ 25 * (d * (m + n + 1))) (a2 : Y ≤ ν * (n + 1) ^ 2) (a3 : m ≤ (n + 1) ^ 2)
    (a4 : 400 * (n + 1) ^ 4 ≤ d ∧ 50 * (ν * (n + 1) ^ 4) ≤ d) :
    (ν * ((n + 1) ^ 2 : ℕ) + ((X + 2 * Y : ℕ) + q * (n + 1 : ℕ) + (m + 2 - d) * m) + n • (d + 2 * ν + q + 3 : ℤ) : ℤ) ≤
      ((2 * n + 1) * (d + q) + (n + 1) ^ 2 + n : ℕ) - ((d / 4 : ℕ) + 20 + n + 2 * (n + 1) ^ 2 + (n + 1) ^ 4) := by
  have b1 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have b2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right n.succ_pos (by norm_num)
  have b3 := Nat.mul_le_mul_left ν b1
  have b4 := Nat.mul_le_mul_left ν b2
  have b5 := Nat.mul_le_mul a3 a3
  have b6 := Nat.mul_div_le d 4
  generalize d / 4 = e at b6
  obtain ⟨a4, a5⟩ := a4
  rw [nsmul_eq_mul]
  zify at *
  linarith [Int.natCast_nonneg n, Int.natCast_nonneg ν]

variable [IsCNL A]

theorem eventually_char (p0 : (p : k) = 0) (x : F.G →* k) (c : IsCont A x) (u : ∀ g ∈ inertiaOff F.G S.set, x g = 1) :
    ∀ᶠ T in big F, S ≤ T → ∀ (Z : Type) [AddCommGroup Z] [Module k Z] (V : Submodule k Z) [FiniteDimensional k V] (X : Z →ₗ[k] F.G → k),
    (∀ v ∈ V, (∀ g h, X v (g * h) = X v g * x h + x g * X v h) ∧ IsCont A (X v) ∧ ∀ g ∈ inertiaOff F.G T.set, X v g = 0) →
    Cuts V (X · = 0) (F.d + 2 * (wildLev F).primes.card + tamePrimeCount T.primes + 3) := by
  have top : spanOf k 0 x = ⊤ := (Ideal.eq_top_iff_one _).2 (one_mem_spanOf (S := S) (zero_mem _))
  let D : Setup S 0 A k 1 x := ⟨p0, S, le_rfl, zero_mem _, c, u, by simp [top], fun _ => ⊤, by simp, by simp, 0, fun _ => .proj 0, 0,
    fun w _ => ⟨fun _ => x (frob w), rfl⟩, by simp, by simp [mul_comm]⟩
  filter_upwards [D.eventually_cuts] with T H l Z _ _ V _ X h
  refine (H l Z V X (fun w => .pi fun _ => .proj (tau w) ∘ₗ X) fun v m =>
    ⟨(h v m).1, (h v m).2.1, (h v m).2.2, by simp [top], fun _ _ _ _ => trivial, fun _ _ => (add_zero _).symm⟩).mono (fun _ _ => And.left) ?_
  have one {W : Submodule k k} (e : W = ⊤) : finrank k W = 1 := by rw [e, finrank_top, finrank_self]
  have two (w) := one (W := spanOf k 0 x ⊓ D.B w) (inf_eq_top_iff.2 ⟨top, rfl⟩)
  simp only [one top, two, mul_one, Finset.sum_add_distrib, sum_wild, Finset.sum_const, smul_eq_mul]
  push_cast; linarith

theorem eventually_tangent (base : F.IsBase (n + 1) b.A) {P : GPt F n k} (hP : IsPt b S A P) (p0 : (p : k) = 0) (t0 : P.t = 0)
    {s} (hs : Gens b.ψ s) (s1 : ∀ g ∈ s, (P.x g).y = 1) (ns : ¬ P.Spans)
    (ne : ∀ v w, Wild w → v.place ∈ b.A → w.place ∉ b.A → ∀ i l, Out (up w) i l → i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 → P.k v i l ≠ P.k w i l) :
    ∀ᶠ T in big F, S ≤ T → ∀ (R : Type) [CommRing R] (Q : GPt F n R) (f : R →+* k), IsPt b T R Q → Q.map f = P →
    ∀ V ≤ Der f (Set.range Q.t), FiniteDimensional k V → (∀ d ∈ V, ∀ h : F.G → R, IsCont R h → IsCont A fun g => d (h g)) →
    (∀ d ∈ V, ∀ g, (Q.x g).y.map d ∈ Submodule.span k (Set.range fun g => (P.x g).y)) →
    Cuts V (fun d => ∀ c, d (Q.coord c) = 0) (expectedDimension n T - ((F.d / 4 : ℕ) + 20 + n + 2 * (n + 1) ^ 2 + (n + 1) ^ 4)) := by
  obtain ⟨S', hψ⟩ := b.level
  let _ : Algebra A (O n k) := .compHom _ (algebraMap A k)
  have : IsScalarTower A k (O n k) := .of_algebraMap_eq' rfl
  have cont {y : F.G → Mat n k} (h : ∀ i l, IsCont A (y · i l)) : IsCont A fun g => Ot.of (0 : Fin n → k) (y g) :=
    (show IsCont A y from .pi fun i => .pi (h i)).map ((Ot.of (0 : Fin n → k)).toLinearMap.restrictScalars A)
  let x : F.G →* O n k := ⟨⟨fun g => Ot.of 0 (P.x g).y, by simp [hP.one]⟩, fun g h => by simp [hP.mul, t0]⟩
  have hx (g) : x g = Ot.of 0 (P.x g).y := rfl
  let u (v) : (O n k)ˣ := ⟨Ot.of 0 (P.k v), Ot.of 0 (uinv 0 (P.k v)), congrArg El.y ((hP.uni v).uinv 0).2.2, congrArg El.y ((hP.uni v).uinv 0).2.1⟩
  have top : spanOf k b.ψ x ≠ ⊤ := fun e => ns <| eq_top_iff.2 fun y _ =>
    (show spanOf k b.ψ x ≤ (Submodule.span k ((fun g => (P.x g).y) '' {g | F.ε g = 1})).comap ent.toLinearMap from
      Submodule.span_le.2 (Set.forall_mem_image.2 fun g m => Submodule.subset_span ⟨g, m.1, rfl⟩)) (e.ge (Submodule.mem_top (x := Ot.of 0 y)))
  have lt := (Submodule.finrank_lt top).trans_eq finrank_O
  have n0 : n ≠ 0 := by
    rintro rfl
    have := one_mem_spanOf (k := k) (x := x) hψ
    rw [Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 lt)] at this
    exact one_ne_zero (α := Mat 0 k) this
  let D : Setup S b.ψ A k (n + 1) x :=
    { p_zero := p0, lev := S ⊔ S', le := le_sup_left, homs := S'.homs_mono le_sup_right hψ
      cont := cont hP.cont_y, unr g h := by simp [hx, hP.unr g h]
      mem := hs.mem (A := A) hψ (cont hP.cont_y) fun g m => by simp [hx, s1 g m]
      B v := borel₂ (up v) (u v), mul_mem _ := mul_mem_borel
      mem_B w a g m := by have := hP.tri w a g m; rwa [GPt.loc, t0] at this
      e := b.deg
      U w := Fintype.linearCombination k fun i => (x (frob w ^ b.deg w) - 1) ^ i.1
      Θ w a := ∑ i, P.η w i • dpow (x (frob w ^ b.deg w) - 1) a i.1
      hits w h := ⟨Pi.single 0 1 + Pi.single ⟨1, by omega⟩ 1, by simp [Frame.deg, h]⟩
      new w h a := by simp [hP.η_zero w fun e => h (S.mem_primes.2 e.2)]
      inner w h a := by
        rw [hx (tau w), hP.chart w h, t0]
        simp only [dpow_inner, orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_sub, Ot.of_one, ← hx, mul_add, add_mul, Finset.mul_sum,
          Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib, mul_one, one_mul, add_sub_add_left_eq_sub] }
  let χ (j : Fin n) : F.G →* k := ⟨⟨fun g => minor 0 j (P.x g).y, by simp [hP.one]⟩, fun g h => by simp [hP.mul, t0, minor_algebraMul_eq_mul_add_defect]⟩
  have hχ (j g) : χ j g = minor 0 j (P.x g).y := rfl
  filter_upwards [D.eventually_cuts, Filter.eventually_all.2 fun j => eventually_char (A := A) (S := S) p0 (χ j)
    ((IsCont.prod _ fun i _ => hP.cont_y i i).congr fun g => (minor_zero j _).symm) fun g h => by simp [hχ, hP.unr g h]]
    with T H1 H2 l R _ Q f hQ e V hV _ dc dm
  have ht : f ∘ Q.t = 0 := (congrArg GPt.t e).trans t0
  have ey (g) : (Q.x g).y.map f = (P.x g).y := congrArg (fun P => (P.x g).y) e
  have ex (g) : ev f (Q.x g).y = x g := ey g
  have ek (v) : (Q.k v).map f = P.k v := congrArg (·.k v) e
  have eη (v i) : f (Q.η v i) = P.η v i := congrArg (·.η v i) e
  let L (y : Mat n R) : (R → k) →ₗ[k] O n k := ⟨⟨(ev · y), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have tan {d} (m : d ∈ V) (dk : ∀ v ∈ (wildLev F).primes, ev d (Q.k v) = 0) : D.IsTan T (fun g => ev d (Q.x g).y) fun w i => d (Q.η w i) := by
    have hd := hV m
    refine ⟨fun g h => by rw [hQ.mul, groupMul_y_eq_algebraMul, derivation_triangularAlgebraMul ht hd, ex, ex], cont fun i l => dc d m _ (hQ.cont_y i l),
      fun g h => by rw [hQ.unr g h]; exact der_one hd, fun g => ?_, fun w a g h => ?_, fun w h => ?_⟩
    · exact (Submodule.span_le (p := (spanOf k b.ψ x).comap (Ot.of 0).toLinearMap)).2 (Set.range_subset_iff.2 D.mem) (dm d m g)
    · have k0 := dk w (mem_wildLev.2 a)
      have k1 : ev f (Q.k w) = (u w).1 := ek w
      have k2 : ev f (uinv Q.t (Q.k w)) = (u w)⁻¹.1 := by rw [ev, map_unipotentInverse, ht, ek]; rfl
      have k3 := congrArg (ev d ·.y) ((hQ.uni w).uinv Q.t).2.1
      simp only [groupMul_y_eq_algebraMul, El.one_y, der_one hd, derivation_triangularAlgebraMul ht hd, k0, k1, mul_zero, add_zero, Units.mul_left_eq_zero] at k3
      have : ent (ev d (Q.loc w g).y) ∈ tri n k (up w) := fun i l o => by rw [ent_ev, hQ.tri w a g h i l o, d_zero hd]
      refine mem_borel_iff_conj_mem_triangular.2 ?_
      simpa only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, derivation_triangularAlgebraMul ht hd, k0, k1, k2, k3, mul_zero, zero_mul, add_zero, zero_add] using this
    · rw [hQ.chart w h, der_orderPolyShift ht hd, ex]; simp only [eη]; rfl
  refine (((cuts_all V (wildLev F).primes fun v => L (Q.k v)).trans fun W a _ dk =>
    H1 l _ W (.pi fun g => L (Q.x g).y) (fun w => .funLeft k k (Q.η w)) fun d m => tan (a m) (dk d m)).trans fun W a _ h =>
    Cuts.all Finset.univ fun j _ => H2 j l _ W (.funLeft k k fun g => (Q.x g).e j) fun d m => ?_).mono ?_ ?_
  · have hd := hV (a m)
    have z (g g') := d_defect hd (congrFun (h d m).2.1 g) (congrFun (h d m).2.1 g') j
    refine ⟨fun g g' => ?_, dc d (a m) _ (hQ.cont_e j), fun g h => by simp [hQ.unr g h, d_zero hd]⟩
    simp only [LinearMap.funLeft_apply, hQ.mul, groupLaw₂, d_sub hd, hd.1, hd.2.1, z g g', z g' g, hd.2.2 _ ⟨j, rfl⟩, map_mul, map_minor, ht, ey, hχ,
      show f (Q.t j) = 0 from congrFun ht j]
    ring
  · rintro d m ⟨⟨dk, dx, dη⟩, de⟩ (j | ⟨g, i, l⟩ | ⟨g, j⟩ | ⟨v, i, l⟩ | ⟨v, i⟩)
    · exact (hV m).2.2 _ ⟨j, rfl⟩
    · exact congrFun₂ (congrFun dx g) i l
    · exact congrFun (de j (Finset.mem_univ _)) g
    · by_cases h : Wild v
      · exact congrFun₂ (dk v (mem_wildLev.2 h)) i l
      · rw [GPt.coord, hQ.k_tame v h, d_one (hV m)]
    · by_cases h : Deep v ∧ v.place ∈ T
      · exact congrFun (dη v (T.mem_primes.2 h.2) h.1.not_wild) i
      · rw [GPt.coord, hQ.η_zero v h]; exact d_zero (hV m)
  have a1 : 25 * ∑ v ∈ (wildLev F).primes, v.place.locDeg F.G * finrank k ↥(spanOf k b.ψ x ⊓ D.B v) + _ ≤ _ :=
    sum_finrank_inf_borel_le base top (fun _ a _ => mul_mem_spanOf hψ a) u (fun v => (hP.uni v).2) ne
  have a2 := Finset.sum_le_card_nsmul (wildLev F).primes (fun v => finrank k ↥(spanOf k b.ψ x ⊓ D.B v)) _
    fun v _ => (Submodule.finrank_le _).trans finrank_O.le
  rw [Finset.sum_congr rfl fun (v : F.Prime) _ => Nat.add_mul (v.place.locDeg F.G) 2 (finrank k ↥(spanOf k b.ψ x ⊓ D.B v)),
    Finset.sum_add_distrib (M := ℕ), ← Finset.mul_sum, finrank_O]
  rw [Finset.sum_const, Finset.card_fin]
  exact slack a1 a2 lt.le (d_large base)

end ArtinAllFields.Gal.NonSpan
