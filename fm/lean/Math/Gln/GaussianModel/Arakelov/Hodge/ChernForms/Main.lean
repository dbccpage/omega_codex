import Gln.GaussianModel.Arakelov.Hodge.ChernForms.OrthogonalProjector
import Gln.GaussianModel.Arakelov.Hodge.Surjectivity
import Gln.GaussianModel.Arakelov.FlagBundles.DiagonalClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (C : Currents γ) [C.Supports]
open Matrix Finset GaussianVarieties.Statement
open scoped Kronecker
variable {X Y : Factor} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {p q : AmbientAffineSpace X.blocks → Matrix I I ℂ}

def shift {A : Type*} [Ring A] (θ : A) (ν : ℕ → A) (k : ℕ) : A := ∑ t ∈ antidiagonal k, k.choose t.1 • (θ ^ t.1 * ν t.2)

omit [Algebra Qbar ℂ] in
theorem shift_shift {A : Type*} [Ring A] {a b : A} (c : Commute a b) (ν k) : shift a (shift b ν) k = shift (a + b) ν k := by
  have succ (a : A) (ν k) : shift a ν (k + 1) = shift a (fun j => ν (j + 1)) k + a * shift a ν k :=
    (sum_antidiagonal_choose_succ_nsmul (a ^ · * ν ·) k).trans (congrArg _ ((sum_congr rfl fun t m => by
      rw [mul_smul_comm, pow_succ', mul_assoc, Nat.choose_symm_of_eq_add (mem_antidiagonal.1 m).symm]).trans (mul_sum ..).symm))
  induction k generalizing ν with
  | zero => simp [shift]
  | succ k ih =>
    simp only [succ, ← ih, add_mul]
    generalize shift b ν = f, shift b _ = g
    simp only [shift, mul_add, smul_add, sum_add_distrib, mul_sum, mul_smul_comm, (c.pow_left _).left_comm]; abel

theorem lifts_congr (a : HasSmoothEntries p) (b : HasSmoothEntries q) (e : ∀ x ∈ locus _, p x = q x) : lifts p = lifts q :=
  Matrix.ext fun i j => Subtype.ext ((a i j).lift_val.trans (((a i j).congr (b i j) fun x m => by rw [e x m]).1.trans (b i j).lift_val.symm))

namespace Currents

def roots (p : Matrix I I (basic X.blocks)) (k : ℕ) : (super γ).H (obj X) := (Complex.I / (2 * Real.pi)) ^ k • C.cls (obj X) ((calculus _).ch k p).1

theorem cls_eq {a b : basic X.blocks} (h : ∀ ℓ : _ →ₗ[ℂ] ℂ, (∀ a, ℓ ((calculus _).d a) = 0) → ℓ a = ℓ b) : C.cls (obj X) a.1 = C.cls (obj X) b.1 :=
  Module.eval_apply_injective ℂ (LinearMap.ext fun φ => h (φ ∘ₗ C.cls (obj X) ∘ₗ (basic X.blocks).val.toLinearMap) fun a => (congrArg φ (C.cls_exact (V := obj X) (d_exact a))).trans φ.map_zero)

variable (X) in
def near : Submodule ℂ (Form X.blocks) := cycles _ 0 ⊔ exact _

theorem fubini_mul {a} (h : a ∈ near X) (n : ℕ) : Hodge.fubini () ^ n * a ∈ near X ∧ C.cls (obj X) (Hodge.fubini () ^ n * a) = toH γ (ω γ X) ^ n * C.cls (obj X) a := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← ih.2]
    obtain ⟨a, h, b, k, e⟩ := Submodule.mem_sup.1 ih.1
    have f : Hodge.fubini () ∈ cycles X.blocks 0 := recast (mem_cycles (pure_fubini _).1 (pure_fubini _).2)
    have x : Hodge.fubini () * a ∈ cycles X.blocks 0 := recast (m := 0 + 0) ⟨(closed _).mul_mem f.1 h.1, charge_mul f.2 h.2⟩
    have comm {u b : Form X.blocks} (f : u ∈ charge _ 0) (h : b ∈ basic _) : Commute u b :=
      basic_induction h (fun _ _ => .add_right) fun _ _ _ h => (charge_comm f h).trans (by rw [zero_mul, zpow_zero, one_smul])
    have y : Hodge.fubini () * b ∈ exact _ := by rw [(comm f.2 (k.elim fun _ h => h.2 ▸ h.1.d_mem : b ∈ basic _)).eq]; exact exact_mul k f.1
    have s := Classical.arbitrary (Classes C)
    rw [← e, mul_add, map_add, map_add, C.cls_exact (V := obj X) y, C.cls_exact (V := obj X) k, add_zero, add_zero, ← C.cls_fubini,
      ← s.zero (W := obj X) x, ← s.zero (W := obj X) f, ← s.zero (W := obj X) h, ← s.mul (W := obj X) f h, add_zero]
    exact ⟨Submodule.add_mem_sup x y, rfl⟩

theorem roots_twist {a : ℕ} {u : AmbientAffineSpace X.blocks → Matrix J I ℂ} {v : AmbientAffineSpace X.blocks → Matrix I J ℂ} (hu : Weight a u) (hv : Weight (-a) v)
    (e : ∀ x ∈ locus _, u x * v x * u x = u x ∧ v x * u x * v x = v x) (n : ∀ k, chern k (fun x => u x * v x) ∈ near X) :
    C.roots (lifts fun x => v x * u x) = shift (a • toH γ (ω γ X)) (C.roots (lifts fun x => u x * v x)) := by
  induction a generalizing J with
  | zero =>
    have a := weight_zero.1 hu
    have b := weight_zero.1 hv
    have vu := b.lifts_mul a (b.mul a) fun _ _ => rfl
    ext1 k
    rw [← vu, ← a.lifts_mul b (a.mul b) fun _ _ => rfl, show ∀ ν, shift (0 • toH γ (ω γ X)) ν k = ν k by cases k <;> simp [shift, Nat.sum_antidiagonal_succ]]
    exact congrArg _ (C.cls_eq fun _ z => Calculus.chernForm_swap k z even_lifts even_lifts (vu ▸ a.lifts_mul (b.mul a) a fun x m => by rw [← Matrix.mul_assoc, (e x m).1])
      (vu ▸ (b.mul a).lifts_mul b b fun x m => (e x m).2)).symm
  | succ a ih =>
    let u' (x) : Matrix (J × X.Var) I ℂ := .of fun j i => u x j.1 i * (conj (x ⟨(), j.2⟩) * (square x ())⁻¹)
    let v' (x) : Matrix I (J × X.Var) ℂ := .of fun i j => v x i j.1 * x ⟨(), j.2⟩
    have hu' : Weight a u' := ⟨fun x m => ((hu.1 x m).and (isOpen_opens.eventually_mem m.1)).mono fun _ h _ _ =>
      (h.1 _ _).mul (.mul (by fun_prop) (.inv (by unfold square; fun_prop) (square_ne h.2 _))), fun {t} n x => by
        have : conj t ≠ 0 := by simpa
        ext; simp [u', hu.2 n, square_smul, zpow_add₀ n]; field_simp⟩
    have hv' : Weight (-a) v' := ⟨fun x m => (hv.1 x m).mono fun _ h _ _ => (h _ _).mul (by fun_prop), fun n x => by ext; simp [v', hv.2 n, zpow_add₀ n]; field_simp⟩
    have vu (x) (m : x ∈ locus _) : v' x * u' x = v x * u x := Matrix.ext fun _ _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ =>
      .trans (by rw [square.eq_1 x (), mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by simp [u', v', square]; ring) (mul_inv_cancel_right₀ (square_ne m.1 ()) _))
    have s := hu.smooths hv
    have t := hasSmoothEntries_plane (S := X.blocks) ()
    have uv : (lifts fun x => u' x * v' x) = (lifts fun x => u x * v x) ⊗ₖ lifts (plane (S := X.blocks) ()) := by
      ext; simp only [kroneckerMap_apply, lifts, of_apply]; push_cast
      rw [(s _ _).lift_val, (t _ _).lift_val, (hu'.smooths hv' (by omega) _ _).lift_val, ← map_mul, ← map_mul]; congr 2; ext
      exact (sum_congr rfl fun _ _ => by simp [u', v', plane, entry]; ring).trans (sum_mul ..).symm
    have nz : Complex.I / (2 * Real.pi) ≠ 0 := by simp
    have twist (k) := Calculus.chernForm_kronecker_line k (c := (Complex.I / (2 * Real.pi))⁻¹ • ⟨_, closed_basic (pure_fubini (S := X.blocks) ()).1⟩) even_lifts even_lifts
      (s.lifts_mul s s fun x m => by rw [← Matrix.mul_assoc, (e x m).1]) (t.lifts_mul t t (plane_mul _)) (by ext; simp [par_val, mem_type.1 (pure_fubini _).2])
      (Matrix.ext fun a b => Subtype.ext (((eq_inv_smul_iff₀ nz).2 (curvature_plane_eq_mul_fubini _ a b)).trans (by simp [lifts, (t _ _).lift_val, (fn_comm _).eq]))) (trace_plane _)
    rw [← lifts_congr (hv'.smooths hu') (hv.smooths hu) vu, ih hu' hv' (fun x m => ?_) fun k => ?_]
    · ext1 k
      rw [succ_nsmul, ← shift_shift ((Commute.refl _).smul_left _)]; congr 1; ext1 k
      rw [roots, uv, twist]; push_cast
      simp only [map_sum, smul_sum, map_nsmul, smul_pow, smul_mul_assoc, map_smul]
      refine sum_congr rfl fun t m => ?_
      rw [← chern, (C.fubini_mul (n _) _).2, roots, mul_smul_comm, ← mem_antidiagonal.1 m, chern, inv_pow, pow_add]; match_scalars; field_simp
    · rw [Matrix.mul_assoc, vu x m]
      refine ⟨Matrix.ext fun j i => .trans ?_ (congrArg (· * _) (congrFun₂ ((Matrix.mul_assoc ..).symm.trans (e x m).1) j.1 i)),
        Matrix.ext fun i j => .trans ?_ (congrArg (· * _) (congrFun₂ (e x m).2 i j.1))⟩ <;> exact (sum_congr rfl fun _ _ => by simp [u', v']; ring).trans (sum_mul ..).symm
    rw [chern, uv, twist]; push_cast
    simp only [smul_pow, smul_mul_assoc]
    exact sum_mem fun t _ => nsmul_mem (Submodule.smul_mem _ _ (C.fubini_mul (n _) _).1) _

theorem roots_add {E : Flag.Family X I} (M : Flag.Arrow X I J) {r s p'} (a : Flag.IsSub E (r + s)) (b : Flag.IsSub (fun x => E x ⊓ (M.at x).ker) r)
    (c : Flag.IsSub (fun x => (E x).map (M.at x)) s) (hp : Projects E p) (hq : Projects (fun x => E x ⊓ (M.at x).ker) q) (hp' : Projects (fun x => (E x).map (M.at x)) p')
    (n : ∀ k, chern k p' ∈ near X) (k) : C.roots (lifts p) k = C.roots (lifts q) k + shift (M.deg • toH γ (ω γ X)) (C.roots (lifts p')) k := by
  have le {x} := hq.le hp (fun _ => inf_le_left) (x := x)
  obtain ⟨t, st, sum⟩ : ∃ t : AmbientAffineSpace X.blocks → Matrix I I ℂ, HasSmoothEntries t ∧ ∀ x, t x = p x - q x := ⟨p - q, fun i j => sub_mem (H := smooths _) (hp.1 i j) (hq.1 i j), fun _ => rfl⟩
  have idem (x) (m : x ∈ locus _) : t x * t x = t x := by simp [sum, mul_sub, sub_mul, le m, hp.2 x m, hq.2 x m]
  have onto {x} (m : x ∈ locus _) : (fibre E x).map (complex M x).mulVecLin = fibre (fun x => (E x).map (M.at x)) x := by
    obtain ⟨rank, K, _, N, span⟩ := a
    let P : Flag.Arrow X K J := ⟨_, M.val * N.val, fun _ _ => .sum _ _ _ fun _ _ => (M.homogeneous ..).mul (N.homogeneous ..)⟩
    rw [(fibre_eq m rank span).1, (fibre_eq m c.1 (M := P) fun y => ?_).1, ← LinearMap.range_comp, ← mulVecLin_mul]
    · exact congr(($(Matrix.map_mul (f := (MvPolynomial.aeval (R := ℤ) (up.symm x)).toRingHom) (L := M.val) (M := N.val))).mulVecLin.range).symm
    rw [← span, ← LinearMap.range_comp]; congr 1
    exact (congrArg _ (Matrix.map_mul (f := (MvPolynomial.aeval (R := ℤ) y.1.rep).toRingHom))).trans (mulVecLin_mul ..)
  have ker {x} (m : x ∈ locus _) : fibre (fun x => E x ⊓ (M.at x).ker) x = fibre E x ⊓ (complex M x).mulVecLin.ker := by
    refine Submodule.eq_of_le_of_finrank_eq (le_inf (fibre_mono fun _ => inf_le_left) (LinearMap.le_ker_iff_map.2 (bot_unique ((map_fibre M).trans
      ((fibre_mono (E' := ⊥) fun _ => (LinearMap.le_ker_iff_map.1 inf_le_right).le).trans (Submodule.finrank_eq_zero.1
        (finrank_fibre m ⟨fun _ => finrank_bot .., Empty, inferInstance, ⟨0, 0, nofun⟩, fun _ => LinearMap.range_eq_bot.2 (Subsingleton.elim ..)⟩)).le))))) ?_
    have := ((complex M x).mulVecLin.domRestrict (fibre E x)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, onto m, finrank_fibre m c, finrank_fibre m a, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at this
    rw [finrank_fibre m b]; omega
  have range {x} (m : x ∈ locus _) : (complex M x * t x).mulVecLin.range = fibre (fun x => (E x).map (M.at x)) x := by
    have : complex M x * q x = 0 := mulVec_injective (funext fun v => by simpa using (((hq.4 x m).trans (ker m)).le ⟨v, rfl⟩).2)
    rw [sum, Matrix.mul_sub, this, sub_zero, mulVecLin_mul, LinearMap.range_comp, hp.4 x m, onto m]
  have hu : Weight M.deg _ := (weight_complex M).mul (weight_zero.2 st)
  obtain ⟨v, w, e⟩ := hu.exists_inverse (r := s) fun x m => by rw [Matrix.rank, range m, finrank_fibre m c]
  have hv := zero_add (-M.deg : ℤ) ▸ (weight_zero.2 st).mul w
  have uv (x) (m : x ∈ locus _) : complex M x * t x * (t x * v x) = complex M x * t x * v x := by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (t x) (t x), idem x m]
  have vu (x) (m : x ∈ locus _) : t x * v x * (complex M x * t x) = t x := by
    obtain ⟨D, d⟩ : ∃ D, D = t x * v x * (complex M x * t x) - t x := ⟨_, rfl⟩
    have z : complex M x * D = 0 := by rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ (t x), (e x m).2, sub_self]
    have f : t x * D = D := by simp only [d, mul_sub, ← Matrix.mul_assoc, idem x m]
    have g : p x * D = D := by rw [← f, ← mul_assoc, sum, mul_sub, hp.2 x m, (le m).1]
    rw [← sub_eq_zero, ← d, ← proj_mul (M := D) (hq.2 x m), ← f, ← mul_assoc, sum, mul_sub, hq.2 x m, (le m).2, sub_self, zero_mul]
    rw [hq.4 x m, ker m, ← hp.4 x m]
    exact le_inf (g ▸ range_mul_le ..) (LinearMap.range_le_ker_iff.2 (by rw [← mulVecLin_mul, z, mulVecLin_zero]))
  have good : Projects (fun x => (E x).map (M.at x)) _ := ⟨hu.smooths hv, fun x m => by rw [uv x m, ← Matrix.mul_assoc, (e x m).2],
    fun x m => uv x m ▸ (e x m).1, fun x m => by rw [uv x m, range_proj (e x m).2, range m]⟩
  have same := lifts_congr good.1 hp'.1 fun x m => (good.le hp' le_rfl m).1.symm.trans (hp'.le good le_rfl m).2
  rw [← same, ← C.roots_twist hu hv (fun x m => ⟨by rw [uv x m, (e x m).2], by rw [vu x m, ← Matrix.mul_assoc, idem x m]⟩) (by simpa only [chern, same] using n),
    lifts_congr (hv.smooths hu) st vu, show lifts p = lifts q + lifts t by
      ext; simp [lifts, (hp.1 _ _).lift_val, (hq.1 _ _).lift_val, (st _ _).lift_val]; rw [← map_add, ← map_add]; congr 2; ext; simp [sum]]
  have zero : lifts (0 : AmbientAffineSpace X.blocks → Matrix I I ℂ) = 0 := by ext; exact (Smooth.const 0).lift_val.trans ((res.comp fn).map_zero)
  exact (congrArg _ (C.cls_eq fun _ z => (Calculus.chernForm_add k z even_lifts even_lifts (hq.1.lifts_mul hq.1 hq.1 hq.2) (st.lifts_mul st st idem)
    ((hq.1.lifts_mul st (P := 0) (fun _ _ => .const 0) fun x m => by simp [sum, mul_sub, le m, hq.2 x m]).trans zero)
    ((st.lifts_mul hq.1 (P := 0) (fun _ _ => .const 0) fun x m => by simp [sum, sub_mul, le m, hq.2 x m]).trans zero)).trans (map_add ..).symm)).trans (by rw [Subalgebra.coe_add, map_add, smul_add]; rfl)

theorem exists_isChern : ∃ ν, Flag.IsChern γ ν ∧ ∀ {X J r} [Fintype J] {E : Flag.Family X J} k, Flag.IsSub E r → ν k E ∈ (cycles _ 0).map (C.cls (obj X)) := by
  have all (X J) [Fintype J] (E : Flag.Family X J) : ∃ ν, ∀ [DecidableEq J] p, Projects E p → ν = C.roots (lifts p) := by
    classical
    by_cases! h : ∃ p, Projects E p
    · exact h.elim fun p h => ⟨C.roots (lifts p), fun q k => by rw [lifts_congr h.1 k.1 fun x m => (h.le k le_rfl m).1.symm.trans (k.le h le_rfl m).2]; congr!⟩
    · exact ⟨0, by simp [h]⟩
  choose ν val using all
  have good {X J r} [Fintype J] [DecidableEq J] {E : Flag.Family X J} (h : Flag.IsSub E r) : ∃ p, Projects E p ∧ ∀ k, chern k p ∈ cycles _ 0 :=
    (exists_projects h).imp fun p h => ⟨h.1, fun k => recast (mem_cycles (h.1.1.closed h.1.2 k) (h.2 k))⟩
  classical
  refine ⟨fun k X J _ E => ν X J E k, ⟨fun X k => ?_, fun M k a b c => ?_, fun {X Y J r _ E} f k a => ?_⟩, fun k a => ?_⟩
  · rw [val X Unit ⊤ 1 ⟨fun _ _ => .const 1, by simp, by simp, by simp [fibre_top]⟩,
      show lifts (1 : AmbientAffineSpace X.blocks → Matrix Unit Unit ℂ) = 1 by ext; exact (Smooth.const 1).lift_val.trans (res.comp fn).map_one]
    cases k <;> simp [roots, Calculus.ch, Calculus.curvature₂]; exact C.cls_one
  · obtain ⟨⟨p, hp, -⟩, ⟨q, hq, -⟩, p', hp', n⟩ := And.intro (good a) (And.intro (good b) (good c))
    simp only [val _ _ _ _ hp, val _ _ _ _ hq, val _ _ _ _ hp']
    exact C.roots_add M a b c hp hq hp' (fun k => Submodule.mem_sup_left (n k)) k
  · obtain ⟨p, h, n⟩ := good a
    have c := Classical.arbitrary (Choice f)
    have s := Classical.arbitrary (Classes C)
    choose g smooth e fn df using fun i j => c.induced.2 (h.1 i j)
    let q (x) := Matrix.of (g · · x)
    replace e (x m) : q x = p (c.fn x) := Matrix.ext (e · · x m)
    have maps := c.induced.1
    rw [val _ _ _ _ h, val _ _ _ q ⟨smooth, fun x m => e x m ▸ h.2 _ (maps x m), fun x m => e x m ▸ h.3 _ (maps x m), fun x m => ?_⟩, roots, roots, map_smul,
      ← chern, ← chern, ← s.zero (W := obj X) (n k), ← s.morphism c (n k), s.zero (W := obj Y) (c.pull_cycles (n k))]
    · have eq {S} {A : Type} [Ring A] (φ : basic S →+* A) (p : Matrix J J _) :
          φ ((calculus S).ch k p) = (φ.mapMatrix p * (φ.mapMatrix p * φ.mapMatrix (((calculus S).matrix J).d p) * φ.mapMatrix (((calculus S).matrix J).d p)) ^ k).trace := by
        simp only [RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_pow]; exact map_sum ..
      congr 2
      refine (eq (basic _).val.toRingHom _).trans (.trans (congrArg₂ (fun a b : Matrix J J (Form Y.blocks) => (a * (a * b * b) ^ k).trace) ?_ ?_) (eq (c.pull.comp (basic _).val).toRingHom _).symm) <;> ext i j
      exacts [(smooth i j).lift_val.trans ((fn i j).symm.trans (congrArg c.pull (h.1 i j).lift_val.symm)), (smooth i j).d_lift.trans ((df i j).symm.trans (congrArg c.pull (h.1 i j).d_lift.symm))]
    rw [e x m, h.4 _ (maps x m)]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ((finrank_fibre (maps x m) a).trans (finrank_fibre m (Flag.IsSub.back a f)).symm)
    rintro _ ⟨s, h, rfl⟩
    exact ⟨fun j => (s j).aeval (c.at' x).poly, fun v y o => Set.mem_of_eq_of_mem (funext fun j => MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval v) (s j)) (h _ _ ((c.at' x).on o)),
      funext fun j => MvPolynomial.comp_aeval_apply ..⟩
  obtain ⟨p, h, n⟩ := good a
  simp only [val _ _ _ _ h]; exact Submodule.smul_mem _ _ ⟨_, n k, rfl⟩

theorem diagonal (X : Factor) (pos : 0 < X.d) : C.Diagonal (obj X) := by
  obtain ⟨ν, h, mem⟩ := C.exists_isChern
  obtain ⟨δ, k, e⟩ := h.diagonal γ X pos
  obtain ⟨δ, m, rfl⟩ := (Submodule.span_le (p := ((cycles _ 0).map (C.cls (obj (segre X X)))).restrictScalars ℝ)).2 (by rintro _ ⟨_, _, _, h, rfl⟩; exact mem _ h) k
  refine ⟨_, (Arrow.of (seg X X)).pull_cycles m, fun y => ?_⟩
  rw [C.cls_pull (.of (seg X X)) m, Arrow.of_hom, e, ← (commute_toH ..).eq]
  exact (chi_push_mul γ (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 (obj X))) 1 y).trans (by rw [map_one, one_mul])

end Currents

theorem Classes.span {C : Currents γ} [C.Supports] (s : Classes C) (X) : Submodule.span ℂ {s.cls (p - q) (obj X) a | (a) (p : ℕ) (q : ℕ) (_ : a ∈ closed _ ∧ a ∈ type _ p q)} = ⊤ := by
  obtain ⟨v, -⟩ := exists_pt (P := space 1) (x := 1) ⟨0, one_ne_zero⟩ nofun
  let g : 𝟙_ Obj ⟶ obj (space 1) := { map := v.fromPoint, linear := ⟨v.eval.commutes⟩, moderate := ⟨0, fun _ _ => Variety.Generated.zero⟩ }
  let f := Arrow.of (CartesianMonoidalCategory.lift (toUnit _ ≫ g) (𝟙 _) ≫ Weil.seg (space 1) X)
  refine top_unique fun y _ => ?_
  rw [show y = H.pull f.hom (pullRight γ (space 1) X y) by rw [Arrow.of_hom, ← H.pull_pull, seg_pullRight, H.pull_pull, lift_snd, H.pull_id]]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (H.pull f.hom).toLinearMap ((s.onto (C.diagonal _ (by simp [space]))).ge (x := pullRight γ _ X y) trivial))
  rintro _ ⟨_, ⟨a, p, q, k, rfl⟩, rfl⟩
  exact ⟨_, p, q, ⟨f.isMap.pull_closed k.1, f.isMap.pull_type k.2⟩, s.pull f (mem_cycles k.1 k.2)⟩

end Arakelov.Hodge
