import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.MahlerCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.MahlerAux
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.L.Vec.Smooth (Bd)
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem prod_zpow_near {J : Type} [Fintype J] {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (a : J → ℂ_[p]) (h : ∀ j, ‖a j - 1‖ ≤ c) (z : J → ℤ) :
    ‖∏ j, a j ^ z j - 1‖ ≤ c := by
  have mul : ∀ x y : ℂ_[p], ‖x - 1‖ ≤ c → ‖y - 1‖ ≤ c → ‖x * y - 1‖ ≤ c := fun x y hx hy => by
    rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
    exact Vec.Smooth.add_le (by rw [norm_mul, Vec.Smooth.norm_unit (hy.trans_lt c1), mul_one]; exact hx) hy
  have inv : ∀ x : ℂ_[p], ‖x - 1‖ ≤ c → ‖x⁻¹ - 1‖ ≤ c := fun x hx => by
    have x1 : ‖x‖ = 1 := Vec.Smooth.norm_unit (hx.trans_lt c1)
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    rw [show x⁻¹ - 1 = (1 - x) * x⁻¹ by field_simp, norm_mul, norm_inv, x1, inv_one, mul_one, norm_sub_rev]
    exact hx
  have pw : ∀ (x : ℂ_[p]), ‖x - 1‖ ≤ c → ∀ n : ℕ, ‖x ^ n - 1‖ ≤ c := fun x hx n => by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hx
  refine Finset.prod_induction _ (fun x : ℂ_[p] => ‖x - 1‖ ≤ c) mul (by simpa) fun j _ => ?_
  rcases Int.eq_nat_or_neg (z j) with ⟨n, e | e⟩
  · rw [e, zpow_natCast]; exact pw _ (h j) n
  · rw [e, zpow_neg, zpow_natCast]; exact inv _ (pw _ (h j) n)

def psi (E : Emb p K → ℤ) (u : K) : ℂ_[p] := ∏ σ, embIn ℂ_[p] σ u ^ E σ

theorem psi_mul (E : Emb p K → ℤ) (u v : K) : psi E (u * v) = psi E u * psi E v := by
  simp only [psi, map_mul, mul_zpow, Finset.prod_mul_distrib]

theorem norm_psi (E : Emb p K → ℤ) {u : K} (h : ‖u‖ = 1) : ‖psi E u‖ = 1 := by
  simp [psi, norm_prod, norm_zpow, Vec.FarTwistSite.norm_embIn, h]

theorem psi_near (E : Emb p K → ℤ) {u : K} {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (h : ‖u - 1‖ ≤ c) : ‖psi E u - 1‖ ≤ c :=
  prod_zpow_near c0 c1 _ (fun σ => by rw [← map_one (embIn ℂ_[p] σ), ← map_sub, Vec.FarTwistSite.norm_embIn]; exact h) E

def adj (m : Emb p K → Fin N → Fin N → ℕ) (x : Vec.Mat K N) : ℂ_[p] :=
  ∏ σ, ∏ i, ∏ j, embIn ℂ_[p] σ (x.adjugate i j) ^ m σ i j

theorem monom_eq (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (x : GL (Fin N) K) :
    monom m D x = psi (fun σ => D σ - ∑ i, ∑ j, (m σ i j : ℤ)) x.val.det * adj m x.val := by
  have d0 : x.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det x).ne_zero
  have inv : ∀ i j, (x⁻¹).val i j = (x.val.det)⁻¹ * x.val.adjugate i j := fun i j => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [monom, algHom_apply, psi, adj, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have s0 : embIn ℂ_[p] σ x.val.det ≠ 0 := (map_ne_zero _).2 d0
  simp only [inv, map_mul, map_inv₀, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Matrix.GeneralLinearGroup.val_det_apply]
  rw [zpow_sub₀ s0, ← mul_assoc]
  congr 1
  rw [inv_pow, div_eq_mul_inv]
  simp only [← Nat.cast_sum, zpow_natCast]

theorem norm_p' : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem bd_adj {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hB : ∀ i r c, ‖B i r c‖ ≤ δ)
    {a b : Vec.Mat K N} (ha : ∀ r c, ‖a r c‖ ≤ 1) (hb : ∀ r c, ‖b r c‖ ≤ 1) (m : Emb p K → Fin N → Fin N → ℕ) (n : ℕ) :
    Bd δ n 1 fun k : I →₀ ℕ => adj m (a * Vec.latPt B k * b) := by
  let S := Vec.Smooth.ring I ℂ_[p] n h0
  let A : Emb p K → Matrix (Fin N) (Fin N) S := fun σ => .of fun r c => ⟨fun _ => embIn ℂ_[p] σ (a r c), Bd.const h0 (by rw [Vec.FarTwistSite.norm_embIn]; exact ha r c)⟩
  let B' : Emb p K → Matrix (Fin N) (Fin N) S := fun σ => .of fun r c => ⟨fun _ => embIn ℂ_[p] σ (b r c), Bd.const h0 (by rw [Vec.FarTwistSite.norm_embIn]; exact hb r c)⟩
  let L : Emb p K → Matrix (Fin N) (Fin N) S := fun σ => .of fun r c => ⟨fun k => embIn ℂ_[p] σ (Vec.latPt B k r c),
    Vec.Smooth.bd_entry h0 h1 _ (fun i r c => by rw [Vec.FarTwistSite.norm_embIn]; exact hB i r c) n r c⟩
  refine Bd.congr (∏ σ, ∏ i, ∏ j, (A σ * L σ * B' σ).adjugate i j ^ m σ i j : S).2 rfl fun k => ?_
  let φ : S →+* ℂ_[p] := (Pi.evalRingHom _ k).comp S.subtype
  change φ (∏ σ, ∏ i, ∏ j, (A σ * L σ * B' σ).adjugate i j ^ m σ i j) = _
  simp only [adj, map_prod, map_pow]
  refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have e : φ.mapMatrix (A σ * L σ * B' σ) = (embIn ℂ_[p] σ).mapMatrix (a * Vec.latPt B k * b) := by
    rw [map_mul, map_mul, map_mul, map_mul]; rfl
  have := congrFun₂ (congrArg Matrix.adjugate e) i j
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at this
  exact this

theorem monom_le {I : Type} [Fintype I] {B : I → Vec.Mat K N} (hB : ∀ i r c, ‖B i r c‖ ≤ (p : ℝ)⁻¹ ^ 2)
    {a b : GL (Fin N) K} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : I →₀ ℕ) :
    ‖Vec.mahlerCoefficient (1 : I → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt B k)) n‖ ≤ (p : ℝ)⁻¹ ^ n.degree := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have e0 : 0 < (p : ℝ)⁻¹ ^ 2 := pow_pos p0 2
  have e1 : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := pow_le_of_le_one p0.le p1.le two_ne_zero
  set E : Emb p K → ℤ := fun σ => D σ - ∑ i, ∑ j, (m σ i j : ℤ) with hE
  have det_le : ∀ l, Bd (I := I) ((p : ℝ)⁻¹ ^ 2) l 1 fun k => (Vec.latPt B k).det := fun l =>
    Bd.det e0.le (A := fun k => Vec.latPt B k) (Vec.Smooth.bd_entry e0.le (e1.trans p1.le) (.id K) hB l)
  have det_near : ∀ k : I →₀ ℕ, ‖(Vec.latPt B k).det - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun k => by
    have h := (det_le 2).osc (by rw [one_mul]; exact e0.le) k
    rw [one_mul, Vec.Smooth.latPt_zero, Matrix.det_one] at h
    exact h
  have key : ∀ k : I →₀ ℕ, ext0 (fun x => monom m D (a * x * b)) (Vec.latPt B k) =
      (psi E (a.val.det * b.val.det) * adj m (a.val * Vec.latPt B k * b.val)) * psi E (Vec.latPt B k).det := fun k => by
    obtain ⟨x, hx⟩ : IsUnit (Vec.latPt B k) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => by
      have := det_near k; rw [e, zero_sub, norm_neg, norm_one] at this; exact absurd this (e1.trans_lt p1).not_ge)
    rw [← hx, show ext0 (fun x => monom m D (a * x * b)) x.val = monom m D (a * x * b) from Units.val_injective.extend_apply _ _ x, monom_eq, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, ← hE, psi_mul, psi_mul, psi_mul]
    ring
  simp only [key]
  have g_bd : ∀ l, Bd (I := I) (p : ℝ)⁻¹ l 1 fun k => psi E (a.val.det * b.val.det) * adj m (a.val * Vec.latPt B k * b.val) := fun l =>
    ((Bd.const p0.le (norm_psi E (show ‖a.val.det * b.val.det‖ = 1 by rw [norm_mul]; exact (congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1))).le).mul
      (bd_adj p0.le p1.le (fun i r c => (hB i r c).trans e1) ha.1 hb.1 m l)).congr (one_mul _) fun _ => rfl
  refine Vec.norm_mahler_mul_det_le e0 le_rfl hB p1 norm_p'.le (psi E) (fun u v _ _ => psi_mul E u v)
    (fun u hu => (norm_psi E (Vec.Smooth.norm_unit hu)).le)
    (fun u hu => psi_near E (sq_nonneg _) (pow_lt_one₀ p0.le p1 two_ne_zero) (hu.trans (by gcongr)))
    (fun i => ?_) (fun l => ?_) n
  · have := (det_near (Finsupp.single i 1))
    rw [← zero_add (Finsupp.single i 1), Vec.Smooth.latPt_succ, Vec.Smooth.latPt_zero] at this
    simpa using (psi_near E e0.le (e1.trans_lt p1) this).trans e1
  · simpa using Vec.Smooth.norm_mahler_mul_le_of_bounded (z := (1 : I → ℂ_[p])) (F := fun _ => (1 : ℂ_[p]))
      (fun i => ⟨fun _ => 1, fun _ => (one_mul _).symm, fun _ => ⟨Bd.const p0.le norm_one.le, Bd.const p0.le (by simp)⟩⟩)
      norm_one.le g_bd l

end ArtinAllFieldsProofs.AnalyticPairing.MahlerAux
