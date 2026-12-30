import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.MahlerCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.MahlerMonomialBounds
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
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

theorem psi_one (E : Emb p K → ℤ) : psi E 1 = 1 := by
  simp [psi]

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

theorem bd_adj {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hB : ∀ i r c, ‖B i r c‖ ≤ δ)
    {a b : Vec.Mat K N} (ha : ∀ r c, ‖a r c‖ ≤ 1) (hb : ∀ r c, ‖b r c‖ ≤ 1) (m : Emb p K → Fin N → Fin N → ℕ) (n : ℕ) :
    Bd δ n 1 fun k : I →₀ ℕ => adj m (a * Vec.latPt B k * b) := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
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

theorem bd_det_zpow {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (d0 : 0 ≤ δ) (δ1 : δ < 1)
    (hB : ∀ i r c, ‖B i r c‖ ≤ δ) (σ : Emb p K) (z : ℤ) (l : ℕ) :
    Bd δ l 1 fun k : I →₀ ℕ => embIn ℂ_[p] σ (Vec.latPt B k).det ^ z := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have det_le : Bd (I := I) δ 2 1 fun k => (Vec.latPt B k).det :=
    Bd.det d0 (A := fun k => Vec.latPt B k) (Vec.Smooth.bd_entry d0 δ1.le (.id K) hB 2)
  have nrm : ∀ k : I →₀ ℕ, ‖embIn ℂ_[p] σ (Vec.latPt B k).det‖ = 1 := fun k => by
    have h := det_le.osc (by rw [one_mul]; exact d0) k
    rw [one_mul, Vec.Smooth.latPt_zero, Matrix.det_one] at h
    rw [Vec.FarTwistSite.norm_embIn]; exact Vec.Smooth.norm_unit (h.trans_lt δ1)
  have hσ : Bd (I := I) δ l 1 fun k => embIn ℂ_[p] σ (Vec.latPt B k).det :=
    (Bd.det d0 (A := fun k => (embIn ℂ_[p] σ).mapMatrix (Vec.latPt B k))
      (fun r c => Vec.Smooth.bd_entry d0 δ1.le (embIn ℂ_[p] σ) (fun i r c => by rw [Vec.FarTwistSite.norm_embIn]; exact hB i r c) l r c)).congr rfl
      fun k => (RingHom.map_det _ _).symm
  let S := Vec.Smooth.ring I ℂ_[p] l d0
  rcases Int.eq_nat_or_neg z with ⟨n, e | e⟩
  · refine Bd.congr ((⟨_, hσ⟩ : S) ^ n).2 rfl fun k => ?_
    rw [e, zpow_natCast]; rfl
  · refine Bd.congr ((⟨_, Bd.inv hσ nrm⟩ : S) ^ n).2 rfl fun k => ?_
    rw [e, zpow_neg, zpow_natCast, ← inv_pow]; rfl

theorem bd_psi_det {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (d0 : 0 ≤ δ) (δ1 : δ < 1)
    (hB : ∀ i r c, ‖B i r c‖ ≤ δ) (E : Emb p K → ℤ) (l : ℕ) :
    Bd δ l 1 fun k : I →₀ ℕ => psi E (Vec.latPt B k).det := by
  let S := Vec.Smooth.ring I ℂ_[p] l d0
  refine Bd.congr (∏ σ, (⟨_, bd_det_zpow d0 δ1 hB σ (E σ) l⟩ : S)).2 rfl fun k => ?_
  let φ : S →+* ℂ_[p] := (Pi.evalRingHom _ k).comp S.subtype
  change φ (∏ σ, (⟨_, bd_det_zpow d0 δ1 hB σ (E σ) l⟩ : S)) = _
  rw [map_prod]; rfl

theorem monom_le_small {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (d0 : 0 ≤ δ) (δ1 : δ < 1)
    (hB : ∀ i r c, ‖B i r c‖ ≤ δ)
    {a b : GL (Fin N) K} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : I →₀ ℕ) :
    ‖Vec.mahlerCoefficient (1 : I → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt B k)) n‖ ≤ δ ^ n.degree := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  set E : Emb p K → ℤ := fun σ => D σ - ∑ i, ∑ j, (m σ i j : ℤ) with hE
  have det_le : Bd (I := I) δ 2 1 fun k => (Vec.latPt B k).det :=
    Bd.det d0 (A := fun k => Vec.latPt B k) (Vec.Smooth.bd_entry d0 δ1.le (.id K) hB 2)
  have det_near : ∀ k : I →₀ ℕ, ‖(Vec.latPt B k).det - 1‖ ≤ δ := fun k => by
    have h := det_le.osc (by rw [one_mul]; exact d0) k
    rw [one_mul, Vec.Smooth.latPt_zero, Matrix.det_one] at h
    exact h
  have key : ∀ k : I →₀ ℕ, ext0 (fun x => monom m D (a * x * b)) (Vec.latPt B k) =
      (psi E (a.val.det * b.val.det) * adj m (a.val * Vec.latPt B k * b.val)) * psi E (Vec.latPt B k).det := fun k => by
    obtain ⟨x, hx⟩ : IsUnit (Vec.latPt B k) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => by
      have := det_near k; rw [e, zero_sub, norm_neg, norm_one] at this; exact absurd this δ1.not_ge)
    rw [← hx, show ext0 (fun x => monom m D (a * x * b)) x.val = monom m D (a * x * b) from Units.val_injective.extend_apply _ _ x, monom_eq, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, ← hE, psi_mul, psi_mul, psi_mul]
    ring
  have f_bd : ∀ l, Bd (I := I) δ l 1 fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt B k) := fun l =>
    ((((Bd.const d0 (norm_psi E (show ‖a.val.det * b.val.det‖ = 1 by rw [norm_mul]; exact (congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1))).le).mul
      (bd_adj d0 δ1.le hB ha.1 hb.1 m l)).congr (one_mul _) fun _ => rfl).mul (bd_psi_det d0 δ1 hB E l)).congr (one_mul _) fun k => (key k).symm
  have := Vec.Smooth.norm_mahler_mul_le_of_bounded (z := (1 : I → ℂ_[p])) (F := fun _ => (1 : ℂ_[p]))
      (fun i => ⟨fun _ => 1, fun _ => (one_mul _).symm, fun _ => ⟨Bd.const d0 norm_one.le, Bd.const d0 (by simp [d0])⟩⟩)
      norm_one.le f_bd n
  simpa using this

theorem psi_inv (E : Emb p K → ℤ) (u : K) : psi E u⁻¹ = psi (fun σ => -E σ) u := by
  simp only [psi, map_inv₀, inv_zpow']

theorem bd_adj_gen {I : Type} [Fintype I] {δ : ℝ} (h0 : 0 ≤ δ) (l : ℕ) (M : (I →₀ ℕ) → Vec.Mat K N)
    (hM : ∀ (σ : Emb p K) r c, Bd δ l 1 fun k => embIn ℂ_[p] σ (M k r c)) (m : Emb p K → Fin N → Fin N → ℕ) :
    Bd δ l 1 fun k => adj m (M k) := by
  let S := Vec.Smooth.ring I ℂ_[p] l h0
  let L : Emb p K → Matrix (Fin N) (Fin N) S := fun σ => .of fun r c => ⟨fun k => embIn ℂ_[p] σ (M k r c), hM σ r c⟩
  refine Bd.congr (∏ σ, ∏ i, ∏ j, (L σ).adjugate i j ^ m σ i j : S).2 rfl fun k => ?_
  let φ : S →+* ℂ_[p] := (Pi.evalRingHom _ k).comp S.subtype
  change φ (∏ σ, ∏ i, ∏ j, (L σ).adjugate i j ^ m σ i j) = _
  simp only [adj, map_prod, map_pow]
  refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have e : φ.mapMatrix (L σ) = (embIn ℂ_[p] σ).mapMatrix (M k) := by ext; rfl
  have := congrFun₂ (congrArg Matrix.adjugate e) i j
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at this
  exact this

theorem bd_inv_entry {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (d0 : 0 ≤ δ) (δ1 : δ < 1)
    (hB : ∀ i r c, ‖B i r c‖ ≤ δ) {a b : Vec.Mat K N} (ha : ∀ r c, ‖a r c‖ ≤ 1) (hb : ∀ r c, ‖b r c‖ ≤ 1) (l : ℕ)
    (σ : Emb p K) (r c : Fin N) :
    Bd δ l 1 fun k : I →₀ ℕ => embIn ℂ_[p] σ ((a * (Vec.latPt B k)⁻¹ * b) r c) := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let S := Vec.Smooth.ring I ℂ_[p] l d0
  have dz := bd_det_zpow d0 δ1 hB σ (-1) l
  let dinv : S := ⟨_, dz⟩
  let A : Matrix (Fin N) (Fin N) S := .of fun r c => ⟨fun _ => embIn ℂ_[p] σ (a r c), Bd.const d0 (by rw [Vec.FarTwistSite.norm_embIn]; exact ha r c)⟩
  let B' : Matrix (Fin N) (Fin N) S := .of fun r c => ⟨fun _ => embIn ℂ_[p] σ (b r c), Bd.const d0 (by rw [Vec.FarTwistSite.norm_embIn]; exact hb r c)⟩
  let L : Matrix (Fin N) (Fin N) S := .of fun r c => ⟨fun k => embIn ℂ_[p] σ (Vec.latPt B k r c),
    Vec.Smooth.bd_entry d0 δ1.le _ (fun i r c => by rw [Vec.FarTwistSite.norm_embIn]; exact hB i r c) l r c⟩
  refine Bd.congr ((A * (dinv • L.adjugate) * B') r c).2 rfl fun k => ?_
  let φ : S →+* ℂ_[p] := (Pi.evalRingHom _ k).comp S.subtype
  change φ ((A * (dinv • L.adjugate) * B') r c) = _
  have e1 : φ.mapMatrix L = (embIn ℂ_[p] σ).mapMatrix (Vec.latPt B k) := by ext; rfl
  have hadj : ∀ i j, φ (L.adjugate i j) = embIn ℂ_[p] σ ((Vec.latPt B k).adjugate i j) := fun i j => by
    have := congrFun₂ (congrArg Matrix.adjugate e1) i j
    rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at this
    exact this
  have hd : φ dinv = (embIn ℂ_[p] σ (Vec.latPt B k).det)⁻¹ := by
    change embIn ℂ_[p] σ (Vec.latPt B k).det ^ (-1 : ℤ) = _
    rw [zpow_neg_one]
  have hA : ∀ i j, φ (A i j) = embIn ℂ_[p] σ (a i j) := fun _ _ => rfl
  have hB' : ∀ i j, φ (B' i j) = embIn ℂ_[p] σ (b i j) := fun _ _ => rfl
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, Matrix.inv_def, Ring.inverse_eq_inv', hadj, hd, hA, hB', map_inv₀]

theorem monom_inv_le_small {I : Type} [Fintype I] {B : I → Vec.Mat K N} {δ : ℝ} (d0 : 0 ≤ δ) (δ1 : δ < 1)
    (hB : ∀ i r c, ‖B i r c‖ ≤ δ)
    {a b : GL (Fin N) K} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : I →₀ ℕ) :
    ‖Vec.mahlerCoefficient (1 : I → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x⁻¹ * b)) (Vec.latPt B k)) n‖ ≤ δ ^ n.degree := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  set E : Emb p K → ℤ := fun σ => D σ - ∑ i, ∑ j, (m σ i j : ℤ) with hE
  have det_le : Bd (I := I) δ 2 1 fun k => (Vec.latPt B k).det :=
    Bd.det d0 (A := fun k => Vec.latPt B k) (Vec.Smooth.bd_entry d0 δ1.le (.id K) hB 2)
  have det_near : ∀ k : I →₀ ℕ, ‖(Vec.latPt B k).det - 1‖ ≤ δ := fun k => by
    have h := det_le.osc (by rw [one_mul]; exact d0) k
    rw [one_mul, Vec.Smooth.latPt_zero, Matrix.det_one] at h
    exact h
  have key : ∀ k : I →₀ ℕ, ext0 (fun x => monom m D (a * x⁻¹ * b)) (Vec.latPt B k) =
      (psi E (a.val.det * b.val.det) * adj m (a.val * (Vec.latPt B k)⁻¹ * b.val)) * psi (fun σ => -E σ) (Vec.latPt B k).det := fun k => by
    obtain ⟨x, hx⟩ : IsUnit (Vec.latPt B k) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => by
      have := det_near k; rw [e, zero_sub, norm_neg, norm_one] at this; exact absurd this δ1.not_ge)
    have d0' : x.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det x).ne_zero
    rw [← hx, show ext0 (fun x => monom m D (a * x⁻¹ * b)) x.val = monom m D (a * x⁻¹ * b) from Units.val_injective.extend_apply _ _ x, monom_eq, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← hE, psi_mul, psi_mul, psi_mul, psi_inv]
    ring
  have f_bd : ∀ l, Bd (I := I) δ l 1 fun k => ext0 (fun x => monom m D (a * x⁻¹ * b)) (Vec.latPt B k) := fun l =>
    ((((Bd.const d0 (norm_psi E (show ‖a.val.det * b.val.det‖ = 1 by rw [norm_mul]; exact (congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1))).le).mul
      (bd_adj_gen d0 l _ (fun σ r c => bd_inv_entry d0 δ1 hB ha.1 hb.1 l σ r c) m)).congr (one_mul _) fun _ => rfl).mul
      (bd_psi_det d0 δ1 hB _ l)).congr (one_mul _) fun k => (key k).symm
  have := Vec.Smooth.norm_mahler_mul_le_of_bounded (z := (1 : I → ℂ_[p])) (F := fun _ => (1 : ℂ_[p]))
      (fun i => ⟨fun _ => 1, fun _ => (one_mul _).symm, fun _ => ⟨Bd.const d0 norm_one.le, Bd.const d0 (by simp [d0])⟩⟩)
      norm_one.le f_bd n
  simpa using this

end ArtinAllFieldsProofs.AnalyticPairing.MahlerMonomialBounds

namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)

theorem mahler_fine (𝔉 : Vec.Frame N F) (e : ℕ) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ),
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt (𝔉.b j) k)) n‖ ≤
      ((p : ℝ)⁻¹ ^ (e + 1)) ^ n.degree := by
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  have small : ∀ᶠ j in atTop, ∀ i r c, ‖𝔉.b j i r c‖ ≤ (p : ℝ)⁻¹ ^ (e + 1) := by
    simp only [eventually_all]
    intro i r c
    have h : ∀ j, ‖𝔉.b j i r c‖ = ((p : ℝ)⁻¹ ^ 2) ^ j * ‖𝔉.b₀ i r c‖ := fun j => by
      change ‖(p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i r c‖ = _
      rw [norm_smul, norm_pow, Padic.norm_p, pow_mul]
    simp only [h]
    refine Tendsto.eventually_le_const (v := (0 : ℝ)) (pow_pos p0 (e + 1)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (pow_lt_one₀ p0.le p1 two_ne_zero)).mul_const ‖𝔉.b₀ i r c‖
  filter_upwards [small] with j hj a ha b hb m D n
  exact MahlerMonomialBounds.monom_le_small (pow_pos p0 _).le (pow_lt_one₀ p0.le p1 (Nat.succ_ne_zero e)) hj ha hb m D n

theorem mahler_fine' (𝔉 : Vec.Frame N F) (e : ℕ) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ), n ≠ 0 →
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt (𝔉.b j) k)) n‖ ≤
      (p : ℝ)⁻¹ ^ e * (p : ℝ)⁻¹ ^ n.degree := by
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  filter_upwards [mahler_fine F 𝔉 e] with j hj a ha b hb m D n hn
  refine (hj a ha b hb m D n).trans ?_
  have d1 : 1 ≤ n.degree := Nat.one_le_iff_ne_zero.2 fun h => hn ((Finsupp.degree_eq_zero_iff n).1 h)
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one p0.le p1.le (by nlinarith)

theorem mahler_fine_inv (𝔉 : Vec.Frame N F) (e : ℕ) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ),
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x⁻¹ * b)) (Vec.latPt (𝔉.b j) k)) n‖ ≤
      ((p : ℝ)⁻¹ ^ (e + 1)) ^ n.degree := by
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  have small : ∀ᶠ j in atTop, ∀ i r c, ‖𝔉.b j i r c‖ ≤ (p : ℝ)⁻¹ ^ (e + 1) := by
    simp only [eventually_all]
    intro i r c
    have h : ∀ j, ‖𝔉.b j i r c‖ = ((p : ℝ)⁻¹ ^ 2) ^ j * ‖𝔉.b₀ i r c‖ := fun j => by
      change ‖(p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i r c‖ = _
      rw [norm_smul, norm_pow, Padic.norm_p, pow_mul]
    simp only [h]
    refine Tendsto.eventually_le_const (v := (0 : ℝ)) (pow_pos p0 (e + 1)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (pow_lt_one₀ p0.le p1 two_ne_zero)).mul_const ‖𝔉.b₀ i r c‖
  filter_upwards [small] with j hj a ha b hb m D n
  exact MahlerMonomialBounds.monom_inv_le_small (pow_pos p0 _).le (pow_lt_one₀ p0.le p1 (Nat.succ_ne_zero e)) hj ha hb m D n

theorem mahler_fine_inv' (𝔉 : Vec.Frame N F) (e : ℕ) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ), n ≠ 0 →
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x⁻¹ * b)) (Vec.latPt (𝔉.b j) k)) n‖ ≤
      (p : ℝ)⁻¹ ^ e * (p : ℝ)⁻¹ ^ n.degree := by
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  filter_upwards [mahler_fine_inv F 𝔉 e] with j hj a ha b hb m D n hn
  refine (hj a ha b hb m D n).trans ?_
  have d1 : 1 ≤ n.degree := Nat.one_le_iff_ne_zero.2 fun h => hn ((Finsupp.degree_eq_zero_iff n).1 h)
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one p0.le p1.le (by nlinarith)

end ArtinAllFieldsProofs.AnalyticPairing
