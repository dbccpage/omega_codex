import Gln.ArtinConjecture.AllFields.EveryField.Companions.Exponentials.PolarParts
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.RigidExponentials
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen Filter Topology LocalAtP
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν α Γ : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [Fintype ν] [DecidableEq ν] [Fintype α]
open CriticalPoints₂ (ch)
variable [HasQuad K] (F : Frame K) (hp : p ≠ 2) {V : MatRep K.fixingSubgroup ν C} {w : ν → ℤ} (o : IsOrd V w) {η : Kˣ →ₜ* Cˣ} {κ : ℕ}

def twistRepresentation : ContinuousWeilRep K C ν := .comp ⟨V, o.cont⟩ weilToGalois
@[simp] theorem wrep_apply_eq_galK (s) : twistRepresentation o s = V (weilToGalois s) := rfl

variable (w) in
theorem ind {P : ν → Prop} (h : ∀ i, (∀ l, w l < w i → P l) → P i) : ∀ i, P i := by
  by_contra! n
  obtain ⟨i, n, le⟩ := Set.exists_min_image {i | ¬ P i} w (Set.toFinite _) n
  exact n (h i fun l lt => by_contra fun k => (le l k).not_gt lt)

structure Col (κ : ℕ) (j : ν) (X : Matrix ν Unit (Per p C)) : Prop where
  diag : X j () = lk C F fun _ => κ
  tri : ∀ l, w l < w j → X l () = 0
  per : IsPeriod X (ofChar (ch o j * xz C fun _ : Emb p K => (κ : ℤ))) (twistRepresentation o)

include hp in
theorem exists_col : ∃ κ, ∀ j, ∃ X, Col F o κ j X := by
  obtain ⟨κ, le⟩ := Finite.exists_le fun x : ν × ν => (w x.1 - w x.2).toNat
  refine ⟨κ, fun j => ?_⟩
  obtain ⟨x, a, b, c⟩ := (CriticalPoints₂.ord_tri o).col (κ := κ) F hp (by exact CriticalPoints₂.ord_bd o fun i j => Int.toNat_le.1 (le (i, j))) j
  refine ⟨.of fun i _ => x i, by rwa [Matrix.of_apply], b, fun s i _ => ?_⟩
  replace c := congrFun (c s) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.map_apply, ← Algebra.smul_def] at c
  rw [Fintype.sum_unique, ofChar_apply, CriticalPoints₂.mul_val, CriticalPoints₂.xz_const, mul_comm]
  simp only [Matrix.of_apply, wrep_apply_eq_galK, c]

include o in
theorem sum_lead {M : Type} [AddCommGroup M] [Module C M] {i} (y : ν → M) (h : ∀ l, w l < w i → y l = 0) (a g) : ∑ l, (a * V g i l) • y l = (a * V g i i) • y i :=
  Fintype.sum_eq_single i fun l ne => ((CriticalPoints₂.ord_inj o).ne ne).lt_or_gt.elim (fun k => by simp [h l k]) fun k => by simp [o.tri g i l k]

theorem cob_lead {i} {y : ν → Per p C} (h : ∀ l, w l < w i → y l = 0) (s) : cob (twist (twistRepresentation o) η) y s i = dd (ch o i * η) s (y i) := by
  rw [characterCoboundary_apply, mul_comm, CriticalPoints₂.mul_val, ← CriticalPoints₂.diag_galK_eq_ch]
  exact congrArg (· - y i) (sum_lead o (s.1 • y ·) (fun l k => by simp [h l k]) _ _)

section
variable {χ : K.fixingSubgroup → C} (c : Continuous χ) (e : ∀ s, χ (weilToGalois s) = η (recip s))
include c e
theorem link : Link (fun g => χ g • V g) (twist (twistRepresentation o) η) := ⟨c.smul o.cont, by simp [e]⟩

variable {F o} in
theorem Col.lead {j X} (col : Col F o κ j X) {z Y} (hz : z ∈ cocycles fun g => χ g • V g) (cl : ofGal _ z = (per_tw col.per η).mul Y)
    (nm : ∀ i v, (∀ g, z g i = (χ g * V g i i - 1) * v) → v = 0) (sh : Shift (fun _ : Emb p K => κ) _ (ch o j * η)) :
    (∀ g i, w i < w j → z g i = 0) ∧ ofGal _ (fun g _ => z g j) = F.shift sh Y := by
  obtain ⟨b, hb, rfl⟩ := Y.exists_cls
  rw [IsPeriod.mul_cls _ hb] at cl
  obtain ⟨y, hy⟩ := (cls_eq_iff ((link o c e).mem hz) ((per_tw col.per η).mem hb)).1 cl
  have L (i) : Link (one fun g => χ g * V g i i) (ofChar (ch o i * η)) :=
    .char (c.mul (o.cont.matrix_elem i i)) fun s => by rw [e, CriticalPoints₂.diag_galK_eq_ch o, mul_comm]; rfl
  have key (i) (h : ∀ l, w l < w i → y l = 0 ∧ ∀ g, z g l = 0) : (fun g _ => z g i) ∈ cocycles (one fun g => χ g * V g i i) ∧
      ∀ s u, cob (ofChar (ch o i * η)) (fun _ => y i) s u = algebraMap C _ (z (weilToGalois s) i) - X i () * b s () := by
    refine ⟨⟨continuous_pi fun _ => (continuous_apply i).comp hz.1, fun g k => funext fun _ => ?_⟩, fun s u => ?_⟩
    · simp only [hz.2, Pi.add_apply, one_vec, add_right_inj]; exact sum_lead o (z k) (fun l lt => (h l lt).2 k) _ _
    · rw [cob_char, ← cob_lead o fun l lt => (h l lt).1, hy]; simp [Matrix.mulVec]
  have low : ∀ i, w i < w j → y i = 0 ∧ ∀ g, z g i = 0 := ind w fun i ih lt => by
    obtain ⟨m, k⟩ := key i fun l h => ih l h (h.trans lt)
    simp only [col.tri i lt, zero_mul, sub_zero] at k
    obtain ⟨v, hv, h⟩ := (L i).const m k
    replace h (g) : z g i = (χ g * V g i i - 1) * v () := by simpa [sub_mul] using congrFun (h g) ()
    simp [hv (), h, nm i _ h]
  obtain ⟨m, k⟩ := key j low
  refine ⟨fun g i h => (low i h).2 g, ?_⟩
  rw [Frame.shift, IsPeriod.mul_cls _ hb]
  exact (cls_eq_iff ((L j).mem m) ((F.isPeriod sh).mem hb)).2 ⟨fun _ => y j, funext₂ fun s u => by rw [k, col.diag]; simp [Matrix.mulVec, lk]⟩
end

def Inv (l : ν) (n : Emb p K → ℤ) (x : ν → Per p C) : Prop := cob (twist (twistRepresentation o) ((ch o l)⁻¹ / xz C n)) x = 0

include hp
theorem coboundary_twist_lk_smul (W : ContinuousWeilRep K C ν) (k y) : cob (twist W (η / xz C fun σ => ((k : Emb p K → ℕ) σ : ℤ))) (lk C F k • y) = lk C F k • cob (twist W η) y := by
  funext s
  have := cob_per (Kinds.period_eig (eigen_ellMonomial C F k hp) (twist W (η / xz C (k ·)))) y s
  rwa [Kinds.twist_twist, div_mul_cancel, Matrix.diagonal_const_mulVec, Matrix.diagonal_const_mulVec] at this

variable {o} {l : ν} {n : Emb p K → ℤ} {x y : ν → Per p C}
theorem Inv.mul (h : Inv o l n x) (k : Emb p K → ℕ) {n'} (e : ∀ σ, n' σ = n σ + k σ) : Inv o l n' (lk C F k • x) := by
  rw [Inv, funext e, xz_add, ← div_div, coboundary_twist_lk_smul F hp, h, smul_zero]

variable (min : ∀ k, w l ≤ w k)
include min
theorem Inv.eq_zero (h : Inv o l n x) (z : x l = 0) : x = 0 := funext <| ind w (P := (x · = 0)) fun i ih => by
  obtain e | lt := (min i).eq_or_lt
  · rwa [← CriticalPoints₂.ord_inj o e]
  refine CriticalPoints₂.eq_zero_of_twistedCoboundary_eq_zero hp (m := n) (CriticalPoints₂.pos_noH2_avoids_ch_div o i l lt).2.2 fun s => ?_
  rw [div_eq_mul_inv (ch o i), mul_div_assoc, ← cob_lead o ih, h]; rfl

include F in
theorem Inv.of_v2 (h : Inv o l n y) {k : ℕ} (v2 : V2 V l k) {𝔰} (one : n 𝔰 + 1 = k) (le : ∀ σ ≠ 𝔰, k ≤ n σ) : y = 0 := by
  obtain ⟨x, hx, ne⟩ := v2
  have a : Inv o l (fun _ => k) x := funext₂ fun s i => by
    rw [cob_apply, Kinds.tw_twist, Pi.sub_apply, Pi.smul_apply, show tw (twistRepresentation o) s x i = _ from hx s i, zpow_natCast, nrm, ← CriticalPoints₂.xz_const, CriticalPoints₂.diag_galK_eq_ch o,
      smul_smul, ← CriticalPoints₂.mul_val, ← CriticalPoints₂.mul_val, div_mul_mul_cancel, inv_mul_cancel]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Emb p K → ℕ, ∀ σ, j σ = (n σ - k).toNat := ⟨_, fun _ => rfl⟩
  replace a := a.mul F hp j (n' := fun σ => (k + j σ : ℕ)) fun _ => rfl
  replace h := h.mul F hp (Pi.single 𝔰 1) (n' := fun σ => (k + j σ : ℕ)) fun σ => by
    obtain rfl | ne := eq_or_ne σ 𝔰
    · rw [hj, Pi.single_eq_same]; omega
    · have := le σ ne; rw [hj, Pi.single_eq_of_ne ne]; omega
  have H {x} (h : Inv o l (fun σ => (k + j σ : ℕ)) x) : ∃ c : C, x l = c • lk C F (k + j ·) :=
    h0_eq F hp (δ := ch o l * ((ch o l)⁻¹ / xz C fun σ => (k + j σ : ℕ))) (fun σ => by rw [wt_mul, wt_div, wt_inv, wt_xz]; push_cast; ring)
      fun s => by rw [← cob_lead o fun i lt => absurd lt (min i).not_gt, h]; rfl
  obtain ⟨c, hc⟩ := H a
  obtain ⟨d, hd⟩ := H h
  rw [ellMonomial_single] at h hd
  have e := sub_eq_zero.1 <| Inv.eq_zero (o := o) (n := fun σ => (k + j σ : ℕ)) (x := d • lk C F j • x - c • F.ell C 𝔰 • y) hp min
    (by rw [Inv, map_sub, LinearMap.map_smul, LinearMap.map_smul, a, h]; simp) (by rw [Pi.sub_apply, Pi.smul_apply d, Pi.smul_apply c, hc, hd, smul_comm, sub_self])
  obtain ⟨i, ne⟩ := ne (F.pt 𝔰)
  rw [fontaineMap_pt_smul_eq_val] at ne
  have u : val F 𝔰 (lk C F j) ≠ 0 := by rw [lk, val_prod F hp, map_ne_zero, Ne, per_prod F hp, hj]; exact fun h => h.2 (by omega)
  have z : d = 0 := by simpa [val_ell F hp, u, ne] using congrArg (val F 𝔰) (congrFun e i)
  exact funext fun i => (eig_ell C F 𝔰 hp).2.injective ((congrFun (h.eq_zero hp min (by rw [hd, z, zero_smul])) i).trans (mul_zero _).symm)

set_option maxHeartbeats 400000 in
theorem independent {X : ν → _} (col : ∀ j, Col F o κ j (X j)) {T : Finset (Emb p K)} {m : Emb p K → ℤ} (hi : ∀ σ ∈ T, ∀ j, 2 ≤ m σ + w j) {i 𝔰}
    (max : ∀ k, w k ≤ w i) (v2 : V2 V l (w i - w l)) (mv : 𝔰 ∉ T) (one : m 𝔰 + w i = 1) (le : ∀ σ ∉ T, σ ≠ 𝔰 → m σ + w i ≤ 0)
    (e : η = (ch o l)⁻¹ * xz C (m · + w l)) {a : T × ν → C} (rel : ∑ b, a b • (per_tw (col b.2).per η).mul (F.exp _ b.1) = 0) : ∀ j σ, a (σ, j) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Emb p K → ℕ, ∀ σ, k σ = if σ ∈ T then (m σ + w i + κ).toNat else 0 := ⟨_, fun _ => rfl⟩
  choose u c mem ex hu dvd unit using fun b : T × ν => pole F hp (δ := (ch o b.2 * xz C fun _ : Emb p K => (κ : ℤ)) * η) (σ := b.1) (k := k)
    (n := (m b.1 + w b.2 + κ).toNat) (d := (w i - w b.2).toNat)
    (by rw [← Int.cast_natCast (R := C), Int.toNat_of_nonneg (by have := hi _ b.1.2 b.2; omega), e, wt_mul, wt_mul, wt_mul, wt_inv, wt_xz, wt_xz,
      CriticalPoints₂.wt_of_type (CriticalPoints₂.ofType_ch o _), CriticalPoints₂.wt_of_type (CriticalPoints₂.ofType_ch o _)]; push_cast; ring)
    (by have := hi _ b.1.2 b.2; have := max b.2; rw [hk, if_pos b.1.2]; omega)
  have zz (b : T × ν) := (per_tw (col b.2).per η).mem (mem b)
  obtain ⟨y, hy⟩ := (rel_cls zz (a := a)).1 <| by
    rw [← rel]; exact Finset.sum_congr rfl fun b _ => by rw [ex b, IsPeriod.mul_cls _ (mem b)]
  have inv : Inv o l (fun σ => k σ + -(m σ + w l)) (∑ b, a b • (X b.2 *ᵥ fun _ => F.ell C b.1 ^ (w i - w b.2).toNat * u b) - lk C F k • y) := by
    rw [Inv, xz_add, xz_neg, mul_comm, ← div_div, div_inv_eq_mul, ← e, map_sub, coboundary_twist_lk_smul F hp, hy, map_sum, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, smul_comm]
    refine congrArg _ (funext fun s => ?_)
    rw [cob_per (per_tw (col b.2).per _), Pi.smul_apply, ← Matrix.mulVec_smul, ← mul_div_assoc]
    exact congrArg _ (funext fun _ => (cob_char ..).trans (hu b s))
  have mi := min i
  have z := sub_eq_zero.1 <| inv.of_v2 F hp min (k := (w i - w l).toNat) (𝔰 := 𝔰) (by rwa [Int.toNat_of_nonneg (by omega)])
    (by simp only [hk, if_neg mv]; omega) fun σ ne => by
      simp only [hk]; split_ifs with h
      exacts [by omega, by have := le σ h ne; omega]
  refine ind w fun j ih σ => ?_
  replace z := congrFun z j
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct_pUnit, smul_eq_mul] at z
  have d : F.ell C σ ^ k σ ∣ lk C F k * y j := (Finset.dvd_prod_of_mem (fun σ => F.ell C σ ^ k σ) (Finset.mem_univ _)).mul_right _
  rw [← z, Fintype.sum_eq_add_sum_compl (σ, j), dvd_add_left (Finset.dvd_sum ?_)] at d
  · obtain ⟨q, hq⟩ := (pow_dvd_pow _ (show (w i - w j).toNat + κ + 1 ≤ k σ by have := hi _ σ.2 j; have := max j; rw [hk, if_pos σ.2]; omega)).trans d
    dsimp only at hq
    rw [(col j).diag, lk, Fintype.prod_eq_mul_prod_compl σ.1] at hq
    have : a (σ, j) • (u (σ, j) * ∏ τ ∈ {σ.1}ᶜ, F.ell C τ ^ κ) = F.ell C σ * q := ((eig_ell C F σ hp).pow ((w i - w j).toNat + κ)).2.injective <| by
      simp only [Algebra.smul_def] at hq ⊢; linear_combination hq
    replace := congrArg (val F σ) this
    rwa [map_smul, map_mul, map_mul, val_ell F hp, zero_mul, smul_eq_mul, ((unit (σ, j)).mul (unit_val F hp σ.1 fun _ => κ)).mul_left_eq_zero] at this
  rintro ⟨τ, j'⟩ ne
  obtain lt | eq | lt := lt_trichotomy (w j') (w j)
  · simp [ih j' lt]
  · rw [Algebra.smul_def]
    exact (((dvd (τ, j') σ fun h => by simp [CriticalPoints₂.ord_inj o eq, Subtype.ext h] at ne).mul_left _).mul_left _).mul_left _
  · simp [(col j').tri j lt]

end ArtinAllFields.EF.Companions₂.RigidExponentials
