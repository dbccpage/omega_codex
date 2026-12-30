import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.C.Rec.Sh
open Filter Topology Disc
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {j : ℕ}

lemma map_mem_spanRange {R Q : Type} [CommRing R] [CommRing Q] {f : X → R} {g : Y → Q} (φ : R →+* Q) {x} (h : x ∈ sp f) (e : X → Y) (k : ∀ i, φ (f i) = g (e i)) :
    φ x ∈ sp g := spanRange_le_of_mem (J := (sp g).comap φ) (fun i => by rw [Ideal.mem_comap, k]; exact mem_spanRange _ _) h

def lft (ρ : Rad (ι ⊕ κ)) : Rad ι := ⟨ρ.w ∘ .inl, fun _ => ρ.pos _, fun a c h => congrArg (· ∘ Sum.inl) (ρ.generic (Sum.elim a 0) c (by simpa using h))⟩
def rgt (ρ : Rad (ι ⊕ κ)) : Rad κ := ⟨ρ.w ∘ .inr, fun _ => ρ.pos _, fun a c h => congrArg (· ∘ Sum.inr) (ρ.generic (Sum.elim 0 a) c (by simpa using h))⟩
lemma w_eq (ρ : Rad (ι ⊕ κ)) : ρ.w = Sum.elim (lft ρ).w (rgt ρ).w := (Sum.elim_comp_inl_inr _).symm

section
variable (D : Disc p (Fin 1) X) (E : Disc p (Fin (j + 1)) Y) (ρ ρ' : Rad (Fin 1 ⊕ Fin (j + 1)))
def p₁ : D.hol →+* (D.prod E).hol := isMor_fst.hom
def p₂ : E.hol →+* (D.prod E).hol := isMor_snd.hom
def free₂ (s : Set (Fin (j + 1))) : Submonoid (D.prod E).hol := free _ ρ (.inr '' s) ⊓ free _ ρ' (.inr '' s)
variable {D E ρ ρ'} in
lemma mem_free₂ {s F} : F ∈ free₂ D E ρ ρ' s ↔ F ≠ 0 ∧ ∀ l ∈ s, (D.prod E).ord ρ F (.inr l) = 0 ∧ (D.prod E).ord ρ' F (.inr l) = 0 :=
  ⟨fun h => ⟨h.1.1, fun l m => ⟨h.1.2 _ ⟨l, m, rfl⟩, h.2.2 _ ⟨l, m, rfl⟩⟩⟩,
    fun h => ⟨⟨h.1, Set.forall_mem_image.2 fun l m => (h.2 l m).1⟩, h.1, Set.forall_mem_image.2 fun l m => (h.2 l m).2⟩⟩
lemma free₂_anti {s t} (h : s ⊆ t) : free₂ D E ρ ρ' t ≤ free₂ D E ρ ρ' s := fun _ k => mem_free₂.2 ((mem_free₂.1 k).imp_right fun k l m => k l (h m))

def annulus : Pol (D.prod E).hol (M p (Fin 1 ⊕ Fin (j + 1))) (Fin (j + 2)) where
  d F g := (torus _ ρ).d F g - (torus _ ρ').d F g
  S := Fin.cases (free₂ D E ρ ρ' .univ) fun l => free₂ D E ρ ρ' {l}ᶜ ⊓ same _ ρ ρ'
  N := free₂ D E ρ ρ' .univ ⊓ same _ ρ ρ'
  ne := Fin.cases (fun _ h => h.1.1) fun _ _ h => h.2.1
  neN _ h := h.2.1
  add F h a b := by simp only [Pol.add _ F h]; abel
  cancel F h c k g := by simp only [Pol.cancel _ F h c k]
  miss := Fin.cases ⟨same _ ρ ρ', inf_le_right, Fin.cases (fun h => (h rfl).elim) fun _ _ _ h => h.2, fun F h g => by simp only [torus, polar, h.2, sub_self]⟩
    fun l => ⟨free₂ D E ρ ρ' {l}, inf_le_left.trans (free₂_anti _ _ _ _ (Set.subset_univ _)), Fin.cases (fun _ => free₂_anti _ _ _ _ (Set.subset_univ _))
      fun i k _ h => free₂_anti _ _ _ _ (by simpa [eq_comm] using k) h.1, fun F h g => by
        simp only [torus, polar_eq_zero ((mem_free₂.1 h).2 l rfl).1, polar_eq_zero ((mem_free₂.1 h).2 l rfl).2, sub_self]⟩

variable {D E ρ ρ'} {u a : D.hol} {s : E.hol}
lemma p₁_ne (h : u ≠ 0) : p₁ D E u ≠ 0 := fun e => h (Subtype.ext (funext fun x => congrArg (·.1 (x, E.nonempty.some)) e))
lemma p₂_ne (h : s ≠ 0) : p₂ D E s ≠ 0 := fun e => h (Subtype.ext (funext fun x => congrArg (·.1 (D.nonempty.some, x)) e))
lemma ord_p₁ (h : u ≠ 0) : (D.prod E).ord ρ (p₁ D E u) = Sum.elim (D.ord (lft ρ) u) 0 := by
  have e := ord_prod (w_eq ρ) u.2 E.hol.one_mem (ne0.1 h) (ne0.1 (one_ne_zero' E.hol))
  simp only [ord_one', Pi.one_apply, mul_one] at e; exact e
lemma ord_p₂ (h : s ≠ 0) : (D.prod E).ord ρ (p₂ D E s) = Sum.elim (0 : Fin 1 → PInvertedNaturals p) (E.ord (rgt ρ) s) := by
  have e := ord_prod (w_eq ρ) D.hol.one_mem s.2 (ne0.1 (one_ne_zero' D.hol)) (ne0.1 h)
  simp only [ord_one', Pi.one_apply, one_mul] at e; exact e
lemma p₁_mem (h : u ≠ 0) : p₁ D E u ∈ free₂ D E ρ ρ' .univ := mem_free₂.2 ⟨p₁_ne h, by simp [ord_p₁ h]⟩

lemma res_prod {V : Type} [TopologicalSpace V] {w : Fin (j + 1) → E.hol} {v : V → Y} {Ψ α β} (F : Fr w s β v Ψ) (u0 : u ≠ 0)
    (out : D.polar (lft ρ) a u = α) (inn : D.polar (lft ρ') a u = 0) {r : ℝ} (r1 : r < 1) (lt : ∀ i, r < rr p ρ i) (lt' : ∀ i, r < rr p ρ' i)
    (h : ∀ a, F.e.1 (v a) = 1 → E.rad (v a) ≤ r) :
    (annulus D E ρ ρ').Res (Fin.cons (p₁ D E u) fun l => p₂ D E (w l)) (p₁ D E a * p₂ D E (F.ψ * F.γ)) (α.tmul β) := by
  obtain ⟨s, A, m, m', hA, e⟩ := present (ρ := rgt ρ) (ρ' := rgt ρ') (g := F.ψ * F.γ * F.e) F.zeros F.idem
    (F.res.congr (ReciprocityFractions.ofEq (mem_spanRange_iff_mem_ideal.1 F.cut) (mul_sub_one ..).symm)) (by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ F.idem) r1 (fun _ => lt _) (fun _ => lt' _) h
  obtain ⟨B, hB, dB⟩ : ∃ B : Matrix (Fin (j + 2)) (Fin (j + 2)) (D.prod E).hol, B *ᵥ Fin.cons (p₁ D E u) (fun l => p₂ D E (w l)) =
      p₂ D E F.e • (Fin.cons (p₁ D E u) fun l => p₂ D E (s l) : Fin (j + 2) → (D.prod E).hol) ∧ B.det = p₂ D E (F.e * A.det) := by
    refine ⟨.of (Fin.cons (Fin.cons (p₂ D E F.e) 0) fun i => Fin.cons 0 fun l => p₂ D E (A i l)), funext fun i => ?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero => simp
      | succ i => simpa [Matrix.mulVec, dotProduct] using congrArg (p₂ D E) (congrFun hA i)
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (by simp), add_zero, Fin.val_zero, pow_zero, one_mul, map_mul, RingHom.map_det]; rfl
  refine ⟨_, _, B, Fin.cases (p₁_mem u0) fun l => ?_, le_sat ?_, hB, ?_⟩
  rotate_right
  · refine ⟨mem_free₂.2 ⟨p₂_ne (m l).1, fun i k => ?_⟩, p₂_ne (m l).1, ?_⟩ <;> simp only [Fin.cons_succ, ord_p₂ (m l).1, ← (m' l).2, and_self]
    exact (m l).2 i k
  · rw [mul_assoc, ← map_one (p₂ D E), ← map_sub, ← map_mul]
    exact Ideal.mul_mem_left _ _ (map_mem_spanRange (p₂ D E) F.cut Fin.succ fun _ => rfl)
  have z := (same E _ _).prod_mem (t := .univ) fun i _ => m' i
  have k (ρ) (b : E.hol) : (torus _ ρ).d (p₁ D E u * p₂ D E (∏ i, s i)) (p₁ D E a * p₂ D E b) = (D.polar (lft ρ) a u).tmul ((torus _ (rgt ρ)).d (∏ i, s i) b) :=
    polar_prod (w_eq ρ) u.2 (∏ i, s i).2 (ne0.1 u0) (ne0.1 z.1) a.2 b.2
  rw [Fin.prod_cons, ← map_prod, dB, mul_assoc, ← map_mul, ← mul_assoc]; dsimp only [annulus]
  rw [k, k, e, out, inn, sub_eq_self]; ext; simp [M.tmul_apply]
end

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
section
variable (G : Cover p K ι) (χ : K →*₀ ℂ_[p]) (k : Emb p K → ℤ)
def qk (τ : Emb p K) : G.D.hol := ⟨G.q τ, mem_hol (G.q_mem τ)⟩ ^ (k τ).toNat
def off (I : κ → Emb p K) : G.D.hol := ∏ τ ∈ (Finset.univ.image I)ᶜ, qk G k τ
abbrev CFr (I : ι → Emb p K) (v : G.X) :=
  Fr (fun i => qk G k (I i)) (off G k I) (G.frac I v (onUnits (smooth χ k)) k) (fun a : K => a • v) (onUnits (smooth χ k))
lemma off_comp {I : κ → Emb p K} (h : Function.Injective I) (e : ι → κ) : off G k (I ∘ e) = (∏ l ∈ (Finset.univ.image e)ᶜ, qk G k (I l)) * off G k I := by
  rw [← Finset.prod_image h.injOn, off, off, ← Finset.image_image,
    ← Finset.prod_sdiff (Finset.compl_subset_compl.2 (Finset.image_subset_image (f := I) (Finset.subset_univ (Finset.univ.image e)))),
    compl_sdiff_compl, ← Finset.image_sdiff _ _ h]; rfl
variable {G χ k} {I : ι → Emb p K} {v : G.X}
lemma nonempty_cfr_of_hasIntegerWeights (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ τ, 1 ≤ k τ) : Nonempty (CFr G χ k I v) := by
  have ok := (h.fractionHypotheses_smooth hχ fun _ => hk _).toDisc
  have a : ∏ τ, G.q τ ^ (-k τ).toNat = 1 := Finset.prod_eq_one fun τ _ => by rw [show (-k τ).toNat = 0 by have := hk τ; omega, pow_zero]
  have b : (off G k I).1 = ∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ ^ (k τ).toNat := SubmonoidClass.coe_finset_prod ..
  unfold CFr Cover.frac
  rw [a, ← b] at ok ⊢; exact nonempty_fr (f := fun i => qk G k (I i)) ok
lemma e_val (F : CFr G χ k I v) (a : K) : F.e.1 (a • v) = if ‖a‖ = 1 then 1 else 0 := by
  refine (F.valE a).trans ?_
  split_ifs with h
  · have a0 : a ≠ 0 := by rintro rfl; simp at h
    exact Set.indicator_of_mem (by simp [onUnits, smooth, h, a0, LF.algChar_ne k a0]) _
  · simp [onUnits, h]
lemma e_one (F : CFr G χ k I v) {a : K} (h : F.e.1 (a • v) = 1) : ‖a‖ = 1 := by simpa [e_val] using h
end

lemma norm_ne_radius (z : ℂ_[p]) (ρ : Rad (Fin 1)) : ‖z‖ ≠ rr p ρ 0 := fun h => by
  have z0 := h ▸ radius_pos₃ (p := p) ρ 0
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt z z0
  rw [dist_eq_norm] at hy
  rw [← LF.norm_eq_of_near hy, PadicComplex.norm_extends] at h z0
  have p0 : (0 : ℝ) < p := mod_cast hp.out.pos
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral y) (norm_pos_iff.1 z0)),
    ← Real.rpow_intCast, ← Real.rpow_mul p0.le, rr, Real.rpow_right_inj p0 (mod_cast hp.out.ne_one)] at h
  exact one_ne_zero (ρ.generic 1 (((minpoly ℚ_[p] y).coeff 0).valuation / (minpoly ℚ_[p] y).natDegree) (by simpa [div_eq_mul_inv] using h.symm))

variable {L : Cover p K (Fin 1)} {U : Unif p K} {ρ ρ' : Rad (Fin 1)} {x : L.X}
lemma rad_eq (x : L.X) : L.D.rad x = ‖L.D.T x 0 1‖ := le_antisymm (ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, by simp⟩) (ReciprocityFractions.le_rad ..)
lemma rad_pos (h : x ≠ 0) : 0 < L.D.rad x := (norm_nonneg _).lt_of_ne' fun e => h <| L.D.inj <| funext <| Fin.forall_fin_one.2 <| AddChar.ext _ _ fun a => by
  by_cases a0 : a = 0
  · simp [a0]
  have z {y} (e : L.D.rad y = 0) : L.D.T y 0 a = 0 := by rw [← norm_eq_zero, norm_addChar, ← rad_eq, e, Real.zero_rpow (by simpa)]
  rw [z e, z L.rad_zero]

variable (hL : L.IsShift U)
include hL
lemma rad_π (x : L.X) : L.D.rad (U.π • x) = L.D.rad x ^ p ^ U.f := by rw [rad_eq, rad_eq, hL.zero, norm_pow]; rfl

lemma climb (P : L.X → Prop) (step : ∀ x, P x → P (U.π⁻¹ • x)) (h : P x) (x0 : x ≠ 0) (lt : L.D.rad x < rr p ρ 0) :
    ∃ y, P y ∧ rr p ρ 0 ^ p ^ U.f < L.D.rad y ∧ L.D.rad y < rr p ρ 0 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (rad_pos x0) (radius_lt_one₂ (p := p) ρ 0)
  have q := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt
  have r0 := radius_pos₃ (p := p) ρ 0
  clear x0
  induction n generalizing x with
  | zero => exact ((L.D.rad_lt x).not_gt (by simpa using hn)).elim
  | succ n ih =>
    by_cases k : rr p ρ 0 ^ p ^ U.f < L.D.rad x
    · exact ⟨x, h, k, lt⟩
    rw [← smul_inv_smul₀ U.ne x, rad_π hL] at k hn
    have l := (le_of_pow_le_pow_left₀ (by omega) r0.le (not_lt.1 k)).lt_of_ne (by rw [rad_eq]; exact norm_ne_radius _ _)
    have z : 0 ≤ L.D.rad (U.π⁻¹ • x) := norm_nonneg _
    have := hn.trans_le (pow_le_pow_of_le_one (m := 2) z (L.D.rad_lt _).le q)
    rw [pow_succ] at this
    exact ih (step x h) l (by nlinarith)

variable (hu : ∀ u : K, ‖u‖ = 1 → ∀ x, L.D.rad (u • x) = L.D.rad x)
include hu
lemma rad_mono {a b : K} (b0 : b ≠ 0) (h : ‖a‖ ≤ ‖b‖) (x : L.X) : L.D.rad (a • x) ≤ L.D.rad (b • x) := by
  by_cases a0 : a = 0
  · rw [a0, zero_smul, L.rad_zero]; exact norm_nonneg _
  obtain ⟨n, e⟩ := U.exists_zpow (div_ne_zero a0 b0)
  lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (norm_pos_iff.2 U.ne) U.lt).1 (by rw [← e, norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
  rw [show a = a / b / U.π ^ n * U.π ^ n * b by simp [U.ne, b0], mul_smul, mul_smul, hu _ (by rw [norm_div, e]; simp [U.ne])]
  clear e
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, rad_π hL]; exact (pow_le_of_le_one (norm_nonneg _) (L.D.rad_lt _).le (NeZero.ne _)).trans ih

lemma one_leg {χ : K →*₀ ℂ_[p]} {k τ} (F : CFr L χ k (fun _ => τ) x) (u0 : qk L k τ ≠ 0) (hρ : rr p ρ' 0 = rr p ρ 0 ^ p ^ U.f)
    (lo : rr p ρ' 0 < L.D.rad x) (hi : L.D.rad x < rr p ρ 0) :
    L.D.polar ρ (F.ψ * F.γ).1 (qk L k τ) = L.frac (fun _ => τ) x (onUnits (smooth χ k)) k ∧ L.D.polar ρ' (F.ψ * F.γ).1 (qk L k τ) = 0 ∧
      ∃ t ∈ same L.D ρ ρ', t * (F.e - 1) ∈ sp fun _ : Fin 1 => qk L k τ := by
  have self (ρ) : (torus L.D ρ).Res (fun _ => qk L k τ) (F.ψ * F.γ) (L.D.polar ρ (F.ψ * F.γ).1 (qk L k τ)) :=
    ⟨1, fun _ => qk L k τ, 1, fun i => ⟨u0, fun l h => (h (Subsingleton.elim l i)).elim⟩, by simp, by simp, by simp [torus]⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, A, m, -, hA, e⟩ := present (ρ := ρ) (ρ' := ρ) F.zeros F.idem F.res F.cut (L.D.rad_lt x) (by simpa) (by simpa) fun a h => (hu a (e_one F h) x).le
    exact (self ρ).unique ⟨_, s, A, m, le_sat F.cut, hA, e⟩
  · obtain ⟨s, m, h⟩ := outside F.zeros F.idem (fun _ : Unit => ρ') ((radius_pos₃ ρ' 0).trans lo) (L.D.rad_lt x) (by simpa) fun a h => (hu a (e_one F h) x).ge
    obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    refine (self ρ').unique ⟨_, fun _ => s, fun _ => A, fun _ => ⟨(h ()).1, fun l _ => congrFun (h ()).2 l⟩, le_sat F.cut, funext fun _ => hA, ?_⟩
    rw [Fin.prod_univ_one]; exact polar_eq_zero (congrFun (h ()).2 0) _
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have := FiniteDimensional.proper ℚ_[p] K
  have o := IsUltrametricDist.isClopen_ball (0 : K) 1
  obtain ⟨e, -, idem, val⟩ := exists_idem F.zeros o (Metric.isCompact_of_isClosed_isBounded o.1 Metric.isBounded_ball)
  have val (a : K) : e.1 (a • x) = if ‖a‖ < 1 then 1 else 0 := by simpa [Set.indicator] using val a
  have l1 : L.D.rad (U.π • x) < rr p ρ' 0 := by rw [rad_π hL, hρ]; exact pow_lt_pow_left₀ hi (norm_nonneg _) (NeZero.ne _)
  have l2 : rr p ρ 0 < L.D.rad (U.π⁻¹ • x) := lt_of_pow_lt_pow_left₀ (p ^ U.f) (norm_nonneg _) (by rwa [← rad_π hL, smul_inv_smul₀ U.ne, ← hρ])
  obtain ⟨s, m, h⟩ := inside F.zeros idem ![ρ, ρ'] 0 (Fin.forall_fin_two.2 ⟨l1.trans (lo.trans hi), l1⟩)
    fun a h => rad_mono hL hu U.ne (U.max a (by simpa [val] using h)) x
  obtain ⟨t, m', h'⟩ := outside (e := (1 - e) * (1 - F.e)) F.zeros
    (by convert Ideal.add_mem _ (Ideal.mul_mem_left _ ((1 - F.e) ^ 2) idem) (Ideal.mul_mem_left _ (1 - e) F.idem) using 1; ring)
    ![ρ, ρ'] ((radius_pos₃ ρ 0).trans l2) (L.D.rad_lt _) (by simp [l2, (lo.trans hi).trans l2]) fun a h => rad_mono hL hu (by rintro rfl; have := val 0; simp_all) (by
      have a1 : 1 < ‖a‖ := not_le.1 fun l => by rcases l.lt_or_eq with l | l <;> simp [val, e_val, l] at h
      rw [norm_inv]; exact inv_le_of_inv_le₀ (one_pos.trans a1) (by simpa using U.max a⁻¹ (by simpa using inv_lt_one_of_one_lt₀ a1))) x
  refine ⟨s * t, Submonoid.mul_mem _ ((h 0).2 1) ⟨(h' 0).1, (h' 0).2.trans (h' 1).2.symm⟩, ?_⟩
  convert Ideal.sub_mem _ (Ideal.mul_mem_left _ (t * (F.e - 1)) m) (Ideal.mul_mem_left _ s m') using 1; ring
end ArtinSoluble.C.Rec.Sh
