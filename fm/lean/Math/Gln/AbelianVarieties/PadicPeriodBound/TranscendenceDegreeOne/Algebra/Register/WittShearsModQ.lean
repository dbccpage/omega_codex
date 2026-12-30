import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.IntegralMapsModQ
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.BlocksInterleaving

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open MumfordTateTateForms.AW Lg Vl
open WittVector (teichmuller ghostComponent)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
namespace Lg
section
variable {V R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
theorem unit_nil {π : MvPolynomial V ℤ →+* R} (h : ∀ v, IsNilpotent (π (X v))) {t : Matrix ι ι (MvPolynomial V ℤ)} (e : t.map constantCoeff = 1) : IsUnit (t.map π) := by
  have := DFunLike.congr_fun (ringHom_ext (f := (Ideal.Quotient.mk (nilradical R)).comp π) (g := (Int.castRingHom _).comp constantCoeff) (by simp)
    fun v => by simpa [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] using h v) (t.det - 1)
  rw [RingHom.comp_apply, RingHom.comp_apply, map_sub constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, e, det_one, map_one, sub_self, map_zero] at this
  simpa [isUnit_iff_isUnit_det, RingHom.map_det] using (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)).isUnit_add_one
theorem nil_span {C t N : ℕ} {y : Fin C → R} (h : ∀ i, y i ^ t = 0) {x} (m : x ∈ Ideal.span (Set.range y)) (l : C * t < N) : x ^ N = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  refine pow_eq_zero_of_le (m := Finset.univ.card * t + 1) (by simpa using l) (Ideal.span_le.2 ?_ (Ideal.sum_pow_mem_span_pow _ _ t) : _ ∈ (⊥ : Ideal R))
  rintro _ ⟨i, -, rfl⟩
  simp [mul_pow, pow_succ, h]
end
variable {q : ℕ} [hq : Fact q.Prime] {w C s : ℕ} {Z R : Type} [CommRing R]
abbrev WittShearVariables (Z : Type) (w C : ℕ) := (Z × Option (Fin C)) × Fin w ⊕ Fin C
variable (q w s) in
def wv (y : Z × Option (Fin C)) : WittVector q (MvPolynomial (WittShearVariables Z w C) ℤ) := .mk q fun i => if h : s ≤ i ∧ i < w then X (.inl (y, ⟨i, h.2⟩)) else 0
variable (q w C) in
def un (s : Z → ℕ) (z : Z) : WittVector q (MvPolynomial (WittShearVariables Z w C) ℤ) := wv q w (s z) (z, none) + ∑ i, wv q w 0 (z, some i) * teichmuller q (X (.inr i))
theorem wittVar_map_sub_mem_verschiebungIdeal {φ : MvPolynomial (WittShearVariables Z w C) ℤ →+* R} {y} {t : WittVector q R} (m : t ∈ VI q R s) (h : ∀ i, φ (X (.inl (y, i))) = t.coeff i) :
    WittVector.map φ (wv q w s y) - t ∈ VI q R w := sub_mem_verschiebungIdeal_iff.2 fun i l => by
  rw [WittVector.map_coeff, wv, WittVector.coeff_mk]
  split_ifs with a
  exacts [h _, (map_zero _).trans (mem_verschiebungIdeal_iff.1 m i (by omega)).symm]
theorem universalWitt_spec {s : Z → ℕ} {u : Z → WittVector q R} {ε : Fin C → R} (h : ∀ z, u z ∈ VI q R (s z) ⊔ .span (Set.range fun i => teichmuller q (ε i))) :
    ∃ φ : MvPolynomial (WittShearVariables Z w C) ℤ →+* R, (∀ i, φ (X (.inr i)) = ε i) ∧ ∀ z, WittVector.map φ (un q w C s z) - u z ∈ VI q R w := by
  choose a ha y hy e using fun z => Submodule.mem_sup.1 (h z)
  choose x hx using fun z => Ideal.mem_span_range_iff_exists_fun.1 (hy z)
  refine ⟨eval₂Hom (Int.castRingHom _) (Sum.elim (fun y => (y.1.2.elim (a y.1.1) (x y.1.1)).coeff y.2) ε), fun i => eval₂Hom_X' _ _ _, fun z => ?_⟩
  rw [← e, ← hx, un, map_add, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine add_mem (wittVar_map_sub_mem_verschiebungIdeal (ha z) fun i => eval₂Hom_X' _ _ _) (sum_mem fun i _ => ?_)
  rw [map_mul, WittVector.map_teichmuller, eval₂Hom_X', Sum.elim_inr, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (wittVar_map_sub_mem_verschiebungIdeal (mem_verschiebungIdeal_iff.2 (by simp)) fun i => eval₂Hom_X' _ _ _)
theorem wittVar_map_constantCoeff (y : Z × Option (Fin C)) : WittVector.map constantCoeff (wv q w s y) = 0 := WittVector.ext fun i => by
  rw [WittVector.map_coeff, wv, WittVector.coeff_mk]; split_ifs <;> simp
theorem universalWitt_map_constantCoeff (s : Z → ℕ) (z) : WittVector.map constantCoeff (un q w C s z) = 0 := by
  simp only [un, map_add, map_sum, map_mul, wittVar_map_constantCoeff, zero_mul, Finset.sum_const_zero, add_zero]
theorem ghostComponent_wittVar_eq_zero (y : Z × Option (Fin C)) {r} (l : r < s) : ghostComponent r (wv q w s y) = 0 :=
  (gh_congr (sub_mem_verschiebungIdeal_iff.2 fun i l => (dif_neg (by omega)).trans (WittVector.zero_coeff _ _ _).symm) l).trans (map_zero _)
theorem universalWitt_filtered_degree (s : Z → ℕ) (z) : FD q w (weightedDegreeSubgroup ℤ 1) 2 (un q w C s z) := by
  have f := isFiltration_weightedDegreeSubgroup (R := ℤ) (1 : WittShearVariables Z w C → ℕ)
  have p : ∀ y i, X y ∈ weightedDegreeSubgroup ℤ (1 : WittShearVariables Z w C → ℕ) (1 * q ^ i) := fun y i => f.1 (by simpa using Nat.one_le_pow _ _ hq.out.pos) (X_mem_weightedDegreeSubgroup _ y)
  have a : ∀ s (y : Z × Option (Fin C)), FD q w (weightedDegreeSubgroup ℤ 1) 1 (wv q w s y) := fun s y i _ => by
    rw [wv, WittVector.coeff_mk]; split_ifs; exacts [p _ _, zero_mem _]
  refine FD.add f (FD.mono f one_le_two (a _ _)) (FD.sum f _ fun i _ => FD.mul f (a _ _) (δ' := 1) fun r _ => ?_)
  rcases r.eq_zero_or_pos with rfl | l
  · exact p _ _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ l]; exact zero_mem _
variable {L N : Type} [Fintype L] [DecidableEq L] {R' : Type} [CommRing R']
abbrev Zz (L N : Type) := L × (L ⊕ N)
def mkA (u : Zz L N → R) : Aff L N R := ⟨1 + of fun y y' => u (y, .inl y'), of fun y t => u (y, .inr t)⟩
theorem mkAffine_map (f : R →+* R') (u : Zz L N → R) : Aff.map f (mkA u) = mkA fun z => f (u z) :=
  Aff.ext (Matrix.ext fun _ _ => by simp [Aff.map, mkA, one_apply, apply_ite f]) rfl
theorem mkA_zero : mkA (fun _ : Zz L N => (0 : R)) = 1 := Aff.ext (add_zero _) rfl
theorem isUnit_det_mkAffine {V : Type} {π : MvPolynomial V ℤ →+* R} (h : ∀ v, IsNilpotent (π (X v))) {u : Zz L N → MvPolynomial V ℤ} (e : ∀ z, constantCoeff (u z) = 0) :
    IsUnit (mkA fun z => π (u z)).a.det := by
  rw [← mkAffine_map, ← isUnit_iff_isUnit_det]
  have := mkAffine_map constantCoeff u
  simp only [e, mkA_zero] at this
  exact unit_nil (t := (mkA u).a) h (congrArg Aff.a this)
theorem mkAffine_factor (u : Zz L N → R) {u₁ : Zz L N → R} (h : IsUnit (mkA u₁).a.det) : ∃ g : Aff L N R, mkA u = mkA u₁ * g ∧
    ∀ I : Ideal R, (∀ z, u z - u₁ z ∈ I) → ∀ y z, fromCols (g.a - 1) g.b y z ∈ I := by
  refine ⟨⟨1 + (mkA u₁).a⁻¹ * ((mkA u).a - (mkA u₁).a), (mkA u₁).a⁻¹ * ((mkA u).b - (mkA u₁).b)⟩, Aff.ext (by simp [Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ h])
    (by simp [mul_nonsing_inv_cancel_left _ _ h]), fun I m y z => ?_⟩
  rw [add_sub_cancel_left]
  cases z <;> exact sum_mem fun y' _ => Ideal.mul_mem_left _ _ (by simpa [mkA] using m _)
theorem num_lt {C t p e Q D : ℕ} (a : p ≤ e * Q) (b : (C * e + 1) * (t + 1) ≤ D) (c : 0 < Q) : C * ((t + 1) * p) < Q * D := by
  nlinarith [Nat.mul_le_mul_left (C * (t + 1)) a, Nat.mul_le_mul_left Q b, mul_pos c t.succ_pos]
theorem mkAffine_linear_sub (u : Zz L N → R) (h : Aff L N R) (y z) : (mkA u).a y z - h.a y z = u (y, .inl z) - fromCols (h.a - 1) h.b y (.inl z) := by simp [mkA]; ring
theorem mkAffine_translation_sub (u : Zz L N → R) (h : Aff L N R) (y z) : (mkA u).b y z - h.b y z = u (y, .inr z) - fromCols (h.a - 1) h.b y (.inr z) := rfl
end Lg
open TranscendenceDegreeOne.E.Lg
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {σ : Type} [Fintype σ] {f : ℕ → σ → NameSampleSpace → ℤ} {ρ : ∀ j, σ → c.LevelRowIndex j} {d : σ → ℕ}
def Dep {L N : Type} (i d : σ → ℕ) (ρ : σ → L) (f : σ → NameSampleSpace → ℤ) (w : ℕ) (z : Zz L N) (s : ℕ) : Prop :=
  ∀ r < w, ∀ α : Act i d r, z.1 = ρ α.1 → r < s ∨ ∃ γ : Act i d r, z.2 = .inl (ρ γ.1) ∧ f γ.1 = 0
omit [Fintype σ] in
theorem Alw.dep {𝔞 : Type} [CommRing 𝔞] {j N} {ρ : σ → c.LevelRowIndex j} {f} {h : c.LevelAffineMap j (Wt v j 𝔞)} (a : Alw v N d ρ f h) (r : ρ.Injective) (u : ∀ α, d α ≤ 2 * k) :
    ∃ i : σ → Fin (2 * k + 1), (∀ α, i α + d α ≤ 2 * k) ∧ ∀ z : Zz (c.LevelRowIndex j) (c.Co j), ∃ s, fromCols (h.a - 1) h.b z.1 z.2 ∈ VI _ _ s ⊔ N ∧ Dep (i ·) d ρ f (2 * k) z s := by
  have o : ∀ {i} {z : Zz (c.LevelRowIndex j) (c.Co j)} {t : Wt v j 𝔞}, t = 0 → ∃ s, t ∈ VI _ _ s ⊔ N ∧ Dep i d ρ f (2 * k) z s := fun e => ⟨2 * k, e ▸ zero_mem _, fun _ l _ _ => .inl l⟩
  rcases a with a | ⟨α, y, s, t, t', rfl, a', a⟩
  · refine ⟨0, by simpa using u, fun ⟨z, z'⟩ => (Classical.em (∃ α, ρ α = z)).elim (fun ⟨α, e⟩ => o ?_) fun e => ⟨0, by simp [verschiebungIdeal_zero], fun _ _ α e' => (e ⟨_, e'.symm⟩).elim⟩⟩
    cases z' <;> simp [← e, a α, one_apply, Pi.single_apply, eq_comm]
  have o' : ∀ {i : σ → ℕ} {z : c.LevelRowIndex j ⊕ c.Co j}, i α = 0 → Dep i d ρ f (2 * k) (ρ α, z) (d α) := fun e _ _ γ e' => .inl (by have := γ.2.2; rw [← r e'] at this; omega)
  have g : ∀ i : σ → ℕ, i α = 0 → (∃ s, t ∈ VI _ _ s ⊔ N ∧ Dep (N := c.Co j) i d ρ f (2 * k) (ρ α, .inl y) s) → ∀ z : Zz (c.LevelRowIndex j) (c.Co j), ∃ s',
      fromCols (1 + single (ρ α) y t - 1) (single (ρ α) s t') z.1 z.2 ∈ VI _ _ s' ⊔ N ∧ Dep i d ρ f (2 * k) z s' := by
    rintro i e p ⟨z, z' | z'⟩
    · by_cases e' : ρ α = z ∧ y = z'
      · obtain ⟨rfl, rfl⟩ := e'; simpa using p
      · exact o (by simp [single, e'])
    · by_cases e' : ρ α = z ∧ s = z'
      · obtain ⟨rfl, rfl⟩ := e'; exact ⟨_, by simpa using a', o' e⟩
      · exact o (by simp [single, e'])
  rcases a with a | ⟨γ, rfl, z, a⟩
  · exact ⟨0, by simpa using u, g _ rfl ⟨_, a, o' rfl⟩⟩
  have := u α
  have e : (if α = γ then d α - d γ else 0) = 0 := by split_ifs with e <;> simp [e]
  refine ⟨fun β => ⟨if β = γ then d α - d γ else 0, by split_ifs <;> omega⟩, fun β => ?_, g _ e ⟨_, a, fun s _ β e' => (lt_or_ge s _).imp_right fun l => ⟨⟨γ, ?_⟩, rfl, z⟩⟩⟩
  · have := u β
    dsimp only; split_ifs with e
    · subst e; omega
    · omega
  · have := β.2.2
    simp only [← r e', e, if_true] at this ⊢; omega
variable (v) in
def eu (C j : ℕ) : WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C → ℕ := Sum.elim (fun _ => 2 * c.wt (fun j => (v j).p.1) j) fun _ => C * pw v (2 * k - 1) j
variable (v) in
abbrev tu (C : ℕ) (s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ) (j : ℕ) := tauM v j (mkA (un (v j).p.1 (2 * k) C (s j)))
theorem degreeOf_universalTau_le {C s j} (y z u) : (tu v C s j y z).degreeOf u ≤ 2 * c.wt (fun j => (v j).p.1) j := by
  have f := isFiltration_weightedDegreeSubgroup (R := ℤ) (1 : WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C → ℕ)
  have o : ∀ (P : Prop) [Decidable P], FD (v j).p.1 (2 * k) (weightedDegreeSubgroup ℤ (1 : WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C → ℕ)) 0 (if P then 1 else 0) := fun P _ => by
    have := FD.int (q := (v j).p.1) (w := 2 * k) f (if P then 1 else 0)
    rwa [Int.cast_ite, Int.cast_one, Int.cast_zero] at this
  refine (degreeOf_le_totalDegree _ _).trans ((weightedTotalDegree_one _).ge.trans ((mem_weightedDegreeSubgroup.1 (tau_fil _ _ _ 2 f (fun y z => ?_) (fun y => universalWitt_filtered_degree _ _) _ _)).trans
    (Nat.mul_le_mul_left _ z.wt_le)))
  exact FD.mul f (FD.add f (FD.mono f (Nat.zero_le _) (o _)) (universalWitt_filtered_degree _ _)) (o _)
theorem universalTau_spec {𝔞 : Type} [CommRing 𝔞] {C j} {ε : Fin C → 𝔞} {h : c.LevelAffineMap j (Wt v j 𝔞)} {s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ}
    (w : ∀ z, fromCols (h.a - 1) h.b z.1 z.2 ∈ VI _ _ (s j z) ⊔ .span (Set.range fun i => teichmuller _ (ε i))) :
    ∃ φ : MvPolynomial (WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C) ℤ →+* 𝔞, tauM v j h = (tu v C s j).map φ ∧ ∀ i, φ (X (.inr i)) = ε i := by
  obtain ⟨φ, a, e⟩ := universalWitt_spec (w := 2 * k) (s := s j) (u := fun z => fromCols (h.a - 1) h.b z.1 z.2) w
  refine ⟨φ, .trans (tauM_congr v j (fun y z => ?_) fun y z => ?_).symm ((tauM_map v j φ _).trans (congrArg _ (mkAffine_map _ _))).symm, a⟩
  · rw [mkAffine_linear_sub]; exact e (y, .inl z)
  · rw [mkAffine_translation_sub]; exact e (y, .inr z)
theorem card_wittVariables_small (C : ℕ) : IsSmallAgainst c.UU (fun j => card (WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C)) c.τ :=
  (((c.J_τ' 2).const (card ℛ * (card ℛ + card 𝒞) * (C + 1) * (2 * k))).add ((c.J_τ' 0).const C)).mono (.of_forall fun j => le_of_eq (by simp; ring)) (.of_forall fun _ => le_rfl)
variable (κ : c.Kit) (i : c.WindowInRange v) (al : Alg v) (af : c.AllK fun v _ _ r e f => AffS v r e f)
  (G : ∀ (e : c.Fm σ) f, c.Sm' e f → Ind (c := c) (fun j => (v j).p) e → GhS v e f) (r : ∀ᶠ j in c.UU, (ρ j).Injective) (a : c.Adm f)
include i af in
theorem turn₀ {s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ} {t : σ → ℕ} (h : ∀ᶠ j in c.UU, ∀ z, Dep t d (ρ j) (f j) (2 * k) z (s j z))
    (sm : c.Sm' (c.sg ρ) fun j α ω => md v j (f j α ω)) (o : c.CommutativeCoefficients₂ c.K.K) (u u₁ : ∀ j, ℕ → Zz (c.LevelRowIndex j) (c.Co j) → o.𝔞 j) {r} (l : r < 2 * k) (I : ∀ j, Ideal (o.𝔞 j))
    (un : ∀ j r, IsUnit (mkA (u₁ j r)).a.det) (z₀ : ∀ j z, r < s j z → u₁ j r z = 0) (m : ∀ j z, u j r z - u₁ j r z ∈ I j)
    (nl : ∀ᶠ j in c.UU, ∀ x ∈ I j, x ^ (c.Q j ^ (2 * k - 1 - r) * c.D₁ j) = 0) (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j fun r => mkA (u j r))) :
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j fun r => mkA (u j r))
      (c.K.S.cp 1 (hon v r (σ := Act t d r) (fun j α => c.sg ρ j α.1) fun j α ω => md v j (f j α.1 ω))) =
      c.K.S.cp 1 (hon v r (σ := Act t d r) (fun j α => c.sg ρ j α.1) fun j α ω => md v j (f j α.1 ω)) := by
  choose g₂ e₂ m₂ using fun j r => mkAffine_factor (u j r) (un j r)
  have e : (o.on (M := WindowMonomialIndex v) fun j => affM v j fun r => mkA (u j r)) = fun j =>
      o.on (M := WindowMonomialIndex v) (fun j => affM v j (g₂ j)) j * o.on (M := WindowMonomialIndex v) (fun j => affM v j fun r => mkA (u₁ j r)) j := funext fun j =>
    (congrArg (thr (o.r j)) ((congrArg (affM v j) (funext (e₂ j))).trans (affM_mul v j (fun r => mkA (u₁ j r)) (g₂ j)))).trans (blockSubst_mul _ _ _)
  rw [e] at q ⊢
  obtain ⟨q₂, q₁⟩ := IsQuasiIsomorphism₂.of_mul (ι := (WindowMonomialIndex v).mul o.ν) (κ := (WindowMonomialIndex v).mul o.ν) (μ := (WindowMonomialIndex v).mul o.ν) q (.refl _)
  have af := af v i _ r l _ _ (sm.sub fun α => t α ≤ r ∧ r < t α + d α)
  refine (c.K.S.op_mul _ _ q₂ q₁ _).trans ((congrArg _ (af.span o _ q₁ ((h.and eventually_abs_rowForm_le_pow).mono fun j h α => ⟨h.2 _ _, ?_, ?_⟩))).trans
    (af.aff o g₂ 0 _ _ (sm.sub _) q₂ (nl.mono fun j nl α => ⟨funext fun _ => by simp [lin], fun y => nl _ ?_⟩)))
  · rw [single_vecMul_eq_row₂]
    exact funext fun y => z₀ j _ ((h.1 (_, .inr y) r l α rfl).resolve_right fun ⟨_, e, _⟩ => Sum.inr_ne_inl e)
  · rw [single_vecMul_eq_row₂, pi_eq_sum_univ' (((mkA (u₁ j r)).a - 1) (ρ j α))]
    refine sum_mem fun y _ => (h.1 (_, .inl y) r l α rfl).elim (fun e => by simp [mkA, z₀ j _ e]) fun ⟨γ, e, z⟩ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, funext fun _ => by simp [z], funext fun y' => by simp [sg, Pi.single_apply, Sum.inl.inj e]⟩)
  · rw [single_vecMul_eq_row₂]
    convert m₂ j r _ (m j) (ρ j α) y using 1
    cases y <;> simp [sg, one_apply, Pi.single_apply, eq_comm]
include κ i af in
theorem turn {C : ℕ} {s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ} {t : σ → ℕ} (h : ∀ᶠ j in c.UU, ∀ z, Dep t d (ρ j) (f j) (2 * k) z (s j z))
    (sm : c.Sm' (c.sg ρ) fun j α ω => md v j (f j α ω)) (o : c.CommutativeCoefficients₂ fun _ => ℤ) (π : ∀ j, MvPolynomial (WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C) ℤ →+* o.𝔞 j)
    (nl : ∀ j y, IsNilpotent (π j (X y))) (nl' : ∀ j i, π j (X (.inr i)) ^ ((c.τ j + 1) * pw v (2 * k - 1) j) = 0)
    (q' : IsQuasiIsomorphism₂ ((o.cast c.K.K).on (M := WindowMonomialIndex v) fun j => affM v j (gh v (Aff.map (WittVector.map (π j)) (mkA (un _ (2 * k) C (s j))))))) {r} (l : r < 2 * k) :
    c.K.S.op ((o.cast c.K.K).on (M := WindowMonomialIndex v) fun j => affM v j (gh v (Aff.map (WittVector.map (π j)) (mkA (un _ (2 * k) C (s j))))))
      (c.K.S.cp 1 (hon v r (σ := Act t d r) (fun j α => c.sg ρ j α.1) fun j α ω => md v j (f j α.1 ω))) =
      c.K.S.cp 1 (hon v r (σ := Act t d r) (fun j α => c.sg ρ j α.1) fun j α ω => md v j (f j α.1 ω)) := by
  have e : ∀ j, gh v (Aff.map (WittVector.map (π j)) (mkA (un (v j).p.1 (2 * k) C (s j)))) = fun r => mkA fun z => π j (ghostComponent r (un (v j).p.1 (2 * k) C (s j) z)) :=
    fun j => funext fun r => by simp only [gh, mkAffine_map, gh_map]
  simp only [e] at q' ⊢
  refine turn₀ i af h sm (o.cast c.K.K) _ (fun j r z => π j (ghostComponent r (wv (v j).p.1 (2 * k) (s j z) (z, none)))) l
    (fun j => .span (Set.range fun i => π j (X (.inr i)) ^ pw v r j)) (fun j r => isUnit_det_mkAffine (nl j) fun z => by rw [← gh_map, wittVar_map_constantCoeff, map_zero])
    (fun j z e => by rw [ghostComponent_wittVar_eq_zero _ e, map_zero]) (fun j z => ?_) ?_ q'
  · simp only [un, map_add, add_sub_cancel_left, map_sum, map_mul, WittVector.ghostComponent_teichmuller, map_pow]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  filter_upwards [i.eventually_windowPower_bounds₂ (2 * k - 1 - r), IsSmallAgainst.pow c.τ_top (show 1 < c.C by have := κ.C_le; omega) (C * 2 ^ (2 * k - 1 - r) + 1),
    c.Q_top.eventually_gt_atTop 0] with j z z' p x m
  refine nil_span (t := (c.τ j + 1) * pw v (2 * k - 1 - r) j) (fun i => ?_) m (num_lt z.2.1 (by rwa [pow_one] at z') (pow_pos p _))
  rw [← pow_mul, ← nl' j i, mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
include κ i al af G r a
theorem uni (C : ℕ) {s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ} {t : σ → ℕ} (u : ∀ α, t α + d α ≤ 2 * k) (h : ∀ᶠ j in c.UU, ∀ z, Dep t d (ρ j) (f j) (2 * k) z (s j z)) :
    Uni (c.pl v).S (ι := WindowMonomialIndex v) (eu v C) (tu v C s) (nz v d (c.sg ρ) f) := by
  let N : ∀ j, WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C → ℕ := fun j y => (c.τ j + 1) * y.elim (fun _ => c.wt (fun j => (v j).p.1) j + 1) fun _ => pw v (2 * k - 1) j
  have p : ∀ j y, 0 < N j y := fun j y => mul_pos (Nat.succ_pos _) (by cases y; exacts [Nat.succ_pos _, pow_pos (v j).p.2.pos _])
  let o : c.CommutativeCoefficients₂ fun _ => ℤ :=
    { 𝔞 := fun j => _ ⧸ RingHom.ker (JetModuleSystems.Vl.J ℤ (N j)).toRingHom, r := fun j => RingHom.kerLift _
      ν := { ι := fun j => ExponentBox₅ (N j), ne := fun j => ⟨fun y => ⟨0, p j y⟩⟩, small := ⟨(2 * k + 3 : ℕ) * 2, by
        filter_upwards [(card_wittVariables_small C).lt, i.wt, i.eventually_windowPower_bounds₂ (2 * k - 1), (c.τ_Q 1).lt, c.eventually_logScale_le₂, c.H₀_ge, c.Q_top.eventually_ge_atTop 2, c.Q₀_le] with j a w z y₀ g e q q₀
        rw [card_pi, Nat.cast_prod, Real.log_prod fun y _ => Nat.cast_ne_zero.2 (by simpa using (p j y).ne')]
        refine (Finset.sum_le_card_nsmul _ _ ((2 * k + 3 : ℕ) * c.lg j) fun y _ => ?_).trans ?_
        · rw [lg, ← Real.log_pow, Fintype.card_fin]
          refine Real.log_le_log (Nat.cast_pos.2 (p j y)) ?_
          have z : pw v (2 * k - 1) j ≤ c.Q j ^ (2 * k) := z.2.2.trans_eq (by have := c.pos; congr; omega)
          have : N j y ≤ c.Q j * c.Q j ^ (2 * k + 2) := Nat.mul_le_mul (by rwa [pow_one] at y₀) (by
            cases y
            · exact (w.2.trans_le (Nat.mul_le_mul z ((Nat.div_le_self _ _).trans q₀))).trans_lt (Nat.pow_lt_pow_right (m := 2 * k + 1) q (by first | omega | (have := c.lam_ge; omega)))
            · exact z.trans (Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega))))
          exact_mod_cast this.trans_eq (by ring)
        · refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
          rw [nsmul_eq_mul, Finset.card_univ]
          exact (mul_le_mul (Nat.cast_le.2 a.le) (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)⟩ } }
  let π : ∀ j, MvPolynomial _ ℤ →+* o.𝔞 j := fun j => Ideal.Quotient.mk _
  have nl : ∀ j y, π j (X y) ^ N j y = 0 := fun j y => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Matrix.ext fun a b => by
    change (X y ^ N j y * monomial (mon b) (1 : ℤ)).coeff (mon a) = 0
    rw [X_pow_eq_monomial, monomial_mul, coeff_monomial, if_neg fun e => ?_]
    have := DFunLike.congr_fun e y
    have := (a y).2
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, mon_apply] at *
    omega))
  have q : IsQuasiIsomorphism₂ ((o.cast (c.pl v).K).on (M := WindowMonomialIndex v) fun j => tauM v j (Aff.map (WittVector.map (π j)) (mkA (un _ (2 * k) C (s j))))) :=
    .unit (.of_forall fun j => isUnit_blockSubst _ ((congrArg IsUnit (tauM_map v j (π j) _)).mp (unit_nil (fun y => ⟨_, nl j y⟩) (by
      rw [tauM_map, mkAffine_map]; simp only [universalWitt_map_constantCoeff]; rw [mkA_zero, tauM_one]))))
  refine ⟨N, o.ν, fun _ => .refl _, _, squeeze_zero' (.of_forall fun j => by positivity) (c.τ_pos.mono fun j z => ?_) ((card_wittVariables_small C).const (C + 2)).lim,
    .of_forall fun j y z => by simp only [CommutativeCoefficients₂.on, ← tauM_map]; rfl, q, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (((C + 2 : ℕ) : ℝ) / c.τ j) fun y _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, Nat.cast_mul]; ring)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (p j y)) (Nat.cast_pos.2 z)]
    norm_cast
    cases y <;> simp only [eu, N, Sum.elim_inl, Sum.elim_inr]
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 2 C) (Nat.le_succ _)) (Nat.le_succ _)).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right C 2) le_rfl) (Nat.le_succ _)).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have sm := small_rowForm_mod i a r
  rw [eq_reduce_mod_of_admissible i a]
  exact lift al (G _ _ sm (independent_rowForm r)) (G _ _ sm (independent_rowForm r)) u o _ q fun q' r l => turn κ i af h sm o π (fun j y => ⟨_, nl j y⟩) (fun j i => nl j (.inr i)) q' l
theorem core (u : ∀ α, d α ≤ 2 * k) {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {C} (ε : ∀ j, Fin C → 𝔞 j) {h : ∀ j, c.LevelAffineMap j (Wt v j (𝔞 j))}
    (w : ∀ᶠ j in c.UU, Alw v (.span (Set.range fun i => teichmuller _ (ε j i))) d (ρ j) (f j) (h j)) : ∃ (s : ∀ j, Zz (c.LevelRowIndex j) (c.Co j) → ℕ) (φ : ∀ j, MvPolynomial (WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C) ℤ →+* 𝔞 j),
    Uni (c.pl v).S (ι := WindowMonomialIndex v) (eu v C) (tu v C s) (nz v d (c.sg ρ) f) ∧ ∀ᶠ j in c.UU, tauM v j (h j) = (tu v C s j).map (φ j) ∧ ∀ i, φ j (X (.inr i)) = ε j i := by
  obtain ⟨t, w⟩ := Ultrafilter.eventually_exists_iff.1 ((w.and r).mono fun j w => w.1.dep w.2 u)
  have ch : ∀ {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop}, (∀ᶠ j in c.UU, ∃ y, r j y) → ∃ f : ∀ j, P j, ∀ᶠ j in c.UU, r j (f j) :=
    fun {_ _ r} h => ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
  obtain ⟨_, u', -⟩ := w.exists
  obtain ⟨s, w'⟩ := ch (w.mono fun j w => skolem.1 w.2)
  haveI : ∀ j, Nonempty (MvPolynomial (WittShearVariables (Zz (c.LevelRowIndex j) (c.Co j)) (2 * k) C) ℤ →+* 𝔞 j) := fun j => ⟨(Int.castRingHom _).comp constantCoeff⟩
  obtain ⟨φ, e⟩ := ch (w'.mono fun j w => universalTau_spec (s := s) fun z => (w z).1)
  exact ⟨s, φ, uni κ i al af G r a C (t := (t ·)) u' (w'.mono fun j w z => (w z).2), e⟩
end Rc
open Rc
theorem rqStmt (S : SpecStmt) (al : PartsDef26) (H : PartsDef29) (af : PartsDef25) (G : PartsDef28) : RQStmt := fun {k _ _ _ _ _ _ _ _} c κ =>
  ((G c κ).and most_in).mono fun v ⟨G, i⟩ σ _ ρ f r a =>
  { qi := (al c κ v i).jetq
    hat := by
      obtain ⟨E, -, h⟩ := H c κ v i σ (fun j => (v j).p) (2 * k) 0 true (fun j α y => c.sg ρ j α y.1 * pw v y.2 j) f (fun _ => ∅) a.ad
        (r.mono fun j r => .of_comp (LinearMap.funLeft _ _ fun y => (y, ⟨0, by have := c.pos; omega⟩)) (by
          convert linearIndependent_pi_single_intCast (R := ZMod (v j).p.1) r using 2; ext; simp [sg])) (by
        filter_upwards [i.eventually_windowPower_bounds₂ (2 * k), i.bd, c.Q_top.eventually_gt_atTop 0] with j z z' p
        exact ⟨z.2.2.trans ((Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega))).trans (Nat.le_mul_of_pos_left _ two_pos)), z'.1.1, by simp⟩)
      refine h.of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Set.ncard_le_ncard fun s z z' => z ⟨E j s, ?_⟩)⟩)
      convert z' using 3
      ext ω
      simp only [form, gf, Rc.node, MumfordTateTateForms.AW.node, Fintype.sum_prod_type (f := fun y : c.LevelEntryIndex j × Fin (2 * k) => _), Finset.mul_sum, Finset.sum_mul, if_true, Nat.cast_pow]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    ghost := fun t d u s => (G σ _ _ s.sm' (independent_rowForm r)).run t d u
    int := fun d g u h _ => act_integral_affine_mod_q i (al c κ v i) (af c κ) (G σ) r a u g h
    ws := fun d o C ε h u q w => by
      obtain ⟨s, φ, U, e⟩ := core κ i (al c κ v i) (af c κ) (G σ) r a u ε (w.mono fun _ w => w.2)
      have z := IsNearMatrix.of_eq (θ := o.on (M := WindowMonomialIndex v) fun j => tauM v j (h j)) (θ' := fun j => atZ ((o.r j).comp (φ j)) (tu v C s j)) (e.mono fun j e => congrArg _ e.1)
      rw [← (c.pl v).S.op_nr _ _ q z]
      exact S _ _ _ _ _ U ((e.and w).mono fun j ⟨e, w⟩ y => y.rec (fun _ => .inl fun _ _ => degreeOf_universalTau_le _ _ _) fun y => .inr (by
        rw [RingHom.comp_apply, e.2, ← map_pow]; exact (congrArg _ (w.1 y)).trans (map_zero _))) (q.nr z) }

end TranscendenceDegreeOne.E
