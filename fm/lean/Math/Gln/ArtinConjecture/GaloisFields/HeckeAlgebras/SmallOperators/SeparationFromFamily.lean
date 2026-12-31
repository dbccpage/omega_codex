import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.CountabilityStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LaurentPolynomials

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.sm2_L3
open ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas ArtinGalois.SatakeMultiplicativity ArtinGalois.SatakeNonzeroParameters NumberField
open scoped Classical

theorem enum {α : Type*} {N : ℕ} (P : Multiset α) (h : P.card = N) :
    ∃ f : Fin N → α, Finset.univ.val.map f = P := by
  subst h
  refine ⟨fun k => P.toList.get (Fin.cast (Multiset.length_toList P).symm k), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList P]
  refine congrArg _ (List.ext_getElem (by simp) ?_)
  intro n h1 h2
  simp

theorem perm_of_map_eq {α : Type*} {N : ℕ} (f y : Fin N → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map y) : ∃ σ : Equiv.Perm (Fin N), f = y ∘ σ := by
  have hc : ∀ v, Fintype.card {k // f k = v} = Fintype.card {k // y k = v} := by
    intro v
    have := congrArg (Multiset.count v) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun v => Fintype.equivOfCardEq (hc v),
    funext fun k => (Equiv.ofFiberEquiv_map _ k).symm⟩

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def qn (w : RamanujanSelberg.Pl K) : ℕ := Ideal.absNorm w.asIdeal
theorem q_cast (w : RamanujanSelberg.Pl K) : ((RamanujanSelberg.q w : ℝ) : ℂ) = (qn w : ℂ) := by simp [RamanujanSelberg.q, qn]
theorem one_lt_residueCard₃ (w : RamanujanSelberg.Pl K) : 1 < qn w := by
  have h1 : qn w ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : qn w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  omega

theorem par_spec {z : Pt K} {T : Finset (RamanujanSelberg.Pl K)} (hz : HasNonzeroParametersOn N T z) {w : RamanujanSelberg.Pl K} (hw : w ∈ T) :
    (Finset.univ.val.map fun k : Fin N => par z w k) = z w ∧ ∀ k : Fin N, par z w k ≠ 0 := by
  obtain ⟨hc, h0⟩ := hz w hw
  have hl : (z w).toList.length = N := by rw [Multiset.length_toList, hc]
  have hp : ∀ k : Fin N, par z w k = (z w).toList.get (Fin.cast hl.symm k) := fun k => by
    rw [par, List.getD_eq_getElem _ _ (show (k : ℕ) < (z w).toList.length by rw [hl]; exact k.2)]; rfl
  refine ⟨?_, fun k h => h0 ?_⟩
  · rw [Fin.univ_val_map]
    conv_rhs => rw [← Multiset.coe_toList (z w)]
    refine congrArg _ (List.ext_getElem (by simp [hl]) ?_)
    intro n h1 h2
    simp only [List.getElem_ofFn, hp]
    simp
  · rw [← h, hp k, ← Multiset.mem_toList]
    exact List.get_mem _ _

theorem far_pull {d m : ℕ} (f : Fin m → Fin d) (c : Fin m → ℂ) (hc : ∀ k, c k ≠ 0)
    {Z0 : Set (Fin m → ℂ)} {x : Fin d → ℂ} (hx : ∀ i, x i ≠ 0)
    (h : Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev Z0 (fun k => c k * x (f k)))
    {Z : Set (Fin d → ℂ)} (hZ : ∀ z ∈ Z, (∀ i, z i ≠ 0) ∧ (fun k => c k * z (f k)) ∈ Z0) :
    Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev Z x := by
  intro A
  obtain ⟨C, hC⟩ := pull f c hc
  obtain ⟨p, p1, p2⟩ := h (max A 0 * C)
  obtain ⟨r, r1, r2⟩ := hC p
  refine ⟨r, (r2 x hx).trans p1, fun z hz => ?_⟩
  obtain ⟨z1, z2⟩ := hZ z hz
  rw [r2 z z1]
  refine (p2 _ z2).trans_le (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_max_left A 0) (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast r1) (le_max_right A 0)

theorem far_empty (hCC : HeckeLaurentNormComparisonCostNonzero) (V : Set (RamanujanSelberg.Pl K)) (x : Pt K) :
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) (∅ : Set (Pt K)) x := by
  intro A
  have : IsEmpty ((∅ : Finset (RamanujanSelberg.Pl K)) × Fin N) := ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  let e : Fin 0 ≃ ((∅ : Finset (RamanujanSelberg.Pl K)) × Fin N) := Equiv.equivOfIsEmpty _ _
  obtain ⟨C, hC⟩ := hCC K N ∅ 0 e
  obtain ⟨h, h1, -, h3⟩ := hC (Finsupp.single 0 1)
    (fun σ z => congrArg _ (funext fun k => k.elim0))
  refine ⟨⟨h, fun w hw => by simp [h1] at hw⟩, ?_, fun z hz => hz.elim⟩
  show h.ev x = 1
  rw [h3 x (fun w hw => by simp at hw)]
  simp [MvLaurentPolynomial₂.ev]

def Fam (T : Finset (RamanujanSelberg.Pl K)) {r : ℕ} (g : T → Fin N → Fin r) (β : T → Fin N → ℂ) (R : ℝ) : Set (Pt K) :=
  {z | HasNonzeroParametersOn N T z ∧ ∃ s : Fin r → ℂ, (∀ i, ‖s i‖ ≤ R) ∧
    ∀ w : T, z w.1 = Finset.univ.val.map fun k => β w k * (qn w.1 : ℂ) ^ (-s (g w k))}

def placewiseCoordinatePerm {T : Finset (RamanujanSelberg.Pl K)} {d : ℕ} (e : Fin d ≃ (T × Fin N)) (σ : T → Equiv.Perm (Fin N)) : Equiv.Perm (Fin d) where
  toFun k := e.symm ((e k).1, σ (e k).1 (e k).2)
  invFun k := e.symm ((e k).1, (σ (e k).1).symm (e k).2)
  left_inv k := by simp
  right_inv k := by simp

theorem placewiseCoordinatePerm_mul {T : Finset (RamanujanSelberg.Pl K)} {d : ℕ} (e : Fin d ≃ (T × Fin N)) (σ τ : T → Equiv.Perm (Fin N)) :
    placewiseCoordinatePerm e (σ * τ) = placewiseCoordinatePerm e σ * placewiseCoordinatePerm e τ := by
  ext k; simp [placewiseCoordinatePerm]

theorem far_fam (hL2 : L2) (hU : FarUnionLaurentTorus) (hCC : HeckeLaurentNormComparisonCostNonzero) {V : Set (RamanujanSelberg.Pl K)} {T : Finset (RamanujanSelberg.Pl K)}
    (hTV : ∀ w ∈ T, w ∈ V) {r : ℕ} (g : T → Fin N → Fin r) (β : T → Fin N → ℂ) (R : ℝ)
    (hβ : ∀ w k, β w k ≠ 0)
    (hind : ∀ i, ∃ w w' : T, MulIndep (qn w.1) (qn w'.1) ∧ (∃ k, g w k = i) ∧ ∃ k, g w' k = i)
    {x : Pt K} (hxok : HasNonzeroParametersOn N T x)
    (hx : ∀ s : Fin r → ℂ, ∃ w : T, x w.1 ≠ Finset.univ.val.map fun k => β w k * (qn w.1 : ℂ) ^ (-s (g w k))) :
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) (Fam T g β R) x := by
  let d := Fintype.card (T × Fin N)
  let e : Fin d ≃ (T × Fin N) := (Fintype.equivFin (T × Fin N)).symm
  have hq : ∀ w : RamanujanSelberg.Pl K, (qn w : ℂ) ≠ 0 := fun w => Nat.cast_ne_zero.2 (by have := one_lt_residueCard₃ w; omega)
  let X : Fin d → ℂ := fun k => par x (e k).1.1 (e k).2
  have hX : ∀ k, X k ≠ 0 := fun k => (par_spec hxok (e k).1.2).2 _
  let y : (T → Equiv.Perm (Fin N)) → (Fin r → ℂ) → Fin d → ℂ := fun σ s k =>
    β (e k).1 (σ (e k).1 (e k).2) * (qn (e k).1.1 : ℂ) ^ (-s (g (e k).1 (σ (e k).1 (e k).2)))
  have hy : ∀ σ s k, y σ s k ≠ 0 := fun σ s k =>
    mul_ne_zero (hβ _ _) ((Complex.cpow_ne_zero_iff).2 (Or.inl (hq _)))
  let B : Set (Fin r → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall 0 R
  let Z' : Set (Fin d → ℂ) := ⋃ σ, y σ '' B
  have hcpt : IsCompact Z' := isCompact_iUnion fun σ =>
    (isCompact_univ_pi fun _ => isCompact_closedBall 0 R).image (continuous_pi fun k =>
      continuous_const.mul (Continuous.const_cpow (continuous_apply _).neg (Or.inl (hq _))))
  have hnz : ∀ z ∈ Z', ∀ i, z i ≠ 0 := by
    intro z hz i
    simp only [Z', Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨σ, s, -, rfl⟩ := hz
    exact hy σ s i
  have hone : ∀ σ, Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev (y σ '' B) X := by
    intro σ
    obtain ⟨i, hi⟩ : ∃ i, ∀ c : ℂ, ∃ k, g (e k).1 (σ (e k).1 (e k).2) = i ∧
        X k ≠ β (e k).1 (σ (e k).1 (e k).2) * (qn (e k).1.1 : ℂ) ^ (-c) := by
      by_contra hne
      push Not at hne
      choose s hs using hne
      obtain ⟨w, hw⟩ := hx s
      refine hw ?_
      have h1 : (fun k : Fin N => par x w.1 k) = (fun k => β w k * (qn w.1 : ℂ) ^ (-s (g w k))) ∘ σ w := by
        funext k
        have h2 := hs (g w (σ w k)) (e.symm (w, k)) (by simp)
        simpa [X] using h2
      rw [← (par_spec hxok w.2).1, h1]
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv (σ w)]
    let G := {k : Fin d // g (e k).1 (σ (e k).1 (e k).2) = i}
    let ε : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
    let c : Fin (Fintype.card G) → ℂ := fun j => (β (e (ε j).1).1 (σ (e (ε j).1).1 (e (ε j).1).2))⁻¹
    have hc : ∀ j, c j ≠ 0 := fun j => inv_ne_zero (hβ _ _)
    refine far_pull (fun j => (ε j).1) c hc hX (Z0 := Curve (fun j => qn (e (ε j).1).1.1) R)
      (hL2 _ _ _ (fun j => one_lt_residueCard₃ _) ?_ (fun j => mul_ne_zero (hc j) (hX _)) ?_ R) ?_
    · obtain ⟨w, w', hm, ⟨k, hk⟩, k', hk'⟩ := hind i
      refine ⟨ε.symm ⟨e.symm (w, (σ w).symm k), by simpa using hk⟩,
        ε.symm ⟨e.symm (w', (σ w').symm k'), by simpa using hk'⟩, ?_⟩
      simpa using hm
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hi (-s)
      apply hk2
      have := congrFun hs (ε.symm ⟨k, hk1⟩)
      simp only [Equiv.apply_symm_apply, c] at this
      rw [neg_neg]
      exact (inv_mul_eq_iff_eq_mul₀ (hβ _ _)).1 this
    · rintro z ⟨s, hs, rfl⟩
      refine ⟨hy σ s, -s i, ?_, ?_⟩
      · rw [norm_neg]; simpa [B] using hs i (Set.mem_univ i)
      · funext j
        simp only [c, y, (ε j).2]
        rw [← mul_assoc, inv_mul_cancel₀ (hβ _ _), one_mul]
  have hfar : Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev Z' X := by
    let Zs : ℕ → Set (Fin d → ℂ) := fun j =>
      if h : j < Fintype.card (T → Equiv.Perm (Fin N)) then y ((Fintype.equivFin _).symm ⟨j, h⟩) '' B
      else y 1 '' B
    refine hU d X Z' Zs hX hcpt hnz ?_ fun j => ?_
    · intro z hz
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hz
      refine Set.mem_iUnion.2 ⟨Fintype.equivFin _ σ, ?_⟩
      simp only [Zs, dif_pos (Fintype.equivFin _ σ).2, Fin.eta, Equiv.symm_apply_apply]
      exact hσ
    · simp only [Zs]; split <;> exact hone _
  have hinvZ : ∀ σ τ s, y σ s ∘ placewiseCoordinatePerm e τ = y (σ * τ) s := fun σ τ s => by
    funext k; simp [y, placewiseCoordinatePerm]
  obtain ⟨C, hC⟩ := hCC K N T d e
  intro A
  let M := Fintype.card (T → Equiv.Perm (Fin N))
  let D : ℕ := C * (2 * M + 1)
  obtain ⟨p, p1, p2⟩ := hfar (max A 0 * D + M)
  obtain ⟨hL, hp⟩ := cost_one_le_bound_and_bd_laurent p
  set L := p.cost
  let f : (Fin d → ℂ) → ℂ := fun z => 1 - ∏ σ : T → Equiv.Perm (Fin N), (1 - p.ev (z ∘ placewiseCoordinatePerm e σ))
  have hrep : Rep f (M * (L + 1) + 1) := rep_one_sub_prod Finset.univ _ fun σ _ =>
    rep_comp_perm (placewiseCoordinatePerm e σ) ⟨p, hp, fun _ _ => rfl⟩
  have hinv : ∀ τ z, f (z ∘ placewiseCoordinatePerm e τ) = f z := fun τ z => by
    simp only [f]
    conv_rhs => rw [← Equiv.prod_comp (Equiv.mulLeft τ)]
    simp only [Equiv.coe_mulLeft, placewiseCoordinatePerm_mul]
    rfl
  obtain ⟨P, hP, hPf, hPs⟩ := sym (placewiseCoordinatePerm e) (placewiseCoordinatePerm_mul e) hrep hinv
  obtain ⟨h, hS, hcost, hev⟩ := hC P fun σ z => by
    have := hPs σ (fun k => z (e k))
    simpa [Function.comp_def, placewiseCoordinatePerm] using this
  refine ⟨⟨h, fun w hw => hTV w (hS ▸ hw)⟩, ?_, fun z hz => ?_⟩
  · show h.ev x = 1
    rw [hev x hxok, hPf _ hX]
    simp only [f]
    rw [Finset.prod_eq_zero (Finset.mem_univ (1 : T → Equiv.Perm (Fin N))), sub_zero]
    have : X ∘ placewiseCoordinatePerm e 1 = X := by funext k; simp [placewiseCoordinatePerm]
    show 1 - p.ev (X ∘ placewiseCoordinatePerm e 1) = 0
    rw [this, p1, sub_self]
  · obtain ⟨hzok, s, hs, hzs⟩ := hz
    have hσ : ∀ w : T, ∃ σ : Equiv.Perm (Fin N), (fun k : Fin N => par z w.1 k) =
        (fun k => β w k * (qn w.1 : ℂ) ^ (-s (g w k))) ∘ σ :=
      fun w => perm_of_map_eq _ _ ((par_spec hzok w.2).1.trans (hzs w))
    choose σ hσ using hσ
    have hzy : (fun k => par z (e k).1.1 (e k).2) = y σ s := funext fun k => congrFun (hσ (e k).1) (e k).2
    show ‖h.ev z‖ < _
    rw [hev z hzok, hzy, hPf _ (hy σ s)]
    set a : ℝ := max A 0 * D + M
    have hsmall : ∀ τ ∈ (Finset.univ : Finset (T → Equiv.Perm (Fin N))),
        ‖p.ev (y σ s ∘ placewiseCoordinatePerm e τ)‖ ≤ Real.exp (-(a * L)) := fun τ _ => by
      refine (p2 _ ?_).le
      rw [hinvZ]
      exact Set.mem_iUnion.2 ⟨_, s, fun i _ => by simpa using hs i, rfl⟩
    have ha : 0 ≤ a := add_nonneg (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hε : Real.exp (-(a * L)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (Nat.cast_nonneg _)))
    refine ((prod_small _ _ hε (Real.exp_pos _).le hsmall).1).trans_lt ?_
    have h2 : (2 : ℝ) ^ M - 1 < Real.exp M := by
      have : (2 : ℝ) ^ M ≤ Real.exp 1 ^ M := pow_le_pow_left₀ zero_le_two
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
      rw [← Real.exp_nat_mul, mul_one] at this
      linarith
    refine (mul_lt_mul_of_pos_right h2 (Real.exp_pos _)).trans_le ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hcl : (h.cost : ℝ) ≤ D * L := by
      have h3 : P.cost ≤ (2 * M + 1) * L :=
        (cost_laurentPolynomial_size_le_of_bounded (by omega) hP).trans (by nlinarith)
      have : h.cost ≤ D * L := hcost.trans (le_of_le_of_eq (Nat.mul_le_mul_left C h3) (mul_assoc _ _ _).symm)
      exact_mod_cast this
    have h4 : A * h.cost ≤ max A 0 * (D * L) :=
      (mul_le_mul_of_nonneg_right (le_max_left A 0) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hcl (le_max_right _ _))
    have h5 : (M : ℝ) ≤ M * L := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hL)
    simp only [a]
    linarith

end ArtinGaloisProofs.sm2_L3
