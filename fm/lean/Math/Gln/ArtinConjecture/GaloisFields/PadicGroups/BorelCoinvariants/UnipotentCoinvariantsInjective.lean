import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.IwahoriOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
variable {x : LocalCorrespondence.LF} {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def IsUpperUnitriangularMatrix₅ (g : Matrix (Fin m) (Fin m) x.K) : Prop := (∀ a, g a a = 1) ∧ ∀ a b, b < a → g a b = 0

def IsUnipotentSmooth (π : GL (Fin m) x.K →* Module.End ℂ V) : Prop := ∀ y, ∃ j : ℕ, ∀ g : GL (Fin m) x.K, IsUpperUnitriangularMatrix₅ g.val →
  (∀ a b, a ≠ b → Valued.v (g.val a b) ≤ WithZero.exp (-(j : ℤ))) → π g y = y

def cvU (π : GL (Fin m) x.K →* Module.End ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ (g : GL (Fin m) x.K) (a : V), IsUpperUnitriangularMatrix₅ g.val ∧ π g a - a = y}

variable {π : GL (Fin (m + 1)) x.K →* Module.End ℂ V} (ϖ : x.Kˣ)

theorem firstRowUnipotent_isUpperUnitriangular (u : Fin m → x.K) : IsUpperUnitriangularMatrix₅ (rw0 u).val := ⟨firstRowUnipotent_diag u, fun a b h => by
  cases a using Fin.cases with
  | zero => exact absurd h (Fin.not_lt_zero _)
  | succ a => rw [firstRowUnipotent_succ, if_neg h.ne']⟩

theorem firstRowUnipotent_isIwahori {u : Fin m → x.K} (hu : ∀ j, Valued.v (u j) ≤ 1) : IsIwahoriMatrix₃ (rw0 u).val where
  int a b := by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp [firstRowUnipotent_diag]
      | succ b => rw [firstRowUnipotent_zero_succ]; exact hu b
    | succ a => rw [firstRowUnipotent_succ]; split_ifs <;> simp
  low a b h := by rw [(firstRowUnipotent_isUpperUnitriangular u).2 a b h]; simp
  diagonalUnit₆ a := by simp [firstRowUnipotent_diag]

def FirstRowRadiusSpan (π : GL (Fin (m + 1)) x.K →* Module.End ℂ V) (r : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ (w : Fin m → x.K) (a : V),
    (∀ j, Valued.v ((ϖ : x.K) ^ r * w j) ≤ 1) ∧ π (rw0 w) a - a = y}

def e0 : GL (Fin (m + 1)) x.K := ArtinGalois.CyclicBaseChangeInputs.diagonalGL₂ (Fin.cons ϖ 1)

theorem e0_apply (a b : Fin (m + 1)) :
    (e0 (m := m) ϖ).val a b = if a = b then ((Fin.cons ϖ 1 : Fin (m + 1) → x.Kˣ) a : x.K) else 0 := by
  simp [e0, ArtinGalois.CyclicBaseChangeInputs.diagonalGL₂, diagonal_apply]

theorem uniformizerFirst_mul_firstRowUnipotent (w : Fin m → x.K) : e0 ϖ * rw0 w = rw0 (fun j => (ϖ : x.K) * w j) * e0 ϖ :=
  Units.ext <| Matrix.ext fun a b => by
    simp only [Units.val_mul, Matrix.mul_apply, e0_apply]
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [rw0, Fin.sum_univ_succ, eq_comm, (Fin.succ_ne_zero _).symm]

theorem cyc_val (i j : Fin (m + 1)) :
    (i.cycleRange j : ℕ) = if (j : ℕ) < i then (j : ℕ) + 1 else if (j : ℕ) = i then 0 else (j : ℕ) := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [Fin.coe_cycleRange_of_lt h, if_pos (Fin.lt_def.1 h)]
  · simp [Fin.cycleRange_self]
  · rw [Fin.cycleRange_of_gt h, if_neg (Fin.lt_def.1 h).not_gt, if_neg (Fin.lt_def.1 h).ne']

theorem cyc_succ (k : Fin m) :
    (k.succ).cycleRange = k.castSucc.cycleRange * Equiv.swap k.castSucc k.succ := by
  refine Equiv.ext fun j => Fin.ext ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, cyc_val, Fin.val_castSucc, Fin.val_succ]
  by_cases h1 : j = k.castSucc
  · subst h1; simp only [Equiv.swap_apply_left, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
  by_cases h2 : j = k.succ
  · subst h2; simp only [Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2
  split_ifs <;> omega

theorem pm_cycleRange_mul_xk (k : Fin m) (c : x.K) :
    pm x k.castSucc.cycleRange * xk k c = rw0 (Pi.single k c) * pm x k.castSucc.cycleRange := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [Units.val_mul, Units.val_mul, permMatrix_mul_apply₇, mul_permMatrix_apply₅, xk_val_apply]
  obtain ⟨p, rfl⟩ := k.castSucc.cycleRange.surjective a
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have h1 : k.castSucc.cycleRange k.succ = k.succ := Fin.cycleRange_of_gt Fin.castSucc_lt_succ
  have h2 : k.castSucc.cycleRange k.castSucc = 0 := Fin.cycleRange_self _
  generalize hA : k.castSucc.cycleRange p = A
  generalize hB : k.castSucc.cycleRange b = B
  have eab : p = b ↔ A = B := by rw [← hA, ← hB, EmbeddingLike.apply_eq_iff_eq]
  have ea : p = k.castSucc ↔ A = 0 := by rw [← hA, ← h2, EmbeddingLike.apply_eq_iff_eq]
  have eb : b = k.succ ↔ B = k.succ := by rw [← hB, ← h1, EmbeddingLike.apply_eq_iff_eq, h1]
  rw [show ((if p = b then (1 : x.K) else 0) + if p = k.castSucc ∧ b = k.succ then c else 0) =
    (if A = B then 1 else 0) + if A = 0 ∧ B = k.succ then c else 0 by simp only [eab, ea, eb]]
  cases A using Fin.cases <;> cases B using Fin.cases <;>
    simp [rw0, Pi.single_apply, (Fin.succ_ne_zero _).symm, eq_comm]

theorem chain (k : Fin (m + 1)) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → Fin m → x.K) (Ψ : Module.End ℂ V),
    (∀ i j, Valued.v (u i j) ≤ 1) ∧ (∀ h, Fix π h → Fix π (Ψ h) ∧ (Ψ h = 0 → h = 0)) ∧
    ∀ h, Ψ h = ∑ i, π (rw0 (u i) * pm x k.cycleRange) h := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, 1, by simp, fun h hh => ⟨hh, id⟩, fun h => ?_⟩
    have e : rw0 (0 : Fin m → x.K) = 1 :=
      left_eq_mul.1 (by rw [← firstRowUnipotent_add, add_zero] : rw0 (0 : Fin m → x.K) = rw0 0 * rw0 0)
    simp [Fin.cycleRange_zero, pm_one, e]
  | succ k ih =>
    obtain ⟨ι, _, u, Ψ, hu, hΨ, e⟩ := ih
    refine ⟨ι × κ x, inferInstance, fun p => u p.1 + Pi.single k (dig p.2), Ψ * Aop π k, fun p j => ?_,
      fun h hh => ⟨(hΨ _ (Aop_fix hh)).1, fun h0 => Aop_inj hh ((hΨ _ (Aop_fix hh)).2 h0)⟩, fun h => ?_⟩
    · exact v_add (hu _ _) (by rw [Pi.single_apply]; split_ifs <;> simp [valuation_digit_le_one])
    · rw [Module.End.mul_apply, e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Aop_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Module.End.mul_apply, ← map_mul, cyc_succ, permMatrixGL_mul₃, firstRowUnipotent_add]
      simp only [mul_assoc]
      rw [← mul_assoc (pm x _) (xk k _), pm_cycleRange_mul_xk]
      simp only [mul_assoc]; rfl

variable {ϖ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
include hϖ

theorem isIwahoriMatrix_conj_cyclicElement {i : GL (Fin (m + 1)) x.K} (hi : IsIwahoriMatrix₃ i.val) :
    IsIwahoriMatrix₃ ((e0 ϖ)⁻¹ * pm x (Fin.last m).cycleRange * i * ((pm x (Fin.last m).cycleRange)⁻¹ * e0 ϖ)).val := by
  set σ := (Fin.last m).cycleRange with hσ
  have e : ∀ a b, ((e0 ϖ)⁻¹ * pm x σ * i * ((pm x σ)⁻¹ * e0 ϖ)).val a b =
      ((Fin.cons ϖ 1 : Fin (m + 1) → x.Kˣ) a : x.K)⁻¹ * i.val (σ⁻¹ a) (σ⁻¹ b) *
        ((Fin.cons ϖ 1 : Fin (m + 1) → x.Kˣ) b : x.K) := fun a b => by
    have q : (pm x σ)⁻¹ = pm x σ⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← permMatrixGL_mul₃, mul_inv_cancel, pm_one])
    rw [q, ← mul_assoc, mul_assoc ((e0 ϖ)⁻¹) (pm x σ) i]
    simp only [Units.val_mul]
    rw [show ((e0 ϖ)⁻¹ : GL (Fin (m + 1)) x.K).val =
      diagonal fun c => ((Fin.cons ϖ 1 : Fin (m + 1) → x.Kˣ) c : x.K)⁻¹ from ?_]
    · rw [show (e0 ϖ).val = diagonal fun c => ((Fin.cons ϖ 1 : Fin (m + 1) → x.Kˣ) c : x.K) from ?_]
      · rw [mul_diagonal, mul_permMatrix_apply₅, diagonal_mul, permMatrix_mul_apply₇]
      · exact Matrix.ext fun a b => by rw [e0_apply, diagonal_apply]
    · refine Units.inv_eq_of_mul_eq_one_right ?_
      exact Matrix.ext fun a b => by rw [mul_diagonal, e0_apply, one_apply]; split_ifs with h <;> simp [h]
  have s0 : σ⁻¹ 0 = Fin.last m := by rw [Equiv.Perm.inv_eq_iff_eq, hσ, Fin.cycleRange_self]
  have ss : ∀ a : Fin m, σ⁻¹ a.succ = a.castSucc := fun a => by
    rw [Equiv.Perm.inv_eq_iff_eq, hσ, Fin.cycleRange_of_lt (Fin.castSucc_lt_last a)]
    exact Fin.ext (by simp [Fin.val_add_one_of_lt (Fin.castSucc_lt_last a)])
  have v0 := unif_lt hϖ
  have n0 : (ϖ : x.K) ≠ 0 := ϖ.ne_zero
  have hv : ∀ z : x.K, Valued.v z < 1 → Valued.v ((ϖ : x.K)⁻¹ * z) ≤ 1 := fun z hz => by
    rw [mul_comm, ← div_eq_mul_inv]; exact v_unif hϖ hz
  refine ⟨fun a b => ?_, fun a b hab => ?_, fun a => ?_⟩
  · rw [e]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp [s0, hi.diagonalUnit₆, n0]
      | succ b =>
        simp only [s0, ss, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, Units.val_one, mul_one]
        exact hv _ (hi.low _ _ (Fin.castSucc_lt_last b))
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.one_apply, Units.val_one, inv_one, one_mul, map_mul]
        exact mul_le_one' (hi.int _ _) v0.le
      | succ b => simpa using hi.int _ _
  · rw [e]
    cases a using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.one_apply, Units.val_one, inv_one, one_mul, map_mul]
        exact (mul_le_of_le_one_left' (hi.int _ _)).trans_lt v0
      | succ b =>
        simp only [ss, Fin.cons_succ, Pi.one_apply, Units.val_one, inv_one, one_mul, mul_one]
        exact hi.low _ _ (by simpa using hab)
  · rw [e]
    cases a using Fin.cases with
    | zero => simp [s0, hi.diagonalUnit₆, mul_comm ((ϖ : x.K)⁻¹), n0, mul_assoc]
    | succ a => simp [ss, hi.diagonalUnit₆]

theorem shrink {y : V} (hy : Fix π y) {r : ℕ} (h : y ∈ FirstRowRadiusSpan ϖ π (r + 1)) :
    ∃ y', Fix π y' ∧ y' ∈ FirstRowRadiusSpan ϖ π r ∧ (y' = 0 → y = 0) := by
  obtain ⟨ι, _, u, Ψ, hu, hΨ, e⟩ := chain (π := π) (Fin.last m)
  set w := (pm x (Fin.last m).cycleRange)⁻¹ * e0 ϖ with hw
  have hwy : Fix π (π w y) := fun i hi => by
    have q : i * w = w * ((e0 ϖ)⁻¹ * pm x (Fin.last m).cycleRange * i *
        ((pm x (Fin.last m).cycleRange)⁻¹ * e0 ϖ)) := by rw [hw]; group
    rw [← Module.End.mul_apply, ← map_mul, q, map_mul, Module.End.mul_apply, hy _ (isIwahoriMatrix_conj_cyclicElement hϖ hi)]
  refine ⟨Ψ (π w y), (hΨ _ hwy).1, ?_, fun h0 => ?_⟩
  · have : FirstRowRadiusSpan ϖ π (r + 1) ≤ (FirstRowRadiusSpan ϖ π r).comap (Ψ * π w) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, a, hz, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Module.End.mul_apply, e]
      rw [show (∑ i, π (rw0 (u i) * pm x (Fin.last m).cycleRange) (π w (π (rw0 z) a - a))) =
        ∑ i, (π (rw0 fun j => (ϖ : x.K) * z j) (π (rw0 (u i) * e0 ϖ) a) - π (rw0 (u i) * e0 ϖ) a) from ?_]
      · refine sum_mem fun i _ => Submodule.subset_span ⟨_, _, fun j => ?_, rfl⟩
        rw [← mul_assoc, ← pow_succ]; exact hz j
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, ← Module.End.mul_apply, ← map_mul]
        have q : ∀ g, rw0 (u i) * pm x (Fin.last m).cycleRange * (w * g) = rw0 (u i) * e0 ϖ * g := fun g => by
          rw [hw]; group
        have q' : rw0 (u i) * pm x (Fin.last m).cycleRange * w = rw0 (u i) * e0 ϖ := by simpa using q 1
        simp only [mul_assoc] at q q' ⊢
        rw [q, q', uniformizerFirst_mul_firstRowUnipotent, ← mul_assoc, ← firstRowUnipotent_add, add_comm (u i), firstRowUnipotent_add, mul_assoc]
    exact this h
  · have := congrArg (π w⁻¹) ((hΨ _ hwy).2 h0)
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this

def av (π : GL (Fin (m + 1)) x.K →* Module.End ℂ V) (ϖ : x.Kˣ) : ℕ → Module.End ℂ V
  | 0 => 1
  | l + 1 => av π ϖ l * ∑ c : Fin m → κ x, π (rw0 fun j => (ϖ : x.K) ^ l * dig (c j))

theorem average_of_fixed {y : V} (hy : Fix π y) (l : ℕ) :
    av π ϖ l y = ((Fintype.card (Fin m → κ x) : ℂ) ^ l) • y := by
  induction l with
  | zero => simp [av]
  | succ l ih =>
    rw [av, Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_congr rfl (g := fun _ => y) fun c _ => ?_,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, ih, smul_smul, pow_succ']
    exact hy _ (firstRowUnipotent_isIwahori fun j => by
      rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one' (unif_lt hϖ).le l) (valuation_digit_le_one _))

theorem av_rw0_apply_eq_av : ∀ (l : ℕ) (a : V), (∀ u : Fin m → x.K, (∀ j, Valued.v (u j) ≤ 1) →
    π (rw0 fun j => (ϖ : x.K) ^ l * u j) a = a) → ∀ u : Fin m → x.K, (∀ j, Valued.v (u j) ≤ 1) →
    av π ϖ l (π (rw0 u) a) = av π ϖ l a := by
  intro l
  induction l with
  | zero => intro a ha u hu; simpa [av] using ha u hu
  | succ l ih =>
    intro a ha u hu
    rw [av, Module.End.mul_apply, Module.End.mul_apply]
    set B := ∑ c : Fin m → κ x, π (rw0 fun j => (ϖ : x.K) ^ l * dig (c j)) with hB
    have c1 : B (π (rw0 u) a) = π (rw0 u) (B a) := by
      simp only [hB, LinearMap.sum_apply, map_sum, ← Module.End.mul_apply, ← map_mul, ← firstRowUnipotent_add, add_comm u]
    rw [c1]
    refine ih _ (fun w hw => ?_) u hu
    simp only [hB, LinearMap.sum_apply, map_sum]
    let φ : (Fin m → κ x) → Fin m → κ x := fun (c : Fin m → κ x) (j : Fin m) => mo (w j + dig (c j))
    have hi : ∀ (c : Fin m → κ x) j, Valued.v (w j + dig (c j)) ≤ 1 := fun c j => v_add (hw j) (valuation_digit_le_one _)
    have φi : Function.Injective φ := fun c d e => funext fun j => eq_of_valuation_digit_sub_lt_one <| by
      have h1 := valuation_sub_digit_residue_lt_one (hi c j)
      have h2 := valuation_sub_digit_residue_lt_one (hi d j)
      rw [show mo (w j + dig (d j)) = mo (w j + dig (c j)) from (congrFun e j).symm] at h2
      have := Valuation.map_sub Valued.v (w j + dig (c j) - dig (mo (w j + dig (c j))))
        (w j + dig (d j) - dig (mo (w j + dig (c j))))
      rw [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] at this
      exact this.trans_lt (max_lt h1 h2)
    refine Fintype.sum_bijective φ (Finite.injective_iff_bijective.1 φi) _ _ fun c => ?_
    have hz : ∀ j, Valued.v ((w j + dig (c j) - dig (φ c j)) / ϖ) ≤ 1 := fun j => v_unif hϖ (valuation_sub_digit_residue_lt_one (hi c j))
    conv_rhs => rw [← ha _ hz]
    simp only [← Module.End.mul_apply, ← map_mul, ← firstRowUnipotent_add]
    congr 3; funext j
    have := ϖ.ne_zero
    simp only [Pi.add_apply]; field_simp; ring

theorem row_inj (hS : IsUnipotentSmooth π) : ∀ {y : V}, Fix π y → y ∈ Submodule.span ℂ
    {z | ∃ (w : Fin m → x.K) (a : V), π (rw0 w) a - a = z} → y = 0 := by
  intro y hy h
  have hex : ∀ z : x.K, ∃ r : ℕ, Valued.v ((ϖ : x.K) ^ r * z) ≤ 1 := fun z => by
    by_cases h0 : z = 0
    · exact ⟨0, by simp [h0]⟩
    refine ⟨(WithZero.log (Valued.v z)).toNat, ?_⟩
    rw [map_mul, map_pow, hϖ, ← WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 h0), ← WithZero.exp_nsmul,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul, WithZero.log_exp]; omega
  have mono : Monotone (FirstRowRadiusSpan ϖ π) := monotone_nat_of_le_succ fun r => Submodule.span_mono <| by
    rintro _ ⟨w, a, hw, rfl⟩
    refine ⟨w, a, fun j => ?_, rfl⟩
    rw [pow_succ', mul_assoc, map_mul]; exact mul_le_one' (unif_lt hϖ).le (hw j)
  have hr : ∃ r, y ∈ FirstRowRadiusSpan ϖ π r := by
    have hle : Submodule.span ℂ {z | ∃ (w : Fin m → x.K) (a : V), π (rw0 w) a - a = z} ≤ ⨆ r, FirstRowRadiusSpan ϖ π r := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, a, rfl⟩
      choose r hr using fun j => hex (w j)
      refine Submodule.mem_iSup_of_mem (Finset.univ.sup r) (Submodule.subset_span ⟨w, a, fun j => ?_, rfl⟩)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := r) (Finset.mem_univ j))
      rw [hd, pow_add, mul_comm ((ϖ : x.K) ^ r j), mul_assoc, map_mul, map_pow]
      exact mul_le_one' (pow_le_one' (unif_lt hϖ).le d) (hr j)
    exact (Submodule.mem_iSup_of_directed _ mono.directed_le).1 (hle h)
  obtain ⟨r, hr⟩ := hr
  clear h
  induction r generalizing y with
  | succ r ih =>
    obtain ⟨y', h1, h2, h3⟩ := shrink hϖ hy hr
    exact h3 (ih h1 h2)
  | zero =>
    have key : ∀ z ∈ FirstRowRadiusSpan ϖ π 0, ∃ L, ∀ l ≥ L, av π ϖ l z = 0 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, a, hu, rfl⟩ := hz
        obtain ⟨j, hj⟩ := hS a
        refine ⟨j, fun l hl => ?_⟩
        rw [map_sub, sub_eq_zero]
        refine av_rw0_apply_eq_av hϖ l a (fun w hw => hj _ (firstRowUnipotent_isUpperUnitriangular _) fun p q hpq => ?_) u (fun i => by simpa using hu i)
        cases p using Fin.cases with
        | succ p => rw [firstRowUnipotent_succ, if_neg hpq]; simp
        | zero =>
          cases q using Fin.cases with
          | zero => exact absurd rfl hpq
          | succ q =>
            rw [firstRowUnipotent_zero_succ, map_mul, map_pow, hϖ, ← WithZero.exp_nsmul]
            refine (mul_le_of_le_one_right' (hw q)).trans (WithZero.exp_le_exp.2 ?_)
            simp; omega
      | zero => exact ⟨0, fun l _ => map_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨L, hL⟩ := ha; obtain ⟨L', hL'⟩ := hb
        exact ⟨max L L', fun l hl => by rw [map_add, hL l (le_of_max_le_left hl), hL' l (le_of_max_le_right hl), add_zero]⟩
      | smul c a _ ha => obtain ⟨L, hL⟩ := ha; exact ⟨L, fun l hl => by rw [map_smul, hL l hl, smul_zero]⟩
    obtain ⟨L, hL⟩ := key y hr
    have := hL L le_rfl
    rw [average_of_fixed hϖ hy] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
