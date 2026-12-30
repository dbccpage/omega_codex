import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.WhittakerEigenvalues
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.DoubleCosetFunction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
section
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ}
variable (O π) in
def NormalizesIwahoriCharacter (β : GL (Fin (k + 1)) K) : Prop := ∀ h, (Lo.InProUnipotentIwahori O π (β * h * β⁻¹) ↔ Lo.InProUnipotentIwahori O π h) ∧ ell π (β * h * β⁻¹) = ell π h
theorem NormalizesIwahoriCharacter.mul {β γ : GL (Fin (k + 1)) K} (a : NormalizesIwahoriCharacter O π β) (b : NormalizesIwahoriCharacter O π γ) : NormalizesIwahoriCharacter O π (β * γ) := fun h => by
  rw [show β * γ * h * (β * γ)⁻¹ = β * (γ * h * γ⁻¹) * β⁻¹ by group, (a _).1, (a _).2]; exact b h
theorem normalizesIwahoriCharacter_one : NormalizesIwahoriCharacter O π (1 : GL (Fin (k + 1)) K) := fun h => by simp
theorem nm_neg : NormalizesIwahoriCharacter O π (-1 : GL (Fin (k + 1)) K) := fun h => by simp
theorem NormalizesIwahoriCharacter.pow {β : GL (Fin (k + 1)) K} (a : NormalizesIwahoriCharacter O π β) (n : ℕ) : NormalizesIwahoriCharacter O π (β ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact normalizesIwahoriCharacter_one
  | succ n ih => rw [pow_succ]; exact ih.mul a
theorem NormalizesIwahoriCharacter.inv {β : GL (Fin (k + 1)) K} (a : NormalizesIwahoriCharacter O π β) (h) : Lo.InProUnipotentIwahori O π (β⁻¹ * h * β) ↔ Lo.InProUnipotentIwahori O π h := by
  rw [← (a _).1]; simp [mul_assoc]
theorem rot_cs (i : Fin k) : finRotate (k + 1) i.castSucc = i.succ := by rw [finRotate_apply, Fin.coeSucc_eq_succ]
theorem exists_matrix_valuation_det_eq_zpow_add_two : ∃ β : GL (Fin (k + 1)) K, β.val = -(∑ i : Fin k, single i.castSucc i.succ (π : K) + single (Fin.last k) 0 ((π : K) ^ 2)) ∧
    O.valuation β.val.det = O.valuation π ^ (k + 2 : ℤ) ∧ NormalizesIwahoriCharacter O π β := by
  let r := finRotate (k + 1)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := of fun a c => if c = r a then -1 else 0
  have h1 : M * Mᵀ = 1 := by ext a c; simp [M, mul_apply, one_apply, eq_comm]; split_ifs <;> simp
  let u : GL (Fin (k + 1)) K := ⟨M, Mᵀ, h1, mul_eq_one_comm.1 h1⟩
  have hM : ∀ a c, M a c ∈ O := fun a c => by simp only [M, of_apply]; split_ifs; exacts [neg_mem O.one_mem, O.zero_mem]
  have hu : u ∈ Lo.IntegralGeneralLinearSubgroup O (k + 1) := mem_Kg_iff_integral_and_inv_integral.2 ⟨hM, fun a c => hM c a⟩
  let e : Fin (k + 1) → ℤ := fun a => if a = Fin.last k then 2 else 1
  have ec : ∀ i : Fin k, e i.castSucc = 1 := fun i => if_neg (Fin.castSucc_lt_last i).ne
  have el : e (Fin.last k) = 2 := if_pos rfl
  have rl : r (Fin.last k) = 0 := finRotate_last
  have rc : ∀ i : Fin k, r i.castSucc = i.succ := rot_cs
  have cj : ∀ (h : GL (Fin (k + 1)) K) a c, ((Lo.pw π e * u * h * (Lo.pw π e * u)⁻¹).val - 1) a c = (π : K) ^ (e a - e c) * (h.val - 1) (r a) (r c) := fun h a c => by
    have : (u * h * u⁻¹).val a c = h.val (r a) (r c) := by
      change (M * h.val * Mᵀ) a c = _
      simp [M, mul_apply]
    rw [show Lo.pw π e * u * h * (Lo.pw π e * u)⁻¹ = Lo.pw π e * (u * h * u⁻¹) * (Lo.pw π e)⁻¹ by group, pw_inv_eq_pw_neg, Matrix.sub_apply, pw_mul_mul_pw_apply, this, Matrix.sub_apply, mul_sub]
    congr 1
    by_cases hc : a = c
    · subst hc; simp
    · simp [hc]
  have el' : ∀ h : GL (Fin (k + 1)) K, ell π h = ∑ a, (h.val - 1) a (r a) / (π : K) ^ e a := fun h => by
    simp only [ell, sd_eq, Fin.sum_univ_castSucc, ec, el, rl, rc, Finset.sum_div, zpow_ofNat, pow_one]
  refine ⟨Lo.pw π e * u, ?_, ?_, fun h => ⟨?_, ?_⟩⟩
  · ext a c
    rw [Units.val_mul, uniformizerDiagonal_val₃, diagonal_mul]
    change _ * M a c = _
    induction a using Fin.lastCases with
    | last => simp [M, el, rl, Matrix.sum_apply, single_apply, (Fin.castSucc_lt_last _).ne, eq_comm]; split_ifs <;> simp
    | cast i => simp [M, ec, rc, Matrix.sum_apply, single_apply, (Fin.castSucc_lt_last _).ne', ite_and, eq_comm]; split_ifs <;> simp
  · rw [Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_Kg hu, mul_one, det_pw_eq_zpow_sum, map_zpow₀, Fin.sum_univ_castSucc]
    simp [ec, el]
  · have : ∀ a c, Lo.IsDivisibleByUniformizerPow O π (((Lo.pw π e * u * h * (Lo.pw π e * u)⁻¹).val - 1) a c) (if a < c then 0 else 1) ↔
        Lo.IsDivisibleByUniformizerPow O π ((h.val - 1) (r a) (r c)) (if r a < r c then 0 else 1) := fun a c => by
      have : (if a < c then 0 else 1 : ℤ) = e a - e c + if r a < r c then 0 else 1 := by
        induction a using Fin.lastCases <;> induction c using Fin.lastCases <;> simp [ec, el, rl, rc, Fin.le_last]
      rw [cj, Lo.IsDivisibleByUniformizerPow, Lo.IsDivisibleByUniformizerPow, this, zpow_add₀ π.ne_zero, mul_div_mul_left _ _ (zpow_ne_zero _ π.ne_zero)]
    exact ⟨fun x a c => by simpa using (this (r.symm a) (r.symm c)).1 (x _ _), fun x a c => (this a c).2 (x _ _)⟩
  · rw [el', el']
    refine Fintype.sum_equiv r _ _ fun a => ?_
    rw [cj, zpow_sub₀ π.ne_zero]; field_simp
end
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} (F : AdditiveCharacterFrame ka K Om)
def psA (V : P ka K) : AddChar K Om where
  toFun := F.ps V
  map_zero_eq_one' := by simp [AdditiveCharacterFrame.ps]
  map_add_eq_mul' a b := by simp [AdditiveCharacterFrame.ps, Pi.single_add, AddChar.map_add_eq_mul]
theorem ps_add (V : P ka K) (a b : K) : F.ps V (a + b) = F.ps V a * F.ps V b := (psA F V).map_add_eq_mul a b
theorem ps_zero (V : P ka K) : F.ps V 0 = 1 := (psA F V).map_zero_eq_one
theorem ps_neg (V : P ka K) (a : K) : F.ps V (-a) * F.ps V a = 1 := by rw [← ps_add, neg_add_cancel, ps_zero]
theorem unipotentCharacter_mulSingle (ψ : AddChar ka Om) (V : P ka K) (n : GL (Fin (k + 1)) K) : psN F.om ψ (Pi.mulSingle V n) = ψ (F.om (Pi.single V (Lo.sd n))) := by
  unfold psN; congr 2; funext W
  by_cases e : W = V
  · subst e; simp [Lo.sd]
  · rw [Pi.mulSingle_eq_of_ne e, Pi.single_eq_of_ne e]; exact sd_one
theorem unipotentCharacter_on_eq_prod (n : Fam ka K (k + 1)) : psN F.om F.ψ (on F n) = ∏ V ∈ F.T, F.ps V (Lo.sd (n V)) := by
  have : (fun V => Lo.sd (on F n V)) = ∑ V ∈ F.T, Pi.single V (Lo.sd (n V)) := by
    funext W
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, on]
    split_ifs; exacts [rfl, sd_one]
  change F.ψ (F.om fun V => Lo.sd (on F n V)) = _
  rw [this, map_sum]
  induction F.T using Finset.induction_on with
  | empty => simp
  | insert V s hV ih => rw [Finset.sum_insert hV, Finset.prod_insert hV, AddChar.map_add_eq_mul, ih]; rfl
def K0 : B.HDiv ka K := F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S
theorem K0_eq {V : P ka K} (h : V ∉ F.S) : K0 F V = F.D V := by
  have : FunctionFieldLFunctionRoots.fD F.S V = 0 := by
    rw [FunctionFieldLFunctionRoots.fD, Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun W hW => Finsupp.single_eq_of_ne fun e => h (e ▸ hW)
  rw [K0, Finsupp.sub_apply, Finsupp.smul_apply, this]; simp
def a0 (k : ℕ) : Fin (k + 1) → B.HDiv ka K := fun i => ((i : ℕ) : ℤ) • (K0 F + Finsupp.single F.v 1) + (-(k + 1) : ℤ) • F.D
theorem a0_apply (i : Fin (k + 1)) (V) : a0 F k i V = (i : ℕ) * (K0 F V + Finsupp.single F.v 1 V) + -(k + 1) * F.D V := by
  simp only [a0, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
variable {F}
theorem ne_and_notMem_of_notMem_places {V : P ka K} (h : V ∉ F.T) : V ≠ F.v ∧ V ∉ F.S := by simpa [AdditiveCharacterFrame.T] using h
theorem vT : F.v ∈ F.T := Finset.mem_insert_self _ _
theorem a0_off {V} (h : V ∉ F.T) (i : Fin (k + 1)) : a0 F k i V = (i : ℕ) * F.D V + -(k + 1) * F.D V := by
  rw [a0_apply, K0_eq F (ne_and_notMem_of_notMem_places h).2, Finsupp.single_eq_of_ne (ne_and_notMem_of_notMem_places h).1, add_zero]
variable (hF : F.IsAdmissibleAdditiveCharacterFrame)
include hF
theorem unV (V : P ka K) : IsUniformizerOfValuationSubring V.1 (F.pi V) := un_of_isUnif (hF.2.1 V)
theorem D_T {V} (h : V ∈ F.T) : F.D V = 0 := by
  rcases Finset.mem_insert.1 h with rfl | h
  exacts [hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1 V h]
theorem fr_neg : IsGlobalCharacterFrame ka K Om F.gen (K0 F) F.om F.ψ⁻¹ := by
  obtain ⟨a, b, c, d, e, f⟩ := hF.1
  exact ⟨a, b, c, d, e, inv_ne_one.2 f⟩
theorem sq_ne : F.sq ≠ 0 := by
  have := hF.1.1; have := hF.1.2.2.1
  intro e
  exact (Nat.cast_ne_zero.2 (Nat.card_pos (α := ka)).ne') (by rw [← hF.2.2.2.2.2.2.2.1, e]; simp : ((Nat.card ka : ℕ) : Om) = 0)
theorem frame (g1 : B2.G1) (V : P ka K) : (F.sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1) ∧ ∃ ψ : AddChar K Om, Lo.Fr V.1 (F.pi V) ψ ∧ ∀ y, ψ y = F.ps V (y / (F.pi V : K) ^ K0 F V) := by
  obtain ⟨a, b⟩ := (g1 ka K Om _ _ _ _ 0 hF.1).1 V _ (hF.2.1 V)
  exact ⟨by rw [a, ← pow_mul, mul_comm, pow_mul, hF.2.2.2.2.2.2.2.1, Nat.cast_pow], b⟩
theorem frame0 (g1 : B2.G1) {V : P ka K} (h : V ∉ F.S) (h' : F.D V = 0) : Lo.Fr V.1 (F.pi V) (psA F V) := by
  obtain ⟨ψ, a, b⟩ := (frame hF g1 V).2
  have : ψ = psA F V := by ext y; rw [b, K0_eq F h, h', zpow_zero, div_one]; rfl
  exact this ▸ a
theorem frame_v (g1 : B2.G1) : Lo.Fr F.v.1 (F.pi F.v) (psA F F.v) := frame0 hF g1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
theorem exists_Kap (g1 : B2.G1) : ∃ κ, Kap F (tp F.pi (a0 F k)) κ := by
  have vS := hF.2.2.2.2.1
  let H : P ka K → Subgroup (GL (Fin (k + 1)) K) := fun V => if V = F.v then IwahoriSubgroup₇ (unV hF F.v) _ else Kx _ V
  let β : P ka K → GL (Fin (k + 1)) K → Om := fun V h => if V = F.v then F.ps F.v (ell (F.pi F.v) h) else 1
  have key := fun V => exists_kap (UpG (k + 1) K) (H V) (tp F.pi (a0 F k) V) (fun n => F.ps V (Lo.sd n)) (β V)
    (fun a ha b hb => by rw [sd_mul ha hb, ps_add])
    (fun a ha b hb => by
      simp only [β, H] at *
      split_ifs at *
      · obtain ⟨o, ho, e⟩ := ell_mul (unV hF F.v) ha hb
        rw [e, ps_add, ps_add, show F.ps F.v o = 1 from (frame_v hF g1).2.2.2.2.1 o ho, mul_one]
      · simp)
    (by rw [sd_one, ps_zero]) (by simp [β, ell, sd_one, ps_zero])
    (fun n hn h hh e => by
      have e1 : n = tp F.pi (a0 F k) V * h * (tp F.pi (a0 F k) V)⁻¹ := by rw [← e]; simp
      have e2 : h = (tp F.pi (a0 F k) V)⁻¹ * n * (tp F.pi (a0 F k) V)⁻¹⁻¹ := by rw [e1]; group
      have hu : Lo.Up h := by rw [e2, tp, pw_inv_eq_pw_neg, pw_inv_eq_pw_neg]; exact up_conj _ hn
      simp only [tp, a0_apply] at e1
      rw [e1, sd_conj]
      simp only [β, H] at *
      split_ifs at * with hV
      · subst hV
        rw [K0_eq F vS, D_T hF vT, ell, up_sub hu (Fin.zero_le _)]; simp
      · obtain ⟨ψ, a, b⟩ := (frame hF g1 V).2
        rw [Finsupp.single_eq_of_ne hV, add_zero, ← b]
        exact a.2.2.2.2.1 _ (sum_mem fun i _ => (mem_Kg_iff_integral_and_inv_integral.1 hh).1 _ _))
  choose κ k1 k2 k3 k4 using key
  refine ⟨fun g => ∏ V ∈ F.T, κ V (g V), fun g => Finset.prod_congr rfl fun V hV => by rw [on, if_pos hV], fun n g hn => ?_, by simp [k1], fun g h hS hv => ?_, fun g hg => ?_⟩
  · rw [unipotentCharacter_on_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun V _ => k2 V _ (hn.2 V) _
  · simp only [AdditiveCharacterFrame.T, Finset.prod_insert vS, Pi.mul_apply]
    rw [k3 F.v _ (by simp only [H, if_pos]; exact hv), ← mul_assoc]
    congr 1
    · simp [β, ell]
    · refine Finset.prod_congr rfl fun V hV => ?_
      have : V ≠ F.v := fun e => vS (e ▸ hV)
      rw [k3 V _ (by simp only [H, if_neg this]; exact hS V hV)]; simp [β, this]
  · have : ∀ V, ∃ n h, Lo.Up n ∧ h ∈ H V ∧ (V ∉ F.T → n = 1) ∧ (V ∈ F.T → g V = n * tp F.pi (a0 F k) V * h) := fun V => by
      by_cases hV : V ∈ F.T
      · obtain ⟨n, hn, h, hh, e⟩ := k4 V _ (Finset.prod_ne_zero_iff.1 hg V hV)
        exact ⟨n, h, hn, hh, fun c => (c hV).elim, fun _ => e⟩
      · exact ⟨1, 1, up_one, one_mem _, fun _ => rfl, fun c => (hV c).elim⟩
    choose n h a b c d using this
    refine ⟨n, h, ⟨ad_fin F.T fun V hV => c V hV ▸ one_mem _, a⟩, fun V hV => ?_, by have := b F.v; simp only [H, if_pos] at this; exact this, funext fun V => ?_⟩
    · have : V ≠ F.v := fun e => vS (e ▸ hV)
      simpa only [H, if_neg this] using b V
    · simp only [on]; split_ifs with hV; exacts [d V hV, rfl]
omit hF
theorem on_mul (g h : Fam ka K k) : on F (g * h) = on F g * on F h := funext fun V => by simp only [on, Pi.mul_apply]; split_ifs <;> simp
theorem kap_congr {t : Fam ka K (k + 1)} {κ} (h : Kap F t κ) {g g'} (e : ∀ V ∈ F.T, g V = g' V) : κ g = κ g' := by
  rw [h.1 g, h.1 g']; congr 1; funext V; simp only [on]; split_ifs with hV; exacts [e V hV, rfl]
theorem kap_tr {t : Fam ka K (k + 1)} {κ} (h : Kap F t κ) {τ : Fam ka K (k + 1)} (h1 : ∀ z ∈ F.S, τ z = 1) (h2 : NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v)) {C : Om} (hC : C ≠ 0) :
    Kap F (t * τ) fun g => C * κ (g * τ⁻¹) := by
  refine ⟨fun g => congrArg _ (kap_congr h fun V hV => by simp [on, hV]), fun n g hn => by simp only [mul_assoc n, h.2.1 _ _ hn]; ring,
    by simpa [hC] using h.2.2.1, fun g u hS hv => ?_, fun g hg => ?_⟩
  · have := h.2.2.2.1 (g * τ⁻¹) (τ * u * τ⁻¹) (fun z hz => by simpa [h1 z hz] using hS z hz) ((h2 _).1.2 hv)
    have e := (h2 (u F.v)).2
    simp only [ell] at e
    simp only [Pi.mul_apply, Pi.inv_apply, e] at this
    dsimp only
    rw [show g * u * τ⁻¹ = g * τ⁻¹ * (τ * u * τ⁻¹) by group, this]; ring
  · obtain ⟨n, u, a, b, c, d⟩ := h.2.2.2.2 _ (right_ne_zero_of_mul hg)
    refine ⟨n, τ⁻¹ * u * τ, a, fun z hz => by simpa [h1 z hz] using b z hz, (h2.inv _).2 c, ?_⟩
    rw [show n * (t * τ) * (τ⁻¹ * u * τ) = n * t * u * τ by group, on_mul, ← d, ← on_mul]; simp
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
