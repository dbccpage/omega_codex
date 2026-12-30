import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.NewtonBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.InvertiblePart
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)} {p : ℕ} [Fact p.Prime]

structure Ctx (σ : LocalCorrespondence.Irr x (m + 1)) (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (ι : Ql p ≃+* ℂ) (s : Fin (m + 1) → ℝ) : Prop where
  hχ : IsChi c ϖ χ
  hc : 1 ≤ c
  hm : 1 ≤ m
  hI : Set.InjOn (jacquetQuotientMap σ) (InvertiblePartEigenspace σ m c ϖ χ)
  hS : jacquetQuotientMap σ '' InvertiblePartEigenspace σ m c ϖ χ = (JacquetModuleEigenspace σ m χ : Set (Jac σ m))
  hF : ∀ (l : GeneralLinearSucc x m) (v : σ.V), Pos m ϖ l → jacquetQuotientMap σ (star σ m l v) = (idx (x := x) (n := m + 1) m l : ℂ) • jacquetQuotientMap σ (σ.π l v)
  hq : 0 < val ι (x.q : ℂ)
  hs : ∀ k k' : Fin (m + 1), k.val + 1 = k'.val → s k + 2 * val ι (x.q : ℂ) ≤ s k'
  hcc : ∀ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω → val ι (ω ϖ : ℂ) = ∑ k : Fin (m + 1) with k.val < m + 1, s k
  hint : ∀ (i : ℕ) (v : σ.V) (e : ℂ), 0 < i → i < m + 1 → v ≠ 0 → v ∈ InvertiblePartEigenspace σ m c ϖ χ →
    e ≠ 0 → GEv (hkJ σ m χ (lp i ϖ)) e v →
      val ι (x.q : ℂ) * ((i : ℝ) * (((m + 1 : ℕ) : ℝ) - i) / 2) + (∑ k : Fin (m + 1) with k.val < i, s k) ≤ val ι e

abbrev PartialSum₂ (s : Fin (m + 1) → ℝ) (i : ℕ) : ℝ := ∑ k : Fin (m + 1) with k.val < i, s k
abbrev sq (x : LocalCorrespondence.LF) : ℂ := ((Real.sqrt (x.q : ℝ) : ℝ) : ℂ)

theorem sq_ne : sq x ≠ 0 := by
  simp only [sq, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.2 (Nat.cast_pos.2 q_pos)).ne'

theorem sq_sq : sq x * sq x = (x.q : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp

theorem chP_eq (A : Fin m → x.K →*₀ ℂ) (j : ℕ) : chP (n := m + 1) ϖ m A j =
    sq x ^ (j * (m - j)) / sq x ^ j * (Finset.univ.val.map fun k => A k ϖ).esymm j := by
  rw [chP, show m + 1 - m = 1 by omega, mul_one]

def b0 : Fin (m + 1 - m) := ⟨0, by omega⟩
theorem b0_eq (k : Fin (m + 1 - m)) : k = b0 := Fin.ext (by have := k.isLt; simp [b0]; omega)

theorem chM_eq (B : Fin (m + 1 - m) → x.K →*₀ ℂ) : chM (n := m + 1) ϖ m B 1 = sq x ^ m * B b0 ϖ := by
  have hu : (Finset.univ : Finset (Fin (m + 1 - m))) = {b0} := Finset.ext fun k => by simp [b0_eq k]
  rw [chM, hu, show 1 * (m + 1 - m - 1) = 0 by omega, pow_zero, one_mul, one_mul]
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem mem_maxGenEigenspace_restrict_iff {W : Type} [AddCommGroup W] [Module ℂ W] {E : Submodule ℂ W} {f : W →ₗ[ℂ] W} (hf : ∀ v ∈ E, f v ∈ E)
    (e : ℂ) {v : W} (hv : v ∈ E) : (⟨v, hv⟩ : E) ∈ Module.End.maxGenEigenspace (f.restrict hf) e ↔ GEv (⇑f) e v := by
  rw [← genEigenvector_iff_mem_maxGenEigenspace]
  have := genEigenvector_map_iff E.subtype (f := ⇑(f.restrict hf)) (g := f) (E := ⊤) (Set.injOn_of_injective Subtype.val_injective)
    (fun _ _ => trivial) one_ne_zero (fun w _ => (one_smul ℂ _).symm) e (Submodule.mem_top (x := (⟨v, hv⟩ : E)))
  rwa [one_mul] at this

theorem common_eigen {V : Type} [AddCommGroup V] [Module ℂ V] {f g : Module.End ℂ V} (h : Commute f g) {a b : ℂ} {y : V}
    (hy : y ≠ 0) (hf : GEv (⇑f) a y) (hg : GEv (⇑g) b y) : ∃ z ≠ 0, f z = a • z ∧ g z = b • z := by
  have step : ∀ (f g : Module.End ℂ V), Commute f g → ∀ a b y, y ≠ 0 → GEv (⇑f) a y → GEv (⇑g) b y →
      ∃ z ≠ 0, f z = a • z ∧ GEv (⇑g) b z := by
    intro f g h a b y hy hf hg
    obtain ⟨k, hk⟩ := hf
    induction k generalizing y with
    | zero => exact absurd hk hy
    | succ k ih =>
      by_cases hz : f y - a • y = 0
      · exact ⟨y, hy, sub_eq_zero.1 hz, hg⟩
      · refine ih _ hz ?_ (by rw [Function.iterate_succ_apply] at hk; exact hk)
        rw [genEigenvector_iff_mem_maxGenEigenspace] at hg ⊢
        refine sub_mem ?_ (Submodule.smul_mem _ a hg)
        exact Module.End.mapsTo_maxGenEigenspace_of_comm h.symm b hg
  obtain ⟨z, hz, hz1, hz2⟩ := step f g h a b y hy hf hg
  obtain ⟨w, hw, hw1, hw2⟩ := step g f h.symm b a z hz hz2 ⟨1, by simp [hz1]⟩
  by_cases e : f w = a • w
  · exact ⟨w, hw, e, hw1⟩
  · obtain ⟨k, hk⟩ := hw2
    clear e
    induction k generalizing w with
    | zero => exact absurd hk hw
    | succ k ih =>
      by_cases e : f w - a • w = 0
      · exact ⟨w, hw, sub_eq_zero.1 e, hw1⟩
      · refine ih _ e ?_ (by rw [Function.iterate_succ_apply] at hk; exact hk)
        rw [map_sub, map_smul, show g (f w) = f (g w) from (LinearMap.congr_fun h.eq w).symm, hw1, map_smul, smul_sub, smul_comm]

variable {ι : Ql p ≃+* ℂ} {s : Fin (m + 1) → ℝ} (C : Ctx σ c ϖ χ ι s)
include C

theorem int_bound {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ m) {e : ℂ} {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) (h0 : y ≠ 0) (he : e ≠ 0)
    (h : GEv (⇑(HeckeJacquetOperator C.hχ hj σ)) e y) :
    val ι (x.q : ℂ) * ((j : ℝ) * ((m : ℝ) + 1 - j) / 2) + PartialSum₂ s j ≤ j * val ι (x.q : ℂ) + val ι e := by
  rw [← SetLike.mem_coe, ← C.hS] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  have hq : ((x.q : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 q_pos.ne'
  have := C.hint j v ((x.q : ℂ) ^ j * e) h1 (by omega) (fun h => h0 (by rw [h, map_zero])) hv
    (mul_ne_zero (pow_ne_zero _ hq) he) ((genEigenvector_heckeOperator_iff C.hχ C.hc C.hI C.hF hj e (v := v) hv).2 h)
  rw [val_mul ι (pow_ne_zero _ hq) he, val_pow] at this
  push_cast at this
  linarith

theorem top_ne {e : ℂ} {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) (h0 : y ≠ 0) (h : GEv (⇑(HeckeJacquetOperator C.hχ le_rfl σ)) e y) : e ≠ 0 := by
  rintro rfl
  rw [← SetLike.mem_coe, ← C.hS] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  have := (genEigenvector_centralBlockOperator_iff C.hχ C.hc C.hI C.hF 0 (v := v) hv).2 h
  rw [mul_zero] at this
  exact h0 (by rw [eq_zero_of_genEigenvector_centralBlockOperator_zero C.hχ C.hc (v := v) hv this, map_zero])

theorem prod_eq {a b : ℂ} {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) (h0 : y ≠ 0) (ha : GEv (⇑(HeckeJacquetOperator C.hχ le_rfl σ)) a y)
    (hb : GEv (⇑(LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m))) b y) : b ≠ 0 → val ι a + val ι b = PartialSum₂ s (m + 1) := by
  intro hb0
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.GenericIrreducibleCharacters.auxiliary_fact₂ σ
  have k1 : ∀ u ∈ JacquetModuleEigenspace σ m χ, HeckeJacquetOperator C.hχ le_rfl σ u ∈ JacquetModuleEigenspace σ m χ := fun u hu => HJ_mem_JE C.hχ C.hc C.hS C.hF le_rfl hu
  have k2 : ∀ u ∈ JacquetModuleEigenspace σ m χ, LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) u ∈ JacquetModuleEigenspace σ m χ :=
    fun u hu => PJ_mem_JE_of_central C.hχ C.hc lm_lev (fun h hh => lm_comm hh) hu
  obtain ⟨z, hz, z1, z2⟩ := common_eigen (f := (HeckeJacquetOperator C.hχ le_rfl σ).restrict k1) (g := (LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m)).restrict k2)
    (LinearMap.ext fun u => Subtype.ext (PJ_lm_HJ_comm C.hχ C.hc le_rfl u.1).symm) (y := (⟨y, hy⟩ : JacquetModuleEigenspace σ m χ))
    (fun h => h0 (congrArg Subtype.val h)) ((genEigenvector_iff_mem_maxGenEigenspace _ _ _).2 ((mem_maxGenEigenspace_restrict_iff k1 a hy).2 ha)) ((genEigenvector_iff_mem_maxGenEigenspace _ _ _).2 ((mem_maxGenEigenspace_restrict_iff k2 b hy).2 hb))
  have e1 : HeckeJacquetOperator C.hχ le_rfl σ z.1 = a • z.1 := congrArg Subtype.val z1
  have e2 : LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) z.1 = b • z.1 := congrArg Subtype.val z2
  have := HJ_PJ_lm_eq_centralCharacter_smul C.hχ C.hc hω z.2
  rw [e2, map_smul, e1, smul_smul] at this
  have hz' : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  have e3 := smul_left_injective ℂ hz' this
  have ha0 : a ≠ 0 := top_ne C hy h0 ha
  rw [← val_mul ι ha0 hb0, mul_comm, e3]
  exact C.hcc ω hω

theorem mono (k : Fin (m + 1)) (hk : k.val < m) : s k ≤ s ⟨m - 1, by omega⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, k.val + d = m - 1 := ⟨m - 1 - k.val, by omega⟩
  induction d generalizing k with
  | zero => exact le_of_eq (congrArg s (Fin.ext hd))
  | succ d ih =>
    have := C.hs k ⟨k.val + 1, by omega⟩ rfl
    have := ih ⟨k.val + 1, by omega⟩ (by simp; omega) (by simp; omega)
    linarith [C.hq]

omit C in
theorem partialSum_succ_eq_add {i : ℕ} (hi : i ≤ m) : PartialSum₂ s (i + 1) = PartialSum₂ s i + s ⟨i, by omega⟩ := by
  rw [PartialSum₂, PartialSum₂, show ({k : Fin (m + 1) | k.val < i + 1} : Finset _) = insert ⟨i, by omega⟩ ({k : Fin (m + 1) | k.val < i} : Finset _) by
    ext k; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
  ring

theorem partialSum_sub_le_mul_last : ∀ j < m, PartialSum₂ s m - PartialSum₂ s j ≤ ((m : ℝ) - j) * s ⟨m - 1, by omega⟩ := by
  intro j hj
  have : ∀ d i, i + d = m → PartialSum₂ s m - PartialSum₂ s i ≤ (d : ℝ) * s ⟨m - 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro i hi; obtain rfl : i = m := hi; simp
    | succ d ih =>
      intro i hi
      have := ih (i + 1) (by omega)
      have := mono C ⟨i, by omega⟩ (by simp; omega)
      rw [partialSum_succ_eq_add (by omega : i ≤ m)] at *
      push_cast
      linarith
  have := this (m - j) j (by omega)
  rwa [Nat.cast_sub hj.le] at this

theorem A_ne {A : Fin m → x.K →*₀ ℂ} (k : Fin m) : A k ϖ ≠ 0 := by
  have := C.hm
  exact chi_ne _ ϖ.ne_zero

theorem good {A : Fin m → x.K →*₀ ℂ} {B : Fin (m + 1 - m) → x.K →*₀ ℂ} (h : JacquetGenEigenspace σ ϖ χ m A B ≠ ⊥) :
    val ι ((Finset.univ.val.map fun k => A k ϖ).esymm m) + val ι (B b0 ϖ) = PartialSum₂ s (m + 1) ∧
    (val ι ((Finset.univ.val.map fun k => A k ϖ).esymm m) = PartialSum₂ s m →
      (∀ k, val ι (A k ϖ) ≤ s ⟨m - 1, by omega⟩) ∧ Apart ϖ m A B) := by
  obtain ⟨y, ⟨hy, hA, hB⟩, h0⟩ : ∃ y, (y ∈ JacquetModuleEigenspace σ m χ ∧
      (∀ j, 1 ≤ j → j ≤ m → GEv (hkQ σ m χ (lp j ϖ)) (chP (n := m + 1) ϖ m A j) y) ∧
      (∀ j, 1 ≤ j → j ≤ m + 1 - m → GEv (hkQ σ m χ (lm m j ϖ)) (chM ϖ m B j) y)) ∧ y ≠ 0 := by
    by_contra c'
    push_neg at c'
    exact h (Submodule.span_eq_bot.2 fun y hy => c' y hy)
  have hA' : ∀ j, 1 ≤ j → ∀ hj : j ≤ m, GEv (⇑(HeckeJacquetOperator C.hχ hj σ)) (chP (n := m + 1) ϖ m A j) y := fun j h1 hj => by
    have := hA j h1 hj
    rwa [funext (heckeOnJacquet_eq_heckeJacquetOperator (σ := σ) C.hχ hj)] at this
  have hB' : GEv (⇑(LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m))) (sq x ^ m * B b0 ϖ) y := by
    rw [← chM_eq]
    refine (genEigenvector_congr (E := JacquetModuleEigenspace σ m χ) (fun u hu => heckeOnJacquet_eq_leviJacquetAction_of_central C.hχ _ lm_lev (fun g hg => lm_comm hg)
      (by rw [lm_apply, if_pos rfl, if_pos rfl, C.hχ.2.1]) hu) (fun u hu => PJ_mem_JE_of_central C.hχ C.hc lm_lev (fun h hh => lm_comm hh) hu) _ hy).1
      (hB 1 le_rfl (by omega))
  have hem : (Finset.univ.val.map fun k => A k ϖ).esymm m ≠ 0 := by
    rw [esymm_card]; exact Finset.prod_ne_zero_iff.2 fun k _ => A_ne C k
  have hB0 : B b0 ϖ ≠ 0 := chi_ne _ ϖ.ne_zero
  have hsq : ∀ k : ℕ, sq x ^ k ≠ 0 := fun k => pow_ne_zero _ sq_ne
  have hvs : val ι (sq x) = val ι (x.q : ℂ) / 2 := val_sqrt ι x.q
  have hp := prod_eq C hy h0 (hA' m C.hm le_rfl) hB' (mul_ne_zero (hsq m) hB0)
  rw [chP_eq, Nat.sub_self, mul_zero, pow_zero, val_mul ι (one_div_ne_zero (hsq m)) hem, val_mul ι (hsq m) hB0,
    one_div, val_inv, val_pow] at hp
  refine ⟨by linarith, fun hsel => ?_⟩
  have hle : ∀ k, val ι (A k ϖ) ≤ s ⟨m - 1, by omega⟩ := by
    refine newton ι (fun k => A k ϖ) (fun k => A_ne C k) (PartialSum₂ s) _ (by simp [PartialSum₂]) (partialSum_sub_le_mul_last C) ?_ hsel
    intro j h1 hj hne
    have := int_bound C h1 hj hy h0 (by rw [chP_eq]; exact mul_ne_zero (div_ne_zero (hsq _) (hsq _)) hne) (hA' j h1 hj)
    rw [chP_eq, val_mul ι (div_ne_zero (hsq _) (hsq _)) hne, val_div ι (hsq _) (hsq _), val_pow, val_pow, hvs,
      Nat.cast_mul, Nat.cast_sub hj] at this
    linarith
  refine ⟨hle, fun k l _ => ?_⟩
  rw [b0_eq l]
  have h2 : val ι (B b0 ϖ) = s (LastIndex₄ m) := by
    have := partialSum_succ_eq_add (s := s) (le_refl m)
    rw [show LastIndex₄ m = (⟨m, by omega⟩ : Fin (m + 1)) from rfl]
    linarith
  have h3 : s ⟨m - 1, by omega⟩ + 2 * val ι (x.q : ℂ) ≤ s (LastIndex₄ m) := C.hs _ _ (by simp; have := C.hm; omega)
  have := hle k
  have := C.hq
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q_pos.ne'
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> replace e := congrArg (val ι) e <;>
    (try simp only [val_mul ι hq0 (A_ne C k), val_mul ι hq0 hB0] at e) <;> linarith

theorem pair_of {α : ℕ → ℂ} {β : ℂ} {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) (h0 : y ≠ 0)
    (hα : ∀ j, 1 ≤ j → ∀ hj : j ≤ m, GEv (⇑(HeckeJacquetOperator C.hχ hj σ)) (α j) y) (hβ : GEv (⇑(LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m))) β y)
    (hsel : val ι ((x.q : ℂ) ^ m * α m) = val ι (x.q : ℂ) * ((m : ℝ) / 2) + PartialSum₂ s m) :
    ∃ A B, IsPair (n := m + 1) χ m A B ∧ y ∈ JacquetGenEigenspace σ ϖ χ m A B ∧
      val ι ((Finset.univ.val.map fun k => A k ϖ).esymm m) = PartialSum₂ s m := by
  have hu := C.hχ.1
  obtain ⟨R, hR⟩ := exists_esymm m (fun j => α j * sq x ^ j / sq x ^ (j * (m - j)))
  have hsq : ∀ k : ℕ, sq x ^ k ≠ 0 := fun k => pow_ne_zero _ sq_ne
  have ha0 : α m ≠ 0 := top_ne C hy h0 (hα m C.hm le_rfl)
  have hRm := hR m C.hm le_rfl
  have hR0 : ∀ k, R k ≠ 0 := by
    intro k hk
    rw [esymm_card, Finset.prod_eq_zero (Finset.mem_univ k) hk] at hRm
    exact div_ne_zero (mul_ne_zero ha0 (hsq _)) (hsq _) hRm.symm
  have hb0 : β ≠ 0 := by
    rintro rfl
    have k2 : ∀ u ∈ JacquetModuleEigenspace σ m χ, LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) u ∈ JacquetModuleEigenspace σ m χ :=
      fun u hu => PJ_mem_JE_of_central C.hχ C.hc lm_lev (fun h hh => lm_comm hh) hu
    obtain ⟨k, hk⟩ := hβ
    have : ∀ k (u : Jac σ m), (fun w => LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) w - (0 : ℂ) • w)^[k] u = 0 → u = 0 := by
      intro k
      induction k with
      | zero => exact fun u h => h
      | succ k ih =>
        intro u h
        rw [Function.iterate_succ_apply] at h
        have h1 := ih _ h
        simp only [zero_smul, sub_zero] at h1
        have h2 := congrArg (LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m)⁻¹) h1
        rw [map_zero, ← leviJacquetAction_mul hu (lev_inv hu lm_lev) lm_lev, inv_mul_cancel] at h2
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ u
        rwa [PJ_jacquetQuotientMap (isLev_iff.2 fun a ha => ⟨Matrix.one_apply_ne ha, Matrix.one_apply_ne (Ne.symm ha)⟩), map_one] at h2
    exact h0 (this k y hk)
  refine ⟨fun k => unramifiedTwistCharacter₂ 1 (hR0 k), fun _ => unramifiedTwistCharacter₂ χ (div_ne_zero hb0 (hsq m)), ⟨fun k u h => ?_, fun k u h => ?_⟩, ?_, ?_⟩
  · rw [chOf_apply_of_valuation_eq_one _ _ h, triv_of_one (fun e => by simp [e] at h)]
  · rw [chOf_apply_of_valuation_eq_one _ _ h]
  · refine Submodule.subset_span ⟨hy, fun j h1 hj => ?_, fun j h1 hj => ?_⟩
    · rw [funext (heckeOnJacquet_eq_heckeJacquetOperator (σ := σ) C.hχ hj), chP_eq, funext fun k => chOf_apply_uniformizer 1 (hR0 k) hu (triv_of_one ϖ.ne_zero), hR j h1 hj]
      convert hα j h1 hj using 2
      field_simp [sq_ne (x := x)]
    · obtain rfl : j = 1 := by omega
      refine (genEigenvector_congr (E := JacquetModuleEigenspace σ m χ) (fun u hu => heckeOnJacquet_eq_leviJacquetAction_of_central C.hχ _ lm_lev (fun g hg => lm_comm hg)
        (by rw [lm_apply, if_pos rfl, if_pos rfl, C.hχ.2.1]) hu) (fun u hu => PJ_mem_JE_of_central C.hχ C.hc lm_lev (fun h hh => lm_comm hh) hu) _ hy).2 ?_
      rw [chM_eq, chOf_apply_uniformizer χ _ hu C.hχ.2.1]
      convert hβ using 2
      field_simp [sq_ne (x := x)]
  · rw [funext fun k => chOf_apply_uniformizer 1 (hR0 k) hu (triv_of_one ϖ.ne_zero), hRm, Nat.sub_self, mul_zero, pow_zero, div_one,
      val_mul ι ha0 (hsq m), val_pow, show val ι (sq x) = val ι (x.q : ℂ) / 2 from val_sqrt ι x.q]
    rw [val_mul ι (pow_ne_zero _ (Nat.cast_ne_zero.2 q_pos.ne')) ha0, val_pow] at hsel
    linarith
end ArtinGaloisProofs.f42
