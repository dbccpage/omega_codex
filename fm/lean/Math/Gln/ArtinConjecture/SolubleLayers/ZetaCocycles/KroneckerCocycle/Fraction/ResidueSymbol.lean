import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Wiebe

noncomputable section
open Matrix

namespace ArtinSoluble.Z.K.Fr
variable {J O O' : Type} [Fintype J] [CommRing O] [CommRing O']

def mon (w : J → O) (k : J → ℕ) : O := ∏ j, w j ^ k j

abbrev sp (a : J → O) : Ideal O := .span (.range a)

variable {a b : J → O} {F : O} {r : ℕ} {k : J → ℕ}

theorem mem_spanRange_self (a : J → O) (j) : a j ∈ sp a := Ideal.subset_span ⟨j, rfl⟩
theorem spanRange_le {I : Ideal O} (h : ∀ j, a j ∈ I) : sp a ≤ I := Ideal.span_le.2 (Set.range_subset_iff.2 h)
theorem mem_spanRange_iff : F ∈ sp a ↔ ∃ c : J → O, ∑ j, c j * a j = F := Ideal.mem_span_range_iff_exists_fun
theorem mon_add (k l : J → ℕ) : mon a (k + l) = mon a k * mon a l := by simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_mem {j} (h : r < k j) : mon a k ∈ sp (a ^ (r + 1)) :=
  Ideal.prod_mem _ (Finset.mem_univ j) (Ideal.pow_mem_of_pow_mem _ (mem_spanRange_self (a ^ (r + 1)) j) h)

theorem mul_mon_mem (h : F ∈ sp (a ^ (r + 1))) (s : ℕ) : F * mon a (fun _ => s) ∈ sp (a ^ (r + s + 1)) :=
  spanRange_le (I := Submodule.comap (LinearMap.mulRight O (mon a fun _ => s)) (sp (a ^ (r + s + 1))))
    (fun j => Ideal.mem_of_dvd (sp (a ^ (r + s + 1))) (by
      rw [add_right_comm, pow_add]; exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (a · ^ s) (Finset.mem_univ j))) (mem_spanRange_self _ j)) h

theorem exists_mat (h : ∀ j, b j ∈ sp a) : ∃ C : Matrix J J O, C *ᵥ a = b := by
  choose C h using fun j => mem_spanRange_iff.1 (h j)
  exact ⟨C, funext h⟩

def sat (a : J → O) : Ideal O where
  carrier := {F | ∃ r : ℕ, F * mon a (fun _ => r) ∈ sp (a ^ (r + 1))}
  zero_mem' := ⟨0, by simp⟩
  smul_mem' c _ := fun ⟨r, h⟩ => ⟨r, by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h⟩
  add_mem' := fun ⟨r, h⟩ ⟨s, k⟩ => ⟨r + s, by
    convert add_mem (mul_mon_mem h s) (add_comm s r ▸ mul_mon_mem k r) using 1
    rw [← Pi.add_def, mon_add]; ring⟩

variable [Algebra ℂ O] [Algebra ℂ O'] [DecidableEq J]

variable (J O) in
structure Coord where
  w : J → O
  top : ℕ → O →ₗ[ℂ] ℂ
  top_mem : ∀ {r F}, F ∈ sp (w ^ (r + 1)) → top r F = 0
  top_mon : ∀ r k, top r (mon w k) = if ∀ j, k j = r then 1 else 0
  had : ∀ F, ∃ c : ℂ, F - c • 1 ∈ sp w
  scale : ∃ s : O →ₐ[ℂ] O, ∀ j, s (w j) = (2 : ℂ) • w j

namespace Coord
variable (R : Coord J O) {C : Matrix J J O}

theorem ind (r : ℕ) (S : Submodule ℂ O) (h : ∀ F ∈ sp (R.w ^ (r + 1)), F ∈ S) (m : ∀ k, (∀ j, k j ≤ r) → mon R.w k ∈ S) (F) : F ∈ S := by
  suffices ∀ n k F, ∑ j, (r + 1 - k j) = n → F * mon R.w k ∈ S by simpa [mon] using this _ 0 F rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rintro k F rfl
  by_cases! l : ∃ j, r < k j
  · exact h _ (Ideal.mul_mem_left _ _ (mon_mem l.choose_spec))
  obtain ⟨c, hc⟩ := R.had F
  obtain ⟨g, e⟩ := mem_spanRange_iff.1 hc
  rw [← add_eq_of_eq_sub e, add_mul, smul_one_mul, Finset.sum_mul]
  refine add_mem (sum_mem fun j _ => ?_) (S.smul_mem _ (m k l))
  have := ih _ (Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_left le_add_self _) ⟨j, by have := l j; simp; omega⟩) (Pi.single j 1 + k) (g j) rfl
  rwa [mon_add, show mon R.w (Pi.single j 1) = R.w j by simp [mon, Pi.single_apply], ← mul_assoc] at this

theorem eq_top (r : ℕ) (t : O →ₗ[ℂ] ℂ) (c : ℂ) (h : ∀ F ∈ sp (R.w ^ (r + 1)), t F = 0)
    (m : ∀ k, (∀ j, k j ≤ r) → t (mon R.w k) = if ∀ j, k j = r then c else 0) (F) : t F = c * R.top r F :=
  R.ind r (LinearMap.eqLocus t (c • R.top r)) (fun F a => by simp [h F a, R.top_mem a]) (fun k a => by simp [m k a, R.top_mon]) F

theorem top_add (r s : ℕ) (F) : R.top (r + s) (F * mon R.w fun _ => s) = R.top r F :=
  (R.eq_top r (R.top (r + s) ∘ₗ .mulRight ℂ (mon R.w fun _ => s)) 1 (fun _ h => R.top_mem (mul_mon_mem h s))
    (fun k _ => by simp [← mon_add, R.top_mon]) F).trans (one_mul _)

theorem expand (r : ℕ) (F) :
    F - ∑ m : J → Fin (r + 1), R.top r (F * mon R.w (m ·)) • mon R.w (r - m ·) ∈ sp (R.w ^ (r + 1)) := by
  have := R.ind r (((sp (R.w ^ (r + 1))).restrictScalars ℂ).comap
    (LinearMap.id - ∑ m : J → Fin (r + 1), (R.top r ∘ₗ .mulRight ℂ (mon R.w (m ·))).smulRight (mon R.w (r - m ·))))
    (fun F h => by simpa [R.top_mem (Ideal.mul_mem_right _ _ h)]) (fun k h => by
      have : ∀ m : J → Fin (r + 1), (∀ j, k j + m j = r) ↔ m = fun j => ⟨r - k j, by omega⟩ := fun m => by
        simp only [funext_iff, Fin.ext_iff]; exact forall_congr' fun j => by have := h j; omega
      simp [← mon_add, R.top_mon, this, Nat.sub_sub_self (h _)]) F
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.sum_apply] at this; exact this

def Par (a : J → O) : Prop := ∃ (r : ℕ) (C : Matrix J J O), C *ᵥ a = R.w ^ (r + 1)

theorem _root_.ArtinSoluble.Z.K.Fr.exists_pow (h : ∀ j, b j ∈ (sp a).radical) : ∃ (r : ℕ) (C : Matrix J J O), C *ᵥ a = b ^ (r + 1) := by
  choose n h using h
  obtain ⟨r, hr⟩ := Finite.exists_le n
  exact ⟨r, exists_mat fun j => Ideal.pow_mem_of_pow_mem _ (h j) (Nat.le_succ_of_le (hr j))⟩

variable {R} in
theorem Par.of (h : R.Par a) (k : ∀ j, a j ∈ (sp b).radical) : R.Par b :=
  let ⟨r, C, e⟩ := h
  exists_pow fun j => Ideal.radical_le_radical_iff.2 (spanRange_le k) ⟨r + 1, mem_spanRange_iff.2 ⟨C j, congrFun e j⟩⟩

variable {R} in
theorem Par.pow (h : R.Par a) (r : ℕ) : R.Par (a ^ r) := h.of fun j => ⟨r, mem_spanRange_self (a ^ r) j⟩

open Classical in
def res (a : J → O) : O →ₗ[ℂ] ℂ := if h : R.Par a then R.top h.choose ∘ₗ .mulRight ℂ h.choose_spec.choose.det else 0

theorem res_eq (h : C *ᵥ a = R.w ^ (r + 1)) (F) : R.res a F = R.top r (F * C.det) := by
  have up : ∀ {C : Matrix J J O} {r : ℕ} (s : ℕ), C *ᵥ a = R.w ^ (r + 1) → ∃ D : Matrix J J O, D *ᵥ a = R.w ^ (r + s + 1) ∧
      R.top r (F * C.det) = R.top (r + s) (F * D.det) := fun {C r} s h =>
    ⟨diagonal (R.w ^ s) * C, by rw [← mulVec_mulVec, h]; ext; simp [mulVec_diagonal]; ring,
      by rw [← R.top_add r s, det_mul, det_diagonal, mul_assoc, mul_comm C.det]; rfl⟩
  have k : R.Par a := ⟨r, C, h⟩
  obtain ⟨A, hA, e⟩ := up r k.choose_spec.choose_spec
  obtain ⟨B, hB, e'⟩ := up k.choose h
  rw [add_comm r] at hB e'
  rw [res, dif_pos k, e']
  refine e.trans ?_
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← R.top_add _ (k.choose + r + 1), mul_assoc]
  refine R.top_mem (Ideal.mul_mem_left _ _ ?_)
  rw [show k.choose + r + (k.choose + r + 1) + 1 = (k.choose + r + 1) * 2 by ring, pow_mul]
  exact ArtinSoluble.C.Rec.Div.wiebe hA hB

variable {R}

theorem Par.transform (h : R.Par b) (e : C *ᵥ a = b) (F) : R.res b (F * C.det) = R.res a F := by
  obtain ⟨r, D, h⟩ := h
  rw [R.res_eq h, R.res_eq (C := D * C) (r := r) (by rw [← mulVec_mulVec, e, h]), det_mul, mul_assoc, mul_comm C.det]

theorem Par.res_pow (h : R.Par a) (r : ℕ) (F) : R.res (a ^ (r + 1)) (F * mon a fun _ => r) = R.res a F := by
  rw [← (h.pow (r + 1)).transform (C := diagonal (a ^ r)) (a := a) (by ext; simp [mulVec_diagonal, pow_succ]), det_diagonal]; rfl

theorem Par.res_mem (h : R.Par a) (m : F ∈ sp a) : R.res a F = 0 := by
  obtain ⟨r, C, h⟩ := h
  rw [R.res_eq h, mul_comm]
  exact R.top_mem (ArtinSoluble.C.Rec.Div.det_mul_mem C a (fun j => h ▸ mem_spanRange_self _ j) m)

theorem _root_.ArtinSoluble.Z.K.Fr.mem_sat (h : C *ᵥ a = b) (k : ∀ j, a j ∈ (sp b).radical) (m : F * C.det ∈ sp b) : F ∈ sat a := by
  obtain ⟨r, D, e⟩ := exists_pow k
  have h1 := mul_mon_mem (a := a) (r := r) (ArtinSoluble.C.Rec.Div.det_mul_mem D b (fun j => e ▸ mem_spanRange_self _ j) m) (r + 1)
  have h2 : ((D * C).det - (diagonal (a ^ r)).det) * mon a (fun _ => r + 1) ∈ sp (a ^ (r + (r + 1) + 1)) := by
    rw [show r + (r + 1) + 1 = (r + 1) * 2 by ring, pow_mul]
    exact ArtinSoluble.C.Rec.Div.wiebe (x := a) (y := a ^ (r + 1)) (A := D * C) (B := diagonal (a ^ r)) (by rw [← mulVec_mulVec, h, e])
      (by ext; simp [mulVec_diagonal, pow_succ])
  refine ⟨r + (r + 1), ?_⟩
  convert sub_mem h1 (Ideal.mul_mem_left _ F h2) using 1
  rw [← Pi.add_def, mon_add, det_mul, det_diagonal]; simp only [mon, Pi.pow_apply]; ring

theorem _root_.ArtinSoluble.Z.K.Fr.map_mem_of_mem_spanRange (φ : O →ₐ[ℂ] O') {I : Ideal O'} (h : ∀ j, φ (a j) ∈ I) (m : F ∈ sp a) : φ F ∈ I := spanRange_le (I := I.comap φ) h m

theorem _root_.ArtinSoluble.Z.K.Fr.map_vec (φ : O →ₐ[ℂ] O') (h : C *ᵥ a = b ^ r) : φ.mapMatrix C *ᵥ φ ∘ a = (φ ∘ b) ^ r :=
  funext fun j => by simpa [mulVec, dotProduct] using congrArg φ (congrFun h j)

theorem Par.map (h : R.Par a) {R' : Coord J O'} (φ : O →ₐ[ℂ] O') (γ : GL J ℂ)
    (e : φ ∘ R.w = (algebraMap ℂ O').mapMatrix γ⁻¹.val *ᵥ R'.w) :
    R'.Par (φ ∘ a) ∧ ∀ F, R'.res (φ ∘ a) (φ F) = γ.val.det * R.res a F := by
  have e1 : (algebraMap ℂ O').mapMatrix γ.val *ᵥ φ ∘ R.w = R'.w ^ (0 + 1) := by
    rw [e, mulVec_mulVec, ← _root_.map_mul, γ.mul_inv, _root_.map_one, one_mulVec, pow_one]
  have pl : R'.Par (φ ∘ R.w) := ⟨_, _, e1⟩
  obtain ⟨r, C, h⟩ := h
  have pr := pl.pow (r + 1)
  refine ⟨pr.of fun j => Ideal.le_radical (mem_spanRange_iff.2 ⟨_, congrFun (map_vec φ h) j⟩), fun F => ?_⟩
  rw [← pr.transform (map_vec φ h), ← AlgHom.map_det, ← _root_.map_mul, R.res_eq h]
  refine R.eq_top r (R'.res _ ∘ₗ φ.toLinearMap) _
    (fun F m => pr.res_mem (map_mem_of_mem_spanRange φ (fun j => by simpa using mem_spanRange_self ((φ ∘ R.w) ^ (r + 1)) j) m)) (fun k le => ?_) _
  rw [LinearMap.comp_apply, show φ.toLinearMap (mon R.w k) = mon (φ ∘ R.w) k by simp [mon]]
  generalize φ ∘ R.w = l at *
  split_ifs with hk
  · rw [funext hk, ← one_mul (mon _ _), pl.res_pow, R'.res_eq e1, ← RingHom.map_det, one_mul, Algebra.algebraMap_eq_smul_one,
      _root_.map_smul, show R'.top 0 1 = 1 by simpa [mon] using R'.top_mon 0 0, smul_eq_mul, mul_one]
  obtain ⟨s, hs⟩ := R'.scale
  have sl : ∀ j, s (l j) = (2 : ℂ) • l j := by simp [e, mulVec, dotProduct, hs, Finset.smul_sum]
  have sm : ∀ {l : J → O'}, (∀ j, s (l j) = (2 : ℂ) • l j) → ∀ k, s (mon l k) = ((2 : ℂ) ^ ∑ j, k j) • mon l k := fun h k => by
    simp [mon, h, smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum]
  obtain ⟨n, D, hD⟩ := pr
  have a := R'.eq_top n (R'.top n ∘ₗ s.toLinearMap) (2 ^ (Fintype.card J * n))
    (fun F m => R'.top_mem (map_mem_of_mem_spanRange s (fun j => by
      rw [Pi.pow_apply, _root_.map_pow, hs, smul_pow]; exact Submodule.smul_of_tower_mem _ _ (mem_spanRange_self (R'.w ^ (n + 1)) j)) m))
    (fun k _ => by simp +contextual [sm hs, R'.top_mon]) (mon l k * D.det)
  have b := R'.res_eq (C := (2 ^ r / 2 ^ n : ℂ) • s.mapMatrix D) (a := l ^ (r + 1)) (r := n) (by
    have := map_vec s hD
    rw [show s ∘ (l ^ (r + 1)) = (2 ^ (r + 1) : ℂ) • l ^ (r + 1) by ext; simp [sl, smul_pow],
      show s ∘ R'.w = (2 : ℂ) • R'.w from funext hs, smul_pow, ← inv_smul_eq_iff₀ (by simp)] at this
    rw [← this, mulVec_smul, smul_mulVec, smul_smul]; congr 1; field_simp; ring) (mon l k)
  rw [det_smul_of_tower, ← AlgHom.map_det, mul_smul_comm, _root_.map_smul, smul_eq_mul, div_pow, ← pow_mul', ← pow_mul'] at b
  rw [← R'.res_eq hD, LinearMap.comp_apply, AlgHom.toLinearMap_apply, _root_.map_mul, sm sl, smul_mul_assoc, _root_.map_smul, smul_eq_mul] at a
  obtain ⟨j, hj⟩ := not_forall.1 hk
  have lt : ∑ j, k j < Fintype.card J * r := by simpa using Finset.sum_lt_sum (fun j _ => le j) ⟨j, Finset.mem_univ j, (le j).lt_of_ne hj⟩
  refine ((mul_eq_mul_right_iff (a := 2 ^ ∑ j, k j) (b := 2 ^ (Fintype.card J * r))).1 ?_).resolve_left
    (by exact_mod_cast (Nat.pow_lt_pow_right one_lt_two lt).ne)
  conv_lhs => rw [b, mul_left_comm, a]
  field_simp

end Coord
end ArtinSoluble.Z.K.Fr
