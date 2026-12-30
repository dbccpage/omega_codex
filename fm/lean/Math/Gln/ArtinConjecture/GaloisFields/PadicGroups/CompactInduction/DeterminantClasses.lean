import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5e_indep
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_one (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)

theorem norm_det_mul (g h : x.G n) : ‖(g * h).val.det‖ = ‖g.val.det‖ * ‖h.val.det‖ := by
  rw [Units.val_mul, Matrix.det_mul, norm_mul]

theorem cls_mul {i k : ℤ} {g h : x.G n} (hg : InCls i g) (hh : InCls k h) : InCls (i + k) (g * h) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  refine ⟨a + b, ?_⟩
  rw [norm_det_mul, ha, hb, ← zpow_add₀ (zero_lt_one.trans (q_one x)).ne']
  congr 1
  ring

theorem cls_one : InCls 0 (1 : x.G n) := ⟨0, by simp⟩

theorem cls_inv {i : ℤ} {g : x.G n} (hg : InCls i g) : InCls (-i) g⁻¹ := by
  obtain ⟨a, ha⟩ := hg
  have h1 : ‖(g⁻¹ : x.G n).val.det‖ * ‖g.val.det‖ = 1 := by rw [← norm_det_mul, inv_mul_cancel]; simp
  refine ⟨-a, ?_⟩
  rw [eq_inv_of_mul_eq_one_left h1, ha, ← _root_.zpow_neg]
  congr 1
  ring

theorem cls_left {i : ℤ} {g h : x.G n} (hg : InCls 0 g) (hh : InCls i (g * h)) : InCls i h := by
  simpa using cls_mul (cls_inv hg) hh

theorem cls_right {i k : ℤ} {g h : x.G n} (hh : InCls k h) (hg : InCls i (g * h)) : InCls (i - k) g := by
  simpa [sub_eq_add_neg] using cls_mul hg (cls_inv hh)

theorem cls_right0 {i : ℤ} {g h : x.G n} (hh : InCls 0 h) (hg : InCls i (g * h)) : InCls i g := by
  simpa using cls_right hh hg

theorem cls_uniq {i k : Fin n} {g : x.G n} (hi : InCls (i : ℤ) g) (hk : InCls (k : ℤ) g) : i = k := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hk
  have e := zpow_right_injective₀ (zero_lt_one.trans (q_one x)) (q_one x).ne' (ha.symm.trans hb)
  have h1 : ((i : ℕ) : ℤ) + (n : ℤ) * a = (k : ℕ) + (n : ℤ) * b := e
  have h2 := congrArg (fun z : ℤ => z % (n : ℤ)) h1
  simp only [Int.add_mul_emod_self_left] at h2
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h2
  exact Fin.ext (by exact_mod_cast h2)

theorem detClass_zero_of_mem_maximalCompact {k : x.G n} (hk : k ∈ IntegralPointsGL x n) : InCls 0 k := by
  obtain ⟨u, rfl⟩ := ArtinGaloisProofs.a5_e1b.mem_maximalCompact_iff_mem_integralGL.1 hk
  exact ⟨0, by simpa using (ArtinGaloisProofs.a5_e1b.intU_map u).2⟩

theorem centerCompact_cls {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) : InCls 0 g := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  have hd : InCls 0 (RamanujanSelberg.blockScalarDiagonal n z : x.G n) := by
    obtain ⟨r, hr⟩ := SymplecticTransfer.exists_norm_zpow (v := x.v) z.ne_zero
    refine ⟨r, ?_⟩
    have e : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val.det = (z : x.K) ^ n := by simp [RamanujanSelberg.blockScalarDiagonal]
    rw [e, norm_pow, hr, ← zpow_natCast, ← _root_.zpow_mul, zero_add, mul_comm]
    rfl
  simpa using cls_mul hd (detClass_zero_of_mem_maximalCompact hk)

theorem detClass_zero_of_mem_levelSubgroup {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (hg : InCongruenceSubgroup₂ ϖ m X g) : InCls 0 g := centerCompact_cls (ArtinGaloisProofs.a5_e1b.mem_ZK_of_inKm h hm hg)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def tr (g : x.G n) : (x.G n → V) →ₗ[ℂ] (x.G n → V) where
  toFun f y := f (y * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tr_apply (g : x.G n) (f : x.G n → V) (y : x.G n) : tr g f y = f (y * g) := rfl

def cut (i : ℤ) : (x.G n → V) →ₗ[ℂ] (x.G n → V) where
  toFun f y := if InCls i y then f y else 0
  map_add' f f' := funext fun y => by by_cases h : InCls i y <;> simp [h]
  map_smul' r f := funext fun y => by by_cases h : InCls i y <;> simp [h]

theorem cut_apply (i : ℤ) (f : x.G n → V) (y : x.G n) : cut i f y = if InCls i y then f y else 0 := rfl

theorem onCls_cut (i : ℤ) (f : x.G n → V) : OnCls i (cut i f) := fun g hg => by
  by_contra h
  exact hg (by rw [cut_apply, if_neg h])

theorem cut_onCls {i : ℤ} {f : x.G n → V} (hf : OnCls i f) : cut i f = f := funext fun y => by
  rw [cut_apply]
  by_cases h : InCls i y
  · rw [if_pos h]
  · rw [if_neg h]; by_contra h2; exact h (hf y (Ne.symm h2))

theorem cut_off {i k : Fin n} (hik : i ≠ k) {f : x.G n → V} (hf : OnCls (k : ℤ) f) : cut (i : ℤ) f = 0 :=
  funext fun y => by
    rw [cut_apply]
    by_cases h : InCls (i : ℤ) y
    · rw [if_pos h]; by_contra h2; exact hik (cls_uniq h (hf y h2))
    · rw [if_neg h]; rfl

theorem cut_tr {i : ℤ} {g : x.G n} (hg : InCls 0 g) (f : x.G n → V) : cut i (tr g f) = tr g (cut i f) :=
  funext fun y => by
    simp only [cut_apply, tr_apply]
    by_cases h : InCls i y
    · rw [if_pos h, if_pos (by simpa using cls_mul h hg)]
    · rw [if_neg h, if_neg fun h2 => h (cls_right0 hg h2)]

theorem cut_ci (L : Lam x n) (i : ℤ) {f : x.G n → L.V} (hf : f ∈ cIndSet L) : cut i f ∈ cIndSet L := by
  obtain ⟨e1, ⟨C, s⟩, ϖ, m, h, r⟩ := hf
  refine ⟨fun k hk g => ?_, ⟨C, fun g hg => s g fun h0 => hg ?_⟩, ϖ, m + 1, h, fun X u g hu => ?_⟩
  · simp only [cut_apply]
    by_cases hi : InCls i g
    · rw [if_pos hi, if_pos (by simpa using cls_mul (centerCompact_cls hk) hi), e1 k hk]
    · rw [if_neg hi, if_neg fun h2 => hi (cls_left (centerCompact_cls hk) h2), map_zero]
  · rw [cut_apply]; split_ifs
    · exact h0
    · rfl
  · have hu0 := detClass_zero_of_mem_levelSubgroup h (by omega) hu
    simp only [cut_apply]
    by_cases hi : InCls i g
    · rw [if_pos hi, if_pos (by simpa using cls_mul hi hu0),
        r _ u g (ArtinGaloisProofs.a5_e1b.inKm_pow_smul_of_le h (Nat.le_succ m) hu)]
    · rw [if_neg hi, if_neg fun h2 => hi (cls_right0 hu0 h2)]

theorem tr_ci (L : Lam x n) {f : x.G n → L.V} (hf : f ∈ cIndSet L) (g : x.G n) : tr g f ∈ cIndSet L :=
  ArtinGaloisProofs.a5_e1b.translate_mem L f hf g

def supp (J : Finset (Fin n)) : Submodule ℂ (x.G n → V) where
  carrier := {f | ∀ y, f y ≠ 0 → ∃ k ∈ J, InCls (k : ℤ) y}
  zero_mem' := fun y hy => absurd rfl hy
  add_mem' := fun {f f'} hf hf' y hy => by
    by_cases h : f y = 0
    · exact hf' y fun h2 => hy (by simp [h, h2])
    · exact hf y h
  smul_mem' := fun r f hf y hy => hf y fun h => hy (by simp [h])

theorem supp_tr {J : Finset (Fin n)} {g : x.G n} (hg : InCls 0 g) {f : x.G n → V} (hf : f ∈ supp J) :
    tr g f ∈ supp J := fun y hy => by
  obtain ⟨k, hk, hc⟩ := hf (y * g) hy
  exact ⟨k, hk, cls_right0 hg hc⟩

end ArtinGaloisProofs.a5e_indep
