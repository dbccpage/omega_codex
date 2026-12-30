import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.AffineGroup

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices.Stg

abbrev CommutatorLevel (m : ℕ) := Bool × Fin (m + 1)
abbrev CommutatorLevelWord (n m : ℕ) (p : CommutatorLevel m) := Fin p.2 → Fin n
abbrev Idx (n m : ℕ) := Σ p : CommutatorLevel m, CommutatorLevelWord n m p
abbrev CommutatorAmbientGroup (n m J : ℕ) (S : Type) [CommRing S] := Aff (Idx n m) (Fin J × Idx n m) S

variable {n m J : ℕ} {S : Type} [CommRing S]
theorem commutatorLevel_castSucc_ne_succ (i : Bool × Fin m) : ((i.1, i.2.castSucc) : CommutatorLevel m) ≠ (i.1, i.2.succ) :=
  fun e => (Fin.castSucc_lt_succ (i := i.2)).ne (congrArg Prod.snd e)
theorem top_ne : ((false, Fin.last m) : CommutatorLevel m) ≠ (true, Fin.last m) := by simp
def sU (i : Bool × Fin m) (a : Fin n → S) : (Matrix (Idx n m) (Idx n m) S)ˣ :=
  sh (W := CommutatorLevelWord n m) (commutatorLevel_castSucc_ne_succ i) (tensorLeftMatrix i.2 a)
def sG (J : ℕ) (i : Bool × Fin m) (a : Fin n → S) : CommutatorAmbientGroup n m J S := lin (sU i a)
def base (n m : ℕ) (b : Bool) : Idx n m := ⟨(b, 0), Fin.elim0⟩
def τG (S : Type) [CommRing S] (k : Fin J × Idx n m) : CommutatorAmbientGroup n m J S := tr (single (base n m k.2.1.1) k 1)
def ΘU (m : ℕ) (g : (Matrix (Fin n) (Fin n) S)ˣ) : (Matrix (Idx n m) (Idx n m) S)ˣ :=
  ⟨blockDiagonal' fun p => tens p.2 g.1, blockDiagonal' fun p => tens p.2 (g⁻¹).1,
    by rw [← blockDiagonal'_mul]; simp only [← tens_mul, Units.mul_inv, tens_one]; exact blockDiagonal'_one,
    by rw [← blockDiagonal'_mul]; simp only [← tens_mul, Units.inv_mul, tens_one]; exact blockDiagonal'_one⟩
def ςU (e Ψ : (Fin m → Fin n) → S) : (Matrix (Idx n m) (Idx n m) S)ˣ :=
  sh (W := CommutatorLevelWord n m) top_ne (vecMulVec e Ψ)

theorem affineElement_add (i : Bool × Fin m) (a b : Fin n → S) : sG J i (a + b) = sG J i a * sG J i b := by
  rw [sG, sG, sG, ← lin_mul, sU, tensorLeftMatrix_add]; exact congrArg lin (sh_add _ _ _)
theorem affineElement_injective (i : Bool × Fin m) : Function.Injective (sG (n := n) (S := S) J i) := fun a b e => by
  ext l
  have h := congrArg (fun g : CommutatorAmbientGroup n m J S => (g.A.1 *ᵥ fun _ => 1) ⟨(i.1, i.2.succ), fun _ => l⟩) e
  simp only [sG, lin, sU, sh_mulVec, Pi.add_apply, inc_mulVec_same, add_right_inj] at h
  simpa using (tensorLeftMatrix_mulVec i.2 a _ _).symm.trans (h.trans (tensorLeftMatrix_mulVec i.2 b _ _))
theorem Θ_s (g : (Matrix (Fin n) (Fin n) S)ˣ) (i : Bool × Fin m) (a : Fin n → S) :
    lin (ΘU m g) * sG J i a = sG J i (g.1 *ᵥ a) * lin (ΘU m g) := by
  rw [sG, sG, ← lin_mul, ← lin_mul]
  refine congrArg lin (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul]
  exact bd_sh (W := CommutatorLevelWord n m) (fun p => tens p.2 g.1) (commutatorLevel_castSucc_ne_succ i) (tensorPower_mul_tensorLeftMatrix i.2 g.1 a)
theorem single_mv {K : Type} [Fintype K] [DecidableEq K] (p : CommutatorLevel m) (w : CommutatorLevelWord n m p) (k : K) (v : K → S) :
    (single (⟨p, w⟩ : Idx n m) k (1 : S)) *ᵥ v = inc S (CommutatorLevelWord n m) p *ᵥ Pi.single w (v k) := by
  ext ρ; simp [inc, single_mulVec, Function.update_apply]
theorem Θ_τ (g : (Matrix (Fin n) (Fin n) S)ˣ) (k : Fin J × Idx n m) :
    lin (ΘU m g) * τG S k = τG S k * lin (ΘU m g) := by
  rw [τG, lin_tr]
  congr 2
  refine ext_mv fun v => ?_
  have e := single_mv (n := n) (m := m) (k.2.1.1, 0) Fin.elim0 k v
  rw [← mulVec_mulVec, base, e]
  refine (bd_inc (W := CommutatorLevelWord n m) (fun p => tens p.2 g.1) _ _).trans ?_
  congr 1
  have : tens ((0 : Fin (m + 1)) : ℕ) g.1 = 1 := by
    ext w w'
    rw [Subsingleton.elim (α := Fin 0 → Fin n) w w', one_apply_eq]
    exact Finset.prod_eq_one fun l _ => Fin.elim0 l
  exact (congrArg (· *ᵥ _) this).trans (one_mulVec _)
theorem Θ_ς (g : (Matrix (Fin n) (Fin n) S)ˣ) {e e' Ψ : (Fin m → Fin n) → S} {u : S}
    (h : Ψ ᵥ* tens m g.1 = fun w => u * Ψ w) (h' : tens m g.1 *ᵥ e' = fun w => u * e w) :
    ΘU m g * ςU e' Ψ = ςU e Ψ * ΘU m g := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  refine bd_sh (W := CommutatorLevelWord n m) (fun p => tens p.2 g.1) top_ne ?_
  change tens m g.1 * vecMulVec e' Ψ = vecMulVec e Ψ * tens m g.1
  rw [mul_vecMulVec, vecMulVec_mul, h, h']
  ext a b; simp only [vecMulVec_apply]; ring

def gens (n m J : ℕ) (S : Type) [CommRing S] : FreeGroup ((Bool × Fin m) × Fin n ⊕ Fin J × Idx n m) →* CommutatorAmbientGroup n m J S :=
  FreeGroup.lift (Sum.elim (fun p => sG J p.1 (Pi.single p.2 1)) (τG S))
theorem word_single (k : Fin J × Idx n m) (i : Fin (m + 1)) : ∀ w : Fin i → Fin n, ∃ x, ∀ N : ℕ,
    gens n m J (ZMod N) x = tr (single ⟨(k.2.1.1, i), w⟩ k 1) := by
  induction i using Fin.induction with
  | zero =>
    intro w
    refine ⟨.of (.inr k), fun N => ?_⟩
    rw [Subsingleton.elim (α := Fin 0 → Fin n) w Fin.elim0]
    simp [gens, τG, base]
  | succ i ih =>
    intro (w : Fin (i + 1) → Fin n)
    obtain ⟨x, hx⟩ := ih (Fin.tail w)
    refine ⟨.of (.inl ((k.2.1.1, i), w 0)) * x * (.of (.inl ((k.2.1.1, i), w 0)))⁻¹ * x⁻¹, fun N => ?_⟩
    have e : gens n m J (ZMod N) (.of (.inl ((k.2.1.1, i), w 0))) = lin (sU (k.2.1.1, i) (Pi.single (w 0) 1)) := by
      simp [gens, sG]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, e, hx, comm_tr]
    congr 1
    refine ext_mv fun v => ?_
    have e₁ := single_mv (n := n) (m := m) (k.2.1.1, i.castSucc) (Fin.tail w) k v
    have e₂ := single_mv (n := n) (m := m) (k.2.1.1, i.succ) w k v
    rw [sub_mulVec, ← mulVec_mulVec, sub_eq_iff_eq_add']
    refine (sh_mulVec (W := CommutatorLevelWord n m) (commutatorLevel_castSucc_ne_succ (k.2.1.1, i)) _ _).trans (congrArg (_ + ·) (Eq.trans ?_ e₂.symm))
    refine congrArg (_ *ᵥ ·) (funext fun (w' : Fin (i + 1) → Fin n) => ?_)
    refine (tensorLeftMatrix_mulVec i _ _ w').trans ?_
    refine (congrArg (_ * ·) ((congrFun e₁ _).trans (inc_mulVec_same (W := CommutatorLevelWord n m) (k.2.1.1, i.castSucc) _ _))).trans ?_
    change (Pi.single (w 0) 1 : Fin n → ZMod N) (w' 0) * (Pi.single (Fin.tail w) (v k) : (Fin i → Fin n) → ZMod N) (Fin.tail w') =
      (Pi.single w (v k) : (Fin (i + 1) → Fin n) → ZMod N) w'
    by_cases h : w' = w
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]
      by_cases h0 : w' 0 = w 0
      · have : Fin.tail w' ≠ Fin.tail w := fun t => h (by rw [← Fin.cons_self_tail w', h0, t, Fin.cons_self_tail])
        rw [Pi.single_eq_of_ne this, mul_zero]
      · rw [Pi.single_eq_of_ne h0, zero_mul]
theorem word_sum (j : Fin J) (s : Finset (Idx n m)) : ∃ x, ∀ N : ℕ,
    gens n m J (ZMod N) x = tr (∑ ρ ∈ s, single ρ (j, ρ) 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun N => by rw [map_one, Finset.sum_empty]; rfl⟩
  | insert ρ s hρ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := word_single (j, ρ) ρ.1.2 ρ.2
    exact ⟨y * x, fun N => by rw [map_mul, hx, hy, Finset.sum_insert hρ, tr_add]⟩
theorem exists_words (n m J : ℕ) : ∃ w : ℕ → FreeGroup ((Bool × Fin m) × Fin n ⊕ Fin J × Idx n m),
    ∀ (N : ℕ) (j : Fin J), ∃ B, gens n m J (ZMod N) (w j) = tr B ∧ ∀ v ρ, (B *ᵥ v) ρ = -v (j, ρ) := by
  choose x hx using fun j : Fin J => word_sum (n := n) (m := m) j Finset.univ
  refine ⟨fun j => if h : j < J then (x ⟨j, h⟩)⁻¹ else 1, fun N j => ⟨_, by beta_reduce; rw [dif_pos j.2, map_inv, hx, tr_inv], ?_⟩⟩
  intro v ρ
  simp [neg_mulVec, sum_mulVec, single_mulVec, Function.update_apply]
end HeightLimitLattices.Stg
