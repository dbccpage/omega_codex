import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.GeometricReduction

noncomputable section

namespace PadicSections
namespace G

def IsTrivialOnConstants (p : ℕ) {E : Type} [Field E] (g : HE.GK E) : Prop :=
  ∀ c ∈ HE.kSet (K := E) p, g c = c

def PulledBackKummerCharacter {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (u : HE.Cl (RatFunc (ZMod p))) (g : HE.GK K') : HE.Cl (RatFunc (ZMod p)) :=
  th g u / u

def IsGeometricCharacter (p r : ℕ) {K' Y : Type} [Field K'] [Field Y] (χ : HE.GK K' → Y) : Prop :=
  (∀ g h, IsTrivialOnConstants p g → IsTrivialOnConstants p h → χ (g * h) = χ g * χ h) ∧
  (∃ N : Subgroup (HE.GK K'), IsOpen (N : Set (HE.GK K')) ∧ ∀ g ∈ N, χ g = 1) ∧
  ∀ g, IsTrivialOnConstants p g → χ g ^ r = 1

def IsGeometricallyUnramified (p : ℕ) {K' Y : Type} [Field K'] [Field Y] (χ : HE.GK K' → Y) : Prop :=
  ∀ (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'), s ≠ ⊤ → HE.InertAt ta s →
    IsTrivialOnConstants p ta → χ ta = 1

def ExistsDistinctConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), ∃ c : Fin m → HE.Cl (RatFunc (ZMod p)),
    Function.Injective c ∧ ∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p

def VariableNotConstant₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p))), c ∈ HE.kSet (K := RatFunc (ZMod p)) p →
    HE.ratFuncVariableInClosure (F := ZMod p) - c ≠ 0

def KummerUnramifiedCharacterCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∃ G : ℕ, ∀ r : ℕ, r.Prime → r ≠ p →
    ∀ χ : Fin (r ^ G + 1) → HE.GK K' → HE.Cl (RatFunc (ZMod p)),
      (∀ i, IsGeometricCharacter p r (χ i)) → (∀ i, IsGeometricallyUnramified p (χ i)) →
      ∃ i j, i ≠ j ∧ ∀ g, IsTrivialOnConstants p g → χ i g = χ j g

def KummerCharacterIsCharacter : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ r : ℕ, r.Prime → r ≠ p → ∀ u : HE.Cl (RatFunc (ZMod p)), u ≠ 0 →
    (∀ g, IsTrivialOnConstants p g → th g (u ^ r) = u ^ r) →
    IsGeometricCharacter p r (PulledBackKummerCharacter th u)

def GeometricImageMovesRoot : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))), Function.Injective c →
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) → ∃ B₀ : ℕ, ∀ r : ℕ, r.Prime → B₀ < r →
    ∀ k : Fin m → ℤ, (∃ i, ¬ (r : ℤ) ∣ k i) → ∀ u : HE.Cl (RatFunc (ZMod p)),
      u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) → ∃ g, IsTrivialOnConstants p g ∧ th g u ≠ u

def RamifiedKummerFiniteDegrees : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))), Function.Injective c →
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∃ T : Finset ℕ, (∀ d ∈ T, 0 < d) ∧ ∃ N : ℕ, ∀ r : ℕ, r.Prime → N < r →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod r) →
      ∀ (k : Fin m → ℕ) (u : HE.Cl (RatFunc (ZMod p))), u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
      ∀ (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'), s ≠ ⊤ → HE.InertAt ta s →
        IsTrivialOnConstants p ta → th ta u ≠ u →
        ∃ (ph : HE.GK K') (d : ℕ), d ∈ T ∧ ActsOnConstantsWithDegree p ph (ProfiniteInteger.ofNat d) ∧ ∃ e : ProfiniteInteger,
          ActsOnConstantsWithDegree p (th ph) e ∧ (p : ZMod r) ^ d = (p : ZMod r) ^ (e.1 n).val

theorem aut_apply_ratFuncVariable {p : ℕ} [Fact p.Prime] (h : HE.GK (RatFunc (ZMod p))) :
    h (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure (F := ZMod p) := h.commutes _

theorem map_prod_linear_factors_pow_of_fixed {p m : ℕ} [Fact p.Prime] (h : HE.GK (RatFunc (ZMod p)))
    (c : Fin m → HE.Cl (RatFunc (ZMod p))) (hc : ∀ i, h (c i) = c i) (k : Fin m → ℕ) :
    h (∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i)) = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) := by
  rw [map_prod]; refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, map_sub, aut_apply_ratFuncVariable, hc i]

theorem prod_pow_pow_comm {Y : Type} [Field Y] {m : ℕ} (w : Fin m → Y) (e : Fin m → ℕ) (r : ℕ) :
    (∏ i, w i ^ e i) ^ r = ∏ i, (w i ^ r) ^ e i := by
  rw [← Finset.prod_pow]; refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem prod_pow_div_prod_pow_eq_prod_zpow {Y : Type} [Field Y] {m : ℕ} (z : Fin m → Y) (hz : ∀ i, z i ≠ 0)
    (a b : Fin m → ℕ) :
    (∏ i, z i ^ a i) / (∏ i, z i ^ b i) = ∏ i, z i ^ (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)) := by
  rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [zpow_sub₀ (hz i), zpow_natCast, zpow_natCast]

theorem not_dvd_val_sub_val_of_ne {r : ℕ} [NeZero r] (x y : ZMod r) (hxy : x ≠ y) :
    ¬ (r : ℤ) ∣ (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) := by
  intro hd
  apply hxy
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, sub_eq_zero] at h0
  exact h0

theorem pow_add_one_le_pow_succ {r G : ℕ} (hr : 2 ≤ r) : r ^ G + 1 ≤ r ^ (G + 1) := by
  rw [pow_succ]
  have : 1 ≤ r ^ G := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem finiteDegreesAtLargePrimes_of_kummer_characters (hConst : ExistsDistinctConstants) (hZz : VariableNotConstant₂)
    (hU : KummerUnramifiedCharacterCount) (hCh : KummerCharacterIsCharacter) (hMv : GeometricImageMovesRoot)
    (hRam : RamifiedKummerFiniteDegrees) : FiniteDegreesAtLargePrimes := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin
  obtain ⟨G, hG⟩ := hU p F K' hK
  obtain ⟨c, hcinj, hck⟩ := hConst p (G + 1)
  obtain ⟨B₀, hB⟩ := hMv hC hN hH h0 p l hl hpl F K' hK th a hin (G + 1) c hcinj hck
  obtain ⟨T, hT, N', hN'⟩ := hRam hC hN hH h0 p l hl hpl F K' hK th a hin (G + 1) c hcinj hck
  refine ⟨T, hT, max (max B₀ N') p, ?_⟩
  intro r hr hrN n hn
  have hrB : B₀ < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hrN
  have hrN' : N' < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hrN
  have hrp : r ≠ p := by
    intro h; have := lt_of_le_of_lt (le_max_right _ _) hrN; omega
  have : NeZero r := ⟨hr.ne_zero⟩
  have hz0 : ∀ i, HE.ratFuncVariableInClosure (F := ZMod p) - c i ≠ 0 := fun i => hZz p (c i) (hck i)
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c i) hr.pos
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h; apply hz0 i; rw [← hw i, h, zero_pow hr.ne_zero]
  set U : (Fin (G + 1) → ZMod r) → HE.Cl (RatFunc (ZMod p)) := fun e => ∏ i, w i ^ (e i).val with hUdef
  have hU0 : ∀ e, U e ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hw0 i))
  have hUr : ∀ e, U e ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ ((e i).val) := by
    intro e; simp only [hUdef]; rw [prod_pow_pow_comm]
    exact Finset.prod_congr rfl (fun i _ => by rw [hw i])
  have hthc : ∀ g, IsTrivialOnConstants p g → ∀ i, th g (c i) = c i :=
    fun g hg i => (hin.ker g).mpr hg (c i) (hck i)
  have hfix : ∀ e g, IsTrivialOnConstants p g → th g (U e ^ r) = U e ^ r := by
    intro e g hg; rw [hUr]; exact map_prod_linear_factors_pow_of_fixed (th g) c (hthc g hg) _
  by_cases hram : ∃ (e : Fin (G + 1) → ZMod r) (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'),
      s ≠ ⊤ ∧ HE.InertAt ta s ∧ IsTrivialOnConstants p ta ∧ th ta (U e) ≠ U e
  · obtain ⟨e, s, ta, hs, hta, hgeo, hmv⟩ := hram
    exact hN' r hr hrN' n hn (fun i => (e i).val) (U e) (hUr e) s ta hs hta hgeo hmv
  · exfalso
    push Not at hram
    have hcard : Fintype.card (Fin (r ^ G + 1)) ≤ Fintype.card (Fin (G + 1) → ZMod r) := by
      rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact pow_add_one_le_pow_succ hr.two_le
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨i, j, hij, heq⟩ := hG r hr hrp (fun i => PulledBackKummerCharacter th (U (ι i)))
      (fun i => hCh p l hl hpl F K' hK th a hin r hr hrp (U (ι i)) (hU0 _) (hfix _))
      (fun i s ta hs hta hgeo => by
        show th ta (U (ι i)) / U (ι i) = 1
        rw [hram (ι i) s ta hs hta hgeo, div_self (hU0 _)])
    have hne : ι i ≠ ι j := fun h => hij (ι.injective h)
    obtain ⟨i0, hi0⟩ : ∃ i0, ι i i0 ≠ ι j i0 := by
      by_contra h; push Not at h; exact hne (funext h)
    set v := U (ι i) / U (ι j) with hv
    have hvr : v ^ r = ∏ t, (HE.ratFuncVariableInClosure (F := ZMod p) - c t) ^
        ((((ι i t).val : ℕ) : ℤ) - (((ι j t).val : ℕ) : ℤ)) := by
      rw [hv, div_pow, hUr, hUr, prod_pow_div_prod_pow_eq_prod_zpow _ hz0]
    obtain ⟨g, hg, hgv⟩ := hB r hr hrB _ ⟨i0, not_dvd_val_sub_val_of_ne _ _ hi0⟩ v hvr
    apply hgv
    have h1 : th g (U (ι i)) / U (ι i) = th g (U (ι j)) / U (ι j) := heq g hg
    have hA : th g (U (ι j)) ≠ 0 := by
      intro h; exact hU0 (ι j) ((th g).injective (h.trans (map_zero _).symm))
    rw [hv, map_div₀]
    rw [div_eq_div_iff hA (hU0 _)]
    rw [div_eq_div_iff (hU0 _) (hU0 _)] at h1
    linear_combination h1

end G
end PadicSections
