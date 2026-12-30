import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.IrreducibleReductionStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l : ℕ} [Fact l.Prime]

theorem pow_l_eq_one {c : Ql l} {N m : ℕ} (h : c ^ (l ^ N * m) = 1) (hc : ‖c - 1‖ < 1) (hm : ¬ l ∣ m) :
    c ^ l ^ N = 1 := by
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero l)
  have hl : l ^ N * m ≠ 0 := mul_ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) hm0
  have hn := RootOfUnityCharacter₂.norm_root hl h
  let y : Ol l := ⟨c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le⟩
  have hy1 : residue (Ol l) y = 1 := by
    have : residue (Ol l) (y - 1) = 0 := res_iff.2 (by simpa [y] using hc)
    rwa [map_sub, map_one, sub_eq_zero] at this
  set d : Ol l := y ^ l ^ N with hd
  have hdm : d ^ m = 1 := Subtype.ext (by simpa [d, y, ← pow_mul] using h)
  have hd1 : residue (Ol l) d = 1 := by rw [hd, map_pow, hy1, one_pow]
  have hs : residue (Ol l) (∑ i ∈ Finset.range m, d ^ i) = m := by
    simp [map_sum, hd1]
  have hs0 : (∑ i ∈ Finset.range m, d ^ i) ≠ 0 := fun e => by
    rw [e, map_zero] at hs
    exact hm ((CharP.cast_eq_zero_iff (kl l) l m).1 hs.symm)
  have hg := mul_geom_sum d m
  rw [hdm, sub_self] at hg
  have hd' : d - 1 = 0 := (mul_eq_zero.1 hg).resolve_right hs0
  have : d = 1 := sub_eq_zero.1 hd'
  simpa [d, y] using congrArg Subtype.val this

variable {K : Fld} [NumberField K]

theorem exists_chars {w : Pl K} {P : Ideal Zb} (hov : Ov w P) {τ : G} (hτ : GeneratesProLInertia l K P τ) {s : ℕ}
    (c : Fin s → Ql l) (hc : ∀ j, c j ^ Ideal.absNorm w.asIdeal = c j ∧ ‖c j - 1‖ < 1) :
    ∃ (χ : Fin s → Fv w → Ql l) (ζ : Ql l) (N : ℕ), ζ ^ l ^ N = 1 ∧ (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, ∃ n : ℕ, χ j y = ζ ^ n) ∧ ∀ j, χ j (rc w P τ) = c j := by
  set q := Ideal.absNorm w.asIdeal with hq
  have hq0 : q ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have hq2 : q ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have hq1 : 1 ≤ q - 1 := by omega
  set N := (q - 1).factorization l
  set m := (q - 1) / l ^ N
  have hm : q - 1 = l ^ N * m := (Nat.ordProj_mul_ordCompl_eq_self (q - 1) l).symm
  have hml : ¬ l ∣ m := Nat.not_dvd_ordCompl (Fact.out : l.Prime) (by omega)
  have hl : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos _
  haveI : NeZero (l ^ N) := ⟨hl.ne'⟩
  obtain ⟨lg, hadd, hone, hsurj⟩ := TaylorWilesLevels.tameLog K w (l ^ N) hl ⟨m, hm⟩
  haveI : NeZero ((l ^ N : ℕ) : Ql l) := ⟨by exact_mod_cast hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ N)
  let e : ZMod (l ^ N) → Ql l := fun c => ζ ^ c.val
  have he0 : e 0 = 1 := by simp [e]
  have hadd' : ∀ c c', e (c + c') = e c * e c' := fun c c' => by
    simp only [e]
    rw [ZMod.val_add, ← pow_add, pow_eq_pow_mod (c.val + c'.val) hζ.pow_eq_one]
  have hnat : ∀ n : ℕ, e n = ζ ^ n := fun n => by
    simp only [e]
    rw [ZMod.val_natCast, ← pow_eq_pow_mod n hζ.pow_eq_one]
  have hRc := T.rc K w P hov
  have hvI : ∀ g ∈ Ine P ⊓ Gal K, Valued.v (rc w P g) = 1 := hRc.1
  let f : G → Multiplicative (ZMod (l ^ N)) := fun g => Multiplicative.ofAdd (lg (rc w P g))
  have hne : ∀ g ∈ Ine P ⊓ Gal K, rc w P g ≠ 0 := fun g hg e0 => by
    have := hvI g hg
    rw [e0, map_zero] at this
    exact zero_ne_one this
  have hfh : IsHom (Ine P ⊓ Gal K) f := fun x hx y hy => by
    simp only [f]
    rw [(hRc.2.2.1 x y (hne x hx) (hne y hy)).1, hadd _ _ (hvI x hx) (hvI y hy), ofAdd_add]
  have hfs : Sm (Ine P ⊓ Gal K) f := by
    obtain ⟨Nf, hNf, H⟩ := WeilDeligneTheory.F.rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := ParahoricReciprocityLemmas.pt hov) (V := WeilDeligneTheory.F.PrincipalUnits₅ w (-1)) (WeilDeligneTheory.F.isOpen_principalUnits₃ w (-1))
    refine ⟨Nf, hNf, fun g hg hgN => ?_⟩
    have hW : g ∈ (ParahoricReciprocityLemmas.pt hov).W := (WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt hov)).1 hg
    have h1 := (H ⟨g, hW⟩ hg hgN).2
    have h2 : Valued.v (rc w P g - 1) < 1 := by
      rw [ParahoricReciprocityLemmas.rc_mem hov hW]
      refine lt_of_le_of_lt h1 ?_
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    simp only [f]
    rw [hone _ h2]; rfl
  have hft : ∀ g ∈ Ine P ⊓ Gal K, ∃ b : ℕ, f g ^ l ^ b = 1 := fun g _ => ⟨N, by
    simp only [f]
    rw [← ofAdd_nsmul, nsmul_eq_mul]
    simp⟩
  obtain ⟨y, hy, hy1⟩ := hsurj 1
  obtain ⟨g₁, hg₁, hg₂, hg₃, -⟩ := (hRc.2.1 (Units.mk0 y (fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy)))
  have hg₁I : g₁ ∈ Ine P ⊓ Gal K := ⟨hg₃ hy, hg₁.2⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 _ f hfh hfs hft g₁ hg₁I)
  have hk' : (k : ZMod (l ^ N)) * lg (rc w P τ) = 1 := by
    have := congrArg Multiplicative.toAdd hk
    simp only [f, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
    rw [this, hg₂]
    simpa using hy1
  have hroot : ∀ j, ∃ i : ℕ, ζ ^ i = c j := fun j => by
    have hc0 : c j ≠ 0 := fun e0 => by
      have := (hc j).2
      simp [e0] at this
    have h1 : c j ^ (q - 1) = 1 := by
      have := (hc j).1
      rw [show q = q - 1 + 1 by omega, pow_succ] at this
      exact mul_right_cancel₀ hc0 (by rw [this, one_mul])
    rw [hm] at h1
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (pow_l_eq_one h1 (hc j).2 hml)
    exact ⟨i, hi⟩
  choose ex hex using hroot
  refine ⟨fun j y => e ((k : ZMod (l ^ N)) * (ex j : ZMod (l ^ N)) * lg y), ζ, N, hζ.pow_eq_one,
    fun j => ⟨?_, ?_, ?_⟩, fun j y => ⟨_, rfl⟩, fun j => ?_⟩
  · have : lg 1 = 0 := hone 1 (by simp)
    simp [this, he0]
  · intro x y hx hy
    simp only [hadd x y hx hy, mul_add, hadd']
  · intro x hx
    simp [hone x hx, he0]
  · have : (k : ZMod (l ^ N)) * (ex j : ZMod (l ^ N)) * lg (rc w P τ) = (ex j : ZMod (l ^ N)) := by
      rw [mul_right_comm, hk', one_mul]
    simp only [this, hnat, hex]

end HeckeEigensystems
end TameTaylorWilesSystems
