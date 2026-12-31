import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerCharacters

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterDecomposition

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters KummerCharacterUnitVanishing GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem fix_zero {l n N : ℕ} {a : Fin n → Option k} [NeZero N] {ze : k} (hze : IsPrimitiveRoot ze N)
    (H : Subgroup (MarkedLineGaloisGroup l a)) (w : MarkedLineTower l a) (hw : w ≠ 0) (χ : H →* Multiplicative (ZMod N))
    (hχ : ∀ x : H, (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * w) (x : H)
    (hx : (x : MarkedLineGaloisGroup l a) ∈ fx l a (w : AlgebraicClosure (RatFunc k))) :
    Multiplicative.toAdd (χ x) = 0 :=
  kummerExponent_unique hze w hw x (hχ x) (by rw [ZMod.val_zero, pow_zero, one_mul]; exact (mem_fx_iff₃ _ _).1 hx)

theorem toAdd_eq_zero {N : ℕ} {u : Multiplicative (ZMod N)} (h : Multiplicative.toAdd u = 0) : u = 1 := by
  rw [← ofAdd_toAdd u, h, ofAdd_zero]

theorem assemble {l n N : ℕ} {a : Fin n → Option k} [IsAlgClosed k] [NeZero N] {ze : k}
    (hze : IsPrimitiveRoot ze N)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (j : ChainIndex₂ l a)
    (ch : ChainFixer l a j →* Multiplicative (ZMod N))
    (hker : ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ twStab W → ch x = 1)
    (y : MarkedLineTower l a) (hy0 : y ≠ 0)
    (hys : ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) y = cM l a ze ^ (Multiplicative.toAdd (ch x)).val * y)
    (s : Finset k) (m : k → ℕ) (g : k → MarkedLineTower l a) (us : MarkedLineTower l a) (M : ℕ)
    (hyN : y ^ N = ((∏ c ∈ s, g c ^ m c) * us ^ M) ^ N)
    (hg : ∀ c ∈ s, g c ≠ 0 ∧ W.1.valuation (g c) = 1 ∧ (∀ x ∈ ChainFixer l a j, x (g c ^ N) = g c ^ N) ∧
      ∃ ix : ChainIndex₂ l a, ChainFixer l a ix = fx l a (g c : AlgebraicClosure (RatFunc k)) ∧ ChainFixer l a ix ≤ ChainFixer l a j)
    (hu : us ≠ 0 ∧ (∀ x ∈ ChainFixer l a j, x (us ^ N) = us ^ N) ∧
      ∃ ix : ChainIndex₂ l a, ChainFixer l a ix = fx l a (us : AlgebraicClosure (RatFunc k)) ∧ ChainFixer l a ix ≤ ChainFixer l a j) :
    ∃ (t : Finset (ChainIndex₂ l a)) (cf : ChainIndex₂ l a → ZMod N)
        (chc : ChainIndex₂ l a → (ChainFixer l a j →* Multiplicative (ZMod N))),
        (∀ c ∈ t, ChainFixer l a c ≤ ChainFixer l a j ∧ (∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ ChainFixer l a c → chc c x = 1) ∧
          ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ twStab W → chc c x = 1) ∧
        ∀ x : ChainFixer l a j, Multiplicative.toAdd (ch x) = ∑ c ∈ t, cf c * Multiplicative.toAdd (chc c x) := by
  classical
  have hz' := isPrimitiveRoot_cM (l := l) (a := a) hze
  have hχ : ∀ c, ∃ χ : ChainFixer l a j →* Multiplicative (ZMod N), c ∈ s →
      ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) (g c) = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * g c := by
    intro c
    by_cases h : c ∈ s
    · obtain ⟨χ, hχ⟩ := kcN hze (ChainFixer l a j) (g c) (hg c h).1 (hg c h).2.2.1
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose χ hχ using hχ
  have hix : ∀ c, ∃ ix : ChainIndex₂ l a, c ∈ s →
      ChainFixer l a ix = fx l a (g c : AlgebraicClosure (RatFunc k)) ∧ ChainFixer l a ix ≤ ChainFixer l a j := by
    intro c
    by_cases h : c ∈ s
    · obtain ⟨ix, h1⟩ := (hg c h).2.2.2
      exact ⟨ix, fun _ => h1⟩
    · exact ⟨j, fun h' => absurd h' h⟩
  choose ixg hixg using hix
  obtain ⟨hu0, huH, iu, hiu, hiuj⟩ := hu
  obtain ⟨χu, hχu⟩ := kcN hze (ChainFixer l a j) us hu0 huH
  set V : MarkedLineTower l a := (∏ c ∈ s, g c ^ m c) * us ^ M with hVdef
  have hV0 : V ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun c hc => pow_ne_zero _ (hg c hc).1)) (pow_ne_zero _ hu0)
  have hV : ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) V = cM l a ze ^ (∑ c ∈ s, (m c : ZMod N) *
      Multiplicative.toAdd (χ c x) + (M : ZMod N) * Multiplicative.toAdd (χu x)).val * V := by
    intro x
    rw [hVdef, map_mul, map_prod, Finset.prod_congr rfl (fun c hc => by rw [map_pow, hχ c hc x, mul_pow]),
      Finset.prod_mul_distrib, primitiveRoot_prod_pow_val_pow hz', map_pow, hχu x, mul_pow, pow_val_pow_eq_pow_mul_val hz', primitiveRoot_pow_val_add₇ hz']
    ring
  obtain ⟨i, -, hi⟩ := hz'.eq_pow_of_pow_eq_one
    (show (y / V) ^ N = 1 by rw [div_pow, hyN, div_self (pow_ne_zero _ hV0)])
  have hyV : y = cM l a ze ^ i * V := by rw [hi, div_mul_cancel₀ _ hV0]
  have hsum : ∀ x : ChainFixer l a j, Multiplicative.toAdd (ch x) = ∑ c ∈ s, (m c : ZMod N) *
      Multiplicative.toAdd (χ c x) + (M : ZMod N) * Multiplicative.toAdd (χu x) := by
    intro x
    refine kummerExponent_unique hze y hy0 x (hys x) ?_
    rw [hyV, map_mul, map_pow, cM_fix, hV x]
    ring
  let R : ChainFixer l a j →* Multiplicative (ZMod N) := ch * (∏ c ∈ s, χ c ^ m c)⁻¹
  have hR : ∀ x, Multiplicative.toAdd (R x) = Multiplicative.toAdd (ch x) -
      ∑ c ∈ s, (m c : ZMod N) * Multiplicative.toAdd (χ c x) := by
    intro x
    simp only [R, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.finsetProd_apply,
      MonoidHom.pow_apply, toAdd_mul, toAdd_inv, toAdd_prod, toAdd_pow, nsmul_eq_mul]
    ring
  obtain ⟨chc, hQ, hsA⟩ := asm (G := ChainFixer l a j) (Finset.insertNone s) (fun o => o.elim iu ixg)
    (fun o => o.elim 1 (fun c => (m c : ZMod N))) (fun o => o.elim R χ)
    (fun ix x => (x : MarkedLineGaloisGroup l a) ∈ ChainFixer l a ix ∨ (x : MarkedLineGaloisGroup l a) ∈ twStab W) (by
      intro o ho x hx
      cases o with
      | none =>
        apply toAdd_eq_zero
        show Multiplicative.toAdd (R x) = 0
        rw [hR x]
        rcases hx with hx | hx
        · rw [hsum x, fix_zero hze _ us hu0 χu hχu x (by rw [← hiu]; exact hx)]
          ring
        · rw [hker x hx, toAdd_one, Finset.sum_eq_zero (fun c hc => by
            rw [stab_kill hze W x hx (g c) (hg c hc).2.1 (hχ c hc x), mul_zero])]
          ring
      | some c =>
        have hc := Finset.some_mem_insertNone.mp ho
        apply toAdd_eq_zero
        show Multiplicative.toAdd (χ c x) = 0
        rcases hx with hx | hx
        · exact fix_zero hze _ (g c) (hg c hc).1 (χ c) (hχ c hc) x (by rw [← (hixg c hc).1]; exact hx)
        · exact stab_kill hze W x hx (g c) (hg c hc).2.1 (hχ c hc x))
  refine ⟨(Finset.insertNone s).image (fun o => o.elim iu ixg), fun _ => 1, chc, ?_, ?_⟩
  · intro c hc
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨?_, fun x hx => hQ _ x (Or.inl hx), fun x hx => hQ _ x (Or.inr hx)⟩
    cases o with
    | none => exact hiuj
    | some c => exact (hixg c (Finset.some_mem_insertNone.mp ho)).2
  · intro x
    simp only [one_mul]
    rw [hsA x, Finset.sum_insertNone]
    show _ = 1 * Multiplicative.toAdd (R x) + ∑ c ∈ s, (m c : ZMod N) * Multiplicative.toAdd (χ c x)
    rw [hR x]
    ring

end KummerCharacterDecomposition
end G
end PadicSections
