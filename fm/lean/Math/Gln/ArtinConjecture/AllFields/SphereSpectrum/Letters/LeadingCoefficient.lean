import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
open ArtinSoluble Fld BaseChange₃ Iwasawa PowerSeries
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {O κ : Type} [CommRing O] [PComplete p O] [Field κ] [CharP κ p]
  {φ : F.G → ℤ_[p]} (h : φ ∈ S.homs ℤ_[p])

include h in
theorem isFn_choose (m : ℕ) : S.IsFn fun g => Ring.choose (φ g) m := by
  obtain ⟨c, rfl⟩ := Lev.isFn_of_mem h
  exact ⟨.comp ⟨_, PadicInt.continuous_choose m⟩ c, rfl⟩

theorem int_of {f} (hf : S.IsFn f) (g) : S.int (of κ (S.toCl g)) f = padicIntHom p κ (f g) := by
  obtain ⟨c, rfl⟩ := hf
  rw [Lev.int_comp, measureIntegral_of c.continuous]; rfl

def arc : Iwasawa κ S.LevelClassGroup →+* PowerSeries κ := .mk'
  { toFun μ := .mk fun m => S.int μ fun g => Ring.choose (φ g) m
    map_one' := by
      ext m
      simpa [show φ 1 = 0 by simpa using h.1 1 1, Ring.choose_zero_ite, coeff_one] using int_of (κ := κ) (isFn_choose h m) 1
    map_mul' μ ν := by
      ext m
      have := (isFn_choose h m).int_mul μ ν (fun (i : Finset.HasAntidiagonal.antidiagonal m) g => Ring.choose (φ g) i.1.1) (fun i g => Ring.choose (φ g) i.1.2)
        (fun _ => ⟨isFn_choose h _, isFn_choose h _⟩) fun a b => by rw [h.1, Ring.add_choose_eq _ (.all _ _), ← Finset.sum_coe_sort]
      rw [coeff_mul, ← Finset.sum_coe_sort]
      simpa only [coeff_mk] using this }
  fun μ ν => by ext m; simpa [Lev.int] using moment_add_left μ ν (isFn_choose h m).continuous

theorem coeff_arc (μ : Iwasawa κ S.LevelClassGroup) (m) : coeff m (arc h μ) = S.int μ fun g => Ring.choose (φ g) m :=
  coeff_mk m fun m => S.int μ fun g => Ring.choose (φ g) m

abbrev zetaAt (x : Pt O (S.Tor N) κ) (i j : Fin N) : Iwasawa κ S.LevelClassGroup := (x.pull (S.glob i / S.glob j)).zp.taylor S.zeta

def Sharp (x : Pt O (S.Tor N) κ) (f : Fin N → F.G → ℤ_[p]) : Prop :=
  ∀ j, (∀ μ, Associated μ (∏ i, zetaAt x i j) → S.int μ (f j) ≠ 0) ∧ ∀ μ ∈ S.J κ, S.int (μ * ∏ i ∈ Finset.Ioi j, zetaAt x i j) (f j) = 0

def ord (x : Pt O (S.Tor N) κ) (j : Fin N) : ℕ := (arc h (∏ i, zetaAt x i j)).order.toNat

variable {x : Pt O (S.Tor N) κ}

theorem sharp (h0 : bar φ ≠ 0) {m : Fin N → ℕ} (a : IsAdapted S x fun j g => Ring.choose (φ g) (m j)) :
    Sharp x fun j g => Ring.choose (φ g) (ord h x j) := fun j => by
  obtain ⟨a, b⟩ := a j
  simp only [← coeff_arc h] at a b ⊢
  have le : (arc h (∏ i, zetaAt x i j)).order ≤ m j := order_le _ a
  have e : (arc h (∏ i, zetaAt x i j)).order = ord h x j := (ENat.coe_toNat (ne_top_of_le_ne_top (by simp) le)).symm
  refine ⟨fun μ ⟨u, hu⟩ => (order_eq_nat.1 ?_).1, fun μ hμ => coeff_of_lt_order _ ((e.ge.trans le).trans_lt (not_le.1 fun l => ?_))⟩
  · rw [← e, ← hu, map_mul, order_mul, order_zero_of_unit (u.isUnit.map _), add_zero]
  obtain ⟨s, hs⟩ : ∃ s : Iwasawa κ S.LevelClassGroup, (arc h s).order = (1 : ℕ) := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    have u : IsUnit (φ g) := not_not.1 fun n => hg (RingHom.mem_ker.1 (PadicInt.ker_toZMod.ge n))
    refine ⟨of κ (S.toCl g) - 1, ?_⟩
    simp only [order_eq_nat, map_sub, map_one, coeff_arc, int_of (isFn_choose h _)]
    simpa using (u.map (padicIntHom p κ)).ne_zero
  obtain ⟨o, ho, l⟩ := ENat.le_coe_iff.1 l
  refine (order_eq_nat.1 ?_).1 (b (s ^ (m j - o) * μ) (Ideal.mul_mem_left _ _ hμ))
  rw [mul_assoc, map_mul, order_mul, ho, map_pow, order_pow, hs, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, mul_one, Nat.sub_add_cancel l]

theorem le_order (i j) (m : ℕ) : m ≤ (arc h (zetaAt x i j)).order ↔ ∀ k < m, S.zetaMul (fun g => Ring.choose (φ g) k) ∈ S.ratios x.centre i j := by
  refine Iff.trans ⟨fun a k l => coeff_of_lt_order k ((Nat.cast_lt.2 l).trans_le a), nat_le_order _ m⟩ (forall₂_congr fun k _ => ?_)
  rw [coeff_arc, ← Lev.apply_zetaMul (isFn_choose h k), Ideal.mem_comap, Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem ord_layer (h0 : bar φ ≠ 0) {k} {φ' : F'.G → ℤ_[p]} (l : IsLayer φ k φ') (h' : φ' ∈ (S.above l.le).homs ℤ_[p]) (hU : S.HasSplitArtinAndInjectiveUnits)
    (hU' : (S.above l.le).HasSplitArtinAndInjectiveUnits) (e : S.eis O N ≤ x.centre) : ord h' (bc x l.le) = ord h x := by
  refine funext fun j => congrArg ENat.toNat ?_
  rw [map_prod, map_prod, order_prod, order_prod]
  refine Finset.sum_congr rfl fun i _ => ENat.eq_of_forall_natCast_le_iff fun m => ?_
  rw [le_order, le_order, Pt.centre_pull, Lev.ratios_comap hU hU' ((S.above l.le).art_mapH_eq_map_art S l.le rfl) e]
  exact l.order (𝔭 := S.ratios x.centre i j) h h0 (by rw [Ideal.mem_comap, map_natCast]; exact e Lev.p_mem_eis) m

end ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
