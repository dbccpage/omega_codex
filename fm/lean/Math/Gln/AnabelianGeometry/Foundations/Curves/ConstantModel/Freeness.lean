import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearIndependence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedConstants

noncomputable section

open Classical

namespace PadicSections.G.FinitePowerFreeness

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Polynomial

theorem fin_pow {p : ℕ} [Fact p.Prime] (z : AlgebraicClosure (ZMod p)) :
    ∃ n : ℕ, 1 ≤ n ∧ z ^ p ^ n = z := by
  have hint : IsIntegral (ZMod p) z := Algebra.IsIntegral.isIntegral z
  let A := IntermediateField.adjoin (ZMod p) ({z} : Set (AlgebraicClosure (ZMod p)))
  have : FiniteDimensional (ZMod p) A := IntermediateField.adjoin.finiteDimensional hint
  have : Finite A := Module.finite_of_finite (ZMod p)
  have : Fintype A := Fintype.ofFinite A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card A p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨z, IntermediateField.mem_adjoin_simple_self _ z⟩ : A)
  rw [hn] at h
  exact congrArg Subtype.val h

theorem mem_L {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p] (L : Subfield k)
    [IsSepClosed L] (c : k) (n : ℕ) (hn : 1 ≤ n) (hc : c ^ p ^ n = c) : c ∈ L := by
  have hCL : CharP L p := (RingHom.charP_iff (L.subtype) L.subtype_injective p).2 inferInstance
  set q := p ^ n
  have hq : 1 < q := Nat.one_lt_pow (by omega) hp.one_lt
  have hroot : aeval c (X ^ q - X : L[X]) = 0 := by simp [hc]
  have hne : (X ^ q - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hint : IsIntegral L c := ⟨X ^ q - X, by
    rw [show (X ^ q - X : L[X]) = X ^ q - X from rfl]
    exact (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)), by
    rw [eval₂_eq_eval_map]; simpa [aeval_def, eval₂_eq_eval_map] using hroot⟩
  have hsep : (X ^ q - X : L[X]).Separable :=
    galois_poly_separable p q (dvd_pow_self p (by omega))
  have hdvd := minpoly.dvd L c hroot
  have hmsep : (minpoly L c).Separable := hsep.of_dvd hdvd
  have hdeg := IsSepClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hint) hmsep
  obtain ⟨w, hw⟩ := minpoly.mem_range_of_degree_eq_one L c hdeg
  rw [← hw]
  exact w.2

theorem free : PadicSections.G.ConstantModelFreeness.Free := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd n x hx hfree
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : IsSepClosed L := hSL.1
  let L0 := AlgebraicClosure (ZMod p)
  letI : Algebra (ZMod p) Ω :=
    @ZMod.algebra Ω _ p (charP_of_injective_algebraMap (algebraMap k Ω).injective p)
  let ι : L0 →ₐ[ZMod p] Ω := IsAlgClosed.lift
  letI : Algebra L0 Ω := ι.toRingHom.toAlgebra
  letI : Algebra L0 C.F := ((algebraMap Ω C.F).comp (algebraMap L0 Ω)).toAlgebra
  have : IsScalarTower L0 Ω C.F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h5 : ∀ z : L0, algebraMap L0 C.F z ∈ iF C L := by
    intro z
    obtain ⟨m, hm, hzm⟩ := fin_pow (p := p) z
    set w := algebraMap L0 Ω z
    have hw : w ^ p ^ m = w := by rw [← map_pow, hzm]
    have hwk : ∃ c : k, algebraMap k Ω c = w := by
      by_contra hne
      push_neg at hne
      have htr := PadicSections.G.TranscendentalAutomorphismFix.trans_of_not_mem w hne
      apply htr
      refine ⟨X ^ p ^ m - X, FiniteField.X_pow_card_sub_X_ne_zero k
        (Nat.one_lt_pow (by omega) hp.one_lt), ?_⟩
      simp [hw]
    obtain ⟨c, hc⟩ := hwk
    have hcp : c ^ p ^ m = c := (algebraMap k Ω).injective (by rw [map_pow, hc, hw])
    have hcL := mem_L hp L c m hm hcp
    refine ⟨c, hcL, ?_⟩
    show algebraMap k C.F c = algebraMap Ω C.F w
    rw [← hc, IsScalarTower.algebraMap_apply k Ω C.F]
  have hbot : ∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap L0 C.F) := by
    intro r hr
    have := (bot_le : (⊥ : Subfield C.F) ≤ (algebraMap L0 C.F).fieldRange) hr
    exact this
  exact PadicSections.G.FreeGeneratorSpan.free_gen C hC L J hJg hJd h5 hbot n x hx hfree

end PadicSections.G.FinitePowerFreeness
