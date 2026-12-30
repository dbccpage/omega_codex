import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.GenusZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem finrank_add_card_badPlaces_le (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues)
    (Db : ∀ i, HDiv κ (M.Fb i)) (hDb0 : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0)
    (hfd : ∀ i, FiniteDimensional κ (LSp (Db i)))
    (hsurj : ∀ y : {x // x ∈ hfin.toFinset} → κ, ∃ (h : ∀ i, LSp (Db i))
      (z : Quotient (BadPlaceSetoid M hfin hSm) → κ),
      ∀ e : {x // x ∈ hfin.toFinset}, Val e.1.2 (h e.1.1).1 (y e + z (Quotient.mk _ e))) :
    Module.finrank κ (GluedRiemannRochSpace M Db) + Fintype.card {x // x ∈ hfin.toFinset} ≤
      ∑ i, Module.finrank κ (LSp (Db i)) + Fintype.card (Quotient (BadPlaceSetoid M hfin hSm)) := by
  have hk : IsAlgClosed κ := b.ok.1.2.1
  set E := {x // x ∈ hfin.toFinset}
  set st := BadPlaceSetoid M hfin hSm
  have hbad : ∀ e : E, ¬ M.Gd e.1 := fun e => (mem_badPlaces_toFinset_iff M hfin e.1).1 e.2
  have hreg : ∀ (e : E) (f : M.Fb e.1.1), f ∈ LSp (Db e.1.1) → ∃ c, Val e.1.2 f c := by
    intro e f hf
    apply ZeroSetFiniteness.val_ex (M.rd e.1.1).1
    obtain ⟨π, hπ⟩ := ZeroSetFiniteness.unif_ex (M.rd e.1.1).1 e.1.2
    have := (mem_riemannRochSpace_iff_inL₃.1 hf) e.1.2 π hπ
    rw [hDb0 _ _ (hbad e), neg_zero, zpow_zero] at this
    exact (e.1.2.1.valuation_le_one_iff _).1 this
  let Ψ : ((∀ i, LSp (Db i)) × (Quotient st → κ)) →ₗ[κ] (E → κ) :=
    { toFun := fun p e => ValueAtPlace₃ e.1.2 (p.1 e.1.1).1 - p.2 (Quotient.mk st e)
      map_add' := by
        intro p q
        funext e
        obtain ⟨c, hc⟩ := hreg e _ (p.1 e.1.1).2
        obtain ⟨d, hd⟩ := hreg e _ (q.1 e.1.1).2
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add]
        rw [valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hd]
        ring
      map_smul' := by
        intro a p
        funext e
        obtain ⟨c, hc⟩ := hreg e _ (p.1 e.1.1).2
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
          smul_eq_mul]
        rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val hc]
        ring }
  have hΨ : LinearMap.range Ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨h, z, hz⟩ := hsurj y
    refine ⟨(h, z), ?_⟩
    funext e
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [valueAtPlace_eq_of_val (hz e)]
    ring
  let j : GluedRiemannRochSpace M Db →ₗ[κ] LinearMap.ker Ψ :=
    { toFun := fun g => ⟨(fun i => ⟨g.1 i, g.2.1 i⟩,
          fun P => ValueAtPlace₃ (Quotient.out P).1.2 (g.1 (Quotient.out P).1.1)), by
        rw [LinearMap.mem_ker]
        funext e
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hs : M.SameChartValues (Quotient.out (Quotient.mk st e)).1 e.1 := Quotient.mk_out (s := st) e
        rw [g.2.2.2 _ _ (hbad _) (hbad e) hs]
        ring⟩
      map_add' := by
        intro g g'
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext P
          obtain ⟨c, hc⟩ := g.2.2.1 _ (hbad (Quotient.out P))
          obtain ⟨d, hd⟩ := g'.2.2.1 _ (hbad (Quotient.out P))
          show ValueAtPlace₃ (Quotient.out P).1.2 ((g.1 + g'.1) (Quotient.out P).1.1) =
            ValueAtPlace₃ (Quotient.out P).1.2 (g.1 (Quotient.out P).1.1) +
              ValueAtPlace₃ (Quotient.out P).1.2 (g'.1 (Quotient.out P).1.1)
          rw [Pi.add_apply, valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hd]
      map_smul' := by
        intro a g
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext P
          obtain ⟨c, hc⟩ := g.2.2.1 _ (hbad (Quotient.out P))
          show ValueAtPlace₃ (Quotient.out P).1.2 ((a • g.1) (Quotient.out P).1.1) =
            a * ValueAtPlace₃ (Quotient.out P).1.2 (g.1 (Quotient.out P).1.1)
          rw [Pi.smul_apply, valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val hc] }
  have hj : Function.Injective j := by
    intro g g' h
    apply Subtype.ext
    funext i
    have := congrArg (fun x => ((x.1.1 i : LSp (Db i)) : M.Fb i)) h
    exact this
  have hEc : Fintype.card E = Fintype.card {x // x ∈ hfin.toFinset} := rfl
  have h1 := LinearMap.finrank_le_finrank_of_injective hj
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hΨ, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_fintype_fun_eq_card] at h2
  omega

end
end PadicSections.G.LocalCurveModels.X
