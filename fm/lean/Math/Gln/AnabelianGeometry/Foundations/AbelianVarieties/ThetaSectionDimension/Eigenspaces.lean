import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.TwistedPullbacks
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.EigenfunctionIndependence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.TorsionPairingNondegenerate
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.PullbackInjective

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_mul_eq_mul_add_one_of_coprime (m n : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m n) : ∃ u q : ℕ, n * u = m * q + 1 := by
  set u := ((n : ZMod m)⁻¹).val
  have h1 : ((n : ZMod m) * (n : ZMod m)⁻¹) = 1 := ZMod.coe_mul_inv_eq_one n hcop.symm
  have : NeZero m := ⟨by omega⟩
  have h2 : ((n * u : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val, h1]
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have h3 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨u, n * u / m, ?_⟩
  have := Nat.div_add_mod (n * u) m
  omega

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem twistedPullback_add (m n : ℕ) (B : T.M) (f f' : T.M → Ω) :
    TwistedPullback T m n B (f + f') = TwistedPullback T m n B f + TwistedPullback T m n B f' := by
  funext X; simp only [TwistedPullback, Pi.add_apply]; ring

theorem twistedPullback_smul (L : IntermediateField K Ω) (m n : ℕ) (B : T.M) (c : L) (f : T.M → Ω) :
    TwistedPullback T m n B (c • f) = c • TwistedPullback T m n B f := by
  funext X; simp only [TwistedPullback, Pi.smul_apply, Algebra.smul_def]; ring

end

set_option synthInstance.maxHeartbeats 400000 in
theorem twistedPullbackEigensections_of_multiplicationByInteger (hPp : MultiplicationByIntegerProperty) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hCn : ThetaFunctionFifthStatement) (hDv : Dv)
    (hC0 : C0) : TwistedPullbackEigensections := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L n A m hL hn hA hm hpm hcop
  obtain ⟨_, hfinJ, hk0⟩ := hDv p K k Ω hp hU h T hT m hpm
  obtain ⟨_, hCL, _, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨hk0L, _⟩ := hCL L hL
  have hrep : ∀ x : T.TorsionQuotient m, ∃ b : T.M, (∃ hb : b ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨b, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧ T.IsFixedOverSubfield L b := by
    intro x
    set a : T.TorsionPreimageSubgroup m := Quotient.out x with ha
    obtain ⟨y, hy, hFy⟩ := hT.o6b L hL a.1 ((hk0 a.1 a.2).trans hk0L)
    have hmem : a.1 + y ∈ T.TorsionPreimageSubgroup m := by
      show m • (a.1 + y) ∈ T.Λ
      rw [smul_add]; exact T.Λ.add_mem a.2 (AddSubgroup.nsmul_mem _ hy m)
    refine ⟨a.1 + y, ⟨hmem, ?_⟩, hFy⟩
    have hx : (QuotientAddGroup.mk a : T.TorsionQuotient m) = x := Quotient.out_eq' x
    rw [← hx, QuotientAddGroup.eq]
    rw [AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [neg_add_rev, add_assoc, neg_add_cancel, add_zero]
    exact T.Λ.neg_mem hy
  choose b hb hbF using hrep
  have hbT : ∀ x, b x ∈ T.TorsionPreimageSubgroup m := fun x => (hb x).1
  have hdist : ∀ x x', x ≠ x' → b x - b x' ∉ T.Λ := by
    intro x x' hne hin
    apply hne
    obtain ⟨h1, e1⟩ := hb x
    obtain ⟨h2, e2⟩ := hb x'
    rw [← e1, ← e2, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    have : -b x + b x' = -(b x - b x') := by abel
    rw [this]; exact T.Λ.neg_mem hin
  obtain ⟨u, q, hu⟩ := exists_mul_eq_mul_add_one_of_coprime m n hm hcop
  set B : T.TorsionQuotient m → T.M := fun x => u • b x with hBdef
  have hBF : ∀ x, T.IsFixedOverSubfield L (B x) := fun x => fixedPoint_nsmul T L _ u (hbF x)
  have hnB : ∀ x, n • B x - b x ∈ T.Λ := by
    intro x
    have e1 : n • (u • b x) = q • (m • b x) + b x := by
      rw [smul_smul, hu, add_smul, one_smul, smul_smul, mul_comm q m]
    have e : n • B x - b x = q • (m • b x) := by
      show n • (u • b x) - b x = _
      rw [e1]; abel
    rw [e]; exact AddSubgroup.nsmul_mem T.Λ (show m • b x ∈ T.Λ from hbT x) q
  have hmn : ∀ x, m • (n • B x) ∈ T.Λ := by
    intro x
    have e : n • B x = b x + (n • B x - b x) := by abel
    rw [e, smul_add]
    exact T.Λ.add_mem (show m • b x ∈ T.Λ from hbT x) (AddSubgroup.nsmul_mem _ (hnB x) m)
  obtain ⟨Cc, hCc⟩ := hT.o13
  have hmA : T.IsFixedOverSubfield L (m • A) := fixedPoint_nsmul T L A m hA
  have hn2 : 2 ≤ m ^ 2 * n := by nlinarith
  have hfinV := (hCc L n A hL hA hn).1
  have hfinW := (hCc L (m ^ 2 * n) (m • A) hL hmA hn2).1
  have : Fintype (T.TorsionQuotient m) := Fintype.ofFinite _
  let V := Submodule.span L (T.Sec L n A)
  let W := Submodule.span L (T.Sec L (m ^ 2 * n) (m • A))
  have hV : ∀ f ∈ V, f ∈ T.Sec L n A := fun f hf =>
    mem_sections_of_mem_span T hS0d hp hU hT L hL n A hn hA f hf
  let Ψ : (T.TorsionQuotient m → V) →ₗ[L] W :=
    { toFun := fun F => ⟨∑ x, TwistedPullback T m n (B x) (F x).1, Submodule.sum_mem _ fun x _ =>
          Submodule.subset_span (twistedPullback_mem_sections T hPp hS0c hp hU hT L hL n m A (B x) hn (by omega)
            hA (hBF x) (hmn x) _ (hV _ (F x).2))⟩
      map_add' := fun F F' => by
        apply Subtype.ext
        simp only [Pi.add_apply, Submodule.coe_add, twistedPullback_add, Finset.sum_add_distrib]
      map_smul' := fun c F => by
        apply Subtype.ext
        simp only [Pi.smul_apply, Submodule.coe_smul, twistedPullback_smul T L, Finset.smul_sum,
          RingHom.id_apply] }
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro F hF
    rw [LinearMap.mem_ker] at hF
    have hsum : ∑ x, TwistedPullback T m n (B x) (F x).1 = 0 := congrArg Subtype.val hF
    have hall := eigenfunctions_eq_zero_of_sum_eq_zero {t | m • t ∈ T.Λ} (EigenCommonFactor T m n A)
      (fun t _ X => eigenCommonFactor_ne_zero T m n A t X) (fun x t => T.ee m t (b x))
      (fun x x' hne => exists_torsion_weilPairing_ne_of_sub_not_mem_lattice T hT hS2 hp hU m hpm (b x) (b x') (hbT x) (hbT x')
        (hdist x x' hne)) Finset.univ (fun x => TwistedPullback T m n (B x) (F x).1)
      (fun x t ht X => by
        rw [twistedPullback_add_eq_eigenvalue_mul T hS0c hp hU hT L hL n m A (B x) hn hA (hBF x) (hmn x) _ (hV _ (F x).2) t
          ht X]
        congr 2
        exact bicharacter_mul_eq_weilPairing T hT m n u (b x) (hbT x) (hnB x) t ht) hsum
    funext x
    apply Subtype.ext
    exact eq_zero_of_twistedPullback_eq_zero T hS0c hDv hp hU hT L hL n m A (B x) hn hpm hA (hBF x) _ (hV _ (F x).2)
      (hall x (Finset.mem_univ x))
  have hfree : Module.Free L V := Module.Free.of_divisionRing L V
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, hCn p K k Ω hp hU h T hT m hpm] at hle
  exact hle

end PadicSections.G.Mv
