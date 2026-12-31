import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem finrank_riemannRochSpace_le_push_of_constants_onto (β : ConstantPreservingAut₃ k F)
    (hβ : ∀ c : k, ∃ d : k, β.σ (algebraMap k F d) = algebraMap k F c)
    {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F) :
    Module.finrank k (LSp D) ≤ Module.finrank k (LSp (HDiv.push β D)) := by
  haveI := (hg.1 D).1
  haveI := (hg.1 (HDiv.push β D)).1
  let b := Module.finBasis k (LSp D)
  let v : Fin (Module.finrank k (LSp D)) → F := fun i => β.σ (b i : F)
  have hv : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose d hd using fun i => hβ (c i)
    have h1 : β.σ (∑ i, d i • (b i : F)) = 0 := by
      rw [map_sum]
      simp only [Algebra.smul_def, map_mul, hd]
      simpa only [Algebra.smul_def, v] using hc
    have h2 : ∑ i, d i • b i = 0 := by
      apply Subtype.ext
      simpa using (map_eq_zero_iff _ β.σ.injective).mp h1
    have hdz := Fintype.linearIndependent_iff.mp b.linearIndependent d h2
    intro i
    have := hd i
    rw [hdz i, map_zero, map_zero] at this
    exact (algebraMap k F).injective (by rw [map_zero]; exact this.symm)
  have hsub : Submodule.span k (Set.range v) ≤ LSp (HDiv.push β D) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_of_InL (inL_push_map β (inL_of_mem_LSp₂ (b i).2))
  have := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hv, Fintype.card_fin] at this
  exact this

theorem finrank_riemannRochSpace_push_frobenius [IsAlgClosed k] {q : ℕ} (m : FrobeniusModel q k F) (hQ : 0 < q ^ m.s) {g : ℤ}
    (hg : IsGenus k F g) (D : HDiv k F) :
    Module.finrank k (LSp (HDiv.push m.pi D)) = Module.finrank k (LSp D) := by
  have h1 : ∀ c : k, ∃ d : k, m.pi.σ (algebraMap k F d) = algebraMap k F c := fun c => by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    exact ⟨d, by rw [m.const, hd]⟩
  have h2 : ∀ c : k, ∃ d : k, (ConstantPreservingAut₃.inv m.pi).σ (algebraMap k F d) = algebraMap k F c :=
    fun c => ⟨c ^ (q ^ m.s), by
      change m.pi.σ.symm _ = _
      rw [RingEquiv.symm_apply_eq, m.const]⟩
  refine le_antisymm ?_ (finrank_riemannRochSpace_le_push_of_constants_onto m.pi h1 hg D)
  have := finrank_riemannRochSpace_le_push_of_constants_onto (ConstantPreservingAut₃.inv m.pi) h2 hg (HDiv.push m.pi D)
  rwa [divisor_push_inv_push₄] at this

theorem frobenius_pic0Class_eq_of_push_sub_mem_prin {q : ℕ} (m : FrobeniusModel q k F) (D : HDiv k F) (hD : D.deg = 0)
    (h : HDiv.push m.pi D - D ∈ Prin k F) : m.piP (Pic0ClassOfDegZero D hD) = Pic0ClassOfDegZero D hD := by
  unfold FrobeniusModel.piP PicardZero.push Pic0ClassOfDegZero
  rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-(DegreeZeroDivisors.push placeDegreeAutInvariant_holds m.pi ⟨D, hD⟩) + ⟨D, hD⟩ : DegreeZeroDivisors k F) : HDiv k F) =
      -(HDiv.push m.pi D - D) := by
    change -(HDiv.push m.pi D) + D = -(HDiv.push m.pi D - D)
    abel
  rw [e]
  exact neg_mem h

end

theorem riemannRoch_frobenius_fixed_class (q : ℕ) (hB : CurveBasicProperties.{u}) (hRR : RiemannRochAlgClosed.{u}) (k F : Type u) [Field k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F) (hq0 : 0 < q) (g : ℤ)
    (hg : IsGenus k F g) (m : FrobeniusModel q k F) :
    ∃ K : HDiv k F, HDiv.deg K = 2 * g - 2 ∧ HDiv.push m.pi K - K ∈ Prin k F ∧
      ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
        HDiv.deg D + 1 - g := by
  obtain ⟨-, hu, hdiv, hL0, -, -, -⟩ := hB k F hF
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := CPDeg1_all k F hF
  have hdp : PrincipalDivisorDegreeZero₄.{u} := principalDegreeZeroOfBaseFacts_holds hB hRR
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [hL0, hd0] at this
    omega
  obtain ⟨K, hK⟩ := hRR k F hF g.toNat (by rwa [Int.toNat_of_nonneg hg0])
  have hK' : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g := fun D => by
    have := hK D
    rwa [Int.toNat_of_nonneg hg0] at this
  have h0 := hK' 0
  have hKK := hK' K
  rw [sub_zero, hL0, hd0] at h0
  rw [sub_self, hL0] at hKK
  refine ⟨K, by omega, ?_, hK'⟩
  have hKp := hK' (HDiv.push m.pi K)
  rw [finrank_riemannRochSpace_push_frobenius m (pow_pos hq0 _) hg, divisor_deg_push_of_place_deg_one hdeg] at hKp
  have hl1 : Module.finrank k (LSp (K - HDiv.push m.pi K)) = 1 := by omega
  have hne : LSp (K - HDiv.push m.pi K) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hl1
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨X, hX⟩ := hdiv f hf0
  have hXle := le_of_InL hu hX (inL_of_mem_LSp₂ hf)
  have hdX : HDiv.deg X = 0 := hdp k F hF X ⟨f, hf0, hX⟩
  have hdsum : HDiv.deg (X + (K - HDiv.push m.pi K)) = 0 := by
    have e : HDiv.deg (X + (K - HDiv.push m.pi K)) = degHom k F (X + (K - HDiv.push m.pi K)) := rfl
    rw [e, map_add, map_sub]
    change HDiv.deg X + (HDiv.deg K - HDiv.deg (HDiv.push m.pi K)) = 0
    rw [divisor_deg_push_of_place_deg_one hdeg, hdX]
    ring
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg hXle hdsum
  have e : HDiv.push m.pi K - K = X := by
    rw [← neg_sub]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  rw [e]
  exact ⟨f, hf0, hX⟩

theorem canonicalSym_of_riemannRoch (q : ℕ) (hB : CurveBasicProperties.{u}) (hRR : RiemannRochAlgClosed.{u}) : CanonicalClassThetaSymmetry.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g hg m
  obtain ⟨K, hKdeg, hKπ, hK⟩ := riemannRoch_frobenius_fixed_class q hB hRR k F hF hq.pos g hg m
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := CPDeg1_all k F hF
  have hPdeg : HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = 1 := by
    rw [divisor_deg_single_eq_mul, hdeg]; simp
  have hdsub : ∀ A B : HDiv k F, HDiv.deg (A - B) = HDiv.deg A - HDiv.deg B :=
    fun A B => map_sub (degHom k F) A B
  have hdadd : ∀ A B : HDiv k F, HDiv.deg (A + B) = HDiv.deg A + HDiv.deg B :=
    fun A B => map_add (degHom k F) A B
  have hdsmul : ∀ (n : ℤ) (A : HDiv k F), HDiv.deg (n • A) = n * HDiv.deg A := fun n A => by
    show degHom k F (n • A) = n * degHom k F A
    rw [map_zsmul, smul_eq_mul]
  have hK1 : HDiv.deg (K - (2 * g - 2) • Finsupp.single m.P0 (1 : ℤ)) = 0 := by
    rw [hdsub, hdsmul, hPdeg, hKdeg]; ring
  have hK0G : m.piP (Pic0ClassOfDegZero _ hK1) = Pic0ClassOfDegZero _ hK1 := by
    refine frobenius_pic0Class_eq_of_push_sub_mem_prin m _ hK1 ?_
    rw [map_sub, map_zsmul, divisor_push_single_eq, m.P0_rat]
    convert hKπ using 1
    abel
  have hA : ∀ A : HDiv k F, HDiv.deg A = g - 1 → LSp A ≠ ⊥ → LSp (K - A) ≠ ⊥ := by
    intro A hA hL hL'
    have h := hK A
    rw [hL', finrank_bot, hA] at h
    haveI := (hg.1 A).1
    apply hL
    rw [← Submodule.finrank_eq_zero]
    omega
  have key : ∀ y ∈ m.W0 g, Pic0ClassOfDegZero _ hK1 - y ∈ m.W0 g := by
    rintro y ⟨hy, D, hD, rfl, hL⟩
    have hD' : HDiv.deg (K - (2 * g - 2) • Finsupp.single m.P0 (1 : ℤ) - D) = 0 := by
      rw [hdsub, hK1, hD]; ring
    refine ⟨?_, _, hD', ?_, ?_⟩
    · rw [map_sub, hK0G, hy]
    · unfold Pic0ClassOfDegZero
      exact map_sub (QuotientAddGroup.mk' ((Prin k F).addSubgroupOf (DegreeZeroDivisors k F))) (⟨_, hK1⟩ : DegreeZeroDivisors k F) (⟨D, hD⟩ : DegreeZeroDivisors k F)
    · have e : K - (2 * g - 2) • Finsupp.single m.P0 (1 : ℤ) - D + (g - 1) • Finsupp.single m.P0 1 =
          K - (D + (g - 1) • Finsupp.single m.P0 (1 : ℤ)) := by
        rw [show (2 * g - 2) = (g - 1) + (g - 1) by ring, add_smul]; abel
      rw [e]
      exact hA _ (by rw [hdadd, hdsmul, hPdeg, hD]; ring) hL
  refine ⟨Pic0ClassOfDegZero _ hK1, hK0G, fun x _ => ⟨key x, fun h => ?_⟩⟩
  have := key _ h
  rwa [sub_sub_cancel] at this

end O
end PadicSections
