import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

private lemma formIn_mul {k F : Type u} [Field k] [Field F] [Algebra k F] (b : F) (B E : HDiv k F)
    (hB : IsDivOf k F b B) (ω : KaehlerDifferential k F) (hω : FormIn E ω) :
    FormIn (E - B) (b • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨b * h, by rw [mul_smul], ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  calc V.1.valuation (b * h) = V.1.valuation t ^ (B V) * V.1.valuation h := by
        rw [map_mul, hB V t ht]
    _ ≤ V.1.valuation t ^ (B V) * V.1.valuation t ^ (-(E V)) := by gcongr
    _ = V.1.valuation t ^ (-((E - B) V)) := by
        rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.sub_apply]; ring

private lemma formIn_push {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (E : HDiv k F)
    (ω : KaehlerDifferential k F) (hω : FormIn E ω) : FormIn (HDiv.push σ E) (P ω) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push σ V = W := ⟨_, HPlace.push_inv σ W⟩
  have ht' := IsUnif.of_push σ V ht
  obtain ⟨h, rfl, hv⟩ := hω V _ ht'
  refine ⟨σ.σ h, ?_, ?_⟩
  · rw [hP.smul, hP.d, RingEquiv.apply_symm_apply]
  · rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff]
    simpa only [RingEquiv.symm_apply_apply, map_zpow₀] using hv

private lemma pi_inv_id {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P)
    (hP' : IsAutActionOnForms σ.inv P') (ω : KaehlerDifferential k F) : P (P' ω) = ω := by
  have hmem : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    show P (P' (dd (k := k) g)) = dd (k := k) g
    rw [hP'.d, hP.d]
    simp [ConstantPreservingAut₃.inv]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul f x _ hx =>
    rw [hP'.smul, hP.smul, hx]
    simp [ConstantPreservingAut₃.inv]

private lemma divOf_inv {k F : Type u} [Field k] [Field F] [Algebra k F] (a : F) (X : HDiv k F)
    (h : IsDivOf k F a X) : IsDivOf k F a⁻¹ (-X) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

private lemma formIn_mulL {k F : Type u} [Field k] [Field F] [Algebra k F] (b : F) (B E : HDiv k F)
    (hB : InL B b) (ω : KaehlerDifferential k F) (hω : FormIn E ω) :
    FormIn (E + B) (b • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨b * h, by rw [mul_smul], ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  calc V.1.valuation (b * h) = V.1.valuation b * V.1.valuation h := map_mul _ _ _
    _ ≤ V.1.valuation t ^ (-(B V)) * V.1.valuation t ^ (-(E V)) := mul_le_mul' (hB V t ht) hv
    _ = V.1.valuation t ^ (-((E + B) V)) := by
        rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.add_apply]; ring

private lemma formIn_mono {k F : Type u} [Field k] [Field F] [Algebra k F] (E E' : HDiv k F)
    (hE : E ≤ E') (ω : KaehlerDifferential k F) (hω : FormIn E ω) : FormIn E' ω := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨h, rfl, hv.trans ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  have hle : E V ≤ E' V := hE V
  obtain ⟨d, hd⟩ : ∃ d : ℕ, -(E V) = -(E' V) + (d : ℤ) := ⟨(E' V - E V).toNat, by omega⟩
  rw [hd, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le d)

private lemma push_sd {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (S : Finset (HPlace k F)) (hS : ∀ V ∈ S, HPlace.push σ V = V) :
    HDiv.push σ (ReducedDivisorOfFinset₃ S) = ReducedDivisorOfFinset₃ S := by
  unfold ReducedDivisorOfFinset₃
  rw [map_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hS V hV]

private lemma push_push_inv {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (D : HDiv k F) : HDiv.push σ (HDiv.push σ.inv D) = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (HPlace.push σ ∘ HPlace.push σ.inv) = id := funext fun V => HPlace.push_inv σ V
  rw [this, Finsupp.mapDomain_id]

private lemma sd_nonneg {k F : Type u} [Field k] [Field F] [Algebra k F]
    (S : Finset (HPlace k F)) (V : HPlace k F) : 0 ≤ ReducedDivisorOfFinset₃ S V := by
  classical
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun W _ => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num

private lemma cartier_iterate_divisor_bound {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ}
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hH : ∀ (D : HDiv k F), ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D), C ω ∈ BoundedPoleForms k F D) :
    ∀ (i : ℕ) (X : HDiv k F), ∀ ω ∈ BoundedPoleForms k F (((q ^ i : ℕ) : ℤ) • X), (⇑C)^[i] ω ∈ BoundedPoleForms k F X
  | 0, X, ω, hω => by simpa using hω
  | i + 1, X, ω, hω => by
    rw [Function.iterate_succ_apply]
    refine cartier_iterate_divisor_bound C hH i X _ (hH _ ω ?_)
    rwa [← mul_smul, ← Nat.cast_mul, ← pow_succ']

theorem twistedCartierPoleBound_holds (q : ℕ) : TwistedCartierPoleBound.{u} q := by
  intro k F _ _ _ _ _ hq _ hFF g _ _ _ m hCart C P hC hP S hS D a ha hdiv hDS n b hb j ω hω
  have hSpan := hCart.2.1 k F hq hFF
  have hH := hCart.1 k F hq hFF C hC
  have hQ : 0 < m.Q := pow_pos hq.pos _
  set c : ℕ := (j + n + m.Q - 1) / m.Q with hc
  have hjn : j + n ≤ m.Q * c := by
    have h1 := Nat.div_add_mod (j + n + m.Q - 1) m.Q
    have h2 := Nat.mod_lt (j + n + m.Q - 1) hQ
    rw [hc]; omega
  have f0 := (hSpan _ _).1 hω
  have f1 := formIn_mulL b _ _ hb _ f0
  have f2 := formIn_mul a _ _ hdiv _ f1
  have f3 := formIn_push m.pi P hP _ _ f2
  have hE : D + (j : ℤ) • ReducedDivisorOfFinset₃ S + (n : ℤ) • ReducedDivisorOfFinset₃ S - (D - m.Q • HDiv.push m.pi.inv D) =
      (j : ℤ) • ReducedDivisorOfFinset₃ S + (n : ℤ) • ReducedDivisorOfFinset₃ S + m.Q • HDiv.push m.pi.inv D := by abel
  rw [hE, map_add, map_add, map_zsmul, map_zsmul, map_nsmul, push_push_inv,
    push_sd m.pi S fun V hV => (hS V).1 hV] at f3
  have hle : (j : ℤ) • ReducedDivisorOfFinset₃ S + (n : ℤ) • ReducedDivisorOfFinset₃ S + m.Q • D ≤
      (((q ^ m.s : ℕ) : ℤ)) • (D + ((c : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro V
    have hV := sd_nonneg S V
    have hjn' : ((j : ℤ) + n) ≤ (m.Q : ℤ) * c := by exact_mod_cast hjn
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    have : ((q ^ m.s : ℕ) : ℤ) = (m.Q : ℤ) := rfl
    rw [this]
    nlinarith
  have f4 := formIn_mono _ _ hle _ f3
  have h5 := cartier_iterate_divisor_bound C hH m.s _ _ ((hSpan _ _).2 f4)
  exact h5
end O
end PadicSections
