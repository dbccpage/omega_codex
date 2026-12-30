import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.InertiaInvariants
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part05
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.CocycleSurjectivity
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.FiniteImageExtension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart04
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open FrobeniusOnCocyclesPart06 InertiaInvariants
variable {R : ValuationSubringSet K}
theorem cg (hC : CuspInertiaGeneratorsBasis) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (h1 : IsIntegralCongruentOne H H f) (s : Fin n → ClosureValuationSubring K) (hZ : Z.Finite) (hl : R ⊆ Z) (hV : ∃ V ∈ Z \ R, V ≠ ⊤)
    (hs : ∀ i, s i ≠ ⊤ ∧ below (s i) ∈ R ∧ ∀ j, ∀ g ∈ GeometricGaloisSubgroup₇ p H, act g (s i) = s j → i = j) : ∃ τ : Fin n → GK K, (∀ i, τ i ∈ H ⊓ InertiaGroupAt (s i)) ∧
    ∀ i₀ b, ∃ z ∈ GeometricCocycles₂ p H Z f, ∀ i, z (τ i) = if i = i₀ then b else 0 := by
  obtain ⟨τ, t1, t2⟩ := hC l p ka K hB H Z R (GeometricGaloisSubgroup₇ p H) n s hH hZ hl hV (fun _ => mem_ge) hs
  choose w w1 w2 using CocycleSurjectivity.onto hH hR (fun g hg i j => (h1 g hg i j).1) (fun g hg i j => (h1 g hg.1 i j).2 hg.1) τ
    fun P _ _ a f₀ Q _ _ π y b c e k => (t2 P a f₀ Q π y b c e k).2
  refine ⟨fun i => τ i, fun i => ⟨(τ i).2.1, mem_inertiaGroupAt_iff.2 (t1 i)⟩, fun i b => ⟨∑ k, b k • w i k, sum_mem fun k _ => Submodule.smul_mem _ _ (w1 i k), fun j => ?_⟩⟩
  ext k; by_cases q : j = i <;> simp [q, w2, Pi.single_apply]
theorem iv (hC : CuspInertiaGeneratorsBasis) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hl : R ⊆ Z) (hV : ∃ V ∈ Z \ R, V ≠ ⊤) (hs : s ≠ ⊤) (hr : below s ∈ R)
    {z v} (hz : z ∈ GeometricCocycles₂ p H₁ Z f) (hv : IsInertiaFixedVector H₁ f s v) (ha : a ∈ H) (hi : InertAt a s) (hg : g ∈ H₁ ⊓ InertiaGroupAt s) : z (a⁻¹ * g * a) ⬝ᵥ v = z g ⬝ᵥ v := by
  have hm : IsMultiplicativeOn₄ H (fun _ => 1 : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) 1) := ⟨rfl, fun _ _ _ _ => (mul_one _).symm⟩
  obtain ⟨τ, t1, t2⟩ := cg (f := fun _ => (1 : Matrix (Fin 1) (Fin 1) (PadicAlgClosure₃ l))) hC hB (isUnramifiedNormalTower_refl hT).1 ⟨hm, continuousOn_const, ⟨⊥, inferInstance, fun _ _ i j => by
    obtain rfl := Subsingleton.elim i j; simp only [one_apply_eq]; exact one_mem _⟩, fun _ _ _ => rfl⟩ (fun _ _ i j => ⟨by obtain rfl := Subsingleton.elim i j; simp, by simp⟩)
    (fun _ : Fin 1 => s) hT.2.2.2.2.1 hl hV fun _ => ⟨hs, hr, fun _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨x, x1, x2⟩ := t2 0 1
  have k : ∀ m : ℕ, x (τ 0 ^ m) ⬝ᵥ 1 = m := fun m => by
    induction m with
    | zero => simp [z_one hm x1]
    | succ m ih => rw [pow_succ, (ad hB hs le_rfl x1 fun _ _ _ => one_mulVec _).2 _ (pow_mem (t1 0) m) _ (t1 0), ih, x2]; simp
  obtain ⟨N, N0, hN⟩ := Structure₂.pow_mem H₁ hT.1 (τ 0)
  obtain ⟨t, ht⟩ := f6_holds l p ka K hB H₁ s hT.1 hs
  obtain ⟨c, hc⟩ := (ht _ (ad hB hs le_rfl hz hv).1 (ad hB hs le_rfl hz hv).2).1
  have y := ad (v := 1) hB hs hT.2.1 x1 fun _ _ _ => one_mulVec _
  obtain ⟨c', hc'⟩ := (ht _ y.1 y.2).1
  have c0 : c' ≠ 0 := fun e => N0 (by simpa [e, k] using hc' _ ⟨hN, pow_mem (t1 0).2 N⟩)
  have m : a⁻¹ * g * a ∈ H₁ ⊓ InertiaGroupAt s := ⟨by simpa using hT.2.2.1 _ (H.inv_mem ha) _ hg.1, (InertiaGroupAt s).mul_mem ((InertiaGroupAt s).mul_mem ((InertiaGroupAt s).inv_mem (mem_inertiaGroupAt_iff.2 hi)) hg.2) (mem_inertiaGroupAt_iff.2 hi)⟩
  have e := cj (v := 1) x1 (ge_in hB hs hi ha) (ge_in hB hs (mem_inertiaGroupAt_iff.1 hg.2) (hT.2.1 hg.1)) (one_mulVec _)
  rw [one_mulVec, hc' _ m, hc' _ hg] at e
  rw [hc _ m, hc _ hg, mul_left_cancel₀ c0 e]
theorem core (h1 : E1) (hC : CuspInertiaGeneratorsBasis) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hb : ∀ g ∈ H, ∀ i j, ‖f g i j‖ ≤ 1) (s : Fin n → ClosureValuationSubring K) (hZ : Z.Finite) (hl' : R ⊆ Z) (hV : ∃ V ∈ Z \ R, V ≠ ⊤)
    (hs : ∀ i, s i ≠ ⊤ ∧ below (s i) ∈ R ∧ ∀ j, ∀ g ∈ GeometricGaloisSubgroup₇ p H, act g (s i) = s j → i = j) : ∃ τ : Fin n → GK K, (∀ i, τ i ∈ H ⊓ InertiaGroupAt (s i)) ∧
    ∀ a : Fin n → Fin d → PadicAlgClosure₃ l, ∃ z ∈ GeometricCocycles₂ p H Z f, ∀ i v, IsInertiaFixedVector H f (s i) v → z (τ i) ⬝ᵥ v = a i ⬝ᵥ v := by
  obtain ⟨H₁, o1, hl, hn, hz, hP⟩ := exh hH hR hb
  obtain ⟨r, F, r1, -, -, hF, r2, -⟩ := cs hB hH
  have hT : IsUnramifiedNormalTower p H H₁ Z f F r := ⟨o1, hl, hn, hz, hZ, hR, hF, r1, by simpa [IsFrobeniusPowerOnConstants] using r2 1⟩
  have := geometricSubgroup_quotient_finite hT
  have := Fintype.ofFinite (GeometricCosets p H H₁)
  have hR₁ : IsEllAdicRepUnramifiedOff H₁ Z f := let ⟨r1, r2, ⟨E, r3, r3'⟩, r4⟩ := hR
    ⟨⟨r1.1, fun a ha b hb => r1.2 a (hl ha) b (hl hb)⟩, r2.mono hl, ⟨E, r3, fun g hg => r3' g (hl hg)⟩, fun g hg => r4 g (hl hg)⟩
  obtain ⟨m, o, -, -, cov, ho⟩ := par h1 hB o1 (hZ.subset hl')
  obtain ⟨τ, t1, t2⟩ := cg hC hB o1 hR₁ (fun g hg => hP g (hl hg)) _ hZ hl' hV ho
  choose j u hu e using fun i => cov (s i) (hs i).1 (hs i).2.1
  have ti : ∀ i, u i * τ (j i) * (u i)⁻¹ ∈ H₁ ⊓ InertiaGroupAt (s i) := fun i => ⟨hn _ (hl (hu i).1) _ (t1 _).1, mem_inertiaGroupAt_iff.2 (e i ▸ inert_conj _ (mem_inertiaGroupAt_iff.1 (t1 _).2))⟩
  have tg := fun i => ge_in hB (hs i).1 (mem_inertiaGroupAt_iff.1 (ti i).2) (ti i).1
  refine ⟨_, fun i => ⟨hl (ti i).1, (ti i).2⟩, fun a => ?_⟩
  suffices h : ∀ i₀, ∃ z ∈ GeometricCocycles₂ p H Z f, ∀ i v, IsInertiaFixedVector H f (s i) v → z (u i * τ (j i) * (u i)⁻¹) ⬝ᵥ v = if i = i₀ then a i ⬝ᵥ v else 0 by
    choose z z1 z2 using h
    exact ⟨∑ i, z i, sum_mem fun i _ => z1 i, fun i v hv => by simp [sum_dotProduct, fun k => z2 k i v hv]⟩
  intro i₀
  let S := Finset.univ.filter fun q : GeometricCosets p H H₁ => ∃ b ∈ GeometricGaloisSubgroup₇ p H₁, act b (s i₀) = act q.out.1⁻¹ (s i₀)
  have S0 : (S.card : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨((1 : GeometricGaloisSubgroup₇ p H) : GeometricCosets p H H₁), by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) 1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, h⁻¹.2, by rw [e, one_mul]; rfl⟩⟩)
  obtain ⟨z, z1, z2⟩ := t2 (j i₀) ((S.card : PadicAlgClosure₃ l)⁻¹ • du f (u i₀)⁻¹ *ᵥ a i₀)
  obtain ⟨z', y1, y2⟩ := FrobeniusOnCocyclesPart05.co hT z1
  refine ⟨z', y1, fun i v hv => ?_⟩
  have hv1 : IsInertiaFixedVector H₁ f (s i) v := fun g hg => hv g (hl hg)
  have vv : ∀ q : GeometricGaloisSubgroup₇ p H, IsInertiaFixedVector H₁ f (act q.1⁻¹ (s i)) (f q.1⁻¹ *ᵥ v) := fun q => isInertiaFixedVector_of_act hR.1 hl q.2.1 (hn _ q.2.1) (by rwa [← act_mul, mul_inv_cancel, act_one])
  have qi : ∀ q : GeometricGaloisSubgroup₇ p H, q.1⁻¹ * (u i * τ (j i) * (u i)⁻¹) * q ∈ H₁ ∧ InertAt (q.1⁻¹ * (u i * τ (j i) * (u i)⁻¹) * q.1) (act q.1⁻¹ (s i)) := fun q =>
    ⟨by simpa using hn _ q⁻¹.2.1 _ (ti i).1, by simpa using inert_conj q.1⁻¹ (mem_inertiaGroupAt_iff.1 (ti i).2)⟩
  have k0 : ∀ q : GeometricGaloisSubgroup₇ p H, (¬ ∃ b ∈ GeometricGaloisSubgroup₇ p H₁, act b (s i₀) = act q.1⁻¹ (s i)) → z (q.1⁻¹ * (u i * τ (j i) * (u i)⁻¹) * q.1) ⬝ᵥ f q.1⁻¹ *ᵥ v = 0 := fun q hq => by
    obtain ⟨k, b, b1, b2⟩ := cov _ (act_ne q.1⁻¹ (hs i).1) (by rw [below_act]; exact (hs i).2.1)
    have ne : k ≠ j i₀ := fun c => hq ⟨_, mul_mem b1 (inv_mem (hu i₀)), by rw [act_mul, ← e i₀, act_inv, ← c, b2]⟩
    refine van hB o1 hR₁.1 (ho k).1 (t1 k) (fun c => ?_) z1 (fun _ _ => by rw [z2, if_neg ne, zero_dotProduct]) b1 (b2 ▸ vv q) (qi q).1 (b2 ▸ (qi q).2)
    obtain ⟨w, w1, w2⟩ := t2 k (Pi.single c 1)
    exact ⟨w, w1, fun v _ => by simp [w2]⟩
  rw [y2 _ (tg i), sum_dotProduct]
  simp only [dd]
  split_ifs with c
  swap
  · exact Finset.sum_eq_zero fun q _ => k0 _ fun ⟨b, b1, b2⟩ => c ((hs i₀).2.2 i _ (mul_mem q.out.2 (ge_mono hl b1))
      (by rw [act_mul, b2, ← act_mul, mul_inv_cancel, act_one])).symm
  subst c
  rw [← Finset.sum_subset S.subset_univ fun q _ hq => k0 _ fun h => hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
    Finset.sum_congr rfl (g := fun _ => (S.card : PadicAlgClosure₃ l)⁻¹ * a i ⬝ᵥ v) fun q hq => ?_, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ S0]
  obtain ⟨b, b1, b2⟩ := (Finset.mem_filter.1 hq).2
  have m := mul_mem q.out.2 (ge_mono hl b1)
  have mi : InertAt (q.out.1 * b) (s i) := (in_iff hB (hs i).1).2 ⟨by rw [act_mul, b2, ← act_mul, mul_inv_cancel, act_one], actsAsFrobeniusPow_zero_of_mem_geometric m⟩
  have := iv hC hB hT hl' hV (hs i).1 (hs i).2.1 z1 hv1 m.1 mi (ti i)
  rw [← cj z1 (hu i) (tg i) (hv1 _ (inv_mem (ti i).1) (in_inv (mem_inertiaGroupAt_iff.1 (ti i).2))), show (u i)⁻¹ * (u i * τ (j i) * (u i)⁻¹) * u i = τ (j i) by group, z2, if_pos rfl,
    smul_dotProduct, ← dd, dualRep_mulVec_dualRep_mulVec hR.1 (hl (hu i).1) (H.inv_mem (hl (hu i).1)), mul_inv_cancel, dualRep_map_one hR.1, one_mulVec, smul_eq_mul] at this
  rw [← cj z1 b1 (ge_in hB (act_ne _ (hs i).1) (qi _).2 (qi _).1) (vv _ _ (inv_mem (qi _).1) (in_inv (qi _).2)), mulVec_mulVec,
    ← hR.1.2 _ (H.inv_mem (hl b1.1)) _ (H.inv_mem q.out.2.1), ← _root_.mul_inv_rev, hv _ (H.inv_mem m.1) (in_inv mi), ← this]
  simp only [_root_.mul_inv_rev, mul_assoc]
theorem f4 (h1 : E1) (hL : RepresentationOffPlacesProperty) (hC : CuspInertiaGeneratorsBasis) : F4 := by
  intro l p _ ka K _ _ _ hB H Z d f hH hR R n s hZ hl hV hs
  obtain ⟨⟨P, f', hP⟩, -⟩ := hL l p ka K hB H Z d f hH hR
  obtain ⟨τ, t1, t2⟩ := core h1 hC hB hH (isEllAdicRepUnramifiedOff_conj P hR) (fun g hg i j => by rw [← hP g hg]; exact FiniteImageExtension.ob _) s hZ hl hV hs
  have a : P.valᵀ * P⁻¹.valᵀ = 1 := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  have b : P⁻¹.valᵀ * P.valᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
  have e' : ∀ g, du f g = P.valᵀ * du (fun g => P.val * f g * P⁻¹.val) g * P⁻¹.valᵀ := fun g => by
    simp only [du, transpose_mul, mul_assoc]; rw [a, mul_one, ← mul_assoc, a, one_mul]
  obtain ⟨ψ, hψ⟩ := exists_geometricCocycles_conj_linearMap (p := p) (H := H) (Z := Z) b e'
  refine ⟨τ, t1, fun x => ?_⟩
  obtain ⟨z, z1, z2⟩ := t2 fun i => P⁻¹.valᵀ *ᵥ x i
  refine ⟨_, (ψ ⟨z, z1⟩).2, fun i v hv => ?_⟩
  rw [hψ, mulVec_transpose, ← dotProduct_mulVec, z2 i _ fun g hg hi => ?_, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec, hv g hg hi]
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f4Of_holds : CocycleTraceImplication := fun a b c _ _ _ => f4 a b c
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart04
