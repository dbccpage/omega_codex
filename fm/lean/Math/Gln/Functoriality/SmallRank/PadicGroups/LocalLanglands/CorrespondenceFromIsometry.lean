import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace asm
variable {x : Pt} {ψ ψ' : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {n m : ℕ} {θ θ' : CharactersWithLocalConditions.G → ℂ} {a b : Cl x}
theorem poly_eq {P Q : ℂ[X]} (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : ∀ r, P.rootMultiplicity r = Q.rootMultiplicity r) : P = Q := by
  have e : P.roots = Q.roots := Multiset.ext.2 fun r => by rw [count_roots, count_roots, h]
  have p := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  have q := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q) IsAlgClosed.card_roots_eq_natDegree
  rw [← e] at q
  obtain ⟨R, hR⟩ : ∃ R, R = (P.roots.map fun a => X - C a).prod := ⟨_, rfl⟩
  rw [← hR] at p q
  have p0 := congrArg (eval 0) p
  have q0 := congrArg (eval 0) q
  rw [eval_mul, eval_C, hP] at p0
  rw [eval_mul, eval_C, hQ] at q0
  have r0 : R.eval 0 ≠ 0 := fun z => by simp [z] at p0
  have : P.leadingCoeff = Q.leadingCoeff := mul_right_cancel₀ r0 (p0.trans q0.symm)
  rw [← p, ← q, this]
theorem rootMultiplicity_of_separable {P : ℂ[X]} (h : P.Separable) (h0 : P ≠ 0) (r : ℂ) : P.rootMultiplicity r = if P.eval r = 0 then 1 else 0 := by
  rw [← count_roots, Multiset.count_eq_of_nodup (nodup_roots h)]
  simp [mem_roots h0, IsRoot.def]
theorem cu_and_irC_of_sp (A : GaloisWeilCharacterProperties) (I : Iso) (P : Pre ψ 𝓑) (h : Sp 𝓑 ({a}, θ)) : Cu a ∧ IrC x (dm a) θ := by
  obtain ⟨ok, -, f⟩ := I x ψ 𝓑 P _ h
  have t := (f _ h).2
  have i : IC x (dm a) θ := by simpa using ok.2
  refine ⟨ok.1 a (Multiset.mem_singleton_self a), ((A x (dm a) 0 θ 0).1 i).2.2.2.2.2.1 ?_⟩
  simpa [scalarProduct_singleton_left] using t.symm
theorem ff_singleton_eq_m1 (A : GaloisWeilCharacterProperties) (I : Iso) (P : Pre ψ 𝓑) (h : Sp 𝓑 ({a}, θ)) (h' : Sp 𝓑 ({b}, θ')) (s : ℂ) :
    FF {a} {b} s = m1 x (θ * θ' * chQ x (nu x s)) := by
  have t := Sp.tw _ (nu x s) (nu_cont s) h
  have d := iso.sp_duP A P h'
  have r := ((I x ψ 𝓑 P _ t).2.2 _ d).2
  simp only [twP, duP, iso.dualChar_dualChar] at r
  rw [FF, r]
  congr 1
  ring
theorem lp (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (P : Pre ψ 𝓑) (G' : GoodPsi x ψ') (h : Sp 𝓑 ({a}, θ)) (h' : Sp 𝓑 ({b}, θ'))
    {P₀ : ℂ[X]} (L : BaseChangeAndInduction.G.IsRankinSelbergLPolynomial ψ' a b P₀) (z : ℂ) : evq x.v P₀ z = ParameterLFactorInv (parameterOfCharacter x (θ * θ')) z := by
  obtain ⟨ca, ia⟩ := cu_and_irC_of_sp A I P h
  obtain ⟨cb, ib⟩ := cu_and_irC_of_sp A I P h'
  obtain ⟨Q, q0, qb⟩ := (B x ψ' _ _ G' (iso.isWeilChar_mul_of_properties A (iso.ic_of_irC_of_galA A ia) (iso.ic_of_irC_of_galA A ib))).2.2.2.2.2.2.1
  obtain ⟨sep, rt⟩ := L.cusp G' ca cb
  have p0 : P₀.eval 0 = 1 := by obtain ⟨_, _, _, _, _, _, _, _, l⟩ := L; exact l.1
  have ne : P₀ ≠ 0 := by rintro rfl; simp at p0
  have e : P₀ = Q := poly_eq p0 q0 fun r => by
    by_cases r0 : r = 0
    · subst r0
      rw [rootMultiplicity_eq_zero (by simp [IsRoot.def, p0]), rootMultiplicity_eq_zero (by simp [IsRoot.def, q0])]
    · obtain ⟨s, hs⟩ := QuadraticCharacterInduction.exists_evalq_X_eq (x := x) r0
      have hs' : (SymplecticTransfer.qv x.v : ℂ) ^ (-s) = r := by simpa [evq] using hs
      rw [← hs', (qb s).2, ← ff_singleton_eq_m1 A I P h h', twistDualCount_singleton, rootMultiplicity_of_separable sep ne]
      have := rt s
      simp only [evq] at this
      simp only [this]
  rw [e, (qb z).1]
theorem gen_uniq {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {𝓘 : Set (ℂ → ℂ)} {P P' : ℂ[X]} (h : GeneratesLFactorIdeal v 𝓘 P)
    (h' : GeneratesLFactorIdeal v 𝓘 P') : P = P' :=
  LocalHarmonicAnalysis.WhittakerTypeLFactors.eq_of_dvd (LocalHarmonicAnalysis.WhittakerTypeLFactors.lGenerator_dvd_of_subset h h' le_rfl) (LocalHarmonicAnalysis.WhittakerTypeLFactors.lGenerator_dvd_of_subset h' h le_rfl) h.1 h'.1
theorem eq_of_lf_of_le {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)}
    {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} {P P' Pd : ℂ[X]} {ε : ℂ → ℂ} (h : LF ρ ρ' ψ P) (h' : HasPairLAndEpsilonFactors ρ ρ' ψ P' Pd ε) : P = P' := by
  rcases h with ⟨c, h⟩ | ⟨c, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨c', h'⟩ | ⟨c', h'⟩ | ⟨e, h'⟩
  · exact gen_uniq h h'.1
  · omega
  · omega
  · omega
  · exact gen_uniq h h'.1
  · omega
  · omega
  · omega
  · exact gen_uniq h h'.1
theorem psi_gam (C : Cst) (Q : AddCharChange) (P : Pre ψ 𝓑) (G' : GoodPsi x ψ') (d : dm a = n) (d' : dm b = m) (ca : Cu a) (cb : Cu b)
    {σ : x.W →* Mat n ℂ} {σ' : x.W →* Mat m ℂ} (s : Smooth σ) (s' : Smooth σ') (h : Sp 𝓑 ({a}, WeilDeligneTheory.ch σ)) (h' : Sp 𝓑 ({b}, WeilDeligneTheory.ch σ')) :
    MeromorphicEq (gam a b ψ') (gD x ψ' (WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ')) := by
  subst d d'
  have c := C x ψ 𝓑 P a _ h
  exact Q x ψ ψ' a b σ σ' P.good G' ca cb s s' (c.1 σ s rfl) ((C x ψ 𝓑 P b _ h').1 σ' s' rfl) (c.2 b _ h')
theorem det_eq (C : Cst) (P : Pre ψ 𝓑) (d : dm a = n) {σ : x.W →* Mat n ℂ} (s : Smooth σ) (h : Sp 𝓑 ({a}, WeilDeligneTheory.ch σ)) (w) :
    (σ w).det = cc a (weilReciprocityMap x w) := by
  subst d
  exact (C x ψ 𝓑 P a _ h).1 σ s rfl w
end asm
open asm in
theorem asm (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (E : IrreducibleCharSingleClass) (C : Cst) (Q : AddCharChange) : Asm := fun x ψ 𝓑 P S T => by
  have ex : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ∃ σ : x.W →* Mat n ℂ, SC ρ → Smooth σ ∧ Irred σ ∧ Sp 𝓑 ({cl ρ}, WeilDeligneTheory.ch σ) := fun n ρ => by
    by_cases h : SC ρ
    · obtain ⟨θ, hθ⟩ := T (cl ρ) ⟨n, ρ, h, rfl⟩
      have d : dm (cl ρ) = n := by simp [dm_class_eq_card h.2.1]
      have i := (cu_and_irC_of_sp A I P hθ).2
      rw [d] at i
      obtain ⟨σ, s, i, rfl⟩ := i
      exact ⟨σ, fun _ => ⟨s, i, hθ⟩⟩
    · exact ⟨1, fun c => absurd c h⟩
  choose s hs using ex
  have sp : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), SC ρ → Sp 𝓑 ({cl ρ}, WeilDeligneTheory.ch (s n ρ)) := fun n ρ h => (hs n ρ h).2.2
  have ir : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), SC ρ → IrC x n (WeilDeligneTheory.ch (s n ρ)) := fun n ρ h => ⟨_, (hs n ρ h).1, (hs n ρ h).2.1, rfl⟩
  have dm' : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), SC ρ → dm (cl ρ) = n := fun n ρ h => by simp [dm_class_eq_card h.2.1]
  have cu : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), SC ρ → Cu (cl ρ) := fun n ρ h => ⟨n, ρ, h, rfl⟩
  have dsp : ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), SC ρ → Sp 𝓑 ({mirrorClass (cl ρ)}, dv (WeilDeligneTheory.ch (s n ρ))) := fun n ρ h => by
    simpa [duP] using iso.sp_duP A P (sp n ρ h)
  refine ⟨s, ⟨fun n ρ h => ⟨(hs n ρ h).1, (hs n ρ h).2.1⟩, fun n ρ ρ' h h' => ⟨fun e => ?_, fun e => ?_⟩, fun n τ sm iτ => ?_,
    fun n ρ χ h k => ?_, fun n ρ ω h e w => ?_, fun n ρ ρ' h h' e g => ?_, fun n m ρ ρ' ψ' P₀ h h' G' L z => ?_,
    fun n m ρ ρ' ψ' P₀ Pd ε h h' G' L z => ?_⟩, sp⟩
  · have c : cl ρ = cl ρ' := LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso e
    have h2 := sp n ρ' h'
    rw [← c] at h2
    exact iso.cl_uniq A I P (sp n ρ h) h2 (ir n ρ h) (ir n ρ' h')
  · have t := ((I x ψ 𝓑 P _ (sp n ρ h)).2.2 _ (sp n ρ' h')).2
    simp only [] at t
    rw [e, iso.trivialMult_irred_mul_dual_of_properties A (ir n ρ' h') (ir n ρ' h'), if_pos rfl, scalarProduct_singleton_left, Multiset.count_singleton] at t
    have c : cl ρ = cl ρ' := by
      by_contra c
      simp [c] at t
    exact LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ h.2.1 h'.2.1 c
  · obtain ⟨a, sa, da⟩ := (E x ψ 𝓑 P S).1 n _ ⟨τ, sm, iτ, rfl⟩
    obtain ⟨m, ρ, h, rfl⟩ := (cu_and_irC_of_sp A I P sa).1
    obtain rfl : m = n := by simpa [dm_class_eq_card h.2.1] using da
    exact ⟨ρ, h, iso.cl_uniq A I P (sp _ ρ h) sa (ir _ ρ h) ⟨τ, sm, iτ, rfl⟩⟩
  · have h2 := AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist h k
    have t := Sp.tw _ χ k (sp n ρ h)
    simp only [twP, Multiset.map_singleton, tw_cl] at t
    exact iso.cl_uniq A I P (sp n _ h2) t (ir _ _ h2) (((A x n 0 _ 0).2.1 (ir n ρ h)).2.2.2.1 χ k)
  · rw [det_eq C P (dm' n ρ h) (hs n ρ h).1 (sp n ρ h) w, cc_cl h.2.1 e]
  · have d : cl ρ' = mirrorClass (cl ρ) := (LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual h.2.1 h'.2.1 e).uniq (LocalHarmonicAnalysis.ClassTwistDual.Cu.du (cu n ρ h))
    have t := dsp n ρ h
    rw [← d] at t
    exact congrFun (iso.cl_uniq A I P (sp n ρ' h') t (ir n ρ' h') ((((A x n 0 _ 0).2.1 (ir n ρ h)).2.2.1))) g
  · obtain ⟨P₁, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G' (cu n ρ h).pos (cu m ρ' h').pos ((cu n ρ h).gp G') ((cu m ρ' h').gp G')
    rw [eq_of_lf_of_le L (d.any h.2.1 h'.2.1)]
    exact lp A B I P G' (sp n ρ h) (sp m ρ' h') (d.ld G').1 z
  · have i : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric ψ' ρ := ⟨h.1, h.2.1, (generic_class_iff_generic h.2.1).1 ((cu n ρ h).gp G')⟩
    have i' : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric ψ' ρ' := ⟨h'.1, h'.2.1, (generic_class_iff_generic h'.2.1).1 ((cu m ρ' h').gp G')⟩
    have d : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ' (cl ρ) (cl ρ') P₀ Pd ε := ⟨_, _, _, _, i, i', rfl, rfl, L⟩
    have l := d.ld G'
    have e1 := lp A B I P G' (sp n ρ h) (sp m ρ' h') l.1
    have e2 := lp A B I P G' (dsp n ρ h) (dsp m ρ' h') l.2
    have g := psi_gam C Q P G' (dm' n ρ h) (dm' m ρ' h') (cu n ρ h) (cu m ρ' h') (hs n ρ h).1 (hs m ρ' h').1 (sp n ρ h) (sp m ρ' h')
    rw [d.gam G'] at g
    obtain ⟨-, -, -, -, -, -, -, dE⟩ := B x ψ' _ _ G' (iso.isWeilChar_mul_of_properties A (iso.ic_of_irC_of_galA A (ir n ρ h)) (iso.ic_of_irC_of_galA A (ir m ρ' h')))
    have o := BaseChangeAndInduction.G.IsClassRankinSelbergData.one d
    have g2 : MeromorphicEq (fun t => ε t * (evq x.v P₀ t / evq x.v Pd (1 - t)))
        fun t => epsPsi x ψ' (parameterOfCharacter x (WeilDeligneTheory.ch (s n ρ) * WeilDeligneTheory.ch (s m ρ'))) t * (evq x.v P₀ t / evq x.v Pd (1 - t)) := by
      refine MeromorphicEq.trans (MeromorphicEq.of_eq fun t => (mul_div_assoc _ _ _).symm) (g.trans (MeromorphicEq.of_eq fun t => ?_))
      rw [gD, e1, show dv (WeilDeligneTheory.ch (s n ρ) * WeilDeligneTheory.ch (s m ρ')) = dv (WeilDeligneTheory.ch (s n ρ)) * dv (WeilDeligneTheory.ch (s m ρ')) from rfl, ← e2, mul_div_assoc]
    have m2 : IsMeromorphicNowhereLocallyZero fun t => evq x.v P₀ t / evq x.v Pd (1 - t) := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow o.1).div ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow o.2).refl 1)
    exact congrFun ((MeromorphicEq.cancel_right m2 g2).eq_of_cont (BaseChangeAndInduction.G.mono_diff (d.mono G')).continuous dE.continuous) z
end LocalLanglandsCorrespondence
