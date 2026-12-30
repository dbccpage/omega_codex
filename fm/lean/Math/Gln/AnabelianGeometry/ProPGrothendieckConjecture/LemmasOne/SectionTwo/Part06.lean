import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part05

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [hl : Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r r' : ℕ} {S : Sv Λ.P r} {S' : Sv Λ.P r'} (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C)
  {I I' : Type} (Φ : Fa Λ.E S I) (Φ' : Fa Λ.E S' I')
def enH (s : I') (γ : PolarIndex r') (t : I) : S.K := S.C.c (po (S'.C.co (S'.C.h (Φ'.u s))) γ) * S.C.h (Φ.v t) - S.C.c (po (S'.C.co (S'.C.h (Φ'.v s))) γ) * S.C.h (Φ.u t)
theorem sectionTwo_lemma9 (x y) : lg0 S (x + y) = lg0 S x + lg0 S y := r_ext (projection_log_eq_log _) (by rw [map_add, projection_log_eq_log, projection_log_eq_log]) fun γ => by
  rw [← r_th, map_add (S.V.lg γ), map_add Λ.P.θ, r_th, r_th, map_add]; rfl
variable {Φ Φ'} (bf : ObstructionBilinear) (lk : LinkingTerms Φ Φ')
include bf lk
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3200000 in
theorem sectionTwo_lemma8 (z : S.Z) (h : ∃ c : ℕ, l ^ c • S.at z 0 = 0) : ∃ (c : ℂ_[l]) (ω : S.K), ∀ s γ t, c * S.C.re (enH Φ Φ' s γ t * ω) = Λ.P.θ (S'.V.lg γ (Φ'.J' s (Φ.J t z))) := by
  obtain ⟨ω, fm⟩ := reciprocity_two_terms Φ Φ' bf lk
  obtain ⟨x, h⟩ := h
  refine ⟨((l : ℂ_[l]) ^ x)⁻¹, ω (l ^ x • z), fun s γ t => ?_⟩
  rw [enH, sub_mul, bundledCover_residue_sub, mul_assoc, mul_assoc, re_const_mul, re_const_mul, ← fm t s γ (l ^ x • z) h, map_nsmul (Φ.J t), map_nsmul (Φ'.J' s), map_nsmul (S'.V.lg γ), map_nsmul Λ.P.θ, nsmul_eq_mul, Nat.cast_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.1.ne_zero))]
set_option maxHeartbeats 800000 in
theorem sectionTwo_lemma7 [Fintype I] [Fintype I'] (ν : I' × I → ℤ) (h : ∀ γ, ∑ p, ν p • enH Φ Φ' p.1 γ p.2 = 0) : ∃ N ≠ (0 : ℤ), ∃ φ : Pic Ω F →+ Pic Ω F, IsCorrespondence₂ φ ∧ ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → X'.PicardSequenceMapsTo (φ ∘ y) (N • ∑ p, Φ'.J' p.1 ((ν p • Φ.J p.2) z)) := by
  obtain ⟨⟨W⟩, hW⟩ := hO1 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S'
  choose K η t t3 t4 using fun p : I' × I => show ∃ (K : CoverHom Λ.E S) (η : PolarIndex r' → S.K), (∃ (T : Tm Λ.E S S') (α β : _), T.ComparesIdealsNearOne W α β ∧ T.ComputesComposite K (Φ'.J' p.1) ∧ ∀ γ, S.C.h (W.la β γ) = η γ) ∧ (ν p).natAbs • K = ν p • Φ.J p.2 ∧ (ν p).natAbs • η = ν p • fun γ => enH Φ Φ' p.1 γ p.2 by
    obtain ⟨s, t⟩ := p
    obtain ⟨T, t1, t2, t3, t4⟩ := lk t s
    obtain ⟨α, β, al⟩ := hW T W
    have u := (bf l Ω κ b a ε k Λ r' S').2 r S T W α β (Φ.u t) (Φ.v t) (Φ'.u s) (Φ'.v s) al (by rw [t3]; exact (Φ'.ok s).2.2.1) (by rw [t1]; exact (Φ.ok t).2.2.2) (by rw [t2, t3]; exact (Φ'.ok s).2.2.2)
    obtain ⟨T', α', β', x, y, v⟩ := hO5 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S' T W α β _ _ al t4
    exact exists_natAbs_smul_eq_zsmul_of_neg ⟨T, α, β, al, t4, u⟩ ⟨T', α', β', x, y, fun γ => (eq_neg_of_add_eq_zero_right ((map_add ..).symm.trans (v γ))).trans (congrArg (-·) (u γ))⟩ _
  choose T α β t1 t2 t5 using t
  obtain ⟨_, E, sm⟩ := exists_fin_sum_eq_sum_nsmul fun p => (ν p).natAbs
  obtain ⟨φ, N, u, v, y⟩ := LtL_OPb_holds hPT hBS hD2 hN2 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S' F M τ X F M' τ X' W _ _ _ _ _ _ (fun u => t1 (E u)) (fun γ => (map_sum ..).trans ((sm fun p => S.C.h (W.la (β p) γ)).trans
    ((Finset.sum_congr rfl fun p _ => (congrArg _ (t5 p γ)).trans (congrFun (t4 p) γ)).trans (h γ)))) fun u => t2 (E u)
  refine ⟨N, u, φ, v, fun s z p q => ?_⟩
  have := y s z p q
  rwa [sm fun p => Φ'.J' p.1 (K p z), Finset.sum_congr rfl fun p _ => (map_nsmul (Φ'.J' p.1) _ _).symm.trans (congrArg _ (LinearMap.congr_fun (t3 p) z))] at this
end
end ProPGrothendieck.ProPGrothendieckLemmas
