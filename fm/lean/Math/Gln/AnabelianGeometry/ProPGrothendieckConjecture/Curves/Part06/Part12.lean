import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.PicardAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.LatticeBasics
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.UniqueMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.SaturatedLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.FullSpaceImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.FrobeniusRelation

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
theorem transcendental_of_Gs {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {x : F} {P : ValuationSubring F} (h : LiesOverGaussPoint₂ b x P) : Transcendental Ω x := fun o => by
  let f : Ω →+* algebraicClosure ℚ_[l] ℂ_[l] := b.j.codRestrict _ fun c => mem_algebraicClosure_iff.2 ((b.ok.2.2.2 _).1 ⟨c, rfl⟩)
  have : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  have : IsAlgClosed Ω := .of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, fun z => ((b.ok.2.2.2 _).2 (mem_algebraicClosure_iff.1 z.2)).imp fun _ e => Subtype.ext e⟩).symm
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
  have := h.2 0 (zero_mem _)
  rw [map_zero, sub_zero] at this
  simpa using h.2 c ((h.1 c).1 ((P.valuation_le_one_iff _).1 this.le))
theorem weightFirstStatement_of (qw : WeightActionLemma) (q7 : Q7) : WeightFirstStatement := by
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac F' _ _ τ' T' k₀ t x w z P t' n a' ac' ht ht' dk td co
  obtain ⟨M, mt, mv, gh, -⟩ := q0_holds l Ω κ F b a ε k₁ τ T l2 ss ac t x 0 Fin.elim0 ht (transcendental_of_Gs td.1) (fun i => i.elim0) k₀
  obtain ⟨M', mt', -, gh', k₂, h2⟩ := q0_holds l Ω κ F' b a ε k₁ τ' T' l2 ss ac' t' t' n a' ht' ht' co k₀
  obtain ⟨e, rfl⟩ := mv P td.1
  obtain ⟨lv, h3⟩ := q1_holds l Ω κ F b a ε k₁ τ T l2 ss ac
  obtain ⟨k₃, h3⟩ := h3 M gh
  obtain ⟨k₄, h4⟩ := (q1_holds l Ω κ F' b a ε k₁ τ' T' l2 ss ac').2 M' gh'
  obtain ⟨ks, -, hs⟩ := exists_common_extension_field k₀ ![k₁, k₂, k₃, k₄]
  obtain ⟨k, nl, le, ⟨Λ⟩⟩ := lv k₀ ks
  obtain ⟨c⟩ := h3 k ((hs 2).trans le) Λ
  obtain ⟨c'⟩ := h4 k ((hs 3).trans le) Λ
  obtain ⟨C, is⟩ := q2_holds l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ nl
  have k1 : k₁.1 ≤ k.1 := (hs 0).trans le
  have dk' : IsCommutingOrderPrimeAut τ M.t k z := ⟨dk.1, dk.2.1, aut_apply_eq_of_mem_closure_of_autLiesOver (σ := 1) mt ⟨1, dk.1, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩ dk.2.2.1, fun σ g => dk.2.2.2 σ ⟨g.1, fun c m => g.2 c (k1 m)⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := q3_holds l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c is
  obtain ⟨b1, b2, b3, b4⟩ := q3_holds l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is
  obtain ⟨j, c1, c2, c3, c4⟩ := q7 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c z x w e is dk' td
  obtain ⟨W, w1, w2⟩ := qw l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C is
  have i : ∀ σ ∈ C.I, IsIsometryFixingField k₀ σ := fun σ m => ((is.2.2 σ).2.1.1 m).1
  exact ⟨k, _, _, _, C, W, c.U, c.lat, c'.U, c'.lat, k1, fun σ => ⟨(is.2.2 σ).1, (is.2.2 σ).2.1⟩, w1, ⟨a1, a2, a3, fun σ m s o e => a4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩,
    fun σ n s d o e => w2 F τ T M c σ n s d o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o d.1 e), ⟨j, c1, c2, c3, fun σ m s o e => c4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩,
    ⟨b1, b2, b3, fun σ m s o e => b4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt' o (i σ m) e)⟩, fun σ n s d o e => w2 F' τ' T' M' c' σ n s d o (aut_apply_eq_of_mem_closure_of_autLiesOver mt' o d.1 e),
    (q4_holds l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is).1, h2 k ((hs 1).trans le) Λ c',
    q6_of q1_holds q2_holds q4_holds l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k Λ M M' c c' z dk'⟩
end ProPGrothendieck.CurveTowers.L
