import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
theorem aut_apply_eq_of_mem_closure_of_autLiesOver {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {t x : F} {s : ConstantPreservingAut₃ Ω F} {σ : Au l}
    (hx : x ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1}))) (o : AutLiesOver b s σ) (g : IsIsometryFixingField k σ) (e : s.σ t = t) : s.σ x = x := by
  obtain ⟨f, a, c⟩ := o
  refine RingHom.eqOn_field_closure (f := s.σ.toRingHom) (g := RingHom.id F) ?_ hx
  rintro y (rfl | ⟨z, m, rfl⟩)
  · exact e
  · exact (a z).trans (congrArg _ (b.j.injective ((c z).trans (g.2 _ m))))
theorem curveActionAssembly_of_parts (q0 : Q0) (q1 : Q1) (q2 : Q2) (q3 : Q3) (q4 : Q4) (q5 : Q5) (q6 : Q6) : CurveActionAssembly := by
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac F' _ _ τ' T' k₀ t x w z t' n a' ac' ht ht' dk td co
  obtain ⟨M, mt, mv, gh, -⟩ := q0 l Ω κ F b a ε k₁ τ T l2 ss ac t x 0 Fin.elim0 ht td.1 (fun i => i.elim0) k₀
  obtain ⟨M', mt', -, gh', k₂, h2⟩ := q0 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' t' t' n a' ht' ht' co k₀
  obtain ⟨lv, h3⟩ := q1 l Ω κ F b a ε k₁ τ T l2 ss ac
  obtain ⟨k₃, h3⟩ := h3 M gh
  obtain ⟨k₄, h4⟩ := (q1 l Ω κ F' b a ε k₁ τ' T' l2 ss ac').2 M' gh'
  obtain ⟨ks, -, hs⟩ := exists_common_extension_field k₀ ![k₁, k₂, k₃, k₄]
  obtain ⟨k, nl, le, ⟨Λ⟩⟩ := lv k₀ ks
  obtain ⟨c⟩ := h3 k ((hs 2).trans le) Λ
  obtain ⟨c'⟩ := h4 k ((hs 3).trans le) Λ
  obtain ⟨C, is⟩ := q2 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ nl
  have k1 : k₁.1 ≤ k.1 := (hs 0).trans le
  have dk' : IsCommutingOrderPrimeAut τ M.t k z := ⟨dk.1, dk.2.1, aut_apply_eq_of_mem_closure_of_autLiesOver (σ := 1) mt ⟨1, dk.1, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩ dk.2.2.1, fun σ g => dk.2.2.2 σ ⟨g.1, fun c m => g.2 c (k1 m)⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := q3 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c is
  obtain ⟨b1, b2, b3, b4⟩ := q3 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is
  obtain ⟨j, c1, c2, c3, c4⟩ := q5 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c z x w is dk' td mv
  have i : ∀ σ ∈ C.I, IsIsometryFixingField k₀ σ := fun σ m => ((is.2.2 σ).2.1.1 m).1
  exact ⟨k, _, _, _, C, c.U, c.lat, c'.U, c'.lat, k1, fun σ => ⟨(is.2.2 σ).1, (is.2.2 σ).2.1⟩, ⟨a1, a2, a3, fun σ m s o e => a4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩,
    ⟨j, c1, c2, c3, fun σ m s o e => c4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩, ⟨b1, b2, b3, fun σ m s o e => b4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt' o (i σ m) e)⟩,
    (q4 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is).1, h2 k ((hs 1).trans le) Λ c', q6 l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k Λ M M' c c' z dk'⟩
end ProPGrothendieck.AbsoluteGenusZero.N
