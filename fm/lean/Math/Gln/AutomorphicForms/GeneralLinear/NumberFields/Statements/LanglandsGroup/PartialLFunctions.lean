import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.FinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic FunctorialLifts₂.sat FunctorialLifts₂.ps)
open GeneralLinearForms.Local (Has lr LocalRootRules CompletionLanglandsSubgroup LG)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
open GeneralLinearForms.Link
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] {m : ℕ}

theorem incomplete [Footing] (W : CommonWitness) (g : Good K) (s m : ℕ) (π : Fin s → CuspidalRep K) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) (S : Finset (Pl K)) (c : Pl K → ComplexGroup N π)
    (h : ∀ v ∉ S, (∀ i, (π i).conductor v = 0) ∧ IsClass v (c v)) : ∃ L, ObeysRiemann S (fun v => r (c v)) L := by
  obtain ⟨L, _, _, _, _, St, hE, -, -, lab, -⟩ := W.built
  obtain ⟨Λ, -⟩ := lab K
  choose! α hα cj using fun i v hv => (h v hv).2.1 i
  let π' (i) : ModelCorollaries.Statement.CuspFormAnyRank K := ⟨(π i).n, (π i).pos, (π i).form.φ, S, α i, isCuspK_iff.1 (LanglandsGroupStatements.isCuspK_of_isCuspForm (π i).form.cusp),
    fun v hv => Main.SatakeParameterComparison.hasSatake ((sat₁ ..).2 ⟨(h v hv).1 i, (hα i v hv).symm⟩)⟩
  obtain ⟨_, _, -, G⟩ := Footing.fields.2
  obtain ⟨⟨φ, p⟩, t⟩ := (((G K g).2.claims.4 L _ _ _ hE St.absolute).2 Λ).2.2 s π' N
  obtain ⟨f, o, -⟩ := ((t φ p).2.1 m r S c (fun _ => subset_rfl) fun v hv => ⟨fun i => cj i v hv, (h v hv).2.2⟩).1
  exact ⟨f, o.1, o.2, o.3, o.4⟩

section
variable (L : Langlands) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
theorem comp_bij (c : Qbar →+* Ω) : Function.Bijective (c.comp : (K →+* Qbar) → K →+* Ω) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => RingHom.ext fun a => c.injective (RingHom.congr_fun h a), by rw [Embeddings.card, Embeddings.card]⟩
def und (c : Qbar →+* Ω) (t : K →+* Ω) : K →+* Qbar := (Equiv.ofBijective _ (comp_bij c)).symm t
theorem und_comp_eq (c : Qbar →+* Ω) (ε : K →+* Qbar) : und c (c.comp ε) = ε := (Equiv.ofBijective _ (comp_bij c)).symm_apply_apply ε

theorem fin_iff (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (g) : L.fin p g ∈ L.sub ε ↔ g ∈ fixing ((L.padic p).comp ε) :=
  (MainStatements₂.Transfers.mem ..).trans ((forall_congr' fun _ => (L.padic p).injective.eq_iff.symm.trans (Eq.congr_left (L.gal_fin p g _))).trans (Subgroup.mem_iInf (S := fun a =>
    MulAction.stabilizer (PadicGaloisGroup p) ((L.padic p).comp ε a))).symm)
theorem inf_iff (ε : K →+* Qbar) (w) : L.inf w ∈ L.sub ε ↔ (phase w = 0 → ComplexEmbedding.IsReal (L.complex.comp ε)) := by
  rw [MainStatements₂.Transfers.mem, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  simp only [← L.complex.injective.eq_iff, L.gal_inf]
  split_ifs with h <;> simp [h]

theorem system (h : ∀ (F : Type) [Field F] [NumberField F], L.Laws F) : IsLocalSystem fun {_} _ _ {p} _ t P g => L.χ (und (L.padic p) t) P (L.fin p g) := fun k _ _ => by
  refine ⟨fun p _ t P => ?_, fun F _ _ _ p _ t P g m => ?_⟩
  · obtain ⟨ε, rfl⟩ := (comp_bij (L.padic p)).2 t
    simp only [und_comp_eq]
    obtain ⟨ρ, e⟩ := ((h k).bijection ε).parameter P
    refine ⟨⟨ρ.comp ⟨((L.fin p).toMonoidHom.comp (fixing ((L.padic p).comp ε)).subtype).codRestrict _ fun g => (fin_iff L ε p _).2 g.2, ((L.fin p).continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun g => (e ⟨_, (fin_iff L ε p _).2 g.2⟩).symm⟩, fun v pl => ?_⟩
    obtain ⟨b, b1, b2, b3⟩ := ((h k).finite ε p v P pl).factor
    have : L.inertiaOf ε p = inertia p ⊓ (fixing ((L.padic p).comp ε)).comap (MonoidHom.inl _ _) := Subgroup.ext fun τ => and_congr .rfl (fin_iff L ε p (τ, 1))
    exact ⟨b, b1, b2, fun g m j d j0 => this ▸ b3 g j ((fin_iff ..).2 m) d j0⟩
  · obtain ⟨ε, rfl⟩ := (comp_bij (L.padic p)).2 t
    simp only [RingHom.comp_assoc, und_comp_eq]
    exact (h k).transfers.restriction F ε P _ ((fin_iff ..).2 m)

theorem archimedean (h : L.Laws K) : IsArchimedean fun τ (P : Isobaric K) w => L.χ (und L.complex τ) P (L.inf w) := by
  refine ⟨fun τ P r => ?_, fun τ P w r o => ?_, fun τ P w ζ n => ?_, fun P => ?_, fun τ P η _ _ => funext fun w => congrFun (h.transfers.ring _ P {η}).2.1 _⟩
  on_goal 4 =>
    obtain ⟨μ, T, Λ, c, s⟩ := (h.infinite P).gamma
    refine ⟨μ, T, Λ, c, (congrArg (HasShifts · μ) (funext fun w => ?_)).mp s⟩
    rw [Finset.sum_apply]
    exact Fintype.sum_bijective _ (comp_bij L.complex) _ _ fun ε => by rw [und_comp_eq]
  all_goals
    obtain ⟨ε, rfl⟩ := (comp_bij L.complex).2 τ
    simp only [und_comp_eq]
  · obtain ⟨ρ, e⟩ := (h.bijection ε).parameter P
    exact ⟨ρ.comp ⟨L.inf.toMonoidHom.codRestrict _ fun w => (inf_iff L ε w).2 fun _ => r, L.inf.continuous.subtype_mk _⟩, fun w => (e _).symm⟩
  · exact (h.bijection ε).off P _ fun m => r ((inf_iff ..).1 m o)
  · exact (h.infinite P).exponents ε w ζ n
end

theorem others [Footing] (t : AdelicTransferComparison.Transfers) (W : CommonWitness) (L' : Langlands) (ε ε' : K →+* Qbar) (P : Isobaric K) (h : ∀ (F : Type) [Field F] [NumberField F], L'.Laws F) :
    (∀ (p : ℕ) [Fact p.Prime] g, (L'.padic p).comp ε' = (W.L.padic p).comp ε → L'.χ ε' P (L'.fin p g) = W.L.χ ε P (W.L.fin p g)) ∧
    ∀ w, L'.complex.comp ε' = W.L.complex.comp ε → L'.χ ε' P (L'.inf w) = W.L.χ ε P (W.L.inf w) := by
  refine ⟨fun p _ g e => ?_, fun w e => ?_⟩
  · by_cases m : g ∈ fixing ((W.L.padic p).comp ε)
    · have := (finiteAll t W K).2 _ (system L' h) ε p P g m
      beta_reduce at this
      rwa [← e, und_comp_eq] at this
    · exact (((h K).bijection ε').off P _ (mt (fin_iff ..).1 (e ▸ m))).trans (off W ε (.inl (allGood t K)) _ (mt (fin_iff ..).1 m)).symm
  · have := (infinite W K (allGood t K)).2 _ (archimedean L' (h K)) ε P w
    rwa [← e, und_comp_eq] at this

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
