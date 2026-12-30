import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.Functoriality.Statements.AutomorphicForms.Level.Main
open NumberField Filter ArtinGalois.Aut ArtinGalois.Par
open LocalCorrespondence (lf WD)
namespace ArtinSoluble.X.A12
namespace CompF
variable {x : LocalCorrespondence.LF} {n : ℕ}
theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp, by simp⟩
theorem iso_symm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hr⟩ := h
  have k : ∀ A B : LocalCorrespondence.Mat n, A * X.val = X.val * B → B * X⁻¹.val = X⁻¹.val * A := fun A B e =>
    (SemiconjBy.units_inv_symm_left (a := X) e.symm).symm
  exact ⟨X⁻¹, k _ _ hN, fun w => k _ _ (hr w)⟩
theorem iso_trans {V U W : WD x n} (h : V.Iso U) (h' : U.Iso W) : V.Iso W := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨Y, hN', hr'⟩ := h'
  exact ⟨Y * X, (SemiconjBy.mul_left hN'.symm hN.symm).symm, fun w => (SemiconjBy.mul_left (hr' w).symm (hr w).symm).symm⟩
theorem iso_cast {F : Type} [Field F] [NumberField F] {m : ℕ} (h : n = m) (ψ : AutomorphicRepresentation.Fam F n) (v : RamanujanSelberg.Pl F) (U : WD (lf v) m)
    (e : U.Iso ((h ▸ ψ : AutomorphicRepresentation.Fam F m).fin v)) (V : WD (lf v) n) : (ψ.fin v).Iso V ↔ (h ▸ V : WD (lf v) m).Iso U := by
  subst h
  exact ⟨fun a => iso_symm (iso_trans e a), fun a => iso_symm (iso_trans a e)⟩

theorem main (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (L : ArtinGalois.AutomorphicParameterComparison.Lent) (B : ArtinGalois.AutomorphicParameterComparison.FinitePlaceComparison) : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ := by
  intro a ε r hL F _ _ f sp
  obtain ⟨⟨π, hπ⟩, br⟩ := B F f sp
  obtain ⟨-, ⟨ψ, hψ⟩, -⟩ := (L.fn.1.2.2 a ε r hL).1 F _ π hπ.1
  obtain ⟨lu, fl, -, -⟩ := L.ck.1
  have sl : AutomorphicRepresentation.SatLink := L.ck.2.1.2.2.1
  have un : ∀ v σ σ', Loc v f.φ σ → Loc v f.φ σ' → σ.Iso σ' := fun v σ σ' h h' =>
    lu F _ π v σ σ' ((br π hπ v σ).1 h) ((br π hπ v σ').1 h')
  have key : ∀ π', RepOf f π' → ∀ v σ, Loc v f.φ σ → ((r _ _ σ).Unr ↔ ∃ b, π'.HasSatakeParameters v b) := by
    intro π' h' v σ hσ
    classical
    choose τ hτ _ using hψ.1
    have := (sl a ε r hL F _ π' ⟨fun u => r _ _ (Function.update τ v σ u), ψ.inf⟩ (fun u =>
      ⟨Function.update τ v σ u, (br π' h' u _).1 (by
        by_cases e : u = v
        · subst e; simpa using hσ
        · rw [Function.update_of_ne e]; exact (br π hπ u _).2 (hτ u)), iso_refl _⟩) v).1
    simpa using this
  refine ⟨fun v => ⟨?_, un v⟩, fun v => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨σ, h, -⟩ := hψ.1 v
    exact ⟨σ, (br π hπ v σ).2 h, (WeilDeligneDictionary.levelsS S a ε r hL F _ π ψ hπ.1 hψ.1).1 v σ h⟩
  · rintro ⟨-, y, hy, y0, b, hb⟩
    obtain ⟨σ, h, -⟩ := hψ.1 v
    have hσ := (br π hπ v σ).2 h
    obtain ⟨⟨hc, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main f.cusp sp hy y0
    obtain ⟨g0, hg0⟩ := Function.ne_iff.1 f.cusp.ne
    obtain ⟨π', c, u, s⟩ := (fl F).2 ⟨f.n, f.pos, y, hc⟩
    refine ⟨σ, hσ, (key π' ⟨c, u, ?_⟩ v σ hσ).2 ⟨b, s v b hb⟩⟩
    filter_upwards [sp, (ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp sp hg0 hy).sat] with w ⟨d, hd⟩ k
    exact ⟨d, hd, s w d (k d hd)⟩
  · rintro ⟨σ, hσ, hu⟩
    obtain ⟨π', c, u, s⟩ := (fl F).2 f
    obtain ⟨b, hb⟩ := (key π' ⟨c, u, sp.mono fun w ⟨d, hd⟩ => ⟨d, hd, s w d hd⟩⟩ v σ hσ).1 hu
    obtain ⟨cu, -, y, hy, y0, sy⟩ := (fl F).1 _ π' c u
    exact ⟨sp, y, Submodule.subset_span ⟨sp, cu y hy y0, .of_forall fun w d hd => sy w d (s w d hd)⟩, y0, b, sy v b hb⟩
  · rintro φ ⟨h, π', ψ', h', rc, fx⟩
    refine ⟨h, fun v V => Iff.trans ?_ (iso_cast h ψ' v _ (fx.1 v) V)⟩
    obtain ⟨σ, l, i⟩ := rc.1 v
    have hσ := (br π' h' v σ).2 l
    exact ⟨fun ⟨τ, hτ, j⟩ => iso_trans (iso_symm i) (iso_trans ((hL.2.2.inj _ _ σ τ).1 (un v σ τ hσ hτ)) j),
      fun j => ⟨σ, hσ, iso_trans i j⟩⟩
end CompF
theorem CCompF_holds : ArtinGalois.BaseChangeLemmaOfInputs.CCompF := fun I _ L B _ => CompF.main I.loc.llc L B
end ArtinSoluble.X.A12
