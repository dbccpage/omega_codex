import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open SymplecticTransfer AdelicSymplecticBasics ArtinGalois.Par
open LocalCorrespondence (lf)
variable {F : Type} [Field F] [NumberField F]

theorem stdPsi_ker {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} (v : RamanujanSelberg.Pl F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : (lf v).K, ‖x‖ ≤ δ → (D v).ψ x = 1 := by
  have h := SymplecticTransfer.LB.psi_nhds (D v).cont (D v).ne
  obtain ⟨δ, h0, hδ⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨δ / 2, by linarith, fun x hx => hδ (mem_ball_zero_iff.2 (by linarith [norm_nonneg x]))⟩

theorem stdPsi_val {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} (hD : StdPsi D) (T : Finset (RamanujanSelberg.Pl F))
    (hT : ∀ w ∉ T, ∀ y : (lf w).K, ‖y‖ ≤ 1 → (D w).ψ y = 1) {v : RamanujanSelberg.Pl F} (hv : v ∈ T) (x : (lf v).K)
    (δ : RamanujanSelberg.Pl F → ℝ) (hδ : ∀ w, ∀ z : (lf w).K, ‖z‖ ≤ δ w → (D w).ψ z = 1) (q : F)
    (h1 : ‖x - toV v q‖ ≤ δ v) (h2 : ∀ w ∈ T, w ≠ v → ‖toV w q‖ ≤ δ w) (h3 : ∀ w ∉ T, ‖toV w q‖ ≤ 1) :
    ((D v).ψ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F q : ℚ)) = 1 := by
  have e : (∏ᶠ w, ((D w).ψ (algebraMap F (lf w).K q) : ℂ)) = ((D v).ψ (toV v q) : ℂ) := by
    refine finprod_eq_single (fun w => ((D w).ψ (algebraMap F (lf w).K q) : ℂ)) v fun w hw => ?_
    show ((D w).ψ (toV w q) : ℂ) = 1
    by_cases h : w ∈ T
    · rw [hδ w _ (h2 w h hw), Circle.coe_one]
    · rw [hT w h _ (h3 w h), Circle.coe_one]
  have hx : (D v).ψ x = (D v).ψ (toV v q) := by
    have := (D v).ψ.map_add_eq_mul (x - toV v q) (toV v q)
    rw [sub_add_cancel, hδ v _ h1, one_mul] at this
    exact this
  have := hD.2 q
  rw [e] at this
  rw [hx]; exact this

theorem stdPsi_uniq {D D' : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} (hD : StdPsi D) (hD' : StdPsi D') (v : RamanujanSelberg.Pl F) :
    (D v).ψ = (D' v).ψ := by
  have hf := eventually_cofinite.1 (hD.1.and hD'.1)
  let T := insert v hf.toFinset
  have hT : ∀ w ∉ T, (∀ y : (lf w).K, ‖y‖ ≤ 1 → (D w).ψ y = 1) ∧ ∀ y : (lf w).K, ‖y‖ ≤ 1 → (D' w).ψ y = 1 := fun w hw => by
    by_contra h
    exact hw (Finset.mem_insert_of_mem (hf.mem_toFinset.2 h))
  choose δ h0 hδ using stdPsi_ker (D := D)
  choose δ' h0' hδ' using stdPsi_ker (D := D')
  have hne : T.Nonempty := ⟨v, Finset.mem_insert_self _ _⟩
  let e := T.inf' hne fun w => min (δ w) (δ' w)
  have he : 0 < e := (Finset.lt_inf'_iff _).2 fun w _ => lt_min (h0 w) (h0' w)
  have le : ∀ w ∈ T, e ≤ min (δ w) (δ' w) := fun w hw => Finset.inf'_le _ hw
  apply AddChar.ext
  intro x
  obtain ⟨q, h1, h2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => Fv F v) v x)
    ((Set.finite_singleton v).subset fun w hw => by
      by_contra c
      exact hw (by show ‖Pi.single (M := fun v => Fv F v) v x w‖ ≤ 1; rw [Pi.single_eq_of_ne (by simpa using c)]; simp)) T he
  have a : ‖x - toV v q‖ ≤ e := by simpa using h1 v (Finset.mem_insert_self _ _)
  have b : ∀ w ∈ T, w ≠ v → ‖toV w q‖ ≤ e := fun w hw c => by simpa [Pi.single_eq_of_ne c] using h1 w hw
  have c : ∀ w ∉ T, ‖toV w q‖ ≤ 1 := fun w hw => by
    have : w ≠ v := fun c => hw (c ▸ Finset.mem_insert_self _ _)
    simpa [Pi.single_eq_of_ne this] using h2 w hw
  have hv : v ∈ T := Finset.mem_insert_self _ _
  have p := stdPsi_val hD T (fun w hw => (hT w hw).1) hv x δ hδ q (a.trans ((le v hv).trans (min_le_left _ _)))
    (fun w hw d => (b w hw d).trans ((le w hw).trans (min_le_left _ _))) c
  have p' := stdPsi_val hD' T (fun w hw => (hT w hw).2) hv x δ' hδ' q (a.trans ((le v hv).trans (min_le_right _ _)))
    (fun w hw d => (b w hw d).trans ((le w hw).trans (min_le_right _ _))) c
  exact Subtype.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) (p.trans p'.symm))

end ArtinGaloisProofs.EpsilonGammaBounds
