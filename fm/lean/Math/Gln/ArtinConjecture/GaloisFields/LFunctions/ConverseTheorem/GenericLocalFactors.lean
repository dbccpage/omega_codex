import Gln.Functoriality.Statements.AutomorphicForms.SolubleTransfers.Part02
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem mono_at (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (u : AutomorphicTensorProduct.Pl K) (φ : Par (ptV K u)) {n : ℕ} (t : SimpleTraceFormula.SimpleSupercuspidalType u n)
    (hn : 0 < n) : ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → t.In ρ l →
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV K u) _ ρ) φ) s = c * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f := by
  by_cases hex : ∃ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good ∧ t.In ρ l
  swap
  · exact ⟨1, 0, one_ne_zero, fun ρ l g i => absurd ⟨ρ, l, g, i⟩ hex⟩
  obtain ⟨ρ₀, l₀, g₀, i₀⟩ := hex
  obtain ⟨l₀0, -, -⟩ := unramified_twist_of_same_type₂ hn t g₀ g₀ i₀ i₀
  obtain ⟨c, f, c0, hf⟩ := eps_fam (rec' (ptV K u) _ ρ₀) φ
  refine ⟨c * (l₀ ^ f)⁻¹, f, mul_ne_zero c0 (inv_ne_zero (zpow_ne_zero _ l₀0)), fun ρ l g i s => ?_⟩
  obtain ⟨l0, -, Δ, iso, el⟩ := unramified_twist_of_same_type₂ hn t g g₀ i i₀
  have e : rec' (ptV K u) _ ρ = tenP (rec' (ptV K u) _ ρ₀) (NormPowerParameter (ptV K u) Δ) := by
    rw [← rec_twist_eq_tensor_normPowerParameter Z g₀, ← rec_cl Z g, LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso g iso, rec_cl Z (AutomorphicRepresentationsGL.Lc.good_tw (x := ptV K u) g₀ Δ)]
  rw [e]
  refine (hf Δ s).trans ?_
  rw [el, q_eq', show ∀ A B : ℂ, A * l₀ * B = (A * B) * l₀ from fun _ _ => by ring, mul_zpow _ l₀ f]
  have := zpow_ne_zero f l₀0
  field_simp

theorem exists_isD_sum_eq (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : Pt} {ψ : AddChar x.K Circle} (φ : Par x) (G : GoodPsi x ψ) (sm : LocalLanglandsCorrespondence.SmP φ) :
    ∃ D, IsLocalDatumOfParameter x ψ φ D ∧ (D.map R).sum = φ := by
  by_cases d : parameterDim φ = 0
  · obtain rfl := par_zero d
    exact ⟨0, isD0 G, by simp⟩
  have n0 := Nat.pos_of_ne_zero d
  obtain ⟨ρ, g, e⟩ := ((LocalCoefficients.recs Z).1 x).surj (Fin (parameterDim φ)) φ (by simp)
  generalize parameterDim φ = n at *
  subst e
  have P := LocalLanglandsCorrespondence.recs.locP Z
  have w := (P.z97 x n ρ ψ g G).2 (unl sm)
  have hp : 0 < dm (cl ρ) := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
  have gp := (BaseChangeAndInduction.generic_class_iff_generic g).2 w
  by_cases u : Unr (l := locOf x) (rec' x _ ρ)
  · have hs : ((supp (cl ρ)).map R).sum = rec' x _ ρ := (sum_R Z g n0).trans (sup_unr fun a m => (u a m).1)
    have hc := chars Z n0 g sm u hs
    have cu : AllCuspidal (supp (cl ρ)) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp hp
    refine ⟨supp (cl ρ), mk Z G n0 g (fun b m => ⟨(cu b m).pos, ?_⟩) ?_ ?_ ?_ hs fun _ => hc, hs⟩
    · obtain ⟨z, -, rfl⟩ := hc b m
      exact BaseChangeAndInduction.Ai.GP_ch_of_continuous G (BaseChangeAndInduction.nu_cont z)
    · rw [BaseChangeAndInduction.rk_supp hp, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp
    · exact AutomorphicTensorProduct.irr_of_sph G n0 g w ((P.cas x _ ρ g).2 u)
    · rw [Multiset.bind_congr (g := fun b => {b}) fun b m => (cu b m).supp, Multiset.bind_singleton, Multiset.map_id']
  · have hs : (({cl ρ} : Multiset (Cl x)).map R).sum = rec' x _ ρ := by simpa using rec_cl Z g
    refine ⟨{cl ρ}, mk Z G n0 g ?_ ?_ (BaseChangeAndInduction.InductionLocalClassLemmas.irreducible_singleton_of_generic hp gp) (by simp) hs fun h => absurd h u, hs⟩
    · intro a m; rw [Multiset.mem_singleton.1 m]; exact ⟨hp, gp⟩
    · simp [rk, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]

theorem loc_gen (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {φ : Par x} {D : Multiset (Cl x)}
    (hD : IsLocalDatumOfParameter x ψ φ D) (hs : (D.map R).sum = φ) {m : ℕ} (ρ' : Rp (GLv (Fin m) x.v)) (m0 : 0 < m) (g' : ρ'.Good)
    (w' : Generic ρ' ψ) (P Pd : Cl x → Polynomial ℂ) (ε : Cl x → ℂ → ℂ) (L : ∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ' a.out.2 ψ (P a) (Pd a) (ε a))
    (s : ℂ) :
    (D.map fun a => evq x.v (P a) s).prod = ParameterLFactorInv (tenP (rec' x _ ρ') φ) s ∧
    (D.map fun a => evq x.v (Pd a) s).prod = ParameterLFactorInv (dualP (tenP (rec' x _ ρ') φ)) s ∧
    (D.map fun a => ε a s).prod = epsPsi x ψ (tenP (rec' x _ ρ') φ) s := by
  have F := fac (D := D) (ψ := ψ) (rec' x _ ρ') s
  rw [hs] at F
  have hG := hD.1
  have T : ∀ a ∈ D, evq x.v (P a) s = ParameterLFactorInv (tenP (rec' x _ ρ') (R a)) s ∧
      evq x.v (Pd a) s = ParameterLFactorInv (dualP (tenP (rec' x _ ρ') (R a))) s ∧ ε a s = epsPsi x ψ (tenP (rec' x _ ρ') (R a)) s := fun a ha =>
    ((LocalCoefficients.recs Z).1 x).pair m a.out.1 ρ' a.out.2 ψ (P a) (Pd a) (ε a) m0 (good_of (hG a ha).1).1 g' (good_of (hG a ha).1).2.1 G w'
      (out_gen (hG a ha).1 (hG a ha).2) (L a ha) s
  refine ⟨?_, ?_, ?_⟩
  · rw [F.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).1)
  · rw [F.2.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.1)
  · rw [F.2.2]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.2)

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
