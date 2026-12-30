import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open ArtinGalois.Par ArtinGalois.FieldTowers
open ArtinGalois.Aut (Sph)
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor aExp)
open LocalCorrespondence (lf WD)

variable {F : Type} [Field F] [NumberField F]

theorem unr_ev (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∀ᶠ v in cofinite, ArtinGalois.Aut.Unr v f.φ :=
  hf.mono fun v hv => ⟨hf, f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hv⟩

theorem aExp_eq (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F}
    (hf : Sph f.φ) {φ : Fam F} (hφ : OfForm r f φ) (v : RamanujanSelberg.Pl F) : aExp f v = weilDeligneArtinConductor ε (φ.fin v) := by
  have key : ∀ a' ε' r', LocalCorrespondence.IsLocalLanglandsData a' ε' r' → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r' v f.φ V → weilDeligneArtinConductor ε' V = weilDeligneArtinConductor ε (φ.fin v) := fun a' ε' r' h' V hV => by
    obtain ⟨hn, hp⟩ := (hT.compF a' ε' r' h' F f hf).2.2 φ (ofForm_r hT.llc h h' hφ)
    rw [← aW_cast_eq (ε := ε') hn, aW_eq_of_iso ((hp v V).1 hV), aW_eq_of_isL hT.llc h' h]
  obtain ⟨hn, hp⟩ := (hT.compF a ε r h F f hf).2.2 φ hφ
  have hW : ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r v f.φ V := by
    refine ⟨hn.symm ▸ φ.fin v, (hp v _).2 ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 ?_)⟩
    rw [ArtinGaloisProofs.LocalParameterResInd.cast_par, ArtinGaloisProofs.LocalParameterResInd.cast_par]
  obtain ⟨V, hV⟩ := hW
  have e : {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v f.φ V → weilDeligneArtinConductor ε V = c} = {weilDeligneArtinConductor ε (φ.fin v)} := by
    ext c
    exact ⟨fun hc => (hc a ε r h V hV).symm.trans (key a ε r h V hV), fun hc a' ε' r' h' V hV => hc ▸ key a' ε' r' h' V hV⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.aExp
  rw [e, csInf_singleton]

theorem aW_le_of_isTen (hK : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF}
    {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (ht : V.IsTensorProductWD V' U) :
    weilDeligneArtinConductor ε U ≤ m * weilDeligneArtinConductor ε V + n * weilDeligneArtinConductor ε V' := by
  obtain rfl : l = n * m := ht.1
  exact (hK a ε r h x n m V V' U ht).1

def cF (f : RamanujanSelberg.Form F) : ℝ := ∏ᶠ v, RamanujanSelberg.q v ^ aExp f v

theorem q_one (v : RamanujanSelberg.Pl F) : 1 ≤ RamanujanSelberg.q v :=
  Nat.one_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

theorem one_le_cF (f : RamanujanSelberg.Form F) : 1 ≤ cF f :=
  finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le)
    fun v => one_le_pow₀ (q_one v)

theorem finite_conductor_le_cond (f : RamanujanSelberg.Form F) : cF f ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  refine le_mul_of_one_le_right (zero_le_one.trans (one_le_cF f)) (Finset.one_le_prod₀ fun τ _ => ?_)
  refine Multiset.prod_induction (fun y : ℝ => 1 ≤ y) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun y hy => ?_
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
  exact le_add_of_nonneg_right (norm_nonneg z)

theorem prod_abs (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hK : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form F}
    (hf : Sph f.φ) (hg : Sph g.φ) {φ ψ η : Fam F} (h1 : OfForm r f φ) (h2 : OfForm r g ψ) (h3 : IsTensorFamily₃ φ ψ η)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} (hD : StdPsi D) (hΦ : IsGeometricFrobeniusFamily Φ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ Q ≤ ((|discr F| : ℤ) : ℝ) ^ (f.n * g.n) * (cF f ^ g.n * cF g ^ f.n) ∧
      ∀ u : ℂ, ‖∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u)‖ = Q ^ (-u.re) := by
  obtain ⟨he, hn⟩ := hT.epsAbs a ε r h F f g η D Φ hf hg (Or.inr ⟨φ, ψ, h1, h2, h3⟩) hD hΦ
  obtain ⟨en, -⟩ := id h1
  obtain ⟨em, -⟩ := id h2
  obtain ⟨w⟩ := ArtinGaloisProofs.LocalParameterResInd.pl (F := F)
  have el : η.n = f.n * g.n := by rw [(h3.1 w).1, en, em]
  have hd : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have ed : ((|discr F| : ℤ) : ℝ) ^ η.n = ((|discr F| : ℤ) : ℝ) ^ (f.n * g.n) := by rw [el]
  refine ⟨((|discr F| : ℤ) : ℝ) ^ (f.n * g.n) * ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v), ?_, ?_, fun u => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd)
      (finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le)
        fun v => one_le_pow₀ (q_one v))
  · have s0 := eventually_cofinite.1 he
    have s1 := eventually_cofinite.1 (unr_ev f hf)
    have s2 := eventually_cofinite.1 (unr_ev g hg)
    let T := s0.toFinset ∪ s1.toFinset ∪ s2.toFinset
    have o0 : ∀ v ∉ T, weilDeligneArtinConductor ε (η.fin v) = 0 := fun v hv => by
      by_contra c
      exact hv (Finset.mem_union_left _ (Finset.mem_union_left _ (s0.mem_toFinset.2 fun d => c d.1)))
    have o1 : ∀ v ∉ T, aExp f v = 0 := fun v hv => by
      by_contra c
      exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ (s1.mem_toFinset.2 fun d =>
        c (((hT.conductorInfCharCompat₂ F f hf).1 v).2 d))))
    have o2 : ∀ v ∉ T, aExp g v = 0 := fun v hv => by
      by_contra c
      exact hv (Finset.mem_union_right _ (s2.mem_toFinset.2 fun d => c (((hT.conductorInfCharCompat₂ F g hg).1 v).2 d)))
    have k : ∀ e : RamanujanSelberg.Pl F → ℕ, (∀ v ∉ T, e v = 0) → (∏ᶠ v, RamanujanSelberg.q v ^ e v) = ∏ v ∈ T, RamanujanSelberg.q v ^ e v := fun e he => by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      by_contra c
      exact hv (by show RamanujanSelberg.q v ^ e v = 1; rw [he v c, pow_zero])
    rw [cF, cF, k _ o0, k _ o1, k _ o2, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (zero_le_one.trans (q_one v)) _)
      fun v _ => ?_) (pow_nonneg (zero_le_one.trans hd) _)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (q_one v) ?_
    rw [aExp_eq hT h hf h1 v, aExp_eq hT h hg h2 v]
    refine (aW_le_of_isTen hK h (h3.1 v)).trans (le_of_eq ?_)
    rw [en, em]
    ring
  · rw [hn, ed]
    congr 1
    simp

section member
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k}
open ArtinGalois.PW

theorem member_sph {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (h : Tw.Member e t f) : Sph f.φ := h.1.2.2.1

theorem fam_mem (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (i : ArtinGalois.PW.Fam Tw) : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := by
  obtain ⟨a, ε, r, h⟩ := hT.llc.2.2.1
  obtain ⟨t, ht, hF⟩ := i.2.2
  obtain ⟨f, hf⟩ := ht
  refine ⟨t, ?_, f, hf⟩
  rw [hF]
  choose ω hω using f.cusp.cen
  have hc := (hT.compF a ε r h k f (member_sph hf)).1
  refine ⟨⟨f, hf⟩, f, f, hf.1.1, hf.1.1, hf, hf, ⟨ω, hω, hω⟩, fun w _ => ?_⟩
  obtain ⟨⟨σ, hσ, -⟩, hu⟩ := hc w
  refine ⟨σ, σ, hσ, hσ, ?_⟩
  have c : ∀ {m : ℕ} (e : f.n = m), LocalCorrespondence.Irr.Iso (e ▸ σ : LocalCorrespondence.Irr (lf w) m) (e ▸ σ : LocalCorrespondence.Irr (lf w) m) := fun e => by
    subst e; exact hu σ σ hσ hσ
  exact c hf.1.1

theorem exists_norm_epsilon_eq_rpow (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hK : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) (hE : ArtinGalois.DeligneLocalConstants.StdEx) {f g : RamanujanSelberg.Form k} (hf : Sph f.φ) (hg : Sph g.φ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ Q ≤ ((|discr k| : ℤ) : ℝ) ^ (f.n * g.n) * (cF f ^ g.n * cF g ^ f.n) ∧
      ∀ u : ℂ, ‖ArtinGalois.AsaiFamilyMasses.epsF f g (1 / 2 + u)‖ = Q ^ (-u.re) := by
  obtain ⟨a, ε, r, h⟩ := hT.llc.2.2.1
  obtain ⟨φ, h1⟩ := ofForm_ex hT.comp h hf
  obtain ⟨ψ, h2⟩ := ofForm_ex hT.comp h hg
  obtain ⟨η, h3⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ
  obtain ⟨D, hD⟩ := (hE k).1
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
  obtain ⟨Q, q1, q2, q3⟩ := prod_abs hT hK h hf hg h1 h2 h3 hD hΦ
  refine ⟨Q, q1, q2, fun u => ?_⟩
  have ex : ∃ e : ℂ → ℂ, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ ψ η D Φ, OfForm r f φ → OfForm r g ψ → IsTensorFamily₃ φ ψ η →
      StdPsi D → IsGeometricFrobeniusFamily Φ → ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = e s :=
    ⟨fun s => ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s, fun a' ε' r' h' φ' ψ' η' D' Φ' a1 a2 a3 a4 a5 s =>
      prod_indep hT.llc hT.comp h' h hf hg a1 a2 a3 h1 h2 h3 a4 hD a5 hΦ s⟩
  rw [ArtinGalois.AsaiFamilyMasses.epsF, dif_pos ex, ← ex.choose_spec a ε r h φ ψ η D Φ h1 h2 h3 hD hΦ, q3]

end member
end ArtinGaloisProofs.EpsilonGammaBounds
