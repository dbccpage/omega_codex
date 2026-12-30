import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Induction.InducedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedAtInfinityProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem eul_sum {ι : Type} (s : Finset ι) (c : ι → Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (∑ i ∈ s, c i) x = ∏ i ∈ s, eulerFactorPolynomial (c i) x := by
  induction s using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [eulerFactorPolynomial]

theorem lr_sum {k : Type} [Field k] [NumberField k] {T : Finset (Pl k)} {r : ℕ} {c : Fin r → Sys k} {a : Sys k} {e : Pl k → ℂ} {s L : ℂ} {Lj : Fin r → ℂ}
    (h : ∀ u ∉ T, a u = ∑ j, c j u) (hL : GammaMultiplicativity.LR T a e s L) (hj : ∀ j, GammaMultiplicativity.LR T (c j) e s (Lj j)) : L = ∏ j, Lj j := by
  refine hL.unique ?_
  have := hasProd_prod (s := Finset.univ) fun j _ => hj j
  convert this using 2 with u
  rw [h u.1 u.2, eul_sum, Finset.prod_inv_distrib]

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_char → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → DeepCharacters.HighlyRamifiedCharacterFamily → CayleyRelation.GodementJacquetTestFunction → CayleyRelation.EulerProductFunctionsFarRight → CayleyRelation.St_rel → CayleyRelation.St_key → CayleyRelation.St_sets → CayleyRelation.CompletionRealOrComplex → WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → PoincareParseval.InfinitePlaceFactorExists → GlobalArchimedeanVectors.St_vec → GlobalArchimedeanVectors.ArchimedeanVectorProperty → GlobalArchimedeanVectors.TemperedAtInfinityOfWeakInduction := by
  intro adl chr hq hup hdch hgjb hHH hrel hkey sets exE cL cIv pcI vec vw k K _ _ _ _ _ hi hT f hf τ
  have := adl k
  have := adl K
  have hE : Eigen f := hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  have ex : ∀ σ : K →+* ℂ, ∃ (l : Multiset ℂ) (g : Form K), Same f g ∧ HasInfinitesimalCharacter σ g.φ l := fun σ => by
    rcases (exE K σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI K _ σ rfl).1 e
      obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := vec K ℝ P f p1 hE
      exact ⟨l, _, h1, (p2 _ _ _).2 h2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI K _ σ rfl).2 e e1 e2
      obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := vec K ℂ P f p1 hE
      exact ⟨l, _, h1, (p2 _ _ _).2 h2⟩
  choose l hl using ex
  have hfb : {u | ¬ ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hf
  have hex : ∀ u, ∃ a : Multiset ℂ, u ∉ hfb.toFinset → Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun u => by
    by_cases h : ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hfb.mem_toFinset.2 h) h'⟩
  choose β hβ0 using hex
  obtain ⟨Y, hY⟩ := hi f hfb.toFinset β fun u hu => (hβ0 u hu).1
  have hYf : {v | ¬ Y.HasIsobaricSatakeParameters v ((WhittakerExponentBound.ind K β : Sys k) v)}.Finite := hY
  obtain ⟨M₀, T, T', hEx, hEx', hOv, hBk, hBK⟩ := sets k K hYf.toFinset hfb.toFinset
  have hβ := fun u (hu : u ∉ T') => hβ0 u fun h => hu (hBK h)
  have hb : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ T → (∀ i, Sat v (Y.f i).φ (b i)) ∧ (WhittakerExponentBound.ind K β : Sys k) v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := fun v => by
    by_cases h : Y.HasIsobaricSatakeParameters v ((WhittakerExponentBound.ind K β : Sys k) v)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => 0, fun h' => absurd (hBk (hYf.mem_toFinset.2 h)) h'⟩
  choose c hc using hb
  have q1 : ∀ v : Pl k, 1 < q v := fun v => by have := (hq k).1 v; linarith
  have m1 : ∀ v ∉ T, ∀ i, ∀ z ∈ c v i, ‖z‖ * q v ^ (-Y.x i) = 1 := fun v hv i z hz => by
    have hm : z * ((q v ^ (-Y.x i) : ℝ) : ℂ) ∈ (WhittakerExponentBound.ind K β : Sys k) v := by
      rw [(hc v hv).2]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩
    obtain ⟨w, hw, hy⟩ := InducedParameterHeights.mem_ind hup β v _ hm
    have := (hβ w fun h => hv (hw ▸ (hOv w).1 h)).2 _ hy
    rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) ((hup k K).2.2 w).1.ne', norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [q1 v]) _)] at this
    exact this
  have m2 : ∀ v ∉ T, ∀ i, q v ^ (-Y.x i) = 1 := fun v hv i => by
    obtain ⟨η, -, -, h⟩ := (chr k).1 (Y.f i)
    have h1 := (h v _ ((hc v hv).1 i)).2
    have h2 : ((c v i).map fun z => ‖z‖ * q v ^ (-Y.x i)).prod = 1 := Multiset.prod_eq_one fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact m1 v hv i z hz
    have h3 : ((c v i).map fun z => ‖z‖).prod = 1 := by rw [← h1]; exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).symm
    rw [Multiset.prod_map_mul, h3, one_mul, Multiset.map_const', Multiset.prod_replicate, ((hc v hv).1 i).1] at h2
    exact (pow_eq_one_iff_of_nonneg (Real.rpow_nonneg (by linarith [q1 v]) _) (Y.f i).pos.ne').1 h2
  have m3 : ∀ v ∉ T, ∀ i, ∀ z ∈ c v i, ‖z‖ = 1 := fun v hv i z hz => by simpa [m2 v hv i] using m1 v hv i z hz
  have hs : ∀ v ∉ T, (WhittakerExponentBound.ind K β : Sys k) v = ∑ i, c v i := fun v hv => by simp [(hc v hv).2, m2 v hv]
  choose g l' h1 h2 h3 using fun i => hT (Y.f i) (T.eventually_cofinite_notMem.mono fun v hv => ⟨_, (hc v hv).1 i, m3 v hv i⟩)
  obtain ⟨j1, p1⟩ := CayleyEulerProducts.pack hgjb hHH hrel M₀ T' β l hEx' (vw K f T' β l (fun u hu => (hβ u hu).1) hl) fun u hu z hz => by
    rw [norm_inv, (hβ u hu).2 z hz, inv_one]; linarith [(hq K).1 u]
  choose jj pj using fun i => CayleyEulerProducts.pack hgjb hHH hrel M₀ T (fun v => c v i) (l' i) hEx (vw k (Y.f i) T _ (l' i) (fun u hu => (hc u hu).1 i) fun σ => ⟨g i σ, h1 i σ, h2 i σ⟩)
    fun u hu z hz => by rw [norm_inv, m3 u hu i z hz, inv_one]; exact (q1 u).le
  obtain ⟨Js, ⟨χ, hχm⟩, hD, -⟩ := hdch M₀ (max j1 (max 2 (Finset.univ.sup jj))) hEx.1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hχ := hD χ hχm
  obtain ⟨H1, H1', a1, R1⟩ := p1 _ (le_max_left _ _) χ hχ
  choose Hj Hj' aj Rj using fun j => pj j _ (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_right _ _) (le_max_right _ _))) χ hχ
  have hdc := CayleyEulerProducts.dirichletChar_eq_restriction hup k K χ
  have hdci : (fun u : Pl K => (DeepCharacters.dc χ u : ℂ)⁻¹) = characterBaseChange K (fun u : Pl k => (DeepCharacters.dc χ u : ℂ)⁻¹) := by
    funext w; rw [hdc]; simp [characterBaseChange, inv_pow]
  have hs' : ∀ v ∉ T, (WhittakerExponentBound.ind K (GammaMultiplicativity.iv β) : Sys k) v = ∑ i, GammaMultiplicativity.iv (fun v => c v i) v := fun v hv => by
    rw [← cIv k K β]
    have hms := map_sum (Multiset.mapAddMonoidHom fun z : ℂ => z⁻¹) (fun j => c v j) Finset.univ
    simp only [Multiset.coe_mapAddMonoidHom] at hms
    simp only [GammaMultiplicativity.iv]
    rw [← hms, hs v hv]
  have key := hkey Unit (Fin Y.r) (fun _ => H1) (fun _ => H1') (fun _ => ∑ σ, l σ) Hj Hj' (fun j => ∑ σ, l' j σ) 2 (fun _ => R1) Rj fun s h => by
    simp only [Finset.univ_unique, Finset.prod_singleton]
    exact ⟨lr_sum hs (cL k K T T' β _ s _ hOv (hdc ▸ (a1 s h).1)) fun j => (aj j s h).1,
      lr_sum hs' (cL k K T T' _ _ s _ hOv (hdci ▸ (a1 s h).2.2.1)) fun j => (aj j s h).2.2.1, (a1 s h).2.1, (a1 s h).2.2.2⟩
  obtain ⟨g₀, g1, g2⟩ := hl τ
  refine ⟨g₀, l τ, g1, g2, fun z hz => ?_⟩
  have : z ∈ ∑ j, ∑ σ, l' j σ := by
    rw [← key]
    exact Multiset.mem_sum.2 ⟨(), Finset.mem_univ _, Multiset.mem_sum.2 ⟨τ, Finset.mem_univ _, hz⟩⟩
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 this
  obtain ⟨σ, -, hσ⟩ := Multiset.mem_sum.1 hj
  exact h3 j σ z hσ

end GeneralLinearForms.Proofs₂.TemperedAtInfinityProof
