import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.IdentityComponent
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem galQ {M : DworkFamily.St.Fld} [NumberField M] (h : ArtinGalois.Top.GalQ M) : IsGalois ℚ M := by
  suffices h' : M.fixingSubgroup.Normal by
    convert (InfiniteGalois.normal_iff_isGalois M).1 h'
  refine ⟨fun n hn s => ?_⟩
  have h0 : s ∈ CharactersWithLocalConditions.Gal (⊥ : DworkFamily.St.Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact s.commutes q
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2
    (CharactersWithLocalConditions.mem_Gal.1 (h.2 s h0 n (CharactersWithLocalConditions.mem_Gal.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hn))))

theorem deg0Open {x : LocalCorrespondence.LF} (μ : x.W →* ℂˣ) (h : ∀ w, deg w = 0 → μ w = 1) : IsOpen {w | μ w = 1} := by
  have ho : IsOpen {w : x.W | deg w = 0} :=
    (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage (continuous_snd.comp continuous_subtype_val)
  exact μ.ker.isOpen_of_mem_nhds (g := 1) (mem_of_superset (ho.mem_nhds weil_deg_one) fun w hw => h w hw)

theorem memUnder {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] (w : RamanujanSelberg.Pl B) (l : ℕ) :
    (l : 𝓞 A) ∈ (w.under (𝓞 A)).asIdeal ↔ (l : 𝓞 B) ∈ w.asIdeal := by
  show algebraMap (𝓞 A) (𝓞 B) (l : 𝓞 A) ∈ w.asIdeal ↔ _
  rw [map_natCast]

theorem towTwist (hB : ArtinGalois.BaseChangeIntermediate.Base) {K : Type} [Field K] [NumberField K] {σ g χ : RamanujanSelberg.Form K} (hχ : Sph χ.φ) (hn : χ.n = 1)
    (hd : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum σ * cuspFormDatum χ)) (h : HasTowerBaseChanges σ) : HasTowerBaseChanges g := by
  rintro g₁ ⟨hg₁, ψ, hψ1, hψ, hψd⟩
  obtain ⟨o, ho, hon, hod⟩ := (hB.tw K).1 χ ψ hχ hψ hψ1
  refine h g₁ ⟨hg₁, o, hon.trans hn, ho, ?_⟩
  filter_upwards [hd, hψd, hod] with v h1 h2 h3 m hm
  rw [h2 m hm, Pi.mul_apply, Pi.mul_apply, h1 m hm, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, h3 m hm,
    Pi.mul_apply, Pi.mul_apply, mul_assoc]

theorem e53 (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hmf : ArtinGalois.BaseChangeIntermediate.MackeyF) (had : Adapt) (h51 : InducibleCompositumStep) : UnramifiedConstituentsMatch := by
  intro a ε r hl K K' M _ _ _ h h' hKi hG hMi hbK hbM _
  letI := ArtinGalois.Top.alg h
  letI := ArtinGalois.Top.alg h'
  intro σ hσ hGd
  have : IsGalois ℚ M := galQ hG
  have hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r := ⟨a, ε, hl⟩
  have h51K : InducedMultiplicityAtPlaces r K' K := fun l σ P PE φ φ₀ φ₁ X p1 p2 p3 p4 p5 p6 p7 p8 p9 u hu μ hμ => by
    refine h51 a ε r hl K' K hKi l σ P PE φ φ₀ φ₁ X p1 ?_ p3 ?_ p5 ?_ ?_ ?_ p9 u ?_ μ hμ
    all_goals first | assumption | (convert p2) | (convert p4) | (convert p6) | (convert p7) | (convert p8) | (convert hu)
  have h51M : InducedMultiplicityAtPlaces r K' M := fun l σ P PE φ φ₀ φ₁ X p1 p2 p3 p4 p5 p6 p7 p8 p9 u hu μ hμ => by
    refine h51 a ε r hl K' M hMi l σ P PE φ φ₀ φ₁ X p1 ?_ p3 ?_ p5 ?_ ?_ ?_ p9 u ?_ μ hμ
    all_goals first | assumption | (convert p2) | (convert p4) | (convert p6) | (convert p7) | (convert p8) | (convert hu)
  obtain ⟨b₁, hb₁⟩ := had K M
  obtain ⟨b₂, hb₂⟩ := badOf (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := ℚ) (K := K'))
  obtain ⟨b₄, hb₄⟩ := badOf (unrInd (F := K) hm hB ho hL hσ)
  obtain ⟨b₃, hb₃⟩ : ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ w : RamanujanSelberg.Pl K', (l : 𝓞 K') ∈ w.asIdeal →
      ∀ φ', OfForm r σ φ' → (φ'.fin w).inv = ⊤ := by
    by_cases hex : ∃ φ', OfForm r σ φ'
    · obtain ⟨φ'₀, h0⟩ := hex
      obtain ⟨bad, hbad⟩ := badOf (unrForm hm hB ho hL hσ h0)
      refine ⟨bad, fun l p q w hw φ' hφ' => ?_⟩
      obtain ⟨Φ, hΦ⟩ := phi hm.llc.2.1 (lf w)
      refine unrOf _ hΦ fun x y he hlt => ?_
      rw [formTr hm hB ho hL hσ hφ' h0 w x, formTr hm hB ho hL hσ hφ' h0 w y]
      have hu := (hbad l p q w hw).2
      have h1 : (φ'₀.fin w).ρ (x * y⁻¹) = 1 := unrRho hu (by
        rw [dgMul, ← _root_.zpow_neg_one, weil_deg_zpow, he]; ring)
      show ((φ'₀.fin w).ρ x).trace = ((φ'₀.fin w).ρ y).trace
      rw [show x = x * y⁻¹ * y by group, map_mul, h1, one_mul]
    · exact ⟨∅, fun _ _ _ _ _ φ' hφ' => (hex ⟨φ', hφ'⟩).elim⟩
  refine ⟨b₁ ∪ b₂ ∪ b₃ ∪ b₄, fun Sg hSg => ?_⟩
  simp only [Finset.mem_union, not_or] at hSg
  obtain ⟨χ, hn, hχ, hA⟩ := hb₁ Sg fun l hl => ⟨(hSg l hl).1, (hSg l hl).2.1.1.1⟩
  refine ⟨χ, hn, hχ, hA, fun φ' φ φM hφ' hiφ hφM => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ho.1 a ε r hl K K'
  obtain ⟨c, hc⟩ : ∃ c, OfForm r χ c := by
    obtain ⟨c, hc⟩ := (hm.comp a ε r hl K (ArtinGalois.Par.single χ) fun _ => hχ).1
    exact ⟨c, (e6 χ c).1 hc⟩
  obtain ⟨η, hη⟩ := (e1 φ c).1
  obtain ⟨c', hc'⟩ := (e1 c c).2.2.2.2
  obtain ⟨χ', hχ', hχ'1, hχ'd, hc'o⟩ := exists_baseChange_character hm hB ho hL hχ hn hc hc'
  obtain ⟨g, η', hg, -, hgd, hη', hgo⟩ := mulChar hm ho hB hL hσ hχ' hχ'1 hφ' hc'o
  have hc1 : c.n = 1 := (formDat hm ho hL hχ hc).1.symm.trans hn
  have hc'1 : c'.n = 1 := (famRes hc').1.symm.trans hc1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ho.1 a ε r hl K' K'
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ho.1 a ε r hl K K
  have hiη : ArtinGalois.Par.Ind η' η := (ho.2.2.1 K K').1 c η c' φ' η' φ hc' ((f3 φ' c' η' η').1 hη').2 hiφ ((g3 φ c η η).1 hη).2
  obtain ⟨φ₀, hi⟩ := (ho.1 a ε r hl ℚ K).2.1 η
  have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hi' : ArtinGalois.Par.Ind η' φ₀ := ((ho.2.2.1 ℚ K).2.2.2.2 K' φ₀ η η').2 hiη hi
  have hD : HasDat φ₀ (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ))) := by
    have h1 : HasDat φ (ind K (cuspFormDatum σ)) := ((ho.2.1 a ε r hl K K').1 φ' φ hiφ).2.2.2 _ (formDat hm ho hL hσ hφ').2
    have h2 := ((ho.2.1 a ε r hl K K).2.2.1 φ c η hη).2.2 _ _ h1 (formDat hm ho hL hχ hc).2
    rw [mul_comm (cuspFormDatum χ)]
    exact ((ho.2.1 a ε r hl ℚ K).1 η φ₀ hi).2.2.2 _ h2
  have hgT : IsTw σ g := ⟨hg, χ', hχ'1, hχ', hgd⟩
  obtain ⟨P, hP⟩ := hGd.2 g hgT
  have htow := towTwist hB hχ' hχ'1 hgd hGd.1
  have hab : ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl K', (l : 𝓞 K') ∈ w.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Abel (η'.fin w) := fun l hl w hw => by
    refine ⟨hb₂ l (hSg l hl).1 (hSg l hl).2.1.1.2 w hw, ?_⟩
    obtain ⟨Φ, hΦ⟩ := phi hm.llc.2.1 (lf w)
    exact abel_of_isTen_rank_one hc'1 (hη'.1 w) (unrAbel hΦ (hb₃ l (hSg l hl).1 (hSg l hl).2.1.2 w hw φ' hφ'))
  have hunr : ∀ l ∈ Sg, ∀ v : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ v.asIdeal → (φ.fin v).Unr := fun l hl v hv =>
    hb₄ l (hSg l hl).1 (hSg l hl).2.2 v hv φ' φ hφ' hiφ
  refine ⟨?_, ?_⟩
  · obtain ⟨φK, hrK⟩ := ((ho.1 a ε r hl ℚ K).1 φ₀ φ₀).2.2.2.2
    obtain ⟨S, X, hS, hX, hAE, hmult⟩ := mult_eq_mult_twist_at_single_extension hm hB ho hL h51K hbK hg htow hP hgo hi' hD hrK hχ hn hc
    refine ⟨S, X, hS, hX, hAE, fun l hl' u hu => ⟨hunr l hl' u hu, fun μ hμ0 => ?_⟩⟩
    rw [hmult u (fun w hw => hab l hl' w ((memUnder (A := ℚ) w l).1 (hw ▸ (memUnder (A := ℚ) u l).2 hu))) μ (deg0Open μ hμ0)]
    exact mult_twist_eq_of_unramified_identity_component hm hB ho hmf hL hχ hn hc hA hη hi hrK hl' hu (hunr l hl') μ (deg0Open μ hμ0) hμ0
  · obtain ⟨φ₁, hr⟩ := ((ho.1 a ε r hl ℚ M).1 φ₀ φ₀).2.2.2.2
    obtain ⟨cM, hcM⟩ := ((ho.1 a ε r hl K M).1 c c).2.2.2.2
    obtain ⟨χM, hχM, hχM1, hχMd, hcMo⟩ := exists_baseChange_character hm hB ho hL hχ hn hc hcM
    obtain ⟨S, X, hS, hX, hAE, hmult⟩ := mult_eq_mult_twist_at_single_extension hm hB ho hL h51M hbM hg htow hP hgo hi' hD hr hχM hχM1 hcMo
    refine ⟨S, X, hS, hX, ?_, fun l hl' u hu => ⟨famResUnr hm.llc.2.1 hφM rfl (hunr l hl' _ ((memUnder (A := K) u l).2 hu)),
      fun μ hμ0 => ?_⟩⟩
    · filter_upwards [hAE, hχMd] with v v1 v2 m hm'
      rw [Pi.mul_apply, Pi.mul_apply, ← v2 m hm']
      simpa using v1 m hm'
    rw [hmult u (fun w hw => hab l hl' w ((memUnder (A := ℚ) w l).1 (hw ▸ (memUnder (A := ℚ) u l).2 hu))) μ (deg0Open μ hμ0)]
    exact (mult_twist_eq_of_unramified_galois_field hm hB ho hmf hL hχ hn hc hA hη hi hr hφM hcM hl' hu (hunr l hl')).2 μ (deg0Open μ hμ0) hμ0

end ArtinGaloisProofs.e_e53

theorem ArtinGalois.EN.inertia_multiplicity_reduction_holds : ArtinGalois.EN.UnramifiedConstituentsReduction := fun hm hB ho hmf had h51 => ArtinGaloisProofs.e_e53.e53 hm hB ho hmf had h51
