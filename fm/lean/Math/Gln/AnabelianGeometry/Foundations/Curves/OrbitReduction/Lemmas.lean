import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.Reductions
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.AgreementOnGenerators

noncomputable section

open Classical

namespace PadicSections.G.Lemmas₄

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.OrbitPushPullOnePoint PadicSections.G.OrbitReductionCount PadicSections.G.ValuationReductionCriterion PadicSections.G.GaloisLiftValuation

theorem singleReductionPullPush_of_orbitPointReduction (hRd : OrbitPointReduction) (hCt : PullbackOrbitCount) : SingleReductionPullPush := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E _ _ a b ι hE
  obtain ⟨κ, hκ⟩ := hCt p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ'
    Fk Fk' j e j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E a b ι hE
  refine ⟨κ, ?_⟩
  intro q s hs w rd rp hR hq v rv rp' hR'
  have hRd' := hRd p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ'
    Fk Fk' j e j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E a b ι hE q s hs w rd rp hR
    hq v rv rp' hR'
  have hover : ∀ f, ι (a f) ∈ s.w ↔ f ∈ q.1 := fun f =>
    (hRd' (AlgEquiv.refl) (fun c _ => rfl)).1 f
  obtain ⟨D₁, hPu, hcnt⟩ := hκ q s hs hover
  obtain ⟨-, -, hFL, -, -⟩ := hL
  obtain ⟨-, -, hFL', -, -⟩ := hL'
  have hj : ∀ f, j f ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun f => by rw [hFL]; exact ⟨f, rfl⟩
  have hj' : ∀ f, j' f ∈ C'.FunctionSubfieldOver (k0 K k Ω) := fun f => by rw [hFL']; exact ⟨f, rfl⟩
  have hLa : ∀ f, ι (a f) ∈ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) := by
    intro f
    have h1 : ι (a f) ∈ C.ptF (k0 K k Ω) P := by
      rw [(hE.2.2.1 f).2]
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨j f, hj f, (hE.2.2.1 f).1, rfl⟩)
    exact IntermediateField.subset_adjoin _ _ h1
  have hLk : ∀ c : k, algebraMap k Ω c ∈ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) :=
    fun c => IntermediateField.algebraMap_mem _ c
  have hval : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω), σ c = c) →
      ∀ f, σ (ι (b f)) = C'.vl (C'.gp σ Q) (j' f) := by
    intro σ hσ f
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := by
      rintro _ ⟨x, rfl⟩; exact hσ _ (hLk x)
    have hl1 := (hMd'.1.2.2.2.2.2.2.1 σ).1
    have hfix := lift_fix C' hMd'.1 _ σ hσk _ (hj' f)
    rw [vl_gp_eq_of_lift_fixed C' σ hl1 Q hfix, (hE.2.2.2.1 f).2]
  have hwd : ∀ σ σ' : Ω ≃ₐ[K] Ω, (∀ c ∈ (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω), σ c = c) →
      (∀ c ∈ (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω), σ' c = c) →
      C'.gp σ Q = C'.gp σ' Q →
      s.w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) =
        s.w.comap ((σ' : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) := by
    intro σ σ' hσ hσ' hgp
    have key := PadicSections.G.AgreementOnGenerators.wd ι (σ : Ω ≃+* Ω) (σ' : Ω ≃+* Ω) _ hE.2.2.2.2
      (fun c => by
        change σ (algebraMap k Ω c) = σ' (algebraMap k Ω c)
        rw [hσ _ (hLk c), hσ' _ (hLk c)])
      (by
        rintro x (⟨f, rfl⟩ | ⟨f, rfl⟩)
        · change σ (ι (a f)) = σ' (ι (a f))
          rw [hσ _ (hLa f), hσ' _ (hLa f)]
        · change σ (ι (b f)) = σ' (ι (b f))
          rw [hval σ hσ f, hval σ' hσ' f, hgp])
    congr 1
    ext x
    exact key x
  set Lset := (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω) with hLset
  set Sset : Set C'.CurvePlace₂ := {V | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ Lset, σ c = c) ∧ C'.gp σ Q = V} with hSset
  have hfin : Sset.Finite := hO.1
  let σf : C'.CurvePlace₂ → (Ω ≃ₐ[K] Ω) := fun V => if hV : V ∈ Sset then Classical.choose hV else AlgEquiv.refl
  have hσf : ∀ V, ∀ c ∈ Lset, σf V c = c := by
    intro V c hc
    by_cases hV : V ∈ Sset
    · simp only [σf, dif_pos hV]; exact (Classical.choose_spec hV).1 c hc
    · simp only [σf, dif_neg hV]; rfl
  have hσfQ : ∀ V ∈ Sset, C'.gp (σf V) Q = V := by
    intro V hV
    simp only [σf, dif_pos hV]; exact (Classical.choose_spec hV).2
  let vf : C'.CurvePlace₂ → HPlace k Fk' := fun V => Classical.choose ((hRd' (σf V) (hσf V)).2)
  have hvf1 : ∀ V, rp' (C'.gp (σf V) Q) = e' (vf V) := fun V =>
    (Classical.choose_spec ((hRd' (σf V) (hσf V)).2)).1
  have hvf2 : ∀ V f, b f ∈ s.w.comap (((σf V) : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) ↔ f ∈ (vf V).1 :=
    fun V => (Classical.choose_spec ((hRd' (σf V) (hσf V)).2)).2
  have hWk : ∀ V (c : k), algebraMap k E c ∈ s.w.comap (((σf V) : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) := by
    intro V c
    rw [ValuationSubring.mem_comap]
    change σf V (ι (algebraMap k E c)) ∈ s.w
    rw [AlgHom.commutes, hσf V _ (hLk c)]
    exact (hs _ ⟨c, rfl⟩).1
  have hWne : ∀ V, s.w.comap (((σf V) : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) ≠ ⊤ := by
    intro V htop
    obtain ⟨f, hf⟩ : ∃ f : Fk, f ∉ q.1 := by
      by_contra hall
      push_neg at hall
      exact q.2.2 (eq_top_iff.mpr fun x _ => hall x)
    apply hf
    rw [← (hRd' (σf V) (hσf V)).1 f, htop]
    exact ValuationSubring.mem_top _
  let Wf : C'.CurvePlace₂ → HPlace k E := fun V => ⟨_, hWk V, hWne V⟩
  have hWb : ∀ V, (Wf V).1.comap b.toRingHom = (vf V).1 := by
    intro V; ext f; exact hvf2 V f
  let Fs := hfin.toFinset
  have hcard : ∀ W : HPlace k E, D₁ W = ∑ V ∈ Fs.filter (fun V => Wf V = W), ((p ^ κ : ℕ) : ℤ) := by
    intro W
    rw [← hcnt W, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast
    congr 1
    have hset : {V : C'.CurvePlace₂ | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ Lset, σ c = c) ∧ C'.gp σ Q = V ∧
        s.w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = W.1} =
        ↑(Fs.filter (fun V => Wf V = W)) := by
      ext V
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Fs, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨σ, hσ, hgp, hW⟩
        have hV : V ∈ Sset := ⟨σ, hσ, hgp⟩
        refine ⟨hV, ?_⟩
        apply Subtype.ext
        change s.w.comap (((σf V) : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = W.1
        rw [← hW]
        exact hwd _ _ (hσf V) hσ ((hσfQ V hV).trans hgp.symm)
      · rintro ⟨hV, hW⟩
        exact ⟨σf V, hσf V, hσfQ V hV, congrArg Subtype.val hW⟩
    have h2 := (Nat.card_congr (CompatibilityTheory.Equiv.setCongr hset)).trans (Nat.card_eq_finsetCard _)
    exact_mod_cast h2
  let D₂ : HDiv k Fk' := ∑ V ∈ Fs, ((p ^ κ : ℕ) : ℤ) • Finsupp.single (vf V) 1
  refine ⟨D₁, D₂, hPu, ?_, ?_⟩
  · intro V''
    have hmaps : ∀ V ∈ Fs, Wf V ∈ D₁.support := by
      intro V hV
      rw [Finsupp.mem_support_iff, hcard]
      have hpos : (0 : ℤ) < ((p ^ κ : ℕ) : ℤ) := by
        have := hp.pos; positivity
      apply ne_of_gt
      apply Finset.sum_pos (fun _ _ => hpos)
      exact ⟨V, Finset.mem_filter.mpr ⟨hV, rfl⟩⟩
    have hlhs : D₂ V'' = ∑ V ∈ Fs, if vf V = V'' then ((p ^ κ : ℕ) : ℤ) else 0 := by
      simp only [D₂, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_ite,
        smul_zero, smul_eq_mul, mul_one, mul_ite, mul_zero]
    rw [hlhs, Finsupp.sum]
    have hcond : ∀ V, (Wf V).1.comap b.toRingHom = V''.1 ↔ vf V = V'' := by
      intro V; rw [hWb V]; exact Subtype.ext_iff.symm
    calc (∑ V ∈ Fs, if vf V = V'' then ((p ^ κ : ℕ) : ℤ) else 0)
        = ∑ W ∈ D₁.support, ∑ V ∈ Fs.filter (fun V => Wf V = W),
            (if (Wf V).1.comap b.toRingHom = V''.1 then ((p ^ κ : ℕ) : ℤ) else 0) := by
          rw [Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro V _
          simp only [hcond]
      _ = _ := by
          apply Finset.sum_congr rfl
          intro W _
          rw [hcard W]
          split_ifs with hc
          · apply Finset.sum_congr rfl
            intro V hV
            rw [(Finset.mem_filter.mp hV).2, if_pos hc]
          · apply Finset.sum_eq_zero
            intro V hV
            rw [(Finset.mem_filter.mp hV).2, if_neg hc]
  · have hO' : O = ∑ V ∈ Fs, Finsupp.single V 1 := by
      ext V
      rw [hO.2 V, Finsupp.finset_sum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      simp only [Fs, Set.Finite.mem_toFinset]
      rfl
    rw [hO', Finsupp.mapDomain_finsetSum, Finset.smul_sum]
    simp only [D₂, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    apply Finset.sum_congr rfl
    intro V hV
    have hV' : V ∈ Sset := (Set.Finite.mem_toFinset hfin).mp hV
    rw [← hvf1 V, hσfQ V hV']
    first
      | rw [natCast_zsmul]
      | simp [natCast_zsmul]
      | exact (Nat.cast_smul_eq_nsmul ℤ _ _).symm

end PadicSections.G.Lemmas₄
