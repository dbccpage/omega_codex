import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl FieldTower₃)
namespace tg
variable {a a' k k' : Fld} [NumberField a] [NumberField a'] [NumberField k] [NumberField k']
set_option maxHeartbeats 3000000 in
theorem step_B (S : PolarisedDeformation.da.Sp) [IsCMField a] [IsCMField a'] {d s σ η} (C : CycExt a a' d s σ η) (hd : d.Prime)
    (u : IsUnramifiedCMField a) (u' : IsUnramifiedCMField a') (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ B : Cl (PolarisedDeformation.pt a P hP) → Multiset (Cl (PolarisedDeformation.pt a' P hP)),
      (∀ (A : Isob a) (A' : Isob a'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → sP A' P hP = (sP A P hP).bind B) ∧
      (∀ c, Cu c → AllCuspidal (B c) ∧ rk (B c) = dm c ∧ ∀ μ : Chr (PolarisedDeformation.pt a P hP), Continuous μ →
        B (tw μ c) = (B c).map (tw (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP (PolarisedDeformation.pt a P hP) (PolarisedDeformation.pt a' P hP) C.le)))) ∧
      ∀ c b, Cu c → Cu b → ip (B c) (B b) ≠ 0 → ∃ ξ : Chr (PolarisedDeformation.pt a P hP), Continuous ξ ∧ c = tw ξ b := by
  obtain ⟨B, b1, b2, b3⟩ := step_V S C hd u u' (PolarisedDeformation.pt a P hP).v (PolarisedDeformation.pt a' P hP).v (PolarisedDeformation.ka.under_place_point C.le P hP)
  refine ⟨B, b1, fun c hc => ?_, fun c b hc hb h => ?_⟩
  · obtain ⟨q1, q2, q3⟩ := b2 c hc
    exact ⟨q1, q2, fun μ m => q3 μ m⟩
  · obtain ⟨ξ, k1, k2⟩ := b3 c b hc hb h
    exact ⟨ξ, k1, k2⟩
theorem nu_nu (x : Pt) (a : Cl x) (z : ℂ) : tw (nu x (-z)) (tw (nu x z) a) = a := by
  rw [BaseChangeAndInduction.tw_tw, ← BaseChangeAndInduction.nu_add, neg_add_cancel, BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
theorem mem_span_of_twist {x : Pt} {𝓑 : Set (SupportCharacterPair x)} (a : Cl x) (μ ν : Chr x) (hμ : Continuous μ) (e : tw μ (tw ν a) = a) (θ : G → ℂ)
    (h : LocalLanglandsCorrespondence.Sp 𝓑 ({tw ν a}, θ)) : ∃ θ', LocalLanglandsCorrespondence.Sp 𝓑 ({a}, θ') := by
  have f := LocalLanglandsCorrespondence.Sp.tw _ μ hμ h
  rw [twP] at f
  simp only [Multiset.map_singleton, e] at f
  exact ⟨_, f⟩
theorem down (I : GlobalFamilyInputs) (O : TowerStepSurjectivity) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hR : MackeyRestriction) {K' : Fld} [NumberField K'] (P : Ideal Zb)
    (hP : P.IsMaximal) {a : Fld} (t : FieldTower₃ a K') : ∀ [NumberField a] (h : a ≤ K'), Spl a P → ∀ (A₀ : Isob a) (A₁ : Isob K'),
      AutomorphicTensorProduct.Unit A₀ → AutomorphicTensorProduct.Unit A₁ → WBC h A₀ A₁ → (∀ b ∈ sP A₁ P hP, ∃ θ, LocalLanglandsCorrespondence.Sp (Fam K' P hP) ({b}, θ)) →
      ∀ c ∈ sP A₀ P hP, ∃ θ, LocalLanglandsCorrespondence.Sp (Fam a P hP) ({c}, θ) := by
  have S := sp I
  intro _ h
  refine PolarisedDeformation.da.fieldTower_induction_bottom (Q := fun a _ h => Spl a P → ∀ (A₀ : Isob a) (A₁ : Isob K'),
      AutomorphicTensorProduct.Unit A₀ → AutomorphicTensorProduct.Unit A₁ → WBC h A₀ A₁ → (∀ b ∈ sP A₁ P hP, ∃ θ, LocalLanglandsCorrespondence.Sp (Fam K' P hP) ({b}, θ)) →
      ∀ c ∈ sP A₀ P hP, ∃ θ, LocalLanglandsCorrespondence.Sp (Fam a P hP) ({c}, θ))
    (fun _ A₀ A₁ u₀ u₁ W H c m => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih hs A₀ A₁ u₀ u₁ W H c m => ?_) t h
  · obtain rfl := PolarisedDeformation.da.weakBaseChange_unique₃ S u₁ u₀ W (PolarisedDeformation.da.weakBaseChange_refl _ _)
    exact H c m
  · obtain ⟨A₂, u₂, b₂, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A₀ u₀
    obtain ⟨A₃, u₃, b₃⟩ := PolarisedDeformation.da.exists_weakBaseChange_of_fieldTower S t h A₂ u₂
    have eA : A₁ = A₃ := PolarisedDeformation.da.weakBaseChange_unique₃ S u₁ u₃ W (PolarisedDeformation.da.weakBaseChange_trans S b₂ b₃)
    subst eA
    have hs' : Spl a' P := PolarisedDeformation.ke.spl_of_tower (Relation.ReflTransGen.single ⟨d, st⟩) st.2.1 hs
    have IH := ih hs' A₂ A₁ u₂ u₁ b₃ H
    obtain ⟨B, e1, e2, e3⟩ := step_B S C st.2.2.1 u u' P hP
    have hc : Cu c := cus_supI_isobaric A₀ (PolarisedDeformation.pt a P hP).v c m
    have On := O (PolarisedDeformation.pt a P hP) (psi _) (Fam a P hP) (hPr a P hP) (PolarisedDeformation.pt a' P hP) (psi _) (Fam a' P hP) ⟨C.le, rfl⟩ B
      (hS a P hP st.1 hs) (hPr a' P hP)
      (fun p m => LocalLanglandsCorrespondence.Sp.base _ (fam_up hR C.le (fun A uA => by
        obtain ⟨A', x, y, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
        exact ⟨A', x, y⟩) P hP B e1 p m)) (fun c hc => e2 c hc)
    refine On.2 e3 c hc ?_
    have ne : B c ≠ 0 := fun z => by
      have r := (e2 c hc).2.1
      rw [z] at r
      exact hc.pos.ne (by simpa [BaseChangeAndInduction.rk] using r)
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ne
    refine ⟨b, hb, IH b ?_⟩
    rw [e1 A₀ A₂ u₀ u₂ b₂]
    exact Multiset.mem_bind.2 ⟨c, m, hb⟩
end tg
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl FieldTower₃)
set_option maxHeartbeats 4000000 in
theorem globalFamilyTotal_holds (I : GlobalFamilyInputs) (A : GaloisWeilCharacterProperties) (Is : Iso) (O : TowerStepSurjectivity) (hP : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hR : MackeyRestriction) (hFl : PolarisedDeformation.K.Fl) : GlobalFamilyTotal := by
  intro k _ _ P hM hB hSpl a ha
  have hFd : Fd k := hFl.2.2.2.2.2.2.1 k hB
  obtain ⟨u, -, hu⟩ := (AutomorphicTensorProduct.split_infinite k).exists_notMem_finset ({(PolarisedDeformation.pt k P hM).v, cv (k := k) (PolarisedDeformation.pt k P hM).v} : Finset (AutomorphicTensorProduct.Pl k))
  have u1 : u ≠ (PolarisedDeformation.pt k P hM).v := fun e => hu (Finset.mem_insert.2 (Or.inl e))
  have u2 : u ≠ cv (k := k) (PolarisedDeformation.pt k P hM).v := fun e => hu (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 e)))
  have u3 : cv u ≠ (PolarisedDeformation.pt k P hM).v := fun e => u2 (by rw [← e, AutomorphicTensorProduct.conjPlace_conjPlace₂])
  obtain ⟨b, hb, db, -⟩ := AutomorphicTensorProduct.types k u (dm a) ha.pos
  obtain ⟨Q, uQ, ⟨z, hz⟩, -, z', R, hsupp, -⟩ := AutomorphicTensorProduct.supercuspidalGlobalisation_holds₂ k (dm a) u (PolarisedDeformation.pt k P hM).v b a u1 hb db ha le_rfl
  have uπ : AutomorphicTensorProduct.Unit ({cf Q ha.pos} : Isob k) := fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact uQ
  have h9 := I.h90 k hB {u, cv u} {cf Q ha.pos} (fun x m => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at m ⊢
      rcases m with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (AutomorphicTensorProduct.conjPlace_conjPlace₂ _)) uπ (fun ρ m => ⟨u, by simp, by
      rw [Multiset.mem_singleton.1 m]
      show Cu (localComponentClass Q u)
      rw [hz]; exact hb.tw (BaseChangeAndInduction.nu_cont _)⟩)
  obtain ⟨k', _, _, h, T, -, -, hπ⟩ := h9 k inferInstance ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  obtain ⟨π', uπ', W, hl⟩ := hπ (cf Q ha.pos) (Multiset.mem_singleton_self _)
  have t : FieldTower₃ k k' := hFl.2.2.2.2.2.1 k k' _ hFd T
  have top : ∀ c ∈ sP ({cf π' ha.pos} : Isob k') P hM, ∃ θ, LocalLanglandsCorrespondence.Sp (Fam k' P hM) ({c}, θ) := fun c m => by
    have hw : und h (PolarisedDeformation.pt k' P hM).v ∉ ({u, cv u} : Finset (AutomorphicTensorProduct.Pl k)) := by
      rw [PolarisedDeformation.ka.under_place_point h P hM]
      intro m
      rcases Finset.mem_insert.1 m with e | e
      · exact u1 e.symm
      · exact u3 (Finset.mem_singleton.1 e).symm
    have fx := (hl _ hw).1
    have G := (I.gl.glob k' _ π' (PolarisedDeformation.pt k' P hM).v ha.pos).2.2.2.2.2.2.2.2.2.2.2.1.2 fx
    have m' : c ∈ supp (localComponentClass π' (PolarisedDeformation.pt k' P hM).v) := by
      have : sP ({cf π' ha.pos} : Isob k') P hM = supp (localComponentClass π' (PolarisedDeformation.pt k' P hM).v) := Multiset.singleton_bind _ _
      rwa [this] at m
    obtain ⟨y, rfl⟩ := G c m'
    exact ⟨_, tg.span_family_character (k := k') A hP P hM (nu (ptV k' (PolarisedDeformation.pt k' P hM).v) y) (BaseChangeAndInduction.nu_cont y)⟩
  have mem : tw (x := ptV k (PolarisedDeformation.pt k P hM).v) (nu _ z') a ∈ sP ({cf Q ha.pos} : Isob k) P hM := by
    have : sP ({cf Q ha.pos} : Isob k) P hM = supp (localComponentClass Q (PolarisedDeformation.pt k P hM).v) := Multiset.singleton_bind _ _
    rw [this, hsupp]
    exact Multiset.mem_cons_self _ _
  obtain ⟨θ, hθ⟩ := tg.down I O hP hS hR P hM t h hSpl _ _ uπ (fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact uπ') W top _ mem
  have e := tg.nu_nu (ptV k (PolarisedDeformation.pt k P hM).v) a z'
  exact tg.mem_span_of_twist a (nu (ptV k (PolarisedDeformation.pt k P hM).v) (-z')) (nu (ptV k (PolarisedDeformation.pt k P hM).v) z') (BaseChangeAndInduction.nu_cont _) e θ hθ
end LocalLanglandsCorrespondence
end
end
