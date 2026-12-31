import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Trace
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Homology
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.KillingCombinations
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.CommonDenominator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open CategoryTheory ArtinAllFields.EF.BlockStep₂

theorem bridge {Q K0 : Type} {O : Type*} [CommRing Q] [Ring O] [Field K0] [CharZero K0]
    (D : Subring K0) [IsNoetherianRing D] (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a) (gD : Q →+* D)
    (X : ArtinAllFields.OperatorCalculus.Cx Q) (Φ : O → (X ⟶ X)) (Φadd : ∀ T T', Φ (T + T') = Φ T + Φ T') (Φmul : ∀ T T', Φ (T * T') = Φ T' ≫ Φ T)
    (Xe : Bool → ArtinAllFields.OperatorCalculus.Cx Q) (X0 : ArtinAllFields.OperatorCalculus.Cx Q) (r : ∀ b, Xe b ⟶ X0)
    (Φe : ∀ b, O → (Xe b ⟶ Xe b)) (Φ0 : O → (X0 ⟶ X0))
    (Φeadd : ∀ b T T', Φe b (T + T') = Φe b T + Φe b T') (Φemul : ∀ b T T', Φe b (T * T') = Φe b T' ≫ Φe b T)
    (comm : ∀ b T, Φe b T ≫ r b = r b ≫ Φ0 T)
    (u : D) (hu : u ≠ 0)
    (betti : ∃ rk : ℤ →₀ ℕ, ∀ i, ∃ k, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id D) (u ^ k • 𝟙 ((ArtinAllFields.OperatorCalculus.tens gD).cx.obj X)) i (rk i)) :
    ∃ (s : ℕ) (d : Fin s → ℕ) (ρ : ∀ k, O → Matrix (Fin (d k)) (Fin (d k)) K0) (I : Submodule K0 (O →₀ K0)),
      (∀ k T T', ρ k (T + T') = ρ k T + ρ k T') ∧ (∀ k T T', ρ k (T * T') = ρ k T * ρ k T') ∧
      (∀ w ∈ I, ∀ T : O, w.mapDomain (T * ·) ∈ I) ∧ (∀ w ∈ I, ∀ T : O, w.mapDomain (· * T) ∈ I) ∧
      (∃ c0 ∈ D, c0 ≠ 0 ∧ ∀ k T i j, c0 * ρ k T i j ∈ D) ∧
      (∀ (T T' : O) (a : Q), Φ T' = a • Φ T → ∀ k, ρ k T' = ((gD a : D) : K0) • ρ k T) ∧
      ∀ (L : Type) [Field L] (ψ : K0 →+* L) (g : Q →+* L), g = ψ.comp (D.subtype.comp gD) → ∀ w : O →₀ L,
        ((∀ e : O →₀ L, (∀ b k v, (((ArtinAllFields.OperatorCalculus.tens g).cx.map (r b)).f k).hom v = 0 →
              (((ArtinAllFields.OperatorCalculus.tens g).cx.obj (Xe b)).d k (k + 1)).hom v = 0 →
              ∃ y, (((ArtinAllFields.OperatorCalculus.tens g).cx.map (r b)).f (k - 1)).hom y = 0 ∧ (((ArtinAllFields.OperatorCalculus.tens g).cx.obj (Xe b)).d (k - 1) k).hom y =
                ((evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens g).cx.obj (Xe b))) id (fun T => (ArtinAllFields.OperatorCalculus.tens g).cx.map (Φe b T)) e).f k).hom v) →
            ∀ k, IsNilpotent (HomologicalComplex.homologyMap
              (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens g).cx.obj X)) id (fun T => (ArtinAllFields.OperatorCalculus.tens g).cx.map (Φ T)) w *
                evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens g).cx.obj X)) id (fun T => (ArtinAllFields.OperatorCalculus.tens g).cx.map (Φ T)) e) k).hom) ↔
          ∀ e ∈ spanMap ψ I, ∀ k, IsNilpotent (comb ψ (ρ k) w * comb ψ (ρ k) e)) := by
  classical
  obtain ⟨rk, hrk⟩ := betti
  let ι : D →+* K0 := D.subtype
  let FY : ArtinAllFields.OperatorCalculus.Cx Q ⥤ ArtinAllFields.OperatorCalculus.Cx K0 := (ArtinAllFields.OperatorCalculus.tens gD).cx ⋙ (ArtinAllFields.OperatorCalculus.tens ι).cx
  let ΦY : O → End (FY.obj X) := fun T => FY.map (Φ T)
  have hsplit : ∀ i : ℤ, ∃ (m : ℕ) (S : Split (FY.obj X) i m) (c : K0), c ∈ D ∧ c ≠ 0 ∧
      (∀ T j l, c * S.mat (ΦY T) j l ∈ D) ∧ (rk i = 0 → m = 0) := fun i => by
    obtain ⟨N, hN⟩ := hrk i
    exact split_at D frac ((ArtinAllFields.OperatorCalculus.tens gD).cx.obj X) (fun T => (ArtinAllFields.OperatorCalculus.tens gD).cx.map (Φ T)) u hu i (rk i) N hN
  choose m S c hcD hc0 hden hm0 using hsplit
  let deg : Fin rk.support.card → ℤ := fun j => (rk.support.equivFin.symm j : ℤ)
  have hΦadd : ∀ T T', ΦY (T + T') = ΦY T + ΦY T' := fun T T' => by
    simp only [ΦY, Φadd, Functor.map_add]
  have hΦmul : ∀ T T', ΦY (T * T') = ΦY T * ΦY T' := fun T T' => by
    simp only [ΦY, Φmul, Functor.map_comp, End.mul_def]
  let rY : ∀ b, FY.obj (Xe b) ⟶ FY.obj X0 := fun b => FY.map (r b)
  let AY : ∀ b, O → End (FY.obj (Xe b)) := fun b T => FY.map (Φe b T)
  let A0Y : O → End (FY.obj X0) := fun T => FY.map (Φ0 T)
  have hAmul : ∀ b T T', AY b (T * T') = AY b T * AY b T' := fun b T T' => by
    simp only [AY, Φemul, Functor.map_comp, End.mul_def]
  have hAcomm : ∀ b T, AY b T ≫ rY b = rY b ≫ A0Y T := fun b T => by
    simp only [AY, rY, A0Y, ← Functor.map_comp, comm]
  let Pk : (O →₀ K0) → Prop := fun e0 => ∀ b, Kill (rY b) (evalLetters (𝔄 := End (FY.obj (Xe b))) (id : K0 → K0) (AY b) e0)
  let I : Submodule K0 (O →₀ K0) :=
    { carrier := {e0 | Pk e0}
      add_mem' := fun {x y} hx hy b => by rw [operatorCombination_add]; exact kill_add _ _ _ (hx b) (hy b)
      zero_mem' := fun b => by rw [evalLinear_zero]; exact kill_zero _
      smul_mem' := fun c x hx b => by rw [operatorCombination_smul]; exact kill_smul _ _ _ (hx b) }
  have hmemI : ∀ e0, e0 ∈ I ↔ Pk e0 := fun _ => Iff.rfl
  refine ⟨rk.support.card, fun j => m (deg j), fun j T => (S (deg j)).mat (ΦY T), I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j T T'
    simp only [hΦadd, Split.mat_add]
  · intro j T T'
    simp only [hΦmul, Split.mat_mul]
  · intro w hw T
    refine (hmemI _).mpr fun b => ?_
    refine kill_congr _ (AY b T * evalLetters (𝔄 := End (FY.obj (Xe b))) (id : K0 → K0) (AY b) w) _ ?_
      (kill_mul_left _ _ _ (hAcomm b T) _ ((hmemI w).mp hw b))
    intro k v
    rw [operatorCombination_mapDomain_apply]
    show ((AY b T).f k).hom (((evalLetters (𝔄 := End (FY.obj (Xe b))) (id : K0 → K0) (AY b) w).f k).hom v) = _
    rw [operatorCombination_f_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun T' _ => ?_
    rw [map_smul, hAmul]
    rfl
  · intro w hw T
    refine (hmemI _).mpr fun b => ?_
    refine kill_congr _ (evalLetters (𝔄 := End (FY.obj (Xe b))) (id : K0 → K0) (AY b) w * AY b T) _ ?_
      (kill_mul_right _ _ _ (hAcomm b T) _ ((hmemI w).mp hw b))
    intro k v
    rw [operatorCombination_mapDomain_apply]
    show ((evalLetters (𝔄 := End (FY.obj (Xe b))) (id : K0 → K0) (AY b) w).f k).hom (((AY b T).f k).hom v) = _
    rw [operatorCombination_f_apply]
    refine Finsupp.sum_congr fun T' _ => ?_
    rw [hAmul]
    rfl
  · refine ⟨∏ j, c (deg j), prod_mem fun j _ => hcD (deg j), Finset.prod_ne_zero_iff.mpr fun j _ => hc0 (deg j),
      fun j T a b => ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j => c (deg j)) (Finset.mem_univ j), mul_comm (c (deg j)), mul_assoc]
    exact D.mul_mem (prod_mem fun j' _ => hcD (deg j')) (hden (deg j) T a b)
  · intro T T' a hT k
    have h1 : ΦY T' = ((gD a : D) : K0) • ΦY T := by
      simp only [ΦY, FY, Functor.comp_map, hT]
      rw [coeffComplexFunctor_map_smul, coeffComplexFunctor_map_smul]
      rfl
    simp only [h1, Split.mat_smul]
  · intro L _ ψ g hg w
    subst hg
    let G := ArtinAllFields.OperatorCalculus.tens (ψ.comp (D.subtype.comp gD))
    let NI : FY ⋙ (ArtinAllFields.OperatorCalculus.tens ψ).cx ≅ G.cx :=
      Functor.isoWhiskerLeft (ArtinAllFields.OperatorCalculus.tens gD).cx (tensComp ι ψ) ≪≫ tensComp gD (ψ.comp ι)
    have nat : ∀ {M M' : ArtinAllFields.OperatorCalculus.Cx Q} (f : M ⟶ M'),
        NI.hom.app M ≫ G.cx.map f = (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (FY.map f) ≫ NI.hom.app M' :=
      fun f => (NI.hom.naturality f).symm
    have hK : ∀ (e : O →₀ L) (b : Bool),
        Kill ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map (rY b))
            (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (FY.obj (Xe b)))) (id : L → L)
              (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (AY b T)) e) ↔
          Kill (G.cx.map (r b)) (evalLetters (𝔄 := End (G.cx.obj (Xe b))) (id : L → L) (fun T => G.cx.map (Φe b T)) e) :=
      fun e b => kill_trans_iff (NI.app (Xe b)) (NI.app X0) _ _ (nat (r b)) _ _
        (comp_operatorCombination_comm _ _ _ (fun T => nat (Φe b T)) e)
    have hspanI : ∀ e : O →₀ L, e ∈ spanMap ψ I ↔ ∀ b, Kill ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map (rY b))
        (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (FY.obj (Xe b)))) (id : L → L)
          (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (AY b T)) e) :=
      fun e => ⟨fun he b => kill_of_span ψ rY AY e he b, fun h => span_of_kill ψ rY AY e h⟩
    have hN : ∀ (e : O →₀ L) (k : ℤ),
        IsNilpotent (HomologicalComplex.homologyMap
          (evalLetters (𝔄 := End (G.cx.obj X)) id (fun T => G.cx.map (Φ T)) w *
            evalLetters (𝔄 := End (G.cx.obj X)) id (fun T => G.cx.map (Φ T)) e) k).hom ↔
          IsNilpotent (comb ψ (fun T => (S k).mat (ΦY T)) w * comb ψ (fun T => (S k).mat (ΦY T)) e) := by
      intro e k
      rw [hnil, (((S k).base ψ).trans (NI.app X)).nil_iff,
        Split.mat_trans _ _ (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (FY.obj X))) (id : L → L)
            (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (ΦY T)) w *
          evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (FY.obj X))) (id : L → L)
            (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (ΦY T)) e) _
          (comm_mul _ _ _ _ _ (comp_operatorCombination_comm _ _ _ (fun T => nat (Φ T)) w) (comp_operatorCombination_comm _ _ _ (fun T => nat (Φ T)) e)),
        Split.mat_mul, Split.split_mat_operatorCombination, Split.split_mat_operatorCombination]
      simp only [Split.mat_base]
      rfl
    constructor
    · intro hL e he j
      have hKX : ∀ b, Kill (G.cx.map (r b))
          (evalLetters (𝔄 := End (G.cx.obj (Xe b))) (id : L → L) (fun T => G.cx.map (Φe b T)) e) :=
        fun b => (hK e b).mp ((hspanI e).mp he b)
      exact (hN e (deg j)).mp (hL e hKX (deg j))
    · intro hR e hKX k
      have he : e ∈ spanMap ψ I := (hspanI e).mpr fun b => (hK e b).mpr (hKX b)
      by_cases hk : k ∈ rk.support
      · have hdeg : deg (rk.support.equivFin ⟨k, hk⟩) = k := by simp [deg]
        rw [← hdeg]
        exact (hN e _).mpr (hR e he _)
      · exact (hN e k).mpr (nilp_of_size_zero (hm0 k (Finsupp.notMem_support_iff.mp hk)) _)

end ArtinAllFieldsProofs.ComplexesToMatrices
