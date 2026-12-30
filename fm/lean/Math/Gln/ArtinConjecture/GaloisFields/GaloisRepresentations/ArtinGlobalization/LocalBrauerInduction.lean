import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Globalization
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.BrauerTheorem
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.LocalBrauerInduction₂
open Matrix SymmetricPowerDeduction.GlobalParameters₂ ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity

theorem one_mulVec' (B : Matrix (Fin 1) (Fin 1) ℂ) (u : Fin 1 → ℂ) : B *ᵥ u = B.trace • u := by
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Matrix.trace]

theorem tr_induced {G L : Type} [Group G] [Group L] {d : ℕ} (ι : L →* G) [Fintype (G ⧸ ι.range)]
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (σ : L →* Matrix (Fin 1) (Fin 1) ℂ) (j : Matrix (Fin d) (Fin 1) ℂ)
    (hj : ∀ l, ρ (ι l) * j = j * σ l) (hs : ⨆ w, LinearMap.range (ρ w * j).mulVecLin = ⊤)
    (hd : d = Fintype.card (G ⧸ ι.range)) (μ : ι.range →* ℂˣ)
    (hμ : ∀ l, (σ l).trace = μ ⟨ι l, l, rfl⟩) (g : G) :
    (ρ g).trace = SymmetricPowerDeduction.indChar ι.range μ g := by
  let v : G ⧸ ι.range → Fin d → ℂ := fun c => (ρ c.out * j) *ᵥ 1
  let s : G → L := fun w => lr (fun _ : Unit => ι) () w
  have hw : ∀ w, w = (QuotientGroup.mk w : G ⧸ ι.range).out * ι (s w) := lr_spec (fun _ : Unit => ι) ()
  have hv : ∀ w : G, (ρ w * j) *ᵥ (1 : Fin 1 → ℂ) = (σ (s w)).trace • v (QuotientGroup.mk w) := by
    intro w
    rw [mul_rep (ι := fun _ : Unit => ι) (σ := fun _ => σ) (fun _ => hj) () w, ← Matrix.mulVec_mulVec,
      one_mulVec', Matrix.mulVec_smul]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← hs]
    refine iSup_le fun w => ?_
    rintro _ ⟨a, rfl⟩
    have ha : a = a 0 • (1 : Fin 1 → ℂ) := by ext i; fin_cases i; simp
    rw [Matrix.mulVecLin_apply, ha, Matrix.mulVec_smul, hv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  let b := basisOfTopLeSpanOfCardEqFinrank v hspan (by rw [Module.finrank_fin_fun, ← hd])
  have hb : ∀ c, b c = v c := fun c => by simp [b]
  have htr : (ρ g).trace = LinearMap.trace ℂ _ (ρ g).mulVecLin := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ b, indChar_eq, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb]
  show b.repr (ρ g *ᵥ ((ρ c.out * j) *ᵥ 1)) c = _
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, hv, ← hb, map_smul, Module.Basis.repr_self]
  have hk : (QuotientGroup.mk (g * c.out) : G ⧸ ι.range) = c ↔ c.out⁻¹ * g * c.out ∈ ι.range := by
    conv_lhs => rw [eq_comm]; lhs; rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq, mul_assoc]
  by_cases h : c.out⁻¹ * g * c.out ∈ ι.range
  · have e := hw (g * c.out)
    rw [hk.2 h] at e ⊢
    have e' : ι (s (g * c.out)) = c.out⁻¹ * g * c.out := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← e]
    simp only [extendCharacterByZero, dif_pos h, hμ]
    simp [e']
  · rw [extendCharacterByZero, dif_neg h]
    simp [Finsupp.single_eq_of_ne, Ne.symm (fun e => h (hk.1 e))]

theorem ind_inflate {G Γ : Type} [Group G] [Group Γ] (p : G →* Γ) (hp : Function.Surjective p) (K : Subgroup Γ)
    (χ : K →* ℂˣ) (g : G) :
    SymmetricPowerDeduction.indChar (K.comap p) (χ.comp (p.subgroupComap K)) g = SymmetricPowerDeduction.indChar K χ (p g) := by
  rw [indChar_eq, indChar_eq]
  refine finsum_eq_of_bijective (fun c : G ⧸ K.comap p => (QuotientGroup.mk (p c.out) : Γ ⧸ K)) ⟨?_, ?_⟩ fun c => ?_
  · intro a b hab
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    simpa using QuotientGroup.eq.1 hab
  · intro c
    obtain ⟨a, ha⟩ := hp c.out
    refine ⟨QuotientGroup.mk a, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.comap p) a
    show (QuotientGroup.mk _ : Γ ⧸ K) = c
    rw [hk, map_mul, QuotientGroup.mk_mul_of_mem _ (show p k.1 ∈ K from k.2), ha, QuotientGroup.out_eq']
  · rw [extendCharacterByZero_conj_eq_of_coset_eq χ (QuotientGroup.out_eq' (QuotientGroup.mk (p c.out) : Γ ⧸ K)) (p g)]
    simp only [extendCharacterByZero, Subgroup.mem_comap, map_mul, map_inv]
    split_ifs with h
    · refine congrArg (fun z => (χ z : ℂ)) (Subtype.ext ?_)
      show p (c.out⁻¹ * g * c.out) = _
      simp
    · rfl

theorem main : ArtinGalois.LocalGlobalisation.LocalBrauerInduction := by
  intro x n V hfin
  let Γ := (V.ρ.toHomUnits).range
  let p : x.W →* Γ := (V.ρ.toHomUnits).rangeRestrict
  have hp : Function.Surjective p := (V.ρ.toHomUnits).rangeRestrict_surjective
  have hpv : ∀ w, ((p w : (LocalCorrespondence.Mat n)ˣ) : LocalCorrespondence.Mat n) = V.ρ w := fun w => rfl
  haveI : Finite Γ := by
    have : Finite (Set.range V.ρ) := hfin.to_subtype
    refine Finite.of_injective (fun a : Γ => (⟨(a.1 : LocalCorrespondence.Mat n), ?_⟩ : Set.range V.ρ)) ?_
    · obtain ⟨w, rfl⟩ := hp a
      exact ⟨w, rfl⟩
    · intro a b hab
      exact Subtype.ext (Units.ext (Subtype.ext_iff.1 hab))
  obtain ⟨I, hI, c, K, χ, -, hc⟩ := WeilDeligneTheory.Br.unpack (ArtinGaloisProofs.e_brauer.mem (fun g : Γ => (g.1 : LocalCorrespondence.Mat n)) fun a b => rfl)
  let q : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hopen : IsOpen (V.ρ.ker : Set x.W) := V.smooth
  refine ⟨Fintype.card I, fun i => c (q i), fun i => (K (q i)).comap p,
    fun i => (χ (q i)).comp (p.subgroupComap (K (q i))), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Subgroup.isOpen_mono (fun w (hw : V.ρ w = 1) => ?_) hopen
    have : p w = 1 := Subtype.ext (Units.ext hw)
    simp [this]
  · rw [Subgroup.index_comap_of_surjective _ hp]
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  · let μ := (χ (q i)).comp (p.subgroupComap (K (q i)))
    have : IsOpen ((μ.ker.map ((K (q i)).comap p).subtype : Subgroup x.W) : Set x.W) := by
      refine Subgroup.isOpen_mono (fun w (hw : V.ρ w = 1) => ?_) hopen
      have h1 : p w = 1 := Subtype.ext (Units.ext hw)
      refine ⟨⟨w, by simp [h1]⟩, ?_, rfl⟩
      show χ (q i) (p.subgroupComap (K (q i)) ⟨w, _⟩) = 1
      rw [show p.subgroupComap (K (q i)) ⟨w, _⟩ = 1 from Subtype.ext h1, map_one]
    convert this using 1
    ext w
    simp [μ, MonoidHom.mem_ker]
  · exact ⟨Nat.card (K (q i)), Nat.card_pos, fun h => by
      rw [MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]⟩
  intro y e m d U T hH hm hU hT w
  calc V.tr w = ∑ i, (c i : ℂ) * SymmetricPowerDeduction.indChar (K i) (χ i) (p w) := by rw [hc]; rfl
    _ = ∑ i, (c (q i) : ℂ) * SymmetricPowerDeduction.indChar (K (q i)) (χ (q i)) (p w) := (q.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by
      congr 1
      rw [← ind_inflate p hp]
      obtain ⟨hn, j, hs, hj⟩ := hT i
      generalize hX : (χ (q i)).comp (p.subgroupComap (K (q i))) = μ at *
      have hU' : ∀ w' w (h : w ∈ (K (q i)).comap p), (e i).Im w' w → (U i).tr w' = μ ⟨w, h⟩ := by
        intro w' w h he
        rw [← hX]
        exact hU i w' w h he
      have hr : (K (q i)).comap p = (iota (e i)).range := by
        ext z
        rw [hH i z]
        exact ⟨fun ⟨w', hw'⟩ => ⟨w', (iota_eq _ hw').symm⟩, fun ⟨w', hw'⟩ => ⟨w', hw' ▸ iota_im _ w'⟩⟩
      clear hX
      revert μ
      rw [hr]
      intro μ hU'
      obtain ⟨M, M', hl, hb, -⟩ := LocalCorrespondence.exAll' x (y i) (e i)
      have ov : LocalCorrespondence.ModelLiesOver (e i) M M' 1 := ⟨hl.1, one_mem _, fun z => by simpa using hb z⟩
      haveI : (iota (e i)).range.FiniteIndex := ⟨by rw [index_eq ov]; exact deg_ne ov⟩
      letI : Fintype (x.W ⧸ (iota (e i)).range) := Fintype.ofFinite _
      revert hn hs hj j hU'
      generalize U i = U₁
      revert U₁
      rw [hm i]
      intro U₁ hn j hs hj hU'
      rw [iSup_unique] at hs
      refine (tr_induced (iota (e i)) (T i).ρ U₁.ρ (j ()) (fun l => (hj ()).2 l _ (iota_im _ l)) hs ?_ μ
        (fun l => hU' l _ _ (iota_im _ l)) w).symm
      rw [hn, ← Nat.card_eq_fintype_card]
      simp [← index_eq ov, Subgroup.index]

end ArtinGaloisProofs.LocalBrauerInduction₂

namespace ArtinGalois.LocalGlobalisation
theorem localBrauerOfLocalLanglands_holds : ArtinGalois.LocalGlobalisation.LocalBrauerOfLocalLanglands := by
  unfold ArtinGalois.LocalGlobalisation.LocalBrauerOfLocalLanglands
  exact fun _ => ArtinGaloisProofs.LocalBrauerInduction₂.main
end ArtinGalois.LocalGlobalisation
