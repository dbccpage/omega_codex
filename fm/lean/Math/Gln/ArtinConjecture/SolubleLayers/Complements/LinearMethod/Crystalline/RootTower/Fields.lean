import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.GroundFields
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.Kurihara.Artin
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Relations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p}
  {C A : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[J.p] C] [NormedAlgebra (PadicAlgCl J.p) C]
  [NormedAlgebra ℂ_[J.p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl J.p) A] [IsScalarTower (PadicAlgCl J.p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[J.p] A] [IsScalarTower ℂ_[J.p] C A] [IsScalarTower (PadicAlgCl J.p) ℂ_[J.p] C]
  [NormedAlgebra (Ultra ℂ_[J.p]) C] [IsScalarTower ℂ_[J.p] (Ultra ℂ_[J.p]) C]
  {hF : Main.FamilyTheorems} {𝔰 : Fam.Source B} {R : Root J.p C A} {M : Model G B} {M' : Model G' B} (h2 : Main.PartB2 Δ) (hc : Δ.Large c) (inj : Function.Injective R.ι)
include hc inj

theorem Floor.isBC {f f'} (F : Floor hF 𝔰 R M f) (F' : Floor hF 𝔰 R M' f') (d : Down G G')
    (h : ∀ t, R.ι (f (algebraMap M.Y.𝕋 _ (M.e.symm (d.f (M'.e t))))) = R.ι (f' (algebraMap M'.Y.𝕋 _ t))) : (F.zeta h2).IsBC (F'.zeta h2) := by
  obtain ⟨j, _, onT, onW, rel⟩ := exists_rel M M' hF d.bc
  have := F.isLocal
  have := F'.isLocal
  refine ⟨.rfl, 𝔰.laws M.setting.κ_pos, ⟨j, Fam.Tr.scalars_ext (scalars M' hF) R.Λ (f.comp j) f' (fun t => inj ?_) fun w => inj ?_, rel⟩,
    fun z e => ⟨M.cst ⟨_, mu_mem hc e⟩, (F.lin _).trans ?_, fun x m => RingHom.congr_fun (M.exists_cst.choose_spec.2 x m.1) _⟩⟩
  · rw [RingHom.comp_apply, onT, h]
  · rw [RingHom.comp_apply, onW, F.lin, F'.lin]
  · rw [IsScalarTower.algebraMap_apply ℂ_[J.p] C A, IsScalarTower.algebraMap_apply ℂ_[J.p] (Ultra ℂ_[J.p]) C]

theorem nonempty_fields (cl : Main.CrystallineBoundaryPoints.Claims Δ) (low : G.D.F = Δ.d9.F) (eD : R.D = M.setting) (emb : (B.pr M.S.K R.g).emb = R.g) (φ : G.fam.TT → A)
    (ex : ∀ (G' : Main.Ground Δ c) (d : Down G G'), ∃ (M' : Model G' B) (f : _) (F : Floor hF 𝔰 R M' f),
      (∀ t, R.ι (f (algebraMap M'.Y.𝕋 _ t)) = φ (d.f (M'.e t))) ∧ (∀ a ∈ R.D.K, M'.S.IsNontrivialInGamma (a * R.γ * a⁻¹)) ∧ ∀ L, ∃ K, (F.zeta h2).IsKurihara₂ L K) :
    Nonempty R.Fields := by
  obtain ⟨T, hT, down, step⟩ := exists_tower M cl low hF hc
  have hM := Fam.Partner.moreF
  have d (L) := (nonempty_down hF hM (down L).some).some
  choose N f F comp good K hK using fun L => ex _ (d L)
  have eK (L) : (N L).S.K = M.S.K ⊓ L.1 := by rw [(d L).K_eq M, hT]
  have e₀ : (N ⟨_, .refl⟩).S.K = M.S.K := (eK _).trans (inf_of_le_left M.S.K_le_F)
  have eB : R.D.B = B := congrArg Setting.B eD
  refine ⟨{L // (B.pr (N L).S.K R.g).emb = R.g}, ⟨⟨_, .refl⟩, by rwa [e₀]⟩, fun L => (N L.1).setting, by rw [eD]; exact e₀, fun ⟨L, e⟩ => ?_,
    fun L l => ⟨_, K L.1 l⟩, ?_⟩
  · have bc := (d L).isBaseChange M (N L) h2
    obtain ⟨g, m, r⟩ := (N L).S.rot_surj 1
    rw [(N L).S.mem_Kω] at m
    refine ⟨?_, ?_, ?_, ?_, ?_, good L, e⟩ <;> rw [eD]
    exacts [bc.le, (d L).R_eq M _, ⟨g, m.1, (bc.ω_eq g m.1).symm.trans m.2, ((bc.rot_eq g m.1).symm.trans r).trans_ne one_ne_zero⟩]
  rintro ⟨L, e⟩ _ k μ ord ⟨s, ne⟩
  rw [eB] at k
  subst k
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[J.p] C).injective
  obtain ⟨L', st, h⟩ := exists_step (N L).setting μ ord ne
  lift L' to {F // Relation.ReflTransGen D.IsStep M.S.F F} using L.2.tail (by rw [← hT L (N L)]; exact st)
  obtain ⟨b⟩ := nonempty_down hF hM (step L L' (le_trans (α := LimitField J.p) st.galois.le (hT L (N L)).le)).some
  obtain ⟨gal, deg, ker, e'⟩ := h (N L').S.K (by rw [b.K_eq (N L), hT])
  have st : R.IsStep (N L).setting (N L').setting := ⟨gal, deg, by rw [eB]; exact ⟨s, (B.loc _ _ s).2, mt (ker s).2 ne⟩,
    by simpa [mul_assoc] using (N L).S.conj_mem_K (inv_mem (N L).S.c_mem_F) (b.isBaseChange (N L) (N L') h2).c_eq⟩
  refine ⟨⟨L', e'.trans e⟩, st, fun s => by rw [eB]; exact (ker s).2, fun l l' E => ((F L).isBC h2 hc inj (F L') b fun t => ?_).artin st E (hK L l) (hK L' l')⟩
  rw [comp, comp, RingEquiv.apply_symm_apply, Main.LayerFamilies.baseChangeMap_trans hF hM (d L).bc b.bc (d L').bc (Main.LayerFamilies.LayerGroundFields.ν_comp _ _ _)]; rfl

end ArtinSoluble.L.Crys.CrystallineJets
