import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.EmbeddingBijective
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.LocalRestrictionInduction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
open NumberField IsDedekindDomain Matrix Function
open scoped TensorProduct
noncomputable section
namespace ArtinSoluble.X.D9.SplitPlaceParameter
open LocalCorrespondence (lf WD)
variable {x y : LocalCorrespondence.LF} {n : ℕ}

open ArtinGaloisProofs.InducedTraceFormula in
theorem exists_places {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl K}
    (σ : Fin n → L →+* (lf v).Kb) (inj : Injective σ) (ov : ∀ a, ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v (σ a)) (deg : Module.finrank K L = n)
    (fix : ∀ (w : (lf v).W) a z, w.1.1 (σ a z) = σ a z) : ∃ (u : Fin n ≃ {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v})
      (e : ∀ a, LocalCorrespondence.Ext (lf v) (lf (u a).1)), ∀ a, (e a).Over ∧ (e a).deg = 1 ∧ ArtinGalois.InducedFamilyCharacter.Def (σ a) (e a) := by
  have M := ArtinGaloisProofs.LocalParameterResInd.chosenModel (lf v)
  have := Nat.finite_of_card_ne_zero ((card_emb (K := L) v).trans_ne Module.finrank_pos.ne')
  let f (a) : {σ : L →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} := ⟨σ a, ov a⟩
  let g (u : v.Extension (𝓞 L)) : {σ : L →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} := ⟨σU hL u, placeEmbedding_algebraMap hL u⟩
  have bf : Bijective f := Injective.bijective_of_nat_card_le (fun _ _ e => inj (congrArg Subtype.val e)) (by rw [card_emb, deg, Nat.card_fin])
  have eq (q : Σ u : v.Extension (𝓞 L), Quo hL M u) : cosetEmbeddingOverPlace hL M q = g q.1 := Subtype.ext (RingHom.ext fun z => by
    obtain ⟨a, e⟩ := bf.2 (g q.1)
    change (wOf hL M q.2).1.1 ((g q.1).1 z) = _
    rw [← e]; exact fix _ _ _)
  have be := cosetEmbeddingOverPlace_bijective (K := L) hL M
  have ne (u : v.Extension (𝓞 L)) : Nonempty (Quo hL M u) := (Nat.card_pos_iff.1 ((quo_card hL M u).symm ▸ deg_pos hL u)).1
  have bg : Bijective g := ⟨fun a b e => congrArg Sigma.fst (@be.1 ⟨a, (ne a).some⟩ ⟨b, (ne b).some⟩ (by rwa [eq, eq])),
    be.2.forall.2 fun q => ⟨_, (eq q).symm⟩⟩
  let u := (Equiv.ofBijective f bf).trans (Equiv.ofBijective g bg).symm
  refine ⟨u, fun a => eE hL (u a), fun a => ⟨over_eE hL (u a), (quo_card hL M (u a)).symm.trans (Nat.card_eq_one_iff_unique.2
    ⟨⟨fun b c => sigma_mk_injective (β := Quo (K := L) hL M) (be.1 (by rw [eq, eq]))⟩, ne _⟩), ?_⟩⟩
  rw [← show σU hL (u a) = σ a from congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply g bg (f a))]
  exact σU_def hL (u a)

theorem comm1 {R : Type} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) : A * B = B * A := by
  ext i j; simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem N_eq (V : WD x 1) : V.N = 0 := by
  ext i j; simpa [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.trace] using (isNilpotent_trace_of_isNilpotent V.nil).eq_zero

open ArtinGaloisProofs.DescentAtP in
theorem lt_iff (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) (z) : spectralNorm x.K x.Kb z < 1 ↔ spectralNorm y.K y.Kb (e.b z) < 1 :=
  ⟨LocalCorrespondence.ExtensionUniformizerNorm.fwd_lt e, fun k => by simpa [extInv] using LocalCorrespondence.ExtensionUniformizerNorm.fwd_lt (extInv e h) k⟩

open ArtinGaloisProofs.DescentAtP in
theorem exists_char (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) (P : WD y 1) :
    ∃ U : WD x 1, (∀ w' w, e.Im w' w → U.ρ w = P.ρ w') ∧ ∀ w, ∃ w', e.Im w' w := by
  obtain ⟨U, X, -, k⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex (extInv e h) P
  exact ⟨U, fun w' w i => X.mul_left_inj.1 ((k w w' (extInv_im e h i)).trans (comm1 _ _)),
    fun w => (hL.2.1.2.1 _ _ (extInv e h) w).exists.imp fun _ => im_of_inv e h⟩

theorem exists_ind {y : Fin n → LocalCorrespondence.LF} (e : ∀ a, LocalCorrespondence.Ext x (y a)) (h : ∀ a, (e a).deg = 1) (P : ∀ a, WD (y a) 1) (U : Fin n → WD x 1)
    (eq : ∀ a w' w, (e a).Im w' w → (U a).ρ w = (P a).ρ w') (ex : ∀ a w, ∃ w', (e a).Im w' w) : ∃ V : WD x n, WD.IsInd e P V ∧ WD.IsSum U 0 V := by
  obtain ⟨V, H⟩ := ArtinGaloisProofs.LocalParameterResInd.ind_ex (n := n) e P (by simp [h])
  refine ⟨V, H, by simp, ?_⟩
  obtain ⟨-, j, top, H⟩ := H
  have k (a w) : V.ρ w * j a = j a * (U a).ρ w := by obtain ⟨w', i⟩ := ex a w; rw [eq a w' w i, (H a).2 w' w i]
  refine ⟨j, top_unique (top.ge.trans (iSup_mono fun a => iSup_le fun w => ?_)), fun a => ⟨by rw [(H a).1, N_eq, N_eq], fun w => by simp [k, LocalCorrespondence.LF.nrm]⟩⟩
  rw [k, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _

theorem exists_diag {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    V.N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ w, (diagonal fun a => (U a).ρ w 0 0) * X.1 = X.1 * V.ρ w := by
  obtain ⟨-, j, top, H⟩ := h
  obtain ⟨X, e⟩ : IsUnit (Matrix.of fun b a => j a b 0) := mulVec_surjective_iff_isUnit.1 <|
    (LinearMap.range_eq_top (f := mulVecLin _)).1 <| top_unique <| top.ge.trans <| iSup_le fun a => by
      rintro _ ⟨c, rfl⟩; exact ⟨Pi.single a (c 0), by ext; simp [mulVec, dotProduct, mul_comm, Pi.single_apply]⟩
  refine ⟨X.mul_left_eq_zero.1 ?_, X⁻¹, fun w => (SemiconjBy.units_inv_symm_left ?_).symm⟩
  · ext b a; simpa [e, N_eq, Matrix.mul_apply] using congrFun₂ (H a).1 b 0
  · refine Matrix.ext fun b a => ?_
    rw [mul_diagonal]; simpa [e, LocalCorrespondence.LF.nrm, Matrix.mul_apply] using congrFun₂ ((H a).2 w).symm b 0

def dg (R : Type) [CommRing R] : (Fin n → Matrix (Fin 1) (Fin 1) R) →* Matrix (Fin n) (Fin n) R where
  toFun A := diagonal fun a => A a 0 0
  map_one' := by simp
  map_mul' _ _ := by simp [Matrix.mul_apply]

theorem diagonal_rankOneBlocks_map {R S : Type} [CommRing R] [CommRing S] (f : R → S) (h : f 0 = 0) (A : Fin n → Matrix (Fin 1) (Fin 1) R) :
    (dg R A).map f = dg S fun a => (A a).map f := diagonal_map h

theorem isWeilDeligne_sum {p : ℕ} [Fact p.Prime] (hn : 0 < n) {H} {ρ : PadicHodge.LRep p n} {ψ : Fin n → PadicHodge.LRep p 1} 
    {r : Fin n → PadicHodge.Γ p → Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)} {N : Fin n → Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)}
    (h : ∀ a, PadicHodge.IsWeilDeligneRepOf H (ψ a) (r a) (N a)) (e : ∀ g ∈ H, (ρ g).1 = dg _ fun a => (ψ a g).1) :
    PadicHodge.IsWeilDeligneRepOf H ρ (fun g => dg _ fun a => r a g) (dg _ N) := by
  choose rep H' W o le fix hN hr using h
  have act (g) (m : g ∈ H) : PadicHodge.act PadicHodge.σS ρ g (dg _ fun a => (W a).1) = dg _ fun a => PadicHodge.act PadicHodge.σS (ψ a) g (W a).1 := by
    rw [PadicHodge.act, e g m, diagonal_rankOneBlocks_map _ (map_zero _), diagonal_rankOneBlocks_map _ (map_zero _), ← map_mul]; rfl
  obtain ⟨X, hX⟩ := (Pi.isUnit_iff.2 fun a => (W a).isUnit).map (dg _)
  refine ⟨⟨(rep ⟨0, hn⟩).1, fun g m k m' => Units.ext ?_, .congr ?_ e⟩, ⨅ a, H' a, X, by simpa using isOpen_iInter_of_finite o,
    iInf_le_of_le _ (le ⟨0, hn⟩), fun g m => ?_, ?_, fun g m c d k => ?_⟩
  · rw [Units.val_mul, e _ (H.mul_mem m m'), e g m, e k m', ← map_mul]; simp only [(rep _).2.1 g m k m']; rfl
  · exact (show Continuous (dg (n := n) (PadicHodge.Qp p)) from (continuous_pi fun a => (continuous_apply a).matrix_elem 0 0).matrix_diagonal).comp_continuousOn
      (continuousOn_pi.2 fun a => (rep a).2.2)
  · rw [Subgroup.mem_iInf] at m
    rw [hX, act g (le _ (m ⟨0, hn⟩))]; exact congrArg _ (funext fun a => fix a g (m a))
  · rw [hX, diagonal_rankOneBlocks_map _ (map_zero _), diagonal_rankOneBlocks_map _ (map_zero _), ← map_mul]; exact congrArg _ (funext hN)
  · rw [hX, act g m, diagonal_rankOneBlocks_map _ (iterate_map_zero _ _), diagonal_rankOneBlocks_map _ (iterate_map_zero _ _), diagonal_rankOneBlocks_map _ (map_zero _), ← map_mul]
    exact congrArg _ (funext fun a => hr a g m c d k)

end ArtinSoluble.X.D9.SplitPlaceParameter
