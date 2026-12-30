import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
structure SelmerClassInputs : Prop where
  Dual_inv_res : type_of% @ArtinSoluble.Dual.inv_res
  Lines_card_symbols : type_of% @ArtinSoluble.Lines.card_symbols
  Coh_unram_vanish : type_of% @ArtinSoluble.DiscreteCohomology.unram_vanish
  PT_sumL : type_of% @ArtinSoluble.PoitouTate₃.sum_limitLocalInvariant_eq_zero
  MatRep_IsRep_selIdeal_base : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetIdeal_base
  Dual_pair_flip : type_of% @ArtinSoluble.Dual.pair_flip
  MatRep_IsRep_exists_presents_Z1 : type_of% @ArtinSoluble.MatRep.IsRep.exists_presents_Z1
  PT_E2_inv : type_of% @ArtinSoluble.PoitouTate₃.E2.inv
  Cheb_chebotarev : type_of% @ArtinSoluble.Cheb.chebotarev
  Cheb_exists_aux_prime : type_of% @ArtinSoluble.Cheb.exists_aux_prime
  MatRep_Lined_selIdeal_eq : type_of% @ArtinSoluble.MatRep.Lined.selIdeal_eq
  Cheb_exists_qPlace : type_of% @ArtinSoluble.Cheb.exists_qPlace
  chebotarev : type_of% @ArtinSoluble.chebotarev
  MatRep_IsRep_presents_Z1_extend : type_of% @ArtinSoluble.MatRep.IsRep.presents_Z1_extend
  Model_counts_Z1 : type_of% @ArtinSoluble.Model.counts_cocycle_symbol
  MatRep_Lined_exists_galMat : type_of% @ArtinSoluble.MatRep.Lined.exists_galMat
  Lines_kos_surj : type_of% @ArtinSoluble.Lines.kos_surj
  PoitouTate_shaL : type_of% @ArtinSoluble.PoitouTate₃.sha_two_vanishes_limitField
  PT_locQ : type_of% @ArtinSoluble.PoitouTate₃.localDuality_numberField
  Dual_mem_B1_of_pair : type_of% @ArtinSoluble.Dual.mem_B1_of_pair
  Selmer_finrank_Sel_regular : type_of% @ArtinSoluble.Selmer.finrank_Sel_regular
  MatRep_IsRep_selIdeal_extend : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetIdeal_extend
  Dual_inv_surj : type_of% @ArtinSoluble.Dual.inv_surj
  Selmer_selDet_ne_zero_iff : type_of% @ArtinSoluble.Selmer.selDet_ne_zero_iff
  Cheb_chebotarev_seq : type_of% @ArtinSoluble.Cheb.chebotarev_seq
  Chebotarev₂ : type_of% @ArtinSoluble.ClassicalResults.chebotarev
  PT_locL : type_of% @ArtinSoluble.PoitouTate₃.localDuality_limitField
  MatRep_IsRep_span_selDet : type_of% @ArtinSoluble.MatRep.IsRep.span_selDet
  PoitouTate₂ : type_of% @ArtinSoluble.ClassicalResults.poitouTate
  Dual_pair_eq_zero_right : type_of% @ArtinSoluble.Dual.pair_eq_zero_right
  Lines_exists_koszulModel : type_of% @ArtinSoluble.Lines.exists_koszulModel
  ShaTwoVanishing : type_of% @ArtinSoluble.ClassicalResults.sha_two_vanishes_of_dual_sha_one
  Dual_trace_eq_zero_iff : type_of% @ArtinSoluble.Dual.trace_eq_zero_iff
  Selmer_finrank_selCocycles : type_of% @ArtinSoluble.Selmer.finrank_selmerCocyclesTrivialOn
  Dual_trace_add : type_of% @ArtinSoluble.Dual.trace_add
  MatRep_IsRep_selIdeal_map : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetIdeal_map
  Lines_exists_stageModel : type_of% @ArtinSoluble.Lines.exists_stageModel
  Place_exists_unramChar : type_of% @ArtinSoluble.Place.exists_unramChar
  Cheb_isDeep_iff : type_of% @ArtinSoluble.Cheb.isDeep_iff
  Cheb_chebotarevQ : type_of% @ArtinSoluble.Cheb.chebotarevQ
  Selmer_reciprocity' : type_of% @ArtinSoluble.Selmer.reciprocity'
  Dual_hasse : type_of% @ArtinSoluble.Dual.hasse
  PT_eulerL : type_of% @ArtinSoluble.PoitouTate₃.eulerL
  Dual_pair_eq_zero_of_unram : type_of% @ArtinSoluble.Dual.pair_eq_zero_of_unram
  PT_isInvL : type_of% @ArtinSoluble.PoitouTate₃.isInvL
  Model_counts_local : type_of% @ArtinSoluble.Model.counts_local
  MatRep_Lined_galVec_add_prime : type_of% @ArtinSoluble.MatRep.Lined.galVec_add_prime
  PT_ev_inv : type_of% @ArtinSoluble.PoitouTate₃.ev_inv
  Selmer_selIdeal_prodRev : type_of% @ArtinSoluble.Selmer.selIdeal_prodRev
  MatRep_Lined_galVec_map : type_of% @ArtinSoluble.MatRep.Lined.galVec_map
  Selmer_selIdeal_res_quadratic : type_of% @ArtinSoluble.Selmer.selIdeal_res_quadratic
  Dual_inv_deep : type_of% @ArtinSoluble.Dual.inv_deep
  Selmer_finrank_Sel : type_of% @ArtinSoluble.Selmer.finrank_Sel
  MatRep_IsRep_selDet_localHom : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetGenerator_localHom
  MatRep_Lined_galVec_comp : type_of% @ArtinSoluble.MatRep.Lined.galVec_comp
  Selmer_finrank_cocycles : type_of% @ArtinSoluble.Selmer.finrank_cocycles
  Dual_inv_add : type_of% @ArtinSoluble.Dual.inv_add
  PT_tr_bd2 : type_of% @ArtinSoluble.PoitouTate₃.tr_bd2
  Dual_inv_of_trace : type_of% @ArtinSoluble.Dual.inv_of_trace
  Place_IsFixed_exists_qPlace : type_of% @ArtinSoluble.Place.IsFixed.exists_qPlace
  PT_sys : type_of% @ArtinSoluble.PoitouTate₃.sys
  Cheb_exists_coords : type_of% @ArtinSoluble.Cheb.exists_coords
  PT_bdd_local : type_of% @ArtinSoluble.PoitouTate₃.bdd_local
  MatRep_IsRep_isContCocycle_extend : type_of% @ArtinSoluble.MatRep.IsRep.isContCocycle_extend
  exists_mem_I_eps_eq : type_of% @ArtinSoluble.exists_mem_I_eps_eq
  IsBalanced_exists_model : type_of% @ArtinSoluble.IsBalanced.exists_model
  Selmer_selIdeal_relax : type_of% @ArtinSoluble.Selmer.selIdeal_relax
  Selmer_sum_commutator : type_of% @ArtinSoluble.Selmer.sum_commutator
  Dual_trace_surj : type_of% @ArtinSoluble.Dual.trace_surj
  Selmer_selIdeal_mul : type_of% @ArtinSoluble.Selmer.selIdeal_mul
  MatRep_IsRep_exists_presents_dual : type_of% @ArtinSoluble.MatRep.IsRep.exists_presents_dual
  Selmer_span_selDet : type_of% @ArtinSoluble.Selmer.span_selDet
  PT_invL_tame : type_of% @ArtinSoluble.PoitouTate₃.limitLocalInvariant_tame
  Dual_pair_add_left : type_of% @ArtinSoluble.Dual.pair_add_left
  Lines_finite_symbols : type_of% @ArtinSoluble.Lines.finite_symbols
  Dual_trace_map : type_of% @ArtinSoluble.Dual.trace_map
  MatRep_IsRep_exists_presents_H1 : type_of% @ArtinSoluble.MatRep.IsRep.exists_presents_H1
  MatRep_Lined_form_ne_zero_iff : type_of% @ArtinSoluble.MatRep.Lined.form_ne_zero_iff
  Cheb_exists_mem_I_eps_eq : type_of% @ArtinSoluble.Cheb.exists_mem_I_eps_eq
  GreenbergWiles₂ : type_of% @ArtinSoluble.ClassicalResults.greenberg_wiles_formula
  Dual_sum_inv : type_of% @ArtinSoluble.Dual.sum_inv
  Coh_unram_mem_B2 : type_of% @ArtinSoluble.DiscreteCohomology.unram_mem_B2
  MatRep_IsGalMat_map : type_of% @ArtinSoluble.MatRep.IsGalMat.map
  MatRep_Lined_mem_range_cobd : type_of% @ArtinSoluble.MatRep.Lined.mem_range_cobd
  PT_exists_detect : type_of% @ArtinSoluble.PoitouTate₃.exists_detect
  Cheb_exists_inert : type_of% @ArtinSoluble.Cheb.exists_inert
  MatRep_IsRep_isSymbol_extend : type_of% @ArtinSoluble.MatRep.IsRep.isSymbol_extend
  MatRep_Lined_galVec_comp_embedding : type_of% @ArtinSoluble.MatRep.Lined.galVec_comp_embedding
  MatRep_IsRep_presents_H1_extend : type_of% @ArtinSoluble.MatRep.IsRep.presents_H1_extend
  Place_IsFrob_isDeep_iff : type_of% @ArtinSoluble.Place.IsFrob.isDeep_iff
  PT_invL_deep : type_of% @ArtinSoluble.PoitouTate₃.limitLocalInvariant_of_isDeep
  PT_ev_degree : type_of% @ArtinSoluble.PoitouTate₃.ev_degree
  MatRep_Lined_galVec_eq : type_of% @ArtinSoluble.MatRep.Lined.galVec_eq
  Dual_card_pairs : type_of% @ArtinSoluble.Dual.card_pairs
  MatRep_IsRep_selDet_extend : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetGenerator_extend
  Cheb_exists_unramChar : type_of% @ArtinSoluble.Cheb.exists_unramChar
  Selmer_selIdeal_res_abelian : type_of% @ArtinSoluble.Selmer.selIdeal_res_abelian
  Lines_card_lifted : type_of% @ArtinSoluble.Lines.card_lifted
  Dual_mem_B2_of_unram : type_of% @ArtinSoluble.Dual.mem_B2_of_unram
  Dual_inv_eq_zero_iff : type_of% @ArtinSoluble.Dual.inv_eq_zero_iff
  PT_wilesL : type_of% @ArtinSoluble.PoitouTate₃.wilesL
  Selmer_finite_cocycles : type_of% @ArtinSoluble.Selmer.finite_cocycles
  Model_counts_balanced : type_of% @ArtinSoluble.Model.counts_balanced
  Dual_sum_pair : type_of% @ArtinSoluble.Dual.sum_pair
  Cheb_exists_inert_field : type_of% @ArtinSoluble.Cheb.exists_inert_field
  Selmer_span_Xi_insert : type_of% @ArtinSoluble.Selmer.span_Xi_insert
  Selmer_selIdeal_res_pExt : type_of% @ArtinSoluble.Selmer.selIdeal_res_pExt
  Coh_unram_Z1_exists : type_of% @ArtinSoluble.DiscreteCohomology.exists_unramified_cocycle_frobenius_eq
  MatRep_Lined_galVec_ne_zero_iff : type_of% @ArtinSoluble.MatRep.Lined.galVec_ne_zero_iff
  MatRep_IsRep_exists_presents_local : type_of% @ArtinSoluble.MatRep.IsRep.exists_presents_local
  MatRep_Lined_galVec_eq_of_hasModel : type_of% @ArtinSoluble.MatRep.Lined.galVec_eq_of_hasModel
  Selmer_selIdeal_level : type_of% @ArtinSoluble.Selmer.selIdeal_level
  Selmer_selIdeal_res_of : type_of% @ArtinSoluble.Selmer.selIdeal_res_of
  PT_oneL : type_of% @ArtinSoluble.PoitouTate₃.exists_global_cocycle_of_orthogonal
  PT_exists_unr : type_of% @ArtinSoluble.PoitouTate₃.exists_unr
  AbsoluteGalois_chebotarev : type_of% @ArtinSoluble.GQ.chebotarev
  PT_invL_res : type_of% @ArtinSoluble.PoitouTate₃.limitLocalInvariant_res
  PT_up2 : type_of% @ArtinSoluble.PoitouTate₃.up2
  chebotarevQ : type_of% @ArtinSoluble.chebotarevQ
  MatRep_IsRep_selDet_map : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetGenerator_map
  Selmer_selIdeal_congr : type_of% @ArtinSoluble.Selmer.selIdeal_congr
  MatRep_exists_isGalMat : type_of% @ArtinSoluble.MatRep.exists_isGalMat
  Lines_exists_galMat : type_of% @ArtinSoluble.Lines.exists_galMat
  Cheb_exists_inert_seq : type_of% @ArtinSoluble.Cheb.exists_inert_seq
  Dual_hasse_level : type_of% @ArtinSoluble.Dual.hasse_level
  Dual_card_Z1_local : type_of% @ArtinSoluble.Dual.card_Z1_local_euler_characteristic
  Dual_inv_map : type_of% @ArtinSoluble.Dual.inv_map
  MatRep_Lined_exists_chart : type_of% @ArtinSoluble.MatRep.Lined.exists_chart
  Lines_sum_pair_lines : type_of% @ArtinSoluble.Lines.sum_pair_lines
  Dual_pair_eq_zero_left : type_of% @ArtinSoluble.Dual.pair_eq_zero_left
  Selmer_selIdeal_tate : type_of% @ArtinSoluble.Selmer.selIdeal_tate
  Marked_IsDeep_exists_coords : type_of% @ArtinSoluble.Marked.IsDeep.exists_coords
  Dual_pair_deep : type_of% @ArtinSoluble.Dual.pair_deep
  MatRep_Lined_galVec_union : type_of% @ArtinSoluble.MatRep.Lined.galVec_union
  PT_ev_extend : type_of% @ArtinSoluble.PoitouTate₃.ev_extend
  PT_invL_map : type_of% @ArtinSoluble.PoitouTate₃.limitLocalInvariant_map
  Selmer_selIdeal_prod : type_of% @ArtinSoluble.Selmer.selIdeal_prod
  Selmer_XiTilde_eq_Xi : type_of% @ArtinSoluble.Selmer.XiTilde_eq_Xi
  MatRep_IsRep_selDet_base : type_of% @ArtinSoluble.MatRep.IsRep.selmerDetGenerator_base
  MatRep_IsRep_cocycles_extend : type_of% @ArtinSoluble.MatRep.IsRep.cocycles_extend
  Selmer_span_Xi_level : type_of% @ArtinSoluble.Selmer.span_Xi_level
  Dual_pair_add_right : type_of% @ArtinSoluble.Dual.pair_add_right
  MatRep_IsRep_exists_square : type_of% @ArtinSoluble.MatRep.IsRep.exists_square
  Lines_exists_kosPair : type_of% @ArtinSoluble.Lines.exists_kosPair
  Dual_pair_map : type_of% @ArtinSoluble.Dual.pair_map
  LocalEulerCharacteristic : type_of% @ArtinSoluble.ClassicalResults.localEuler
  Selmer_reciprocity : type_of% @ArtinSoluble.Selmer.reciprocity
  Krasner₂ : type_of% @ArtinSoluble.ClassicalResults.krasner
  Dual_mem_B2_of_degree : type_of% @ArtinSoluble.Dual.mem_B2_of_degree
  Selmer_XiTilde_conj_tate : type_of% @ArtinSoluble.Selmer.XiTilde_conj_tate
  Model_counts_H1 : type_of% @ArtinSoluble.Model.counts_H1
  Dual_exists_global : type_of% @ArtinSoluble.Dual.exists_global
variable {p : ℕ} [Fact p.Prime]
def Reg {K : LimitField p} {ν κ : Type} [Fintype ν] [DecidableEq ν] [Field κ] (A : Type) [CommRing A] [Algebra A κ]
    (W : MatRep K.toSubgroup ν κ) (E : ImagQuad p) (S : Set (Place p)) : Prop :=
  (∀ v ∈ S \ E.P, localInv W.lin v = ⊥) ∧ ∀ v ∈ E.P, localInv (W.tate A).lin v = ⊥
structure New (K : LimitField p) (S : Set (Place p)) {ι : Type} (Q : ι → Marked p) : Prop where
  kind : ∀ i, Tame (Q i).w ∨ (Q i).w.IsDeep K
  tau : ∀ i, (Q i).w.IsTau K (Q i).τ
  frob : ∀ i, (Q i).w.IsFrob K (Q i).φ
  not_mem : ∀ i, (Q i).w ∉ S
  inj : ∀ i j, ∀ g ∈ K, g • (Q i).w = (Q j).w → i = j
def HasLines {K : LimitField p} {ν R ι : Type} [Fintype ν] [DecidableEq ν] [CommRing R] (W : MatRep K.toSubgroup ν R)
    (Q : ι → Marked p) (ℓ : ι → ν → R) (X Y : ι → R) : Prop :=
  ∀ i, (∀ g : K.toSubgroup, (g : 𝔾 p) ∈ (Q i).w.I → (Q i).w.tame g = 0 → W g = 1) ∧
    IsLineMat (W (Lines.inK K (Q i).τ)) (W (Lines.inK K (Q i).φ)) (ℓ i) (X i) (Y i)
def SelmerClassCharacterization : Prop := SelmerClassInputs → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (E : ImagQuad p) (K : LimitField p), K ≤ E.E →
  (∀ g ∈ K, PadicInt.toZMod (eps p g : ℤ_[p]) = 1) → ∀ (S : Set (Place p)), IsLevel K S →
  ∀ (A R ν ι : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [IsLocalRing R] [Algebra A R] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι] (W : MatRep K.toSubgroup ν R) (Q : ι → Marked p) (ℓ : ι → ν → R) (X Y : ι → R),
  (p : R) ∈ nonunits R → New K S Q → W.IsRep A (S ∪ Lines.primes K Q) → HasLines W Q ℓ X Y →
  (∀ i, X i ∈ nonunits R ∧ Y i ∈ nonunits R) →
  ∃ M : GalMat R ι,
    W.selmerDetIdeal A (S ∪ Lines.primes K Q) ((S ∪ Lines.primes K Q) \ E.P) = Ideal.span {M.form X Y} ∧
    ∀ (κ : Type) [Field κ] [CharP κ p] [Algebra A κ] (f : R →+* κ), (∀ a, f (algebraMap A R a) = algebraMap A κ a) →
      Reg A (W.map f) E S → (∀ i, (Q i).w.IsFixed → f (X i) = 0) →
      ∃ c : (Fin M.n ⊕ ι → κ) →ₗ[κ] K.toSubgroup → ν → κ,
        let N := (fromRows M.B (M.rows X Y)).map f
        let Z := (W.map f).selmerCocyclesTrivialOn A (S ∪ Lines.primes K Q) (S \ E.P)
        (∀ x, N *ᵥ x = 0 → c x ∈ Z ∧ (c x ∈ LinearMap.range (cobd (W.map f).lin) → x = 0) ∧
          ∀ i, f (X i) = 0 → f (Y i) = 0 → ∀ k, (k = .inl i ∨ k = .inr i) →
            Lines.sf K Q (fun i => f ∘ ℓ i) (c x) k = ((M.C.map f) *ᵥ x) k) ∧
        ∀ z ∈ Z, ∃ x, N *ᵥ x = 0 ∧ z - c x ∈ LinearMap.range (cobd (W.map f).lin)

end ArtinGalois.ReciprocityTheoremAssembly
