import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.da
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
lemma cusp_eq_of_isobaric_singleton_eq {hn : 0 < n} {π π' : Cusp K (Fin n)} (h : ({cf π hn} : Isob K) = {cf π' hn}) : π = π' :=
  eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 h))).2
lemma unit_one {hn : 0 < n} {π : Cusp K (Fin n)} (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} := fun _ m =>
  Multiset.mem_singleton.1 m ▸ u
lemma single_of {B : Isob K} {v β} (h : isobaricSupport B v = {β}) {N : ℕ} (r : AutomorphicTensorProduct.rank B = N) :
    ∃ (hN : 0 < N) (π : Cusp K (Fin N)), B = {cf π hN} := by
  have ne : ∀ π : AutomorphicTensorProduct.CF K, 1 ≤ (supp (localComponentClass π.f v)).card := fun π => Multiset.card_pos.2 fun e => by
    have := BaseChangeAndInduction.rk_supp (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)
    rw [e] at this
    exact (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v).ne this
  have c : B.card ≤ 1 := by
    have := congrArg Multiset.card h
    rw [isobaricSupport, Multiset.card_bind, Multiset.card_singleton] at this
    exact this ▸ (by simpa using Multiset.card_nsmul_le_sum (s := B.map _) (Multiset.forall_mem_map_iff.2 fun π _ => ne π))
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm c (Multiset.card_pos.2 (by rintro rfl; simp [isobaricSupport] at h)))
  obtain rfl : π.rk = N := by simpa [AutomorphicTensorProduct.rank] using r
  exact ⟨π.2, π.f, rfl⟩
lemma supercuspidal_of_support_eq_singleton (S : Sp) (hn : 0 < n) {π : Cusp K (Fin n)} {v β} (h : isobaricSupport {cf π hn} v = {β}) : Cu (localComponentClass π v) := by
  obtain ⟨-, -, G, d, p, -⟩ := S.glob K n π v hn
  have c : Cu β := BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport _ v β (h ▸ Multiset.mem_singleton_self _)
  rwa [← (AutomorphicTensorProduct.genericClassSegments_holds _ _ _ G (hn.trans_eq d.symm) p).2.2.2 β c.pos (c.gp G) (c.supp.trans (h.symm.trans (BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅ _ _)))]
lemma isWeakInduction_unique₂ (S : Sp) {h : K ≤ K'} {X : Isob K'} {B B' : Isob K} (u : AutomorphicTensorProduct.Unit B) (u' : AutomorphicTensorProduct.Unit B') (b : IsWeakAutomorphicInduction h X B)
    (b' : IsWeakAutomorphicInduction h X B') : B = B' := S.smo _ _ _ u u' (by
  filter_upwards [b, b', BaseChangeAndInduction.ae_card S.glob B, BaseChangeAndInduction.ae_card S.glob B'] with v e e' c c'
  exact BaseChangeAndInduction.eq_of_eulerPoly_eq c.2 c'.2 (e.trans e'.symm))
lemma IsAutomorphicInduction₂.wbc {h : K ≤ K'} {X B} (I : IsAutomorphicInduction₂ K h X B) (N : Nor K K') {ι : Type} [Fintype ι] {t : ι → G} (R : Reps K K' t) :
    WBC h B (∑ i, cjI (rs K' (t i)) X) := by
  obtain ⟨ι', _, t', R', b⟩ := I.bc
  rwa [R.sum R' (fun g => cjI (rs K' g) X) fun g hg g' e => by rw [restrictAut_eq_of_mul_inv_mem N h hg e]]
lemma conj_eq_self_of_weakBaseChange (S : Sp) {h : K ≤ K'} (N : Nor K K') {hn : 0 < n} {A₀ : Cusp K (Fin n)} {A : Cusp K' (Fin n)} (u : A.Unitary)
    (b : WBC h {cf A₀ hn} {cf A hn}) {g : G} (hg : g ∈ Gal K) : A.cj (rs K' g) = A := by
  have := ((S.wops K K' h _ 0 _ 0).2 b).2.2.2.2.1 1 (rs K' g) fun x =>
    Subtype.ext ((coe_rs_apply N hg _).trans (mem_Gal.1 hg _ x.2))
  rw [isobaricConj_one] at this
  exact cusp_eq_of_isobaric_singleton_eq (hn := hn) (weakBaseChange_unique₃ S (unitary_isobaricConj _ (unit_one (hn := hn) u)) (unit_one u) this b)
lemma sph_tw {π : Cusp K (Fin n)} {κ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (s : (π.loc v).Sph) (u : (κ.cusp.loc v).Sph) :
    ((π.tw κ).loc v).Sph ∧ ∃ z, lch κ v = nu _ z := by
  obtain ⟨z, e⟩ := SimpleTraceFormula.Glob.unr_nu (ptV K v) (lch κ v) fun y hy => (LocalCoefficients.BaseChangeRankOne.one_loc κ v).sph.1 u y (kb.norm_one hy)
  refine ⟨sph_pull (x := ptV K v) (c := RingEquiv.refl _) ⟨fun _ => rfl, rfl⟩ ?_ (AutomorphicRepresentationsGL.Lc.sph_tw (x := ptV K v) s z), z, e⟩
  exact ((BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist π v κ).trans (e ▸ BaseChangeAndInduction.tw_nu z _)).trans (BaseChangeAndInduction.pull_id _).symm
lemma support_isobaric_singleton_twist (hn : 0 < n) (π : Cusp K (Fin n)) (κ : Hecke K) (v) :
    isobaricSupport {cf (π.tw κ) hn} v = (supp (localComponentClass π v)).map (tw (lch κ v)) :=
  (BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist κ {cf π hn} v).trans (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅])
lemma csd_of_isWeakInduction (S : Sp) {h : K ≤ K'} (fK : Fd K) {hn : 0 < n} {A : Cusp K' (Fin n)} {κ : Hecke K'} {N : ℕ} {hN : 0 < N}
    {B : Cusp K (Fin N)} (u : B.Unitary) (ai : IsWeakAutomorphicInduction h {cf (A.tw κ) hn} {cf B hN}) (hA : IsUnitaryConjSelfDual A) (hκ : IsUnitaryConjSelfDual κ.cusp) : IsUnitaryConjSelfDual B := by
  obtain ⟨_, -⟩ := fd_cm K fK
  obtain ⟨-, _, hA⟩ := hA
  obtain ⟨-, _, hκ⟩ := hκ
  obtain ⟨c, hc⟩ := ke.conj_ex
  obtain ⟨-, -, d, -, cj⟩ := (S.wops K K' h _ 0 _ 0).1 ai
  have := cj (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj K').toRingEquiv fun x => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)
  have e : cjI (IsCMField.complexConj K').toRingEquiv {cf (A.tw κ) hn} = AutomorphicTensorProduct.dualI {cf (A.tw κ) hn} := by
    rw [LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp, LocalCoefficients.Lift.cusp_dual] at hκ
    refine congrArg (fun x => ({cf x hn} : Isob K')) ?_
    show (A.tw κ).cj _ = (A.tw κ).dual
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, AutomorphicRepresentationsGL.dual_tw, hA]
    exact congrArg _ (Hecke.hecke_cusp_injective hκ)
  exact ⟨u, inferInstance, cusp_eq_of_isobaric_singleton_eq (hn := hN) (isWeakInduction_unique₂ S (unitary_isobaricConj _ (unit_one (hn := hN) u))
    (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (unit_one (hn := hN) u)) (e ▸ this) d)⟩
lemma sum_emb {c : ℕ} {σ : Fin c → G} (h : K ≤ K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (φ : Qb →+* ℂ) (F : (K' →+* ℂ) → Multiset ℂ) :
    ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = rsC K φ), F φ' =
      ∑ j, F (rsC K' (φ.comp (σ j : Qb →+* Qb))) := by
  refine (Finset.sum_bij (fun j _ => rsC K' (φ.comp (σ j : Qb →+* Qb))) (fun j _ => ?_) (fun i _ j _ e => ?_)
    (fun φ' m => ?_) fun _ _ => rfl).symm
  · exact Finset.mem_filter.2 ⟨by simp, RingHom.ext fun x => congrArg φ (mem_Gal.1 (h1 j) _ x.2)⟩
  · refine (h2 _ (h1 j)).unique (mem_Gal.2 fun x hx => ?_) (by simp)
    have : σ i x = σ j x := φ.injective (DFunLike.congr_fun e ⟨x, hx⟩)
    show (σ i)⁻¹ (σ j x) = x
    rw [← this]; exact (σ i).symm_apply_apply x
  · obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ'
    obtain ⟨g, hg, e⟩ := AutomorphicRepresentationsGL.exists_g (k := K) (j := φ) (j' := ψ) (RingHom.ext fun x =>
      (hψ (incl h x)).trans (DFunLike.congr_fun (Finset.mem_filter.1 m).2 x))
    obtain ⟨j, hj, -⟩ := h2 g hg
    refine ⟨j, by simp, RingHom.ext fun x => ?_⟩
    rw [← hψ, ← e]
    exact congrArg φ ((congrArg (σ j) (mem_Gal.1 hj _ x.2)).symm.trans ((σ j).apply_symm_apply _))
lemma eventually_satake_induction_eq_tensor (S : Sp) {h : K ≤ K'} {hn : 0 < n} {A₀ : Cusp K (Fin n)} {A : Cusp K' (Fin n)} {κ : Hecke K'} {B T : Isob K}
    (b : WBC h {cf A₀ hn} {cf A hn}) (ai : IsWeakAutomorphicInduction h {cf (A.tw κ) hn} B) (ai' : IsWeakAutomorphicInduction h {cf κ.cusp one_pos} T) :
    ∀ᶠ v in cofinite, satI B v = AutomorphicTensorProduct.tens (satI {cf A₀ hn} v) (satI T v) := by
  filter_upwards [isWeakInduction_iff.1 ai, BaseChangeAndInduction.LocalBaseChange₃.eu1 ai' b, BaseChangeAndInduction.ae_card S.glob B, BaseChangeAndInduction.ae_card S.glob T, BaseChangeAndInduction.ae_card S.glob {cf A₀ hn},
    (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 ((BaseChangeAndInduction.ae_tw S.glob {cf A hn} κ).and (LocalCoefficients.BaseChangeRankOne.unr_ae κ))] with v e1 e2 c1 c2 c3 e3
  have cm : ∀ s t : Multiset ℂ, AutomorphicTensorProduct.tens s t = AutomorphicTensorProduct.tens t s := fun s t => by
    rw [AutomorphicTensorProduct.tens, AutomorphicTensorProduct.tens, Multiset.bind_map_comm]; simp only [mul_comm]
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq c1.2 (fun x hx => ?_) (e1.trans ?_)
  · obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact mul_ne_zero (c3.2 y hy) (c2.2 z hz)
  · rw [cm, ← e2]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [show satI {cf (A.tw κ) hn} w = _ from (e3 w hw).1, ka.satake_isobaric_singleton κ.cusp, quotientKrullDim.satake_heckeChar_eq_singleton κ (e3 w hw).2, AutomorphicTensorProduct.tens,
      Multiset.singleton_bind]
    simp only [mul_comm]
end PolarisedDeformation.da
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.da
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
lemma rel_sum {I α β : Type*} {r : α → β → Prop} (s : Finset I) {F : I → Multiset α} {F' : I → Multiset β}
    (h : ∀ i, Multiset.Rel r (F i) (F' i)) : Multiset.Rel r (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih
lemma psi_sum {c : ℕ} (hn : 0 < n) {A : Cusp K (Fin n)} {κ : Fin c → Hecke K} (u : ∀ j, BaseChangeAndInduction.UH (κ j)) {P : Ideal Zb} {Y}
    (h : IsUnlinkedPrincipalSeries A P Y) {t : Fin c → G → ℂ} (ht : ∀ hP j, ∀ x ∈ Ine P ⊓ Gal K, cq hP (lch (κ j) (pt K P hP).v) x = t j x) :
    IsUnlinkedPrincipalSeriesIsobaric (∑ j, {cf (A.tw (κ j)) hn}) P (∑ j, Y.map fun ξ g => ξ g * t j g) := by
  obtain ⟨hP, Z, e, b, r⟩ := isUnlinkedPrincipalSeries_iff.1 h
  refine psi_iff.2 ⟨hP, ∑ j, Z.map (lch (κ j) _ * ·), ?_, fun χ m => ?_, rel_sum _ fun j => ?_⟩
  · simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum, support_isobaric_singleton_twist, multiset_map_finset_sum₂₃, e, Multiset.map_map, Function.comp_def, BaseChangeAndInduction.twist_charClass]
  · obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 m
    obtain ⟨μ, m', rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c, z, z1, z2⟩ := b μ m'
    exact ⟨((BaseChangeAndInduction.continuous_heckeChar_localChar _ _).mul c :), z, z1, fun x => by
      rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, BaseChangeAndInduction.norm_localCharacter_eq_one (u j), one_mul, z2]⟩
  · exact Multiset.rel_map.2 (r.mono fun μ _ ξ _ q x hx => by rw [localCharacterOnGalois_mul, ht hP j x hx, q x hx, mul_comm])
lemma exists_support_singleton_of_supercuspidalAtNonSplit (S : Sp) {h : K ≤ K'} (N : Nor K K') (hn : 0 < n) {A : Cusp K' (Fin n)} (uA : A.Unitary)
    (fx : ∀ g ∈ Gal K, A.cj (rs K' g) = A) {κ : Hecke K'} {B} (I : IsAutomorphicInduction₂ K h {cf (A.tw κ) hn} B) {P t}
    (H : SupercuspidalAtNonSplitPlace K A κ.cusp t P) (hP : P.IsMaximal) : ∃ β, isobaricSupport B (pt K P hP).v = {β} := by
  obtain ⟨ns, sc, ps, X, pu, H⟩ := H
  have cu : Cu (localComponentClass A (pt K' P hP).v) := sc.2
  refine I.sc P hP ns (tw (lch κ _) (localComponentClass A _)) (by rw [support_isobaric_singleton_twist, cu.supp, Multiset.map_singleton]) fun g hg gn m => ?_
  have g2 := (Subgroup.mem_inf.1 hg).2
  rw [show cjI (rs K' g) {cf (A.tw κ) hn} = {cf ((A.tw κ).cj _) hn} from rfl, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, fx g g2, support_isobaric_singleton_twist, cu.supp,
    Multiset.map_singleton, Multiset.mem_singleton, ← inv_inv g] at m
  obtain ⟨ξ, hξ, H⟩ := H g⁻¹ (inv_mem hg) (by simpa using gn)
  obtain ⟨ξ', m', e⟩ := tw_eq S uA hP sc pu (BaseChangeAndInduction.continuous_heckeChar_localChar _ _) (BaseChangeAndInduction.continuous_heckeChar_localChar _ _) m.symm ξ hξ
  obtain ⟨x, hx, ne⟩ := H ξ' m'
  obtain ⟨y, e'⟩ := localChar_heckeConj_apply_inertia S N hP hP (inv_mem g2) (by rw [inv_inv]; exact (Subgroup.mem_inf.1 hg).1.symm) κ hx
  exact ne (by rw [← localChar_eq_of_principalSeries_singleton ps hP _ y, ← e', ← localChar_eq_of_principalSeries_singleton ps hP _ hx, e x hx])
lemma cq_lch_hcj_inertia (S : Sp) (h : K ≤ K') (N : Nor K K') {κ : Hecke K'} {t : G → ℂˣ} (ht : IsHom (Gal K') t) {P : Ideal Zb}
    (H : Nsp K K' P ∧ IsUnlinkedPrincipalSeries κ.cusp P {fun g => ((t g : ℂˣ) : ℂ)} ∨
      ∀ g ∈ Gal K, IsUnlinkedPrincipalSeries κ.cusp (g • P) {fun g => ((t g : ℂˣ) : ℂ)}) (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal K) {x : G}
    (hx : x ∈ Ine P ⊓ Gal K') : cq hP (lch (hcj κ (rs K' s⁻¹)) (pt K' P hP).v) x = t (s⁻¹ * x * s) := by
  rcases H with ⟨ns, p⟩ | H
  · obtain ⟨g, hg, m⟩ := ns _ hs
    have g2 := (Subgroup.mem_inf.1 hg).2
    have g1 : g⁻¹ • P = P := MulAction.mem_stabilizer_iff.1 (inv_mem (Subgroup.mem_inf.1 hg).1)
    obtain ⟨y, e⟩ := localChar_heckeConj_apply_inertia S N hP hP g2 g1.symm κ hx
    have q : s⁻¹ * x * s ∈ Gal K' := by simpa using N _ (inv_mem hs) _ (Subgroup.mem_inf.1 hx).2
    have e2 : t (g⁻¹ * x * g) = t (s⁻¹ * x * s) := by
      rw [show g⁻¹ * x * g = (s⁻¹ * g)⁻¹ * (s⁻¹ * x * s) * (s⁻¹ * g) by group,
        ht _ (mul_mem (inv_mem m) q) _ m, ht _ (inv_mem m) _ q, ht.inv m, mul_right_comm, inv_mul_cancel, one_mul]
    rw [restrictAut_eq_of_mul_inv_mem N h (inv_mem g2) (h := s⁻¹) (by simpa using m), e, localChar_eq_of_principalSeries_singleton p hP _ y, e2]
  · have hQ := WeilDeligneTheory.smul_max hP s⁻¹
    obtain ⟨y, e⟩ := localChar_heckeConj_apply_inertia S N hP hQ hs rfl κ hx
    exact e.trans (localChar_eq_of_principalSeries_singleton (H _ (inv_mem hs)) hQ _ y)
theorem aiT (S : Sp) : AiT := by
  intro n c K K' _ _ σ A₀ A χ fK t N h1 h2 uA₀ uA uχ ⟨h, hn, b⟩ ⟨P₀, t₀, H₀⟩
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 uχ
  have uX := unit_one (hn := hn) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A κ uκ uA)
  have fx := fun g hg => conj_eq_self_of_weakBaseChange S N uA b (g := g) hg
  obtain ⟨B, I⟩ := exists_isAI_of_tower S t h N _ uX
  have R := reps_inv h1 h2
  let κ' := fun j => hcj κ (rs K' (σ j)⁻¹)
  have uκ' : ∀ j, BaseChangeAndInduction.UH (κ' j) := fun j x => uκ _
  have ecj : ∀ j, cjI (rs K' (σ j)⁻¹) {cf (A.tw κ) hn} = {cf (A.tw (κ' j)) hn} := fun j => by
    rw [show cjI _ {cf (A.tw κ) hn} = {cf ((A.tw κ).cj _) hn} from rfl, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, fx _ (inv_mem (h1 j))]
  have bc := I.wbc N R
  simp only [ecj] at bc
  have uB' : AutomorphicTensorProduct.Unit (∑ j, ({cf (A.tw (κ' j)) hn} : Isob K')) :=
    unit_sum _ fun j _ => unit_one (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A _ (uκ' j) uA)
  obtain ⟨β, hβ⟩ := exists_support_singleton_of_supercuspidalAtNonSplit S N hn uA fx I H₀ H₀.2.1.1
  obtain ⟨hB, B, rfl⟩ := single_of hβ (N := n * c) (by
    rw [← ((S.wops K K' h B B _ 0).2 bc).2.1, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]; simp [mul_comm])
  have uB : B.Unitary := I.u _ (Multiset.mem_singleton_self _)
  have hc : 0 < c := Nat.pos_of_mul_pos_left hB
  have up := spherical_and_infinitesimal_up_tower S t h _ _ (unit_one uA₀) (unit_one uA) b
  refine ⟨B, uB, csd_of_isWeakInduction S fK uB I.ai, fun l _ ι e' θ W aχ iW rW => ?_, fun φ => ?_,
    fun P hP => ⟨fun i H => ⟨hP, I.sph P hP i (fun g hg Q hQ e π m => ?_) _ (Multiset.mem_singleton_self _)⟩,
      fun sp s β ⟨_, β', b1, b2, f⟩ H => ?_, fun t H => ⟨hP, (exists_support_singleton_of_supercuspidalAtNonSplit S N hn uA fx I H hP).elim fun _ => supercuspidal_of_support_eq_singleton S hB⟩,
      fun ⟨_, s⟩ ⟨_, s₀⟩ => ?_⟩, h, hB, _, uB', bc, fun P t Y ht H ps => psi_sum hn uκ' ps fun hP j x hx => cq_lch_hcj_inertia S h N ht H hP (h1 j) hx⟩
  · obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N _ (unit_one (hn := one_pos) uχ)
    have f := fr_ind S N h1 h2 iW rW aχ J.ai (J.wbc N R)
    have sa := eventually_satake_induction_eq_tensor S b I.ai J.ai
    refine ⟨fun π aπ => ⟨hn, hc, hB, ?_⟩, fun e ρ aρ => ?_⟩
    · filter_upwards [sa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps c l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rW) f).2.2.1 _
        (ka.isAttachedIntegerExponent_iff.1 aπ).2.2)] with v e1 e2
      rw [tI, ka.tF, dif_pos (ptV K v).max, dif_pos (ptV K v).max, ka.place_point_of_place] at e2
      rw [e1, Multiset.map_injective (mul_right_injective₀ (ka.q0 K (ptV K v).max e')) e2, ka.satake_isobaric_singleton π]
    · obtain ⟨r, -, f'⟩ := ka.isAttachedIntegerExponent_iff.1 aρ
      have rt := ka.isRep_tensorRep r rW
      refine ka.isAttachedIntegerExponent_iff.2 ⟨rt, ka.sph_AE B, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps _ l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rt) (ka.hasFrobenius_tensorRep f' f)).2.1 _
        ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance sa).mono fun P hP e1 => ?_)⟩
      have e1 : satI _ (pt K P hP).v = AutomorphicTensorProduct.tens (satI _ (pt K P hP).v) (satI T (pt K P hP).v) := e1 hP
      rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at e1
      have := hP
      rw [tI, ka.tF, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, e1,
        zpow_add₀ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne')]
  · obtain ⟨_, -⟩ := fd_cm K' (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    have := I.inf (rsC K φ)
    rw [sum_emb h h1 h2] at this
    refine ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine ((Multiset.singleton_bind _ _).trans (inf_tw A κ _)).trans (congrArg (multisetSumset · _) ?_)
    refine ((Multiset.singleton_bind _ _).symm.trans (up.1 _)).trans ((Multiset.singleton_bind _ _).trans ?_)
    exact congrArg A₀.inf (RingHom.ext fun x => congrArg φ (mem_Gal.1 (h1 j) _ x.2))
  · subst e
    rw [Multiset.mem_singleton.1 m]
    exact (sph_tw (H g hg).1.2 (H g hg).2.2).1
  · refine ⟨hP, repeatBlocks hc β', b1, fun j => by rw [size_repeatBlocks, b2], ?_⟩
    obtain ⟨e, te, g⟩ := support_baseChange_tower_of_split S t h P hP sp
    have un : ∀ j, ∃ z, lch (κ' j) (pt K' P hP).v = nu _ z := fun j => by
      have hQ := WeilDeligneTheory.smul_max hP (σ j)⁻¹
      obtain ⟨_, -, -, -, q⟩ := isobaricConj_local_support S _ (below_restrictAut_smul_place N (inv_mem (h1 j)) P hP hQ)
      have := (q {cf κ.cusp one_pos}).2 (fun π m => Multiset.mem_singleton.1 m ▸ (H _ (inv_mem (h1 j))).2) _
        (Multiset.mem_singleton_self _)
      rw [show (cf ((cf κ.cusp one_pos).f.cj _) _).f = κ.cusp.cj _ from rfl, LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
      exact (sph_tw this this).2
    choose z hz using un
    refine par_sum S hn hc uA₀ (z := z) (fun j u => ?_) (Multiset.map_injective (BaseChangeAndInduction.pull_inj e.symm) ?_) f
    · rw [← BaseChangeAndInduction.nu_pull te, ← hz]; exact BaseChangeAndInduction.norm_localCharacter_eq_one (uκ' j) _ _
    · have e1 := g _ _ I.u uB' bc
      have e2 := g _ _ (unit_one uA₀) (unit_one uA) b
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at e1 e2
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at e2
      refine e1.symm.trans ?_
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum, multiset_map_finset_sum₂₃]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [support_isobaric_singleton_twist, show supp (localComponentClass A _) = _ from e2, hz, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => by
        simp only [Function.comp, BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull te.symm]
  · have cn := (I.sphericalConverse₂ (by simp)).2
    refine ⟨(cn P hP fun π m => Multiset.mem_singleton.1 m ▸ s).1, fun g hg => ?_⟩
    have hQ := WeilDeligneTheory.smul_max hP g
    have e := pt_smul P hP hg hQ
    exact ⟨hQ, (LocalCoefficients.BaseChangeRankOne.one_loc κ _).sph.2 (unramified_of_spherical_twist S hn (up.2 _ hQ (fun π m => Multiset.mem_singleton.1 m ▸ by
      rw [e]; exact s₀) _ (Multiset.mem_singleton_self _)) ((cn _ hQ fun π m => Multiset.mem_singleton.1 m ▸ by
        rw [e]; exact s).2 _ (Multiset.mem_singleton_self _)))⟩
end PolarisedDeformation.da
end
end
