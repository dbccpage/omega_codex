import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter)
open WeilDeligneTheory (ptV)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.da
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
lemma isWeakInduction_iff {h : K ≤ K'} {A : Isob K} {A' : Isob K'} : IsWeakAutomorphicInduction h A' A ↔ ∀ᶠ v in cofinite,
    eulerPolynomial₂ (satI A v) = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) := by
  simp only [IsWeakAutomorphicInduction, BaseChangeAndInduction.setOf_placeUnder_eq_placesOver₂, finprod_mem_coe_finset]
lemma isWeakInduction_refl (A : Isob K) : IsWeakAutomorphicInduction le_rfl A A := isWeakInduction_iff.2 (Eventually.of_forall fun v => by
  rw [BaseChangeAndInduction.LocalBaseChange₃.placesOver_refl₄, Finset.prod_singleton, BaseChangeAndInduction.LocalBaseChange₃.fd_refl]; simp)
lemma isWeakInduction_trans₂ {K'' : Fld} [NumberField K''] {h : K ≤ K'} {h' : K' ≤ K''} {A A' A''} (b : IsWeakAutomorphicInduction h A' A)
    (b' : IsWeakAutomorphicInduction h' A'' A') : IsWeakAutomorphicInduction (h.trans h') A'' A := by
  rw [isWeakInduction_iff] at *
  filter_upwards [b, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 b'] with v e e'
  rw [e, ← Finset.prod_fiberwise_of_maps_to (g := und h') (t := ov h v) fun u hu =>
    BaseChangeAndInduction.mem_placesOver₆.2 ((BaseChangeAndInduction.placeUnder_trans₂ h h' u).symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 hu))]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [e' w hw, map_prod]
  refine Finset.prod_congr ?_ fun u hu => ?_
  · ext u
    simp only [Finset.mem_filter, BaseChangeAndInduction.mem_placesOver₆, BaseChangeAndInduction.placeUnder_trans₂ h h']
    exact ⟨fun e => ⟨by rw [e]; exact BaseChangeAndInduction.mem_placesOver₆.1 hw, e⟩, And.right⟩
  · rw [expand_expand, BaseChangeAndInduction.fd_trans h h', (Finset.mem_filter.1 hu).2]
lemma inertia_smul_inf_gal_le (N : Nor a K') {P : Ideal Zb} (i : Ine P ⊓ Gal a ≤ Gal K') {g : G} (hg : g ∈ Gal a) :
    Ine (g • P) ⊓ Gal a ≤ Gal K' := fun x hx => by
  simpa [mul_assoc] using N g hg _ (i (x := g⁻¹ * x * g) (Subgroup.mem_inf.2
    ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hx.1, mul_mem (mul_mem (inv_mem hg) (Subgroup.mem_inf.1 hx).2) hg⟩))
lemma unramified_of_spherical_twist (S : Sp) {π : Cusp K (Fin n)} (hn : 0 < n) {η : Hecke K} {v : AutomorphicTensorProduct.Pl K} (s : (π.loc v).Sph)
    (s' : ((π.tw η).loc v).Sph) : η.Unr v := fun u hu => by
  obtain ⟨Z, -, e⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex S.glob π hn s
  obtain ⟨Z', -, e'⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex S.glob (π.tw η) hn s'
  have d := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos (cf π hn) v
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (s := Z) (by
    rintro rfl
    have := BaseChangeAndInduction.rk_supp d
    rw [show supp (localComponentClass (cf π hn).f v) = 0 from e] at this
    exact d.ne this)
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist, BaseChangeAndInduction.supp_tw (BaseChangeAndInduction.continuous_heckeChar_localChar _ _) d, show supp (localComponentClass (cf π hn).f v) = _ from e] at e'
  obtain ⟨z', -, q⟩ := Multiset.mem_map.1 (e' ▸ Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hz))
  rw [BaseChangeAndInduction.twist_charClass] at q
  have := DFunLike.congr_fun (BaseChangeAndInduction.charClass_injective q) u
  have o := fun z => WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one (x := ptV K v) z (a := u) (DefiniteUnitaryGroup.v_of_norm (x := ptV K v) hu)
  have e3 : η.loc v u * nu (ptV K v) z u = 1 := this.symm.trans (o z')
  rwa [show nu (ptV K v) z u = 1 from o z, mul_one] at e3
lemma rank_pos {A : Isob K} : 0 < AutomorphicTensorProduct.rank A ↔ A ≠ 0 := by
  refine ⟨fun h e => by simp [e, AutomorphicTensorProduct.rank] at h, fun h => ?_⟩
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero h
  exact π.2.trans_le (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m))
section cyc
variable [NumberField a] [NumberField a'] {d s σ η} (C : CycExt a a' d s σ η)
include C
lemma eta_unr (hd : d.Prime) (N : Nor a a') {P : Ideal Zb} (hP : P.IsMaximal) (i : Ine P ⊓ Gal a ≤ Gal a') :
    η.Unr (pt a P hP).v := by
  have := (AutomorphicTensorProduct.places a a' d s σ η C hd (pt a P hP).v).2.2.2.1.1 (ke.unrIn_of C.le fun Q hQ e => by
    obtain ⟨m, e'⟩ := WeilDeligneTheory.weil.mv (pt a P hP) (pt a Q hQ) le_rfl e
    exact (show Q = _ from e') ▸ inertia_smul_inf_gal_le N i m)
  exact fun u hu => (ClassFieldsTheory.H.cond_zero (η.loc_cont _)).1 this u (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (le_antisymm (WeilDeligneTheory.F.nle.1 hu.le)
    (not_lt.1 fun l => (Valued.toNormedField.norm_lt_one_iff.2 l).ne hu)))
lemma cyc_pow (j : ℕ) (x : a') : ((σ ^ j) x : Qb) = (s ^ j) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
lemma pow_eq_restrictAut_pow (N : Nor a a') (j : ℕ) : σ ^ j = rs a' (s ^ j) :=
  RingEquiv.ext fun x => Subtype.ext ((cyc_pow C j x).trans (coe_rs_apply N (pow_mem C.mem j) x).symm)
lemma cyc_reps (hd : d.Prime) : Reps a a' fun j : Fin d => s ^ j.val := by
  obtain ⟨ξ, k, e⟩ := C.hom
  have : NeZero d := ⟨hd.ne_zero⟩
  have key : ∀ (g : Gal a) (j : ℕ), g * (s ^ j)⁻¹ ∈ Gal a' ↔ (ξ g).toAdd = j := fun g j => by
    have := k (g * (⟨s, C.mem⟩ ^ j)⁻¹)
    rw [map_mul, map_inv, map_pow, e, mul_inv_eq_one] at this
    refine Iff.trans (by simp) (this.symm.trans ?_)
    rw [← ofAdd_nsmul, nsmul_one]; rfl
  refine ⟨fun j => pow_mem C.mem _, fun g hg => ⟨⟨_, ZMod.val_lt (ξ ⟨g, hg⟩).toAdd⟩, (key ⟨g, hg⟩ _).2 (by simp),
    fun j hj => Fin.ext ?_⟩⟩
  rw [show (ξ ⟨g, hg⟩).toAdd = j from (key ⟨g, hg⟩ _).1 hj]
  exact (ZMod.val_cast_of_lt j.2).symm
lemma cyc_not (hd : d.Prime) : s ∉ Gal a' := fun m => by
  have := ((cyc_reps C hd).2 1 (one_mem _)).unique (y₁ := ⟨0, hd.pos⟩) (y₂ := ⟨1, hd.one_lt⟩) (by simp)
    (by simpa using m)
  simp at this
lemma weakBaseChange_isobaricConj_pow (S : Sp) {h : a' ≤ K'} (N : Nor a K') {A A'} (b : WBC h A A') (j : ℕ) :
    WBC h (cjI (σ ^ j) A) (cjI (rs K' (s ^ j)) A') :=
  ((S.wops a' K' h A A A' A').2 b).2.2.2.2.1 _ _ fun x => Subtype.ext
    ((coe_rs_apply N (pow_mem C.mem j) _).trans (cyc_pow C j x).symm)
end cyc
lemma Reps.mul {ι ι' : Type} {t : ι → G} {t' : ι' → G} (h : Reps a a' t) (h' : Reps a' K' t') (le : a ≤ a')
    (le' : a' ≤ K') : Reps a K' fun p : ι × ι' => t' p.2 * t p.1 := by
  refine ⟨fun p => mul_mem (Gal_anti le (h'.1 _)) (h.1 _), fun g hg => ?_⟩
  obtain ⟨i, hi, ui⟩ := h.2 g hg
  obtain ⟨j, hj, uj⟩ := h'.2 _ hi
  refine ⟨(i, j), by simpa [mul_assoc] using hj, fun p hp => ?_⟩
  have e : p.1 = i := ui _ (by simpa [mul_assoc] using mul_mem (Gal_anti le' hp) (h'.1 p.2))
  exact Prod.ext e (uj _ (by simpa [← e, mul_assoc] using hp))
structure IsAutomorphicInduction₂ (a : Fld) [NumberField a] (h : a ≤ K') (X : Isob K') (B : Isob a) : Prop where
  u : AutomorphicTensorProduct.Unit B
  ai : IsWeakAutomorphicInduction h X B
  bc : ∃ (ι : Type) (_ : Fintype ι) (t : ι → G), Reps a K' t ∧ WBC h B (∑ i, cjI (rs K' (t i)) X)
  inf : ∀ φ, isobaricInfinitesimalCharacter B φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter X φ'
  sph : ∀ P hP, Ine P ⊓ Gal a ≤ Gal K' → (∀ g ∈ Gal a, ∀ Q hQ, Q = g • P → SphI X (pt K' Q hQ).v) → SphI B (pt a P hP).v
  sc : ∀ P hP, Nsp a K' P → ∀ b, isobaricSupport X (pt K' P hP).v = {b} →
    (∀ g ∈ loc a P, g ∉ Gal K' → b ∉ isobaricSupport (cjI (rs K' g) X) (pt K' P hP).v) → ∃ β, isobaricSupport B (pt a P hP).v = {β}
  sphericalConverse₂ : X ≠ 0 → B ≠ 0 ∧ ∀ P hP, SphI B (pt a P hP).v → Ine P ⊓ Gal a ≤ Gal K' ∧ SphI X (pt K' P hP).v
theorem exists_isAI_of_tower (S : Sp) (t : FieldTower₃ K K') (h : K ≤ K') (N : Nor K K') (X : Isob K') (uX : AutomorphicTensorProduct.Unit X) :
    ∃ B, IsAutomorphicInduction₂ K h X B := by
  refine fieldTower_induction_bottom (Q := fun a _ h => Nor a K' → ∃ B, IsAutomorphicInduction₂ a h X B) (fun _ => ⟨X, uX, isWeakInduction_refl X,
    ⟨Unit, inferInstance, fun _ => 1, ⟨fun _ => one_mem _, fun g hg => ⟨(), by simpa, fun _ _ => rfl⟩⟩, ?_⟩,
    fun φ => ?_, fun P hP _ H => H 1 (one_mem _) P hP (by simp), fun P hP _ b e _ => ⟨b, e⟩,
    fun x0 => ⟨x0, fun _ _ s => ⟨inf_le_right, s⟩⟩⟩)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih N => ?_) t h N
  · rw [Fintype.sum_unique, restrictAut_eq_one (one_mem _), isobaricConj_one]; exact weakBaseChange_refl _ _
  · rw [show Finset.univ.filter _ = {φ} from Finset.ext fun φ' => by simp; rfl, Finset.sum_singleton]
  obtain ⟨B', I⟩ := ih (N.mono C.le)
  have hd := st.2.2.1
  obtain ⟨B, uB, ai, -⟩ := S.ai a a' d s σ η C hd u u' B' I.u
  obtain ⟨bc, et⟩ := (S.p1 a a' d s σ η C hd B B B' B' uB uB I.u I.u).2.1.1 ai
  have uo : AutomorphicTensorProduct.Unit (orb σ d B') := unit_sum _ fun _ _ => unitary_isobaricConj _ I.u
  obtain ⟨ι, _, τ, R, b⟩ := I.bc
  have bj := fun j => weakBaseChange_isobaricConj_pow C S N b j
  simp only [isobaricConj_sum, isobaricConj_isobaricConj, ← restrictAut_mul₂ N (Gal_anti C.le (R.1 _)) (pow_mem C.mem _)] at bj
  refine ⟨B, uB, isWeakInduction_trans₂ ai I.ai, ⟨_, inferInstance, _, (cyc_reps C hd).mul R C.le h, ?_⟩, fun φ => ?_,
    fun P hP i H => ?_, fun P hP ns b₀ e H => ?_, fun x0 => ?_⟩
  · rw [Fintype.sum_prod_type]
    refine weakBaseChange_trans S (h' := h) bc ?_
    rw [orb, Finset.sum_range]
    exact weakBaseChange_sum S _ fun j _ => bj j
  · rw [(S.inf a a' d s σ η C hd inferInstance B B' uB I.u).2 ai φ, ← Finset.sum_fiberwise_of_maps_to
      (g := fun φ' : K' →+* ℂ => φ'.comp (incl h))
      (t := Finset.univ.filter fun φ' : a' →+* ℂ => φ'.comp (incl C.le) = φ) (by simp; exact fun _ e => e)]
    refine Finset.sum_congr rfl fun ψ hψ => (I.inf ψ).trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext φ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    exact ⟨fun e => ⟨by rw [← hψ, ← e]; rfl, e⟩, And.right⟩
  · have := (((S.locS a a' d s σ η C hd u u' B _ uB uo).2 bc).2 (pt a' P hP).v).2.1
    rw [ka.under_place_point] at this
    refine this (eta_unr C hd (nor_of_step st) hP (i.trans (Gal_anti h))) fun π m => ?_
    obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 m
    have sj := pow_mem C.mem j
    have hQ := WeilDeligneTheory.smul_max hP (s ^ j)
    rw [pow_eq_restrictAut_pow C (nor_of_step st)] at m
    obtain ⟨_, -, -, -, f⟩ := isobaricConj_local_support S _ (below_restrictAut_smul_place (nor_of_step st) sj P hP hQ)
    refine (f B').2 (I.sph _ hQ ((inf_le_inf_left _ (Gal_anti C.le)).trans (inertia_smul_inf_gal_le N i sj)) fun g hg Q hQ' e => ?_) π m
    exact H _ (mul_mem (Gal_anti C.le hg) sj) Q hQ' (by rwa [mul_smul])
  · have le : loc a' P ≤ loc a P := inf_le_inf_left _ (Gal_anti C.le)
    obtain ⟨β, hβ⟩ := I.sc P hP (fun g hg => by
      obtain ⟨x, hx, m⟩ := ns g (Gal_anti C.le hg)
      exact ⟨x, Subgroup.mem_inf.2 ⟨hx.1, by simpa using mul_mem hg (Gal_anti h m)⟩, m⟩) b₀ e fun g hg => H g (le hg)
    obtain ⟨w, hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd (pt a P hP).v).1 fun sp => by
      obtain ⟨x, hx, m⟩ := ns s C.mem
      have := (ke.splitIn_iff a a' P hP C.le).1 sp 1 (one_mem _) (x := x) (by simpa using hx)
      exact cyc_not C hd (by simpa using inv_mem (mul_mem (Gal_anti h m) (inv_mem this)))
    obtain rfl : (pt a' P hP).v = w := Finset.mem_singleton.1 (hw ▸ BaseChangeAndInduction.mem_placesOver₆.2 (ka.under_place_point C.le P hP))
    refine ((((S.locN a a' d s σ η C hd _ _ hw).2 B' B I.u uB ai).2.2.2 β hβ fun e' => ?_).imp fun _ => And.left)
    obtain ⟨F, f, -⟩ := support_baseChange_tower_determined S t h _ _ (ka.under_place_point h P hP)
    have e1 := f _ _ I.u (unit_sum _ fun _ _ => unitary_isobaricConj _ uX) b
    have e2 := f _ _ (unitary_isobaricConj _ I.u) (unit_sum _ fun _ _ => unitary_isobaricConj _ uX) (bj 1)
    rw [pow_one σ, e', ← hβ, ← e1, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum] at e2
    obtain ⟨i, hi, -⟩ := R.2 1 (one_mem _)
    have : b₀ ∈ ∑ i, isobaricSupport (cjI (rs K' (τ i)) X) (pt K' P hP).v := Multiset.mem_sum.2 ⟨i, by simp, by
      rw [restrictAut_eq_one (by simpa using hi), isobaricConj_one, e]; simp⟩
    obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 (e2 ▸ this)
    have gj := mul_mem (Gal_anti C.le (R.1 j)) (pow_mem C.mem 1)
    obtain ⟨x, hx, mx⟩ := ns _ gj
    refine H x hx (fun q => cyc_not C hd ?_) (by rwa [restrictAut_eq_of_mul_inv_mem N (C.le.trans h) gj (N.comm (inv_mem gj) mx)])
    simpa using mul_mem (inv_mem (R.1 j)) (Gal_anti h (inv_mem (mul_mem mx (inv_mem q))))
  · obtain ⟨b0, H⟩ := I.sphericalConverse₂ x0
    have sub : ∀ π ∈ B', π ∈ orb σ d B' := fun π m =>
      Multiset.mem_sum.2 ⟨0, by simpa using hd.pos, by rwa [pow_zero, isobaricConj_one]⟩
    have B0 : B ≠ 0 := by
      obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero b0
      rw [← rank_pos, ← ((S.wops a a' C.le B B _ 0).2 bc).2.1, rank_pos]
      exact fun e => by simpa [e] using sub π m
    refine ⟨B0, fun P hP sp => ?_⟩
    obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero B0
    have un := unramified_of_spherical_twist S π.2 (sp π m) (sp (cf (π.f.tw η) π.2) (et ▸ Multiset.mem_map_of_mem _ m))
    have := hP
    have i := BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le ((AutomorphicTensorProduct.places a a' d s σ η C hd (pt a P hP).v).2.2.2.1.2
      ((ClassFieldsTheory.H.cond_zero (η.loc_cont _)).2 fun u hu => un u (kb.norm_one (x := pt a P hP) (WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 hu)))) (P := P) rfl
    have := ((((S.locS a a' d s σ η C hd u u' B _ uB uo).2 bc).2 (pt a' P hP).v).1 (by rwa [ka.under_place_point])).1
    obtain ⟨h1, h2⟩ := H P hP fun π m => this π (sub π m)
    exact ⟨fun x hx => h1 (Subgroup.mem_inf.2 ⟨hx.1, i hx⟩), h2⟩
theorem spherical_and_infinitesimal_up_tower (S : Sp) (t : FieldTower₃ K K') (h : K ≤ K') : ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧ ∀ P hP, SphI A (pt K P hP).v → SphI A' (pt K' P hP).v := by
  refine fieldTower_induction_bottom (Q := fun a _ h => ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧ ∀ P hP, SphI A (pt a P hP).v → SphI A' (pt K' P hP).v)
    (fun A A' u u' b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih A A'' uA uA'' b => ?_) t h
  · rw [weakBaseChange_unique₃ S u' u b (weakBaseChange_refl _ _)]; exact ⟨fun _ => rfl, fun _ _ => id⟩
  obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
  obtain ⟨A₃, u₃, b₃⟩ := exists_weakBaseChange_of_fieldTower S t h A' uA'
  obtain ⟨i1, i2⟩ := ih _ _ uA' u₃ b₃
  rw [weakBaseChange_unique₃ S uA'' u₃ b (weakBaseChange_trans S b' b₃)]
  exact ⟨fun φ => (i1 φ).trans ((S.inf a a' d s σ η C st.2.2.1 inferInstance A A' uA uA').1 b' _), fun P hP sp => i2 P hP
    ((((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b').2 (pt a' P hP).v).1 (by rwa [ka.under_place_point])).1⟩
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
lemma inertia_mem_weilGroup (P : Ideal Zb) (hP : P.IsMaximal) {x : G} (hx : x ∈ Ine P ⊓ Gal K) : x ∈ (pt K P hP).W :=
  (WeilDeligneTheory.weil.le (pt K P hP)).1 hx
def cq {P : Ideal Zb} (hP : P.IsMaximal) (μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)) : G → ℂ := chQ (pt K P hP) μ
lemma localCharacterOnGalois_mul {P : Ideal Zb} (hP : P.IsMaximal) (μ μ' : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)) (x : G) :
    cq hP (μ * μ') x = cq hP μ x * cq hP μ' x := congrFun (LocalCoefficients.Loc.chQ_mul (x := pt K P hP) (χ := μ) (χ' := μ')) x
def PrincipalSeriesSupportAt (S : ∀ v, Multiset (Cl (ptV K v))) {P : Ideal Zb} (hP : P.IsMaximal) (X : Multiset (G → ℂ)) : Prop :=
  ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)), S _ = Y.map ch ∧
    (∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu _ z a : ℂ)‖) ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, cq hP χ g = ξ g) Y X
lemma ch_eq {P : Ideal Zb} (hP : P.IsMaximal) : ch (x := pt K P hP) = ch (x := ptV K (pt K P hP).v) := rfl
lemma sp_eq (π : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) : supp (clP π P hP) = supp (localComponentClass π (pt K P hP).v) := rfl
lemma psi_iff {A : Isob K} {P : Ideal Zb} {X} : IsUnlinkedPrincipalSeriesIsobaric A P X ↔ ∃ hP : P.IsMaximal, PrincipalSeriesSupportAt (isobaricSupport A) hP X := by
  refine exists_congr fun hP => exists_congr fun Y => and_congr Iff.rfl (and_congr (forall₂_congr fun χ _ =>
    and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl ?_)) Iff.rfl)
  rw [kb.nu_eq]; rfl
lemma isUnlinkedPrincipalSeries_iff {A : Cusp K (Fin n)} {P : Ideal Zb} {X} :
    IsUnlinkedPrincipalSeries A P X ↔ ∃ hP : P.IsMaximal, PrincipalSeriesSupportAt (fun v => supp (localComponentClass A v)) hP X := by
  refine exists_congr fun hP => exists_congr fun Y => and_congr Iff.rfl (and_congr (forall₂_congr fun χ _ =>
    and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl ?_)) Iff.rfl)
  rw [kb.nu_eq]; rfl
lemma localCharacterOnGalois_norm_on_inertia (h : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) (μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)) {x : G}
    (hx : x ∈ Ine P ⊓ Gal K') : cq hP (cN h (pt K' P hP).v μ) x = cq hP μ x := by
  unfold cq
  have h1 := inertia_mem_weilGroup P hP hx
  have h2 := inertia_mem_weilGroup (K := K) P hP (inf_le_inf_left _ (Gal_anti h) hx)
  rw [DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) _ ⟨x, h1⟩, DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) _ ⟨x, h2⟩]
  refine congrArg (fun z => ((μ z : ℂˣ) : ℂ)) (Units.ext ?_)
  exact (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (x := pt K P hP) (y := pt K' P hP) ⟨h, rfl⟩ _).trans
    (LocalCoefficients.Loc.WeilGroupRankOne.rc.norm (pt K P hP) (pt K' P hP) ⟨h, rfl⟩ ⟨x, h2⟩ ⟨x, h1⟩ rfl).symm
lemma below_rs' (N : Nor a K') {g : G} (hg : g ∈ Gal a) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (e : Q = g • P) : AutomorphicTensorProduct.below (rs K' g).toRingHom (pt K' Q hQ).v = (pt K' P hP).v := by
  subst e; exact below_restrictAut_smul_place N hg P hP hQ
lemma localChar_heckeConj_apply_inertia (S : Sp) (N : Nor a K') {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) {g : G} (g2 : g ∈ Gal a)
    (e0 : Q = g⁻¹ • P) (κ : Hecke K') {x : G} (hx : x ∈ Ine P ⊓ Gal K') :
    g⁻¹ * x * g ∈ Ine Q ⊓ Gal K' ∧ cq hP (lch (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj κ (rs K' g⁻¹)) (pt K' P hP).v) x =
      cq hQ (lch κ (pt K' Q hQ).v) (g⁻¹ * x * g) := by
  unfold cq
  obtain ⟨e, he, -, f, -⟩ := isobaricConj_local_support S _ (below_rs' N (inv_mem g2) hP hQ e0)
  have f1 := f (cf κ.cusp one_pos)
  rw [show (cf κ.cusp one_pos).f = κ.cusp from rfl, LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp, BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, BaseChangeAndInduction.pull_character_class] at f1
  have f2 := BaseChangeAndInduction.charClass_injective f1
  have T : WeilDeligneTheory.A.Tp (pt K' P hP) (pt K' Q hQ) g⁻¹ (rs K' g⁻¹) e := ⟨coe_rs_apply N (inv_mem g2), e0, he⟩
  have y : g⁻¹ * x * g ∈ Ine Q ⊓ Gal K' := Subgroup.mem_inf.2 ⟨e0 ▸ AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by
    simpa [mul_assoc] using (Subgroup.mem_inf.1 hx).1), by simpa using N _ (inv_mem g2) _ (Subgroup.mem_inf.1 hx).2⟩
  have := congrFun (ClassFieldsTheory.X.weilCharacter_transport ClassFieldsTheory.classFieldTheory_of_reciprocity T (lch (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj κ (rs K' g⁻¹)) (pt K' P hP).v)) (g⁻¹ * x * g)
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem (inertia_mem_weilGroup Q hQ y)] at this
  refine ⟨y, Eq.trans (by simp [mul_assoc]) (this.trans ?_)⟩
  congr 1
  rw [show AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj κ (rs K' g⁻¹) = LocalCoefficients.BaseChangeRankOne.cjH (rs K' g⁻¹) κ from rfl, f2]
  exact MonoidHom.ext fun b => congrArg (lch κ _) (Units.ext (e.apply_symm_apply _))
lemma localChar_eq_of_principalSeries_singleton {κ : Hecke K} {P : Ideal Zb} {t : G → ℂ} (h : IsUnlinkedPrincipalSeries κ.cusp P {t}) (hP : P.IsMaximal) :
    ∀ x ∈ Ine P ⊓ Gal K, cq hP (lch κ (pt K P hP).v) x = t x := by
  obtain ⟨_, Y, e, -, r⟩ := isUnlinkedPrincipalSeries_iff.1 h
  obtain ⟨μ, Y', m, r', rfl⟩ := Multiset.rel_cons_right.1 r
  obtain rfl := Multiset.rel_zero_right.1 r'
  have : supp (localComponentClass κ.cusp (pt K P hP).v) = {ch μ} := e
  rw [BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.continuous_heckeChar_localChar _ _)).supp, Multiset.singleton_inj] at this
  exact BaseChangeAndInduction.charClass_injective this ▸ m
lemma tw_eq (S : Sp) {A : Cusp K (Fin n)} (uA : A.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (sc : IsSupercuspidalAt₂ A P) {X}
    (h : IsPotentiallyPrincipalSeries A P X) {μ μ' : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)} (c : Continuous μ) (c' : Continuous μ')
    (e : tw μ (localComponentClass A (pt K P hP).v) = tw μ' (localComponentClass A (pt K P hP).v)) : ∀ ξ ∈ X, ∃ ξ' ∈ X, ∀ x ∈ Ine P ⊓ Gal K,
      ξ x * cq hP μ x = ξ' x * cq hP μ' x := fun ξ hξ => by
  obtain ⟨K', _, h, hn, A', t, i, u', b, ps⟩ := h
  obtain ⟨_, Y, y1, y2, y3⟩ := psi_iff.1 ps
  replace sc : Cu (localComponentClass A (pt K P hP).v) := sc.2
  obtain ⟨F, f1, f2⟩ := support_baseChange_tower_determined S t h _ _ (ka.under_place_point h P hP)
  have e1 : Y.map ch = F (localComponentClass A (pt K P hP).v) := by
    have := f1 _ _ (fun π m => by rw [Multiset.mem_singleton.1 m]; exact uA) u' b
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, Cu.supp (c := localComponentClass (cf A hn).f _) sc, Multiset.singleton_bind] at this
    exact y1.symm.trans this
  have e2 := congrArg F e
  rw [(f2 _ sc).2 _ c, (f2 _ sc).2 _ c', ← e1, Multiset.map_map, Multiset.map_map] at e2
  obtain ⟨χ, m, r⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 y3) hξ
  obtain ⟨χ', m', e3⟩ := Multiset.mem_map.1 (e2 ▸ Multiset.mem_map_of_mem _ m)
  obtain ⟨ξ', m'', r'⟩ := Multiset.exists_mem_of_rel_of_mem y3 m'
  simp only [Function.comp, BaseChangeAndInduction.twist_charClass] at e3
  have e4 := BaseChangeAndInduction.charClass_injective e3
  refine ⟨ξ', m'', fun x hx => ?_⟩
  have hx' : x ∈ Ine P ⊓ Gal K' := Subgroup.mem_inf.2 ⟨hx.1, i hx⟩
  have := congrArg (fun z => cq hP z x) e4
  simp only [localCharacterOnGalois_mul, localCharacterOnGalois_norm_on_inertia h hP _ hx'] at this
  rw [← r x hx', ← r' x hx', mul_comm, ← this, mul_comm]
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
variable {l c : ℕ} [Fact l.Prime]
def tI (A : Isob K) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (satI A (pt K P hP).v).map fun α => (GaloisComparison.qq K P : ℂ) ^ e * α else 0
lemma multiset_map_finset_sum₂₃ {I α β : Type*} (s : Finset I) (F : I → Multiset α) (g : α → β) : (∑ i ∈ s, F i).map g = ∑ i ∈ s, (F i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) F s
lemma satake_isobaric_sum₂ {I : Type} (s : Finset I) (A : I → Isob K) (v) : satI (∑ i ∈ s, A i) v = ∑ i ∈ s, satI (A i) v :=
  map_sum (⟨⟨fun A => satI A v, rfl⟩, fun A B => BaseChangeAndInduction.isobaricSatake_add₅ A B v⟩ : Isob K →+ Multiset ℂ) A s
lemma roots_zero {f m : ℕ} (f0 : 0 < f) (h : ¬ f ∣ m) {a : ℂ} (ha : a ≠ 0) : ((nthRoots f a).map (· ^ m)).sum = 0 := by
  have z := Complex.isPrimitiveRoot_exp f f0.ne'
  have := congrArg (fun s : Multiset ℂ => (s.map (· ^ m)).sum) (BaseChangeAndInduction.nthRoots_mul f0 ha (z.ne_zero f0.ne'))
  simp only [z.pow_eq_one, mul_one, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right] at this
  exact (mul_right_eq_self₀.1 this.symm).resolve_left fun e => h ((z.pow_eq_one_iff_dvd m).1 e)
lemma fd_eq (N : Nor K K') (h : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) {w} (hw : und h w = (pt K P hP).v) :
    fd h w = AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P := by
  obtain ⟨m, e⟩ := WeilDeligneTheory.weil.mv (pt K P hP) (ptV K' w) h (by
    rw [← hw, ka.under_eq_place_point]; rfl)
  rw [ka.residueDegree_eq_at_point, show (ptV K' w).P = _ from e, AutomorphicRepresentationsGL.relativeResidueDegree₂, AutomorphicRepresentationsGL.relativeResidueDegree₂, (N.tr m).qq,
    (Nor.tr (a := K) (K' := K) (fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)) m).qq]
  rfl
lemma frob_dvd (h : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (hφ : IsFrob K P φ) {m : ℕ} (hm : φ ^ m ∈ Gal K') :
    AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P ∣ m := by
  obtain ⟨e, f, -, q, d, -⟩ := WeilDeligneTheory.weil.sub (pt K P hP) (pt K' P hP) ⟨h, rfl⟩
  have m1 : φ ∈ (pt K P hP).W := Subgroup.subset_closure hφ
  have dg : ∀ j : ℕ, WeilDeligneTheory.deg K P (φ ^ j) = j := fun j => by
    induction j with
    | zero => exact ((WeilDeligneTheory.weil.ker (pt K P hP) 1 (one_mem _)).1).2 (one_mem _)
    | succ j ih =>
      rw [pow_succ]
      refine (WeilDeligneTheory.weil.mul (pt K P hP) _ (pow_mem m1 j) _ m1).trans ?_
      rw [((WeilDeligneTheory.weil.ker (pt K P hP) φ m1).2).2 hφ]
      exact congrArg (· + 1) ih
  have := hP
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow (show GaloisComparison.qq K' P = GaloisComparison.qq K P ^ f from q)]
  exact Int.natCast_dvd_natCast.1 ⟨_, (dg m).symm.trans (d _ (e ▸ Subgroup.mem_inf.2 ⟨pow_mem m1 m, hm⟩))⟩
variable {σ : Fin c → G} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
lemma reps_inv (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K') : Reps K K' fun j => (σ j)⁻¹ :=
  ⟨fun j => inv_mem (h1 j), fun g hg => by
    simpa only [← inv_mem_iff (x := g * _), mul_inv_rev, inv_inv] using h2 _ (inv_mem hg)⟩
lemma ind_diag (N : Nor K K') (h : K ≤ K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (I : TensorProductLifting.IsInd K K' σ θ W) {g : G} (hg : g ∈ Gal K') :
    (gen W g).val = Matrix.diagonal fun i => ((θ ((σ i)⁻¹ * g * σ i) : Ol l) : Ql l) := by
  ext i j
  have m : ∀ i, (σ i)⁻¹ * g * σ i ∈ Gal K' := fun i => by simpa using N _ (inv_mem (h1 i)) _ hg
  refine (congrArg Subtype.val (I g (Gal_anti h hg) i j)).trans ?_
  by_cases e : i = j
  · subst e; simp [m]
  · rw [if_neg, Matrix.diagonal_apply_ne _ e]; · rfl
    exact fun q => e ((h2 _ (h1 j)).unique (by simpa [mul_assoc] using mul_mem q (inv_mem (m j))) (by simp))
theorem fr_ind (S : Sp) {h : K ≤ K'} (N : Nor K K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (I : TensorProductLifting.IsInd K K' σ θ W) (r : IsRep (Gal K) W) {χ : Cusp K' (Fin 1)} {ι : Ql l ≃+* ℂ} {e : ℤ} (hχ : IsAttachedIntegerExponent χ ι e (c1 θ))
    {B : Isob K} (ai : IsWeakAutomorphicInduction h {cf χ one_pos} B) (bc : WBC h B (∑ j, cjI (rs K' (σ j)⁻¹) {cf χ one_pos})) :
    AutomorphicRepresentationsGL.HasFr K ι (gen W) (tI B e) := by
  obtain ⟨-, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 hχ
  have D := fun g hg => ind_diag N h h1 h2 I (g := g) hg
  have c1v : ∀ g, (gen (c1 θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := fun g => by
    ext i j; rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]; exact congrArg Subtype.val (Matrix.diagonal_apply_eq _ _)
  have f1 : AutomorphicRepresentationsGL.HasFr K' ι (gen W) fun P => ∑ i, ka.tF χ e ((σ i)⁻¹ • P) := by
    refine (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun i => AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.smul f (σ i)⁻¹).mono fun P hP H => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
    · rw [D g hg.2, Units.val_one, ← Matrix.diagonal_one]
      congr 1; funext i
      have := congrArg (fun x => x.val 0 0) ((H i (by simp)).1 ((σ i)⁻¹ * g * σ i) (Subgroup.mem_inf.2
        ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg.1), by simpa using N _ (inv_mem (h1 i)) _ hg.2⟩))
      simpa [c1v] using this
    · rw [D _ (inv_mem hφ.1), Matrix.charpoly_diagonal, Polynomial.map_prod, AutomorphicRepresentationsGL.polyOf, multiset_map_finset_sum₂₃, Multiset.prod_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hP
      have := (H i (by simp)).2 ((σ i)⁻¹ * φ * σ i) ((N.tr (inv_mem (h1 i))).frob.2 (by simpa [mul_assoc] using hφ))
      rw [c1v, Matrix.charpoly_diagonal] at this
      simpa [mul_assoc, AutomorphicRepresentationsGL.polyOf] using this
  obtain ⟨t, f2, -⟩ := AutomorphicRepresentationsGL.exists_fr WeilDeligneTheory.weil inferInstance ι (AutomorphicRepresentationsGL.isRep_genericFibre r).1 ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f1 (AutomorphicRepresentationsGL.ae_Ine_le_gal inferInstance)).mono
    fun P _ e g hg => e.1.1 g ⟨hg.1, e.2 hg.1⟩)
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps c l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f2
  have f3 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps c l K' ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre (r.mono (Gal_anti h))) f1).2.2.1 _ (F.2.2.2.1 K' h inferInstance)
  refine F.2.1 _ ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f2 f3) ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance bc).and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun i =>
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj S.glob {cf χ one_pos} (rs K' (σ i)⁻¹))).smul (σ i)⁻¹))).and
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ((ai.and (BaseChangeAndInduction.ae_card S.glob B)).and ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1
      (BaseChangeAndInduction.ae_card S.glob {cf χ one_pos})))) |>.mono fun P hP ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ => AutomorphicRepresentationsGL.psum_inj fun m => ?_)
  obtain ⟨⟨a5, a6⟩, a7⟩ := a5 hP
  by_cases hm : AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P ∣ m
  · obtain ⟨k, rfl⟩ := hm
    have : (t P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) = (tI B e P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) := by
      have a3 : satI _ (pt K' P hP).v = (satI B (und h (pt K' P hP).v)).map (· ^ fd h (pt K' P hP).v) := a3 hP
      rw [ka.under_place_point, ka.fd_pt] at a3
      have := hP
      obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
      have e1 : ∀ α : ℂ, ((GaloisComparison.qq K P : ℂ) ^ e * α) ^ f = (GaloisComparison.qq K' P : ℂ) ^ e * α ^ f := fun α => by
        rw [mul_pow, hq, Nat.cast_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
      rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq] at a2 a3 ⊢
      rw [← a2, tI, dif_pos hP, Multiset.map_map, show ((· ^ f) ∘ fun α : ℂ => (GaloisComparison.qq K P : ℂ) ^ e * α) =
        (fun α : ℂ => (GaloisComparison.qq K' P : ℂ) ^ e * α) ∘ (· ^ f) from funext e1, ← Multiset.map_map, ← a3, satake_isobaric_sum₂, multiset_map_finset_sum₂₃]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQ := WeilDeligneTheory.smul_max hP (σ i)⁻¹
      have a4 : satI _ (AutomorphicTensorProduct.below _ (pt K' _ hQ).v) = satI _ (pt K' _ hQ).v := a4 i (by simp) hQ
      rw [below_restrictAut_smul_place N (inv_mem (h1 i)) P hP, ka.satake_isobaric_singleton] at a4
      rw [ka.tF, dif_pos hQ, (N.tr (inv_mem (h1 i))).qq, ← a4]
    simpa only [pow_mul, Multiset.map_map, Function.comp_def] using
      congrArg (fun s : Multiset ℂ => (s.map (· ^ k)).sum) this
  · have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    rw [← ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ), ← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre r).1.pow (inv_mem hφ.1), tI, dif_pos hP,
      (BaseChangeAndInduction.eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots a6.2 fun w hw => (a7 w hw).2).1 a5]
    simp only [Multiset.map_map, Function.comp_def, mul_pow, multiset_map_finset_sum₂₃]
    rw [Multiset.sum_sum, Finset.sum_eq_zero fun w hw => ?_, Matrix.trace, Finset.sum_eq_zero fun i _ => ?_, map_zero]
    · refine (congrArg Subtype.val (I _ (pow_mem (inv_mem hφ.1) m) i i)).trans ?_
      rw [if_neg]; · rfl
      exact fun q => hm (frob_dvd h hP hφ (by simpa [mul_assoc] using inv_mem (N _ (h1 i) _ q)))
    · rw [Multiset.sum_map_mul_left, Multiset.map_bind, Multiset.sum_bind, Multiset.sum_eq_zero, mul_zero]
      refine Multiset.forall_mem_map_iff.2 fun a ha => roots_zero (BaseChangeAndInduction.fd_pos h w) ?_ ((a7 w hw).2 a ha)
      rwa [fd_eq N h hP (BaseChangeAndInduction.mem_placesOver₆.1 hw)]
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
lemma ex_equiv {I J β : Type*} [Fintype I] [Fintype J] {f : I → β} {g : J → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun b => Fintype.equivOfCardEq ?_, fun i => Equiv.ofFiberEquiv_map _ i⟩
  have := congrArg (Multiset.count b) h
  simp only [Multiset.count_map, eq_comm (a := b)] at this
  simp only [Fintype.card_subtype]; exact this
lemma multiset_bind_finset_sum₄ {I α β : Type*} (s : Finset I) (F : I → Multiset α) (g : α → Multiset β) :
    (∑ i ∈ s, F i).bind g = ∑ i ∈ s, (F i).bind g :=
  map_sum (⟨⟨fun A => A.bind g, rfl⟩, fun A B => Multiset.add_bind A B g⟩ : Multiset α →+ Multiset β) F s
lemma inf_tw [IsTotallyComplex K] (π : Cusp K (Fin n)) (κ : Hecke K) (τ : K →+* ℂ) :
    (π.tw κ).inf τ = multisetSumset (π.inf τ) (κ.cusp.inf τ) := by
  simp only [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, multisetSumset]
  rcases AutomorphicRepresentationsGL.GaloisRepresentationBasics.emb_cases τ with h | ⟨w, rfl | rfl⟩
  · exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) h).elim
  all_goals
    obtain ⟨k, u, e, h⟩ := κ.exists_complexParam_cusp LocalHarmonicAnalysis.locAll.2.1 w
    simp only [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex, AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj_complex, e, ((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.2.1 κ k u fun y => by rw [AutomorphicRepresentationsGL.hecke_det_complexInclusion, h],
      AutomorphicRepresentationsGL.pz, Multiset.map_map, Multiset.map_singleton, Multiset.bind_singleton, Function.comp_def]
    exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
def repeatBlocks {c : ℕ} (hc : 0 < c) (β : SymplecticTransfer.Blocks n) : SymplecticTransfer.Blocks (n * c) where
  r := β.r
  blk a := β.blk a.divNat
  mono a b h := β.mono (Nat.div_le_div_right h)
  surj i := let ⟨a, ha⟩ := β.surj i
    ⟨finProdFinEquiv (a, ⟨0, hc⟩), by rw [← ha]; exact congrArg (fun p : Fin n × Fin c => β.blk p.1) (finProdFinEquiv.symm_apply_apply (a, ⟨0, hc⟩))⟩
lemma size_repeatBlocks {c : ℕ} (hc : 0 < c) (β : SymplecticTransfer.Blocks n) (i : ℕ) : AutomorphicTensorProduct.sz (repeatBlocks hc β) i = c * AutomorphicTensorProduct.sz β i := by
  refine (Finset.card_equiv (t := (Finset.univ.filter fun a => (β.blk a : ℕ) = i) ×ˢ (Finset.univ : Finset (Fin c)))
    finProdFinEquiv.symm fun a => by simp [repeatBlocks]).trans ?_
  rw [Finset.card_product, Finset.card_fin, mul_comm]; rfl
lemma segL_of {v : AutomorphicTensorProduct.Pl K} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (g : ρ.Good) {M} (h : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl (x := ptV K v) ρ) M) :
    ∃ (r : ℕ) (k : Fin r → ℕ), AutomorphicTensorProduct.HasUnlinkedSegmentLengths ρ (fun i => k i + 1) ∧ M.map Prod.snd = Finset.univ.val.map k := by
  obtain ⟨n', ρ', β, π, Δ, g', e, q, u, i, rfl⟩ := h
  obtain rfl : n' = n := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K v) g, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g'] using congrArg dm e
  exact ⟨β.r, fun i => (Δ i).k, ⟨β, π, Δ, Equiv.refl _, q, u, AutomorphicRepresentationsGL.ZelevinskyClassification.tr i (riso_of_cl_eq (x := ptV K v) e), fun _ => rfl⟩,
    Multiset.map_map _ _ _⟩
theorem par_sum (S : Sp) {c : ℕ} (hn : 0 < n) (hc : 0 < c) {A : Cusp K (Fin n)} {B : Cusp K (Fin (n * c))} (uA : A.Unitary)
    {v : AutomorphicTensorProduct.Pl K} {z : Fin c → ℂ} (hz : ∀ j u, ‖(nu (ptV K v) (z j) u : ℂ)‖ = 1)
    (e : supp (localComponentClass B v) = ∑ j, (supp (localComponentClass A v)).map (tw (nu _ (z j)))) {β : SymplecticTransfer.Blocks n}
    (f : AutomorphicRepresentationsGL.Fixes (A.loc v) (AutomorphicTensorProduct.Par v β)) : AutomorphicRepresentationsGL.Fixes (B.loc v) (AutomorphicTensorProduct.Par v (repeatBlocks hc β)) := by
  have hB := Nat.mul_pos hn hc
  obtain ⟨gA, -, -, -, -, -, -, -, -, -, -, iA, -⟩ := S.glob K n A v hn
  obtain ⟨gB, -, G, dB, pB, -, -, -, -, -, -, iB, -⟩ := S.glob K _ B v hB
  have fA := kb.fixes_mono (kb.iwahori_le_parahoric₃ v β) f
  have fB := iB.1 fun x hx => by
    obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 (e ▸ hx)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨w, rfl⟩ := iA.2 fA y hy
    exact ⟨z j + w, by rw [BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.nu_add]⟩
  obtain ⟨M, s, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global S.glob S.exp K (cf A hn) v uA
  have s' := (AutomorphicTensorProduct.genericClassSegments_holds _ _ _ G (hB.trans_eq dB.symm) pB).2.2.1 (∑ j, M.map fun p => (tw (nu _ (z j)) p.1, p.2))
    (fun p m => by
      obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 m
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
      obtain ⟨cu, t, ex, lt⟩ := sm q hq
      refine ⟨cu.tw (BaseChangeAndInduction.nu_cont _), t, fun u => ?_, lt⟩
      rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont _) cu.pos, BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _), ← ex u]
      simp [hz]) (by
      rw [e, show supp (localComponentClass A v) = _ from s.supp, multiset_bind_finset_sum₄]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Multiset.map_bind, Multiset.bind_map]
      exact Multiset.bind_congr fun p _ => (AutomorphicTensorProduct.str_tw _ p).symm)
  obtain ⟨r, k, l, e1⟩ := segL_of gA s
  obtain ⟨r', k', l', e2⟩ := segL_of gB s'
  obtain ⟨N, n1, n2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K v n r _ _ β hn gA l fA).1 f
  obtain ⟨ε, hε⟩ := ex_equiv (f := k') (g := fun p : Fin c × Fin r => k p.2) (by
    rw [← e2, multiset_map_finset_sum₂₃, ← Finset.univ_product_univ, Finset.product_val]
    refine Eq.trans ?_ (Multiset.map_bind (Finset.univ : Finset (Fin c)).val
      (fun j => (Finset.univ : Finset (Fin r)).val.map (Prod.mk j)) fun p => k p.2).symm
    simp only [Multiset.map_map, Function.comp_def]
    exact Finset.sum_congr rfl fun _ _ => e1)
  refine (AutomorphicTensorProduct.iwahori_segment_product_holds K v _ r' _ _ _ hB gB l' fB).2 ⟨fun j => N (ε j).2, fun j => by rw [n1, hε], fun i => ?_⟩
  rw [size_repeatBlocks, ← n2 i]
  refine (Finset.card_equiv (t := (Finset.univ : Finset (Fin c)) ×ˢ Finset.univ.filter fun j => i ∈ N j) ε
    fun a => by simp).trans ?_
  rw [Finset.card_product, Finset.card_fin]
end PolarisedDeformation.da
end
end
