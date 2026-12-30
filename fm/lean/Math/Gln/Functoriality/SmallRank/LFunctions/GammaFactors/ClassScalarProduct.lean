import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.ScholzeTheorem
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_charTwist_of_iso reidx_charTwist_iso iso_of good_charTwist supercuspidal_charTwist)
open AutomorphicRepresentationsGL.Red (du th)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a b c : Cl x} {χ χ' : Chr x} {S T U : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L : List (Cl x)}
abbrev dC (ι : Type) [Fintype ι] [DecidableEq ι] (χ : Chr x) : GLv ι x.v →* ℂˣ := χ.comp GeneralLinearGroup.det
theorem tw_cl (χ : Chr x) (ρ : Rp (GLv ι x.v)) : tw χ (cl ρ) = cl (twC ρ (χ.comp GeneralLinearGroup.det)) :=
  let ⟨e, h⟩ := cl_eq.1 (cl_out (cl ρ)); cl_eq.2 ⟨e, tr (reidx_charTwist_iso _ _ _) (iso_charTwist_of_iso _ h)⟩
theorem tw_nu (z : ℂ) (ρ : Rp (GLv ι x.v)) : tw (nu x z) (cl ρ) = cl (ρ.tw z) := by rw [tw_cl, Lc.tw_eq]
theorem tw_tw (χ χ' : Chr x) (a : Cl x) : tw χ (tw χ' a) = tw (χ * χ') a := by
  induction a using ind_cl with | h n ρ =>
  simp only [tw_cl]
  exact class_eq_of_iso (iso_of fun g => by
    show (_ : ℂ) • (_ : ℂ) • ρ.π g = (_ : ℂ) • ρ.π g
    rw [smul_smul]; simp)
theorem tw_one (a : Cl x) : tw 1 a = a := by
  induction a using ind_cl with | h n ρ =>
  rw [tw_cl]
  exact class_eq_of_iso (iso_of fun g => one_smul _ _)
theorem tw_inv (χ : Chr x) (a : Cl x) : tw χ⁻¹ (tw χ a) = a := by rw [tw_tw, inv_mul_cancel χ, tw_one]
theorem tw_inv' (χ : Chr x) (a : Cl x) : tw χ (tw χ⁻¹ a) = a := by rw [tw_tw, mul_inv_cancel χ, tw_one]
theorem tw_comm (χ χ' : Chr x) (a : Cl x) : tw χ (tw χ' a) = tw χ' (tw χ a) := by rw [tw_tw, tw_tw, mul_comm χ]
theorem tw_inj (χ : Chr x) : Function.Injective (tw χ) := Function.LeftInverse.injective (tw_inv χ)
theorem classDual_injective : Function.Injective (mirrorClass : Cl x → Cl x) := Function.LeftInverse.injective mirrorClass_mirrorClass
theorem nu_cont (z : ℂ) : Continuous (nu x z) := E.continuous_normQuasicharacter z
theorem nu_add (z w : ℂ) : nu x (z + w) = nu x z * nu x w := by
  ext u
  have : (x.q : ℂ) ≠ 0 := by have := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.1; exact Nat.cast_ne_zero.2 (by omega)
  simp [E.coe_normQuasicharacter, mul_add, Complex.cpow_add _ _ this]
theorem nu_zero : nu x 0 = 1 := by ext u; simp [E.coe_normQuasicharacter]
theorem nu_neg (z : ℂ) : nu x (-z) = (nu x z)⁻¹ := eq_inv_of_mul_eq_one_left (a := nu x (-z)) (b := nu x z) (by rw [← nu_add, neg_add_cancel, nu_zero])
theorem rep (h : 0 < dm a) : ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n ∧ ρ.Good ∧ cl ρ = a :=
  let ⟨ρ, g, e⟩ := LocalHarmonicAnalysis.LinkedSegments.rep h; ⟨_, ρ, h, g, e⟩
theorem out_good (h : 0 < dm a) : a.out.2.Good ∧ dm a = a.out.1 := by
  unfold dm at h ⊢; split_ifs at h ⊢ with g
  · exact ⟨g, rfl⟩
  · exact h.false.elim
theorem rank_class_twist (k : Continuous χ) (a : Cl x) : dm (tw χ a) = dm a := by
  have : ∀ {χ : Chr x}, Continuous χ → ∀ a, 0 < dm a → dm (tw χ a) = dm a := fun k a h => by
    obtain ⟨n, ρ, -, g, rfl⟩ := rep h
    rw [tw_cl, dm_class_eq_card g, dm_class_eq_card (good_charTwist g k)]
  rcases (dm a).eq_zero_or_pos with h | h
  · rcases (dm (tw χ a)).eq_zero_or_pos with h' | h'
    · rw [h, h']
    · rw [← this (χ := χ⁻¹) k.inv _ h', tw_inv]
  · exact this k a h
theorem rank_classDual (a : Cl x) : dm (mirrorClass a) = dm a := by
  have : ∀ a : Cl x, 0 < dm a → dm (mirrorClass a) = dm a := fun a h => by
    obtain ⟨n, ρ, -, g, rfl⟩ := rep h
    rw [mirrorClass_cl, dm_class_eq_card g, dm_class_eq_card (Red.good_dual₂ g)]
  rcases (dm a).eq_zero_or_pos with h | h
  · rcases (dm (mirrorClass a)).eq_zero_or_pos with h' | h'
    · rw [h, h']
    · rw [← this _ h', mirrorClass_mirrorClass]
  · exact this a h
theorem _root_.LocalHarmonicAnalysis.LinkedSegments.Cu.tw (k : Continuous χ) : Cu a → Cu (tw χ a) := fun ⟨n, σ, s, e⟩ =>
  ⟨n, _, supercuspidal_charTwist s k, by rw [← e, tw_cl]⟩
theorem _root_.LocalHarmonicAnalysis.LinkedSegments.Cu.dualClass_supercuspidal (h : Cu a) : Cu (mirrorClass a) := LocalHarmonicAnalysis.ClassTwistDual.Cu.th h
theorem _root_.LocalHarmonicAnalysis.LinkedSegments.IsGenericClass.tw (k : Continuous χ) : IsGenericClass ψ a → IsGenericClass ψ (tw χ a) := fun ⟨n, σ, g, e, l, l0, h⟩ =>
  ⟨n, _, good_charTwist g k, by rw [← e, tw_cl], l, l0, fun u hu y => by
    show l ((χ (GeneralLinearGroup.det u) : ℂ) • σ.π u y) = _
    rw [show GeneralLinearGroup.det u = 1 from Units.ext (SymplecticTransfer.UniT.det hu)]; exact (congrArg l (by simp)).trans (h u hu y)⟩
theorem generic_class_iff_generic {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : IsGenericClass ψ (cl ρ) ↔ Generic ρ ψ :=
  (generic_iff_isGenericClass g).symm.trans Ld.gen_iff.symm
theorem _root_.LocalHarmonicAnalysis.LinkedSegments.IsGenericClass.dualClass_generic (G : GoodPsi x ψ) (h : IsGenericClass ψ a) : IsGenericClass ψ (mirrorClass a) :=
  LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂.gp (LocalHarmonicAnalysis.ClassTwistDual.hy G) (LocalHarmonicAnalysis.ClassTwistDual.DU_thc_of_GP (LocalHarmonicAnalysis.ClassTwistDual.hy G) h) h
theorem exists_cuspidal_multiset_of_dim_pos (h : 0 < dm a) : ∃ M, (∀ c ∈ M, Cu c) ∧ IsQuotientOfProduct₂ a M := by
  obtain ⟨a', d⟩ := (LocalHarmonicAnalysis.ClassTwistDual.isIrreducibleClass_of_dim_pos h).du
  obtain ⟨M, c, e⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (d.dm ▸ h)
  exact ⟨_, LocalHarmonicAnalysis.ClassTwistDual.AllCuspidalClasses.th c, LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.du (LocalHarmonicAnalysis.ClassTwistDual.forall2_DU_map_thc c) d.symm e⟩
theorem quotientOfList_tw (k : Continuous χ) : IsQuotientOfProduct₂ a L → IsQuotientOfProduct₂ (tw χ a) (L.map (tw χ)) := fun ⟨n, ρ, β, π, g, e, d, q⟩ =>
  ⟨n, _, β, fun i => twC (π i) (dC _ χ), good_charTwist g k, by rw [← e, tw_cl],
    ⟨fun i => good_charTwist (d.1 i) k, by rw [← d.2, List.map_ofFn]; exact congrArg _ (funext fun i => (tw_cl _ _).symm)⟩,
    ZelevinskyClassification.quotient_induced_charTwist k (fun i => Lc.RIso.refl) q⟩
theorem supp_tw (k : Continuous χ) (h : 0 < dm a) : supp (tw χ a) = (supp a).map (tw χ) := by
  obtain ⟨M, c, q⟩ := exists_cuspidal_multiset_of_dim_pos h
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c, (quotientOfList_tw k q).sq.supp_eq_of_subquotient_supercuspidal (List.forall_mem_map.2 fun a ha => (c a ha).tw k), Multiset.map_coe]
theorem support_classDual (h : 0 < dm a) : supp (mirrorClass a) = (supp a).map mirrorClass := by
  obtain ⟨M, c, q⟩ := LocalHarmonicAnalysis.LinkedSegments.cs h
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c, (LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th q).sq.supp_eq_of_subquotient_supercuspidal (fun a ha => LocalHarmonicAnalysis.ClassTwistDual.AllCuspidalClasses.th c a (List.mem_reverse.1 ha)), Multiset.map_coe,
    Multiset.coe_reverse]
theorem twist_charClass (χ χ' : Chr x) : tw χ (ch χ') = ch (χ * χ') := by
  rw [ch, tw_cl]
  exact class_eq_of_iso (iso_of fun g => by
    show (_ : ℂ) • (_ : ℂ) • (1 : Module.End ℂ ℂ) = (_ : ℂ) • 1
    rw [smul_smul]; simp)
theorem classDual_twist (χ : Chr x) (a : Cl x) : mirrorClass (tw χ a) = tw χ⁻¹ (mirrorClass a) := by
  induction a using ind_cl with | h n ρ =>
  simp only [tw_cl, mirrorClass_cl]
  exact class_eq_of_iso (iso_of fun g => by
    show (χ (GeneralLinearGroup.det (Red.it g)) : ℂ) • ρ.π _ = (((χ (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • ρ.π _
    rw [← map_inv, ← map_inv]
    congr 3
    exact Units.ext (det_transpose _))
theorem classDual_character (χ : Chr x) : mirrorClass (ch χ) = ch χ⁻¹ := (mirrorClass_cl _).trans (class_eq_of_iso (iso_of fun g => by
  show (χ (GeneralLinearGroup.det (Red.it g)) : ℂ) • (1 : Module.End ℂ ℂ) = (((χ (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • 1
  rw [← map_inv, ← map_inv]
  congr 3))
theorem charClass_injective : Function.Injective (ch : Chr x → Cl x) := fun χ χ' e => by
  obtain ⟨f, h⟩ := cl_eq.1 e
  have h := LocalCoefficients.Loc.sc_of (tr (sy (ZelevinskyClassification.reidx_perm_iso f _)) h)
  ext z
  have : (χ' (LocalCoefficients.Loc.dt _) : ℂ) * 1 = χ _ * 1 := h (GeneralLinearGroup.scalar _ z) (1 : ℂ)
  simpa [LocalCoefficients.Loc.dt_scalar] using this.symm
theorem cuspidal_charClass (k : Continuous χ) : Cu (ch χ) := ⟨1, _, LocalCoefficients.Loc.sc_chr k, rfl⟩
theorem good_chr (k : Continuous χ) : (chr x χ).Good := (LocalCoefficients.Loc.sc_chr k).2.1
theorem dim_charClass (k : Continuous χ) : dm (ch χ) = 1 := (dm_class_eq_card (good_chr k)).trans (by simp)
theorem exists_charClass_of_dim_eq_one (h : dm a = 1) : ∃ χ : Chr x, Continuous χ ∧ ch χ = a := by
  obtain ⟨ρ, g, e⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_surj (Fin 1) a (by omega) (by simpa using h)
  obtain ⟨χ, k, i⟩ := Ld.exists_iso_character_twist_of_gl_one g
  exact ⟨χ, k, (class_eq_of_iso i).trans e⟩
theorem cuspidal_of_rank_eq_one (h : dm a = 1) : Cu a := let ⟨_, k, e⟩ := exists_charClass_of_dim_eq_one h; e ▸ cuspidal_charClass k
theorem cc_cl {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {ω} (h : IsLocalCentralCharacter ρ ω) : cc (cl ρ) = ω := by
  obtain ⟨e, i⟩ := cl_eq.1 (cl_out (cl ρ)).symm
  exact ZelevinskyClassification.cc_uniq (good_cl (cl_out _).symm g) (Classical.epsilon_spec ⟨_, ZelevinskyClassification.cc_iso e i h⟩) (ZelevinskyClassification.cc_iso e i h)
theorem cc_spec {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : IsLocalCentralCharacter ρ (cc (cl ρ)) :=
  let ⟨_, h⟩ := Lt.exists_isLocalCentralCharacter g; cc_cl g h ▸ h
theorem det_sc (z : x.Kˣ) : GeneralLinearGroup.det (GeneralLinearGroup.scalar ι z) = z ^ Fintype.card ι :=
  Units.ext (by simp [GeneralLinearGroup.scalar])
theorem cc_tw (k : Continuous χ) (h : 0 < dm a) : cc (tw χ a) = χ ^ dm a * cc a := by
  obtain ⟨n, ρ, -, g, rfl⟩ := rep h
  rw [tw_cl, dm_class_eq_card g]
  refine cc_cl (good_charTwist g k) fun z => ?_
  show (χ (GeneralLinearGroup.det _) : ℂ) • ρ.π _ = _
  rw [cc_spec g z, det_sc, smul_smul]; simp
theorem centralCharacter_classDual (h : 0 < dm a) : cc (mirrorClass a) = (cc a)⁻¹ := by
  obtain ⟨n, ρ, -, g, rfl⟩ := rep h
  rw [mirrorClass_cl]
  refine cc_cl (Red.good_dual₂ g) fun z => ?_
  show ρ.π (Red.it _) = _
  rw [show Red.it (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar _ z⁻¹ from by
    rw [map_inv]; exact Units.ext (diagonal_transpose _), cc_spec g]; simp
theorem centralChar_charClass (k : Continuous χ) : cc (ch χ) = χ := cc_cl (good_chr k) fun z => by
  show (χ (GeneralLinearGroup.det _) : ℂ) • (1 : Module.End ℂ ℂ) = _
  rw [det_sc]; simp
theorem cc_cont (h : 0 < dm a) : Continuous (cc a) := by
  obtain ⟨n, ρ, -, g, rfl⟩ := rep h
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have c : Continuous fun z : x.Kˣ => GeneralLinearGroup.scalar (Fin n) z :=
    Units.continuous_map (f := (scalar (Fin n) : x.K →+* _).toMonoidHom)
      ((continuous_pi fun _ => continuous_id).matrix_diagonal : Continuous fun z : x.K => diagonal fun _ : Fin n => z)
  refine continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_)
  filter_upwards [((g.1 y).preimage c).mem_nhds (by simp)] with z hz
  have : ρ.π (GeneralLinearGroup.scalar _ z) y = y := hz
  rw [cc_spec g] at this
  exact Units.ext (smul_left_injective ℂ y0 ((one_smul _ _).trans this.symm))
theorem multisetCentralChar_support (h : 0 < dm a) : ccM (supp a) = cc a := by
  obtain ⟨M, c, q⟩ := exists_cuspidal_multiset_of_dim_pos h
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c]
  obtain ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, q⟩ := q
  rw [cc_cl g (ZelevinskyClassification.cc_quo q fun i => cc_spec (d i))]
  simp [ccM, List.map_ofFn, List.prod_ofFn]
theorem rk_supp (h : 0 < dm a) : rk (supp a) = dm a := (LocalHarmonicAnalysis.LinkedSegments.ex_supp h).2.symm
theorem allCuspidal_support (h : 0 < dm a) : AllCuspidal (supp a) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp h
@[simp] theorem multisetCentralChar_add : ccM (S + T) = ccM S * ccM T := by simp [ccM]
@[simp] theorem multisetCentralChar_zero : ccM (0 : Multiset (Cl x)) = 1 := by simp [ccM]
@[simp] theorem multisetCentralChar_cons : ccM (a ::ₘ S) = cc a * ccM S := by simp [ccM]
@[simp] theorem multisetCentralChar_singleton : ccM {a} = cc a := by simp [ccM]
@[simp] theorem rk_add : rk (S + T) = rk S + rk T := by simp [rk]
@[simp] theorem rk_zero : rk (0 : Multiset (Cl x)) = 0 := by simp [rk]
@[simp] theorem rk_cons : rk (a ::ₘ S) = dm a + rk S := by simp [rk]
@[simp] theorem rk_one : rk {a} = dm a := by simp [rk]
theorem rk_tw (k : Continuous χ) : rk (S.map (tw χ)) = rk S := by simp [rk, rank_class_twist k]
theorem rk_map_classDual : rk (S.map mirrorClass) = rk S := by simp [rk, rank_classDual]
theorem AllCuspidal.tw (h : AllCuspidal S) (k : Continuous χ) : AllCuspidal (S.map (tw χ)) := Multiset.forall_mem_map_iff.2 fun a m => (h a m).tw k
theorem AllCuspidal.map_dualClass_allCuspidal (h : AllCuspidal S) : AllCuspidal (S.map mirrorClass) := Multiset.forall_mem_map_iff.2 fun a m => (h a m).dualClass_supercuspidal
theorem AllCuspidal.add (h : AllCuspidal S) (h' : AllCuspidal T) : AllCuspidal (S + T) := fun a m => (Multiset.mem_add.1 m).elim (h a) (h' a)
theorem PS.cuspCondition₂ (h : PS S) : AllCuspidal S := fun a m => cuspidal_of_rank_eq_one (h a m)
theorem continuous_multisetCentralChar (h : AllCuspidal S) : Continuous (ccM S) := by
  induction S using Multiset.induction_on with
  | empty => rw [multisetCentralChar_zero]; exact continuous_const
  | cons a S ih => rw [multisetCentralChar_cons]; exact (cc_cont (h a (by simp)).pos).mul (ih fun b m => h b (by simp [m]))
theorem multisetCentralChar_map_twist (h : AllCuspidal S) (k : Continuous χ) : ccM (S.map (tw χ)) = χ ^ rk S * ccM S := by
  induction S using Multiset.induction_on with
  | empty => ext; simp
  | cons a S ih =>
    rw [Multiset.map_cons, multisetCentralChar_cons, multisetCentralChar_cons, rk_cons, cc_tw k (h a (by simp)).pos, ih fun b m => h b (by simp [m]), pow_add χ,
      mul_mul_mul_comm (χ ^ dm a)]
theorem exists_gen (G : GoodPsi x ψ) (h : AllCuspidal S) (ne : S ≠ 0) : ∃ a, 0 < dm a ∧ IsGenericClass ψ a ∧ supp a = S := by
  induction S using Quotient.inductionOn with | h M =>
  obtain ⟨a, g, q⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient G (L := M) (fun a m => (h a m).pos) fun a m => (h a m).gp G
  refine ⟨a, ?_, g, q.supp_eq_of_subquotient_supercuspidal h⟩
  obtain ⟨b, m⟩ := Multiset.exists_mem_of_ne_zero ne
  exact q.dim.1 ▸ (h b m).pos.trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m))
theorem classScalarProduct_eq_sum {s : Finset (Cl x)} (h : S.toFinset ⊆ s) : ip S T = ∑ a ∈ s, S.count a * T.count a := by
  rw [ip, Finset.sum_multiset_map_count]
  exact Finset.sum_subset h fun a _ m => by simp_all
@[simp] theorem classScalarProduct_add_left : ip (S + T) U = ip S U + ip T U := by simp [ip]
@[simp] theorem classScalarProduct_add_right : ip U (S + T) = ip U S + ip U T := by simp [ip, Multiset.sum_map_add]
@[simp] theorem classScalarProduct_zero_left : ip 0 S = 0 := by simp [ip]
@[simp] theorem classScalarProduct_zero_right : ip S 0 = 0 := by simp [ip]
theorem scalarProduct_singleton_left : ip {a} S = S.count a := by simp [ip]
theorem classScalarProduct_cons_left : ip (a ::ₘ S) T = T.count a + ip S T := by simp [ip]
theorem classScalarProduct_comm : ip S T = ip T S := by
  have z : ∀ {S T : Multiset (Cl x)}, ip S T = ∑ a ∈ S.toFinset ∪ T.toFinset, S.count a * T.count a :=
    classScalarProduct_eq_sum Finset.subset_union_left
  rw [z, z, Finset.union_comm]; simp only [mul_comm]
theorem classScalarProduct_self : ip S S = ∑ a ∈ S.toFinset, S.count a ^ 2 := by rw [classScalarProduct_eq_sum le_rfl]; simp only [sq]
theorem scalarProduct_eq_zero_iff_disjoint : ip S T = 0 ↔ ∀ a ∈ S, a ∉ T := by simp [ip, Multiset.sum_eq_zero_iff]
theorem card_le_classScalarProduct_self : S.card ≤ ip S S := by
  rw [classScalarProduct_self, ← Multiset.toFinset_sum_count_eq]; exact Finset.sum_le_sum fun a _ => Nat.le_self_pow two_ne_zero _
theorem eq_of_classScalarProduct_add_le (h : ip S S + ip T T ≤ 2 * ip S T) : S = T := by
  let s := S.toFinset ∪ T.toFinset
  rw [classScalarProduct_eq_sum (s := s) Finset.subset_union_left, classScalarProduct_eq_sum (s := s) Finset.subset_union_left,
    classScalarProduct_eq_sum (s := s) Finset.subset_union_right] at h
  have k : ∑ a ∈ s, ((S.count a : ℤ) - T.count a) ^ 2 = 0 := le_antisymm (by
    have : ∑ a ∈ s, ((S.count a : ℤ) - T.count a) ^ 2 = ∑ a ∈ s, (S.count a : ℤ) * S.count a +
        ∑ a ∈ s, (T.count a : ℤ) * T.count a - 2 * ∑ a ∈ s, (S.count a : ℤ) * T.count a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sub_nonpos]; exact_mod_cast h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at k
  ext a
  by_cases m : a ∈ s
  · exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (k a m))
  · simp only [s, Finset.mem_union, Multiset.mem_toFinset, not_or] at m
    rw [Multiset.count_eq_zero.2 m.1, Multiset.count_eq_zero.2 m.2]
theorem eq_of_classScalarProduct_eq (h : ip S S = ip S T) (h' : ip S T = ip T T) : S = T := eq_of_classScalarProduct_add_le (by omega)
theorem classScalarProduct_map_of_injective {f : Cl x → Cl x} (h : Function.Injective f) : ip (S.map f) (T.map f) = ip S T := by
  simp [ip, Multiset.count_map_eq_count' _ _ h]
theorem classScalarProduct_map_twist (χ : Chr x) : ip (S.map (tw χ)) (T.map (tw χ)) = ip S T := classScalarProduct_map_of_injective (tw_inj χ)
theorem scalarProduct_map_classDual : ip (S.map mirrorClass) (T.map mirrorClass) = ip S T := classScalarProduct_map_of_injective classDual_injective
@[simp] theorem twistDualCount_add_left (s) : FF (S + T) U s = FF S U s + FF T U s := by simp [FF]
@[simp] theorem twistDualCount_add_right (s) : FF U (S + T) s = FF U S s + FF U T s := by simp [FF]
@[simp] theorem twistDualCount_zero_left (s) : FF 0 S s = 0 := by simp [FF]
@[simp] theorem twistDualCount_zero_right (s) : FF S 0 s = 0 := by simp [FF]
theorem twistDualCount_singleton (s) : FF {a} {b} s = if tw (nu x s) a = mirrorClass b then 1 else 0 := by
  simp [FF, scalarProduct_singleton_left, Multiset.count_singleton]
theorem twistDualCount_eq_zero_iff {s} : FF S T s = 0 ↔ ∀ a ∈ S, ∀ b ∈ T, tw (nu x s) a ≠ mirrorClass b := by
  rw [FF, scalarProduct_eq_zero_iff_disjoint, Multiset.forall_mem_map_iff]
  simp only [Multiset.mem_map, not_exists, not_and]
  exact forall₂_congr fun _ _ => forall₂_congr fun _ _ => ne_comm
theorem rankinSelbergPoleOrder_zero : FF S T 0 = ip S (T.map mirrorClass) := by simp [FF, nu_zero, funext tw_one]
theorem twistDualCount_map_twist (χ : Chr x) (s) : FF (S.map (tw χ)) T s = FF S (T.map (tw χ)) s := by
  rw [FF, FF, ← classScalarProduct_map_twist χ⁻¹]; simp [Multiset.map_map, classDual_twist, tw_comm (nu x s), tw_inv]
theorem twistDualCount_map_twist_nu (z s) : FF (S.map (tw (nu x z))) T s = FF S T (s + z) := by simp [FF, Multiset.map_map, tw_tw, nu_add]
theorem twistDualCount_comm (s) : FF S T s = FF T S s := by
  rw [FF, FF, classScalarProduct_comm, ← scalarProduct_map_classDual, ← classScalarProduct_map_twist (nu x s)]; simp [Multiset.map_map, classDual_twist, mirrorClass_mirrorClass, tw_inv']
theorem twistDualCount_map_classDual (s) : FF (S.map mirrorClass) (T.map mirrorClass) s = FF S T (-s) := by
  rw [FF, FF, ← scalarProduct_map_classDual]; simp [Multiset.map_map, classDual_twist, mirrorClass_mirrorClass, nu_neg]
end BaseChangeAndInduction
