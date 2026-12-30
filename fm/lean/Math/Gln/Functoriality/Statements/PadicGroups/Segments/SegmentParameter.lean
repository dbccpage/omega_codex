import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.Statements.Statements.AdmissibleFields.Prerequisites
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace SegmentParameter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified)
open CMBaseChange (isobaricSegments sg cg1 cgM)
variable {x : Pt}
def InertiaCharacterMatches (d : Cl x) (a : BoundedIrreducibleWeilCharacter x.k x.P) : Prop := a.1 1 = dm d ∧
  (dm d = 1 → ∀ w : x.W, (w : G) ∈ LocalInertiaGroup x.k x.P → a.1 w = cc d (weilReciprocityMap x w))
structure SegmentHasParameter (p : Cl x × ℕ) (b : IrrF x × ℝ) : Prop where
  cu : Cu p.1
  len : b.1.2 = p.2
  ex : Ex p.1 b.2
  dim : b.1.1.1 1 = dm p.1
  chr : dm p.1 = 1 → ∀ w : x.W, b.1.1.1 w * nrm x.k x.P b.2 w = cc p.1 (weilReciprocityMap x w)
theorem SegmentHasParameter.rw {p : Cl x × ℕ} {b} (h : SegmentHasParameter p b) : InertiaCharacterMatches p.1 b.1.1 := ⟨h.dim, fun d w hw => by
  have := h.chr d w
  rwa [nrm_I LocalCoefficients.wlf.weil x _ hw, mul_one] at this⟩
theorem SegmentHasParameter.cen {p : Cl x × ℕ} {b} (h : SegmentHasParameter p b) : nx p.1 = b.2 := h.ex.nx h.cu.pos
theorem norm_rec {w : x.W} : ‖(weilReciprocityMap x w : x.K)‖ = 1 ↔ (w : G) ∈ LocalInertiaGroup x.k x.P := by
  rw [← (LocalCoefficients.wlf.weil.ker x w w.2).1]
  constructor
  · intro h
    have := LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := x) (a := weilReciprocityMap x w) (k := 0) (by simpa using h)
    rwa [LocalCoefficients.Loc.od_recL_eq_neg_deg, neg_eq_zero] at this
  · intro d
    rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, LocalCoefficients.Loc.od_recL_eq_neg_deg, d]; simp
theorem nu_unit (z : ℂ) {u : x.Kˣ} (h : ‖(u : x.K)‖ = 1) : nu x z u = 1 := by
  have := LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := x) (a := u) (k := 0) (by simpa using h)
  ext
  simp [WeilDeligneTheory.E.coe_normQuasicharacter, show WeilDeligneTheory.E.F.od u = 0 from this]
theorem unr_nu {μ : Chr x} (h : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → μ u = 1) : ∃ z, μ = nu x z :=
  BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun u hu => h u (by rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu]; simp)
theorem InertiaCharacterMatches.unr {d : Cl x} {a} (h : InertiaCharacterMatches d a) : IsUnramifiedCharacterClass d ↔ IsUnramifiedIrreducible a := by
  constructor
  · rintro ⟨z, rfl⟩ g hg
    have := h.2 (dim_charClass (nu_cont z)) ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ hg
    rw [centralChar_charClass (nu_cont z), nu_unit z (norm_rec.2 hg)] at this
    exact this
  · intro u
    have d1 : dm d = 1 := by
      have := (h.1.symm.trans (u 1 (one_mem _)))
      exact_mod_cast this
    obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one d1
    obtain ⟨z, rfl⟩ : ∃ z, χ = nu x z := unr_nu fun v hv => by
      obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x v
      have hw := norm_rec.1 hv
      have := (h.2 d1 w hw).symm.trans (u _ hw)
      rw [centralChar_charClass k] at this
      exact Units.ext this
    exact ⟨z, rfl⟩
theorem InertiaCharacterMatches.tw {d : Cl x} {a} (h : InertiaCharacterMatches d a) (z : ℂ) : InertiaCharacterMatches (tw (nu x z) d) a := by
  refine ⟨by rw [rank_class_twist (nu_cont z)]; exact h.1, fun e w hw => ?_⟩
  rw [rank_class_twist (nu_cont z)] at e
  rw [cc_tw (nu_cont z) (by omega), h.2 e w hw]
  simp [nu_unit z (norm_rec.2 hw)]
theorem segmentHasParameter_of_supercuspidal (S : SupercuspidalCorrespondenceExists) {n : ℕ} {σ : Rp (GLv (Fin n) x.v)} (s : AutomorphicRepresentationsGL.SC σ) {a t} (e : rec' x _ σ = {((a, 0), t)}) (j : ℕ) :
    SegmentHasParameter (cl σ, j) ((a, j), t) := by
  have H := LocalCoefficients.ht S
  have W := LocalCoefficients.wlf
  have R := AutomorphicRepresentationsGL.Lc.isRec H x
  have g : σ.Good := s.2.1
  obtain ⟨d, ρ, sm, -, b, hρ⟩ := a.2
  have o := (IsSmoothCharacterBounded.one (b := False) ⟨ρ, sm, False.elim, hρ⟩)
  have hd : n = d := by simpa [e, parameterDim, locOf, o] using (R.dim _ σ g).symm
  have dn : dm (cl σ) = n := (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g).trans (by simp)
  refine ⟨⟨n, σ, s, rfl⟩, rfl, (ex_cl g).2 (AutomorphicRepresentationsGL.Lt.expo W H g e), by rw [dn, hd]; exact o, fun d1 w => ?_⟩
  obtain rfl : d = 1 := by rw [← hd, ← dn]; exact d1
  have c := R.cc _ σ _ 1 _ g (cc_spec g) (sm.tw W.weil t) (by simp [e, character_twist_weilNormHom, chP, seg, hρ]) w
  rw [← c]
  show a.1 w * nrm x.k x.P t w = _
  rw [hρ, ← Pi.mul_apply, ← character_twist_weilNormHom W.weil, WeilDeligneTheory.ch, subgroupExtendByZero_coe]
  simp [Matrix.trace, Matrix.det_unique]
theorem exists_segment_parameter_dictionary (S : SupercuspidalCorrespondenceExists) {a : Cl x} {M : Multiset (Cl x × ℕ)} (hM : IsUnlinkedSegmentProduct a M) {n : ℕ} (ρ' : Rp (GLv (Fin n) x.v))
    (hc : cl ρ' = a) : ∃ T : Multiset ((Cl x × ℕ) × (IrrF x × ℝ)), M = T.map (·.1) ∧ rec' x _ ρ' = T.map (·.2) ∧
      ∀ t ∈ T, SegmentHasParameter t.1 t.2 := by
  obtain ⟨n0, ρ, β, π, Δ, g, c, q, u, ⟨f, hf⟩, rfl⟩ := hM
  have H := LocalCoefficients.ht S
  have W := LocalCoefficients.wlf
  have R := (LocalCoefficients.recs S).1 x
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of W (AutomorphicRepresentationsGL.Lc.isRec H x)
  obtain ⟨b, h1, h2⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.seg_par P q
  have uN := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked W H h2).1 u
  have e0 : rec' x _ ρ = ∑ i, ({b i} : WeilDeligneTheory.Par x) := R.lang n0 β π b ρ h1
    (fun i j _ => uN _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)) g
    (AutomorphicComparison.quo_of _ f.toLinearMap f.surjective hf)
  obtain ⟨e, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (c.trans hc.symm)
  refine ⟨Finset.univ.val.map fun i => ((cl (Δ i).σ, (Δ i).k), b i), by rw [Multiset.map_map]; rfl, ?_, fun t ht => ?_⟩
  · rw [(R.iso _ _ e ρ ρ' g he).symm.trans e0, Multiset.map_map]
    exact (Finset.sum_eq_multiset_sum _ _).trans (by
      rw [show (fun i => ({b i} : WeilDeligneTheory.Par x)) = (fun c => {c}) ∘ b from rfl, ← Multiset.map_map, Multiset.sum_map_singleton]
      rfl)
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
    have := segmentHasParameter_of_supercuspidal S (Δ i).sc (h2 i).2 (b i).1.2
    rw [(h2 i).1]
    exact this
theorem irr_one {θ} (h : IsSmoothCharacterBounded True x.k x.P 1 θ) : IsIrr x.k x.P θ := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  exact ⟨1, ρ, h1, ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩, h2 trivial, h3⟩
theorem isB_one {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : a.1 1 = 1) : IsSmoothCharacterBounded True x.k x.P 1 a.1 := by
  obtain ⟨n, -, k⟩ := a.isB (b := True)
  obtain rfl : n = 1 := by exact_mod_cast k.one.symm.trans h
  exact k
theorem exists_mtc_tensor_of_dim_one {p q : Cl x × ℕ} {b b'} (h : SegmentHasParameter p b) (h' : SegmentHasParameter q b') (d : dm p.1 = 1) (d' : dm q.1 = 1) :
    ∃ c, boundedConstituents x.k x.P (b.1.1.1 * b'.1.1.1) = {c} ∧ ∀ j, SegmentHasParameter (tw (cc p.1) q.1, j) ((c, j), b.2 + b'.2) := by
  have o : b.1.1.1 1 = 1 := by rw [h.dim, d]; simp
  have o' : b'.1.1.1 1 = 1 := by rw [h'.dim, d']; simp
  have k := cc_cont h.cu.pos
  refine ⟨⟨_, irr_one ((isB_one o).mul (isB_one o'))⟩, boundedConstituents_eq_of_sum_eq LocalCoefficients.wlf.weil (by simp), fun j => ⟨h'.cu.tw k, rfl, ?_, ?_, fun _ w => ?_⟩⟩
  · rw [add_comm]
    exact AutomorphicTensorProduct.TensorLocalData.ex_tw k h'.cu.pos h'.ex fun u => by simpa [d] using h.ex u
  · simp [rank_class_twist k, d', o, o']
  · simp only [cc_tw k h'.cu.pos, d', MonoidHom.pow_apply, pow_one, MonoidHom.mul_apply, Units.val_mul, ← h.chr d w, ← h'.chr d' w,
      Complex.ofReal_add, nrm_add LocalCoefficients.wlf.weil, Pi.mul_apply]
    ring
end SegmentParameter
end AdmissibleField
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace SegmentParameter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified)
open CMBaseChange (isobaricSegments sg cg1 cgM)
open AdmissibleField.In
section
variable {x : Pt}
def MultisegmentHasParameter (M : Multiset (Cl x × ℕ)) (φ : WeilDeligneTheory.Par x) : Prop :=
  ∃ T : Multiset ((Cl x × ℕ) × (IrrF x × ℝ)), M = T.map (·.1) ∧ φ = T.map (·.2) ∧ ∀ t ∈ T, SegmentHasParameter t.1 t.2
variable {M N : Multiset (Cl x × ℕ)} {φ ψ : WeilDeligneTheory.Par x}
theorem MultisegmentHasParameter.add (h : MultisegmentHasParameter M φ) (h' : MultisegmentHasParameter N ψ) : MultisegmentHasParameter (M + N) (φ + ψ) := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  obtain ⟨U, rfl, rfl, h'⟩ := h'
  exact ⟨T + U, (Multiset.map_add _ _ _).symm, (Multiset.map_add _ _ _).symm,
    fun t m => (Multiset.mem_add.1 m).elim (h t) (h' t)⟩
theorem MultisegmentHasParameter.bind {α : Type*} (S : Multiset α) {f : α → Multiset (Cl x × ℕ)} {g : α → WeilDeligneTheory.Par x}
    (h : ∀ a ∈ S, MultisegmentHasParameter (f a) (g a)) : MultisegmentHasParameter (S.bind f) (S.bind g) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, rfl, rfl, by simp⟩
  | cons a S ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind]
    exact (h a (by simp)).add (ih fun b m => h b (Multiset.mem_cons_of_mem m))
theorem MultisegmentHasParameter.hgt (h : MultisegmentHasParameter M φ) (θ : ℝ) : CyclicBaseChange.hg θ M = hgP θ φ := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  rw [CyclicBaseChange.hg, hgP, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun t m => ?_)
  simp [locOf, (h t m).dim, (h t m).len, (h t m).cen]
theorem MultisegmentHasParameter.unr (h : MultisegmentHasParameter M φ) : MultisegmentHasParameter (unramifiedSegments M) (unramifiedLinePart φ) := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  refine ⟨T.filter fun t => IsUnramifiedCharacterClass t.1.1, ?_, ?_, fun t m => h t (Multiset.mem_of_mem_filter m)⟩
  · rw [unramifiedSegments, Multiset.filter_map]; rfl
  · rw [unramifiedLinePart, Multiset.filter_map]
    exact congrArg _ (Multiset.filter_congr fun t m => (h t m).rw.unr.symm)
theorem MultisegmentHasParameter.multisegmentHasParameter_tensor (h : MultisegmentHasParameter M φ) (h' : MultisegmentHasParameter N ψ) (d : ∀ p ∈ M, dm p.1 = 1) (d' : ∀ p ∈ N, dm p.1 = 1) :
    MultisegmentHasParameter (cgM M N) (tenP φ ψ) := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  obtain ⟨U, rfl, rfl, h'⟩ := h'
  simp only [cgM, tenP, Multiset.bind_map]
  refine MultisegmentHasParameter.bind _ fun t m => MultisegmentHasParameter.bind _ fun u m' => ?_
  obtain ⟨c, e, k⟩ := exists_mtc_tensor_of_dim_one (h t m) (h' u m') (d _ (Multiset.mem_map_of_mem _ m)) (d' _ (Multiset.mem_map_of_mem _ m'))
  refine ⟨(Multiset.range (min t.1.2 u.1.2 + 1)).map fun i => ((tw (cc t.1.1) u.1.1, t.1.2 + u.1.2 - 2 * i),
    ((c, t.1.2 + u.1.2 - 2 * i), t.2.2 + u.2.2)), ?_, ?_, fun a ha => ?_⟩
  · rw [Multiset.map_map]; rfl
  · simp only [locOf, e, Multiset.singleton_bind, Multiset.map_map, (h t m).len, (h' u m').len]
    rfl
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact k _
theorem ps_iff : PS (M.bind str) ↔ ∀ p ∈ M, dm p.1 = 1 := by
  have e : ∀ (c : Cl x) (t : ℝ), dm (unramifiedTwistClass c t) = dm c := fun c t => by rw [← tw_re]; exact rank_class_twist (nu_cont _) _
  constructor
  · intro h p m
    rw [← e]
    exact h _ (Multiset.mem_bind.2 ⟨p, m, mem_str.2 ⟨0, Nat.zero_le _, rfl⟩⟩)
  · intro h a m
    obtain ⟨p, m', k⟩ := Multiset.mem_bind.1 m
    obtain ⟨i, -, rfl⟩ := mem_str.1 k
    rw [e, h p m']
theorem MultisegmentHasParameter.ab (h : MultisegmentHasParameter M φ) : (∀ p ∈ M, dm p.1 = 1) ↔ AbP φ := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  rw [AbP, Multiset.forall_mem_map_iff, Multiset.forall_mem_map_iff]
  refine forall₂_congr fun t m => ?_
  rw [(h t m).dim, Nat.cast_eq_one]
theorem MultisegmentHasParameter.exists_support_inertiaCharacterMatches (h : MultisegmentHasParameter M φ) : ∃ U : Multiset (Cl x × (IrrF x × ℝ)), M.bind str = U.map (·.1) ∧ sup φ = U.map (·.2) ∧
    ∀ u ∈ U, InertiaCharacterMatches u.1 u.2.1.1 := by
  obtain ⟨T, rfl, rfl, h⟩ := h
  refine ⟨T.bind fun t => (Multiset.range (t.1.2 + 1)).map fun i : ℕ => (tw (nu x (i - t.1.2 / 2)) t.1.1,
    ((t.2.1.1, 0), t.2.2 + (((((locOf x).len t.2.1 : ℕ) : ℝ) - 1) / 2 - i))), ?_, ?_, fun u m => ?_⟩
  · rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun t m => by rw [Multiset.map_map]; rfl
  · rw [sup, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun t m => by rw [Multiset.map_map, ← (h t m).len]; rfl
  · obtain ⟨t, m', k⟩ := Multiset.mem_bind.1 m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 k
    exact (h t m').rw.tw _
theorem le_map_ex {α β : Type*} (f : α → β) (T : Multiset β) : ∀ V : Multiset α, T ≤ V.map f → ∃ V' ≤ V, V'.map f = T := by
  induction T using Multiset.induction_on with
  | empty => exact fun V _ => ⟨0, Multiset.zero_le _, rfl⟩
  | cons b T ih =>
    intro V h
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))
    obtain ⟨V, rfl⟩ := Multiset.exists_cons_of_mem m
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨V', l, rfl⟩ := ih V h
    exact ⟨a ::ₘ V', Multiset.cons_le_cons _ l, Multiset.map_cons _ _ _⟩
theorem MultisegmentHasParameter.ramifiedProductsRamified_of_hasParameter (h : MultisegmentHasParameter M φ) (ps : PS (M.bind str)) (i : RamifiedSupportIndependent φ) : RamifiedProductsRamified (M.bind str) := by
  obtain ⟨U, e, e', h⟩ := h.exists_support_inertiaCharacterMatches
  rw [e] at ps ⊢
  intro T hT T0
  rw [Multiset.filter_map] at hT
  obtain ⟨V, l, rfl⟩ := le_map_ex _ _ _ hT
  have mU : ∀ u ∈ V, u ∈ U := fun u m => Multiset.mem_of_mem_filter (Multiset.mem_of_le l m)
  obtain ⟨g, hg, ne⟩ := i (V.map (·.2)) (by
    rw [e', Multiset.filter_map]
    refine Multiset.map_le_map (l.trans (le_of_eq (Multiset.filter_congr fun u m => ?_)))
    exact not_congr (h u m).unr) (by simpa using T0)
  let w : x.W := ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩
  refine ⟨weilReciprocityMap x w, norm_rec.2 hg, fun o => ne ?_⟩
  have := congrArg (Units.coeHom ℂ) o
  rw [map_multiset_prod, map_one, Multiset.map_map, Multiset.map_map] at this
  rw [Multiset.map_map, ← this]
  exact congrArg _ (Multiset.map_congr rfl fun u m =>
    (h u (mU u m)).2 (ps _ (Multiset.mem_map_of_mem _ (mU u m))) w hg)
end
variable {k : Fld} [NumberField k]
theorem multisegmentHasParameter_isobaric (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (A : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) : MultisegmentHasParameter (isobaricSegments A v) ((isobaricFamily A).fin v) := by
  show MultisegmentHasParameter _ (LocalLanglandsCorrespondence.parI (ptV k v) A)
  rw [isobaricSegments, isobaricLocalClasses, Multiset.bind_map, LocalLanglandsCorrespondence.parI]
  exact MultisegmentHasParameter.bind _ fun π _ => exists_segment_parameter_dictionary S (CMBaseChange.isUnlinkedSegmentProduct_sg_clv I π v) (π.f.loc v) rfl
theorem support_isobaric_eq_bind_segments (I : AutomorphicTensorProduct.In) (A : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport A v = (isobaricSegments A v).bind str := by
  rw [isobaricSegments, isobaricLocalClasses, Multiset.bind_map, isobaricSupport, Multiset.bind_assoc]
  exact Multiset.bind_congr fun π _ => (CMBaseChange.isUnlinkedSegmentProduct_sg_clv I π v).supp
end SegmentParameter
open SegmentParameter
theorem hgD (H : Prerequisites₂) : In.HgD := fun k _ X Z v θ => by
  have dX := multisegmentHasParameter_isobaric H.I H.Z X v
  have dZ := multisegmentHasParameter_isobaric H.I H.Z Z v
  rw [support_isobaric_eq_bind_segments H.I, support_isobaric_eq_bind_segments H.I]
  refine ⟨dX.hgt θ, dX.unr.hgt θ, ps_iff.trans dX.ab, fun p => ⟨dX.ramifiedProductsRamified_of_hasParameter p, fun p' => ?_⟩⟩
  have t := dX.multisegmentHasParameter_tensor dZ (ps_iff.1 p) (ps_iff.1 p')
  exact ⟨t.hgt θ, t.unr.hgt θ⟩
end AdmissibleField
end
end
