import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.ShintaniTransport
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.EllipticNorms
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}
  {P : Ideal Zb} (hP : P.IsMaximal)

variable (k) in
abbrev pl : Pl k := (PolarisedDeformation.pt k P hP).v

namespace Model
open _root_.TotallyRealFunctoriality.V4 (good_F cm_of_good)

theorem isComplexConjugation_conj₃ {c : G} (h : IsCx c) (g : G) : IsCx (g * c * g⁻¹) :=
  let ⟨φ, e⟩ := h; ⟨φ.comp (g⁻¹ : G).toRingEquiv.toRingHom, fun z => by simpa using e (g⁻¹ z)⟩

theorem exists_fld (K M : Fld) [NumberField K] [cm : IsCMField K] [NumberField M] (g : TotallyRealFunctoriality.V4.Good M) {A : Subgroup G} (lo : (Gal M).normalCore ≤ A) (hi : A ≤ Gal K) :
    ∃ (l : Fld) (_ : NumberField l) (_ : IsCMField l), Gal l = A := by
  have o : IsOpen (Gal M : Set G) := M.fixingSubgroup_isOpen
  have := Subgroup.quotient_finite_of_isOpen _ o
  have : (Gal M).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  replace o := Subgroup.isOpen_mono lo (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o)))
  obtain ⟨l, rfl⟩ : ∃ l : Fld, Gal l = A := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨A, Subgroup.isClosed_of_isOpen _ o⟩⟩
  have : NumberField l := { to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite l).1 o }
  have same (a b) (ha : IsCx a) (hb : IsCx b) : a⁻¹ * b ∈ Gal l := lo fun t => by
    convert g.same _ _ (isComplexConjugation_conj₃ ha t) (isComplexConjugation_conj₃ hb t) using 1; group
  obtain ⟨c, φ, hc⟩ : ∃ c, IsCx c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  refine ⟨l, this, cm_of_good l ⟨same, fun a ha x hx => CharactersWithLocalConditions.mem_of_fixed fun t m => ?_⟩ ⟨φ, hc⟩ fun m => ?_, rfl⟩
  · have e := congrArg a (CharactersWithLocalConditions.mem_Gal.1 (mul_mem (same _ _ ha (isComplexConjugation_conj₃ ha t)) m) x hx)
    simpa using e
  · exact IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K Qb))
      (RingHom.ext fun x => (hc x).symm.trans (congrArg φ (CharactersWithLocalConditions.mem_Gal.1 (hi m) x x.2)))

theorem sup_step {Γ : Type} [Group Γ] (N D D' : Subgroup Γ) [N.Normal] (nm : ∀ g ∈ D, ∀ h ∈ D', g * h * g⁻¹ ∈ D') :
    (∀ g ∈ N ⊔ D, ∀ h ∈ N ⊔ D', g * h * g⁻¹ ∈ N ⊔ D') ∧ (N ⊔ D').relIndex (N ⊔ D) = (N ⊔ D').relIndex D := by
  simp only [← QuotientGroup.comap_map_mk', Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N), and_true]
  rintro g ⟨a, m, e⟩ h ⟨b, n, f⟩
  exact ⟨_, nm a m b n, by simp only [_root_.map_mul, map_inv, e, f]⟩

include C hP in
theorem exists_step (hd : d.Prime) (ne : ¬ AutomorphyLiftingStatement.loc k P ≤ Gal k') : ∃ (l l' : Fld) (_ : NumberField l) (_ : NumberField l') (_ : IsCMField l) (_ : IsCMField l'),
    AutomorphyLiftingStatement.loc l P = AutomorphyLiftingStatement.loc k P ∧ AutomorphyLiftingStatement.loc l' P = AutomorphyLiftingStatement.loc k' P ∧ ∃ s σ η, CycExt l l' d s σ η := by
  obtain ⟨K, _, _, -, -, e : AutomorphyLiftingStatement.loc K P = AutomorphyLiftingStatement.loc k P⟩ := LocalLanglandsCorrespondence.fldX_of_fl PolarisedDeformation.flMain (PolarisedDeformation.pt k P hP)
  obtain ⟨K', _, _, -, -, e' : AutomorphyLiftingStatement.loc K' P = AutomorphyLiftingStatement.loc k' P⟩ := LocalLanglandsCorrespondence.fldX_of_fl PolarisedDeformation.flMain (PolarisedDeformation.pt k' P hP)
  have : NumberField (K ⊔ K' : Fld) := { to_finiteDimensional := inferInstance }
  have key (F : Fld) [NumberField F] [IsCMField F] (le : F ≤ K ⊔ K') : ∃ (l : Fld) (_ : NumberField l) (_ : IsCMField l),
      Gal l = (Gal (K ⊔ K')).normalCore ⊔ AutomorphyLiftingStatement.loc F P ∧ AutomorphyLiftingStatement.loc l P = AutomorphyLiftingStatement.loc F P := by
    have hi : (Gal (K ⊔ K')).normalCore ⊔ AutomorphyLiftingStatement.loc F P ≤ Gal F := sup_le ((Subgroup.normalCore_le _).trans (Gal_anti le)) inf_le_right
    obtain ⟨l, a, b, e⟩ := exists_fld F _ ((good_F K (.inr ‹_›)).sup (good_F K' (.inr ‹_›))) le_sup_left hi
    exact ⟨l, a, b, e, le_antisymm (inf_le_inf_left _ (e.trans_le hi)) (le_inf inf_le_left (le_sup_right.trans e.ge))⟩
  obtain ⟨l, _, _, g, D⟩ := key K le_sup_left
  obtain ⟨l', _, _, g', D'⟩ := key K' le_sup_right
  rw [e] at g D; rw [e'] at g' D'
  obtain ⟨ξ, ker, -⟩ := C.hom
  have eq : (Gal k').subgroupOf (Gal k) = ξ.ker := Subgroup.ext fun g => (ker g).symm
  have st := sup_step (Gal (K ⊔ K')).normalCore (AutomorphyLiftingStatement.loc k P) (AutomorphyLiftingStatement.loc k' P) fun a m b n => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ m.1 n.1) (Subgroup.inv_mem _ m.1),
    (ker _).1 (ξ.normal_ker.conj_mem ⟨b, Gal_anti C.le n.2⟩ ((ker _).2 n.2) ⟨a, m.2⟩)⟩
  rw [← g, ← g'] at st
  have le : Gal l' ≤ Gal l := by rw [g, g']; exact sup_le_sup_left (inf_le_inf_left _ (Gal_anti C.le)) _
  replace le : l ≤ l' := fun x m => CharactersWithLocalConditions.mem_of_fixed fun t h => CharactersWithLocalConditions.mem_Gal.1 (le h) x m
  refine ⟨l, l', ‹_›, ‹_›, ‹_›, ‹_›, D, D', CMBaseChange.cyc_of le hd ⟨le, st.1⟩ ?_⟩
  have : (Gal l').subgroupOf (AutomorphyLiftingStatement.loc k P) = (Gal k').subgroupOf _ := Subgroup.ext fun t => ⟨fun m => (D'.le ⟨t.2.1, m⟩).2, fun m => (D'.ge ⟨t.2.1, m⟩).2⟩
  rw [st.2, Subgroup.relIndex, this, ← Subgroup.relIndex]
  refine (hd.eq_one_or_self_of_dvd _ ?_).resolve_left (mt Subgroup.relIndex_eq_one.1 ne)
  rw [← Subgroup.relIndex_subgroupOf (show AutomorphyLiftingStatement.loc k P ≤ Gal k from inf_le_right), eq]
  exact (Subgroup.relIndex_dvd_index_of_normal ..).trans ((Subgroup.index_ker ξ).dvd.trans (ξ.range.card_subgroup_dvd_card.trans (Nat.card_zmod d).dvd))

variable {x y z x' y' z' : Pt}

structure Ident (z : Pt) (a : x.K ≃+* y.K) : Prop where
  tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso a
  W : y.W = x.W
  wc : ∀ c, Cu c → wc y c = wc x (pull a.toRingHom c)
  ext : ∃ f : y.K →+* z.K, x.IsLocalExtension z ∧ y.IsLocalExtension z ∧ x.IsExt z (f.comp a.toRingHom) ∧ y.IsExt z f

theorem ident (h : x.IsLocalExtension z) (k : y.IsLocalExtension z) (D : x.D = z.D) (E : y.D = z.D) : ∃ a : x.K ≃+* y.K, Ident z a := by
  have one {x : Pt} (h : x.IsLocalExtension z) (D : x.D = z.D) : ∃ u : x.K ≃+* z.K, x.IsExt z u.toRingHom ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso u :=
    let ⟨_, e, _⟩ := WeilDeligneTheory.F.ext x z h; ⟨tr.eqv h D e, e, tr.tp h D e⟩
  obtain ⟨u, hu, tu⟩ := one h D
  obtain ⟨v, hv, tv⟩ := one k E
  refine ⟨u.trans v.symm, ⟨fun t => (tv.symm.nrm _).trans (tu.nrm t), tu.q.trans tv.q.symm⟩, (tr.W_eq k E).trans (tr.W_eq h D).symm, fun c cu => ?_, v.toRingHom, h, k, ?_, hv⟩
  · have cu' : Cu (pull v.symm.toRingHom c) := (cuspidal_pull_class_iff tv.symm).2 cu
    have := ((LocalLanglandsCorrespondence.M.rt LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 _ _ _ k E hv _ cu').trans ((LocalLanglandsCorrespondence.M.rt LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 _ _ _ h D hu _ cu').symm
    rwa [BaseChangeAndInduction.pull_pull, BaseChangeAndInduction.pull_pull, v.symm_toRingHom_comp_toRingHom, BaseChangeAndInduction.pull_id] at this
  · rwa [show v.toRingHom.comp (u.trans v.symm).toRingHom = u.toRingHom from RingHom.ext fun _ => v.apply_symm_apply _]

theorem ident_sup {l : Fld} [NumberField l] [NumberField (k ⊔ l : Fld)] (D : AutomorphyLiftingStatement.loc l P = AutomorphyLiftingStatement.loc k P) :
    ∃ a : (PolarisedDeformation.pt k P hP).K ≃+* (PolarisedDeformation.pt l P hP).K, Ident (PolarisedDeformation.pt (k ⊔ l) P hP) a :=
  have e : AutomorphyLiftingStatement.loc k P = AutomorphyLiftingStatement.loc (k ⊔ l) P :=
    le_antisymm (fun _ m => ⟨m.1, IntermediateField.fixingSubgroup_sup.ge ⟨m.2, (D.ge m).2⟩⟩) (inf_le_inf_left _ (Gal_anti le_sup_left))
  ident ⟨(le_sup_left : k ≤ k ⊔ l), rfl⟩ ⟨(le_sup_right : l ≤ k ⊔ l), rfl⟩ e (D.trans e)

variable {a : x.K ≃+* y.K} {b : x'.K ≃+* y'.K}

theorem Ident.homeo (h : Ident z a) : IsHomeomorph a :=
  isHomeomorph_iff_isEmbedding_surjective.2 ⟨(AddMonoidHomClass.isometry_of_norm a h.tp.nrm).isEmbedding, a.surjective⟩

theorem Ident.move (h : Ident z a) (h' : Ident z' b) (lx : x.IsLocalExtension x') (ly : y.IsLocalExtension y') (lz : z.IsLocalExtension z') (e : SimpleTraceFormula.LocalCyclicExtension x.v x'.v d) (ex : x.IsExt x' e.ι) :
    ∃ (e' : SimpleTraceFormula.LocalCyclicExtension y.v y'.v d) (m : Same e e'), m.a = a ∧ m.b = b ∧ y.IsExt y' e'.ι := by
  obtain ⟨f, l₁, l₂, f₁, f₂⟩ := h.ext
  obtain ⟨g, m₁, m₂, g₁, g₂⟩ := h'.ext
  obtain ⟨ι, hι, -⟩ := WeilDeligneTheory.F.ext _ _ ly
  obtain ⟨j, hj, -⟩ := WeilDeligneTheory.F.ext _ _ lz
  have e₁ := (WeilDeligneTheory.F.ext x z' ⟨l₁.1.trans lz.1, l₁.2.trans lz.2⟩).unique (_root_.ClassFieldsTheory.D.isExt_comp lx ex g₁) (_root_.ClassFieldsTheory.D.isExt_comp l₁ f₁ hj)
  have e₂ := (WeilDeligneTheory.F.ext y z' ⟨l₂.1.trans lz.1, l₂.2.trans lz.2⟩).unique (_root_.ClassFieldsTheory.D.isExt_comp l₂ f₂ hj) (_root_.ClassFieldsTheory.D.isExt_comp ly hι g₂)
  have sq (t) : b (e.ι t) = ι (a t) := g.injective ((RingHom.congr_fun e₁ t).trans (RingHom.congr_fun e₂ (a t)))
  obtain ⟨c, hc⟩ : ∃ c : (x'.K ≃+* x'.K) →* (y'.K ≃+* y'.K), ∀ s t, c s (b t) = b (s t) :=
    ⟨.mk' (fun s => b.symm.trans (s.trans b)) fun _ _ => RingEquiv.ext (by simp), by simp⟩
  refine ⟨⟨ι, c e.s, a.surjective.forall.2 fun t => by rw [← sq, h.tp.nrm, h'.tp.nrm, e.nι], b.surjective.forall.2 fun t => by rw [hc, h'.tp.nrm, h'.tp.nrm, e.ns],
    b.surjective.forall.2 fun t => ?_, (orderOf_injective c (fun s t k => RingEquiv.ext fun u => b.injective (by rw [← hc, k, hc])) _).trans e.ord⟩,
    ⟨a, b, h.homeo, h'.homeo, sq, fun _ => (hc ..).symm⟩, rfl, rfl, hι⟩
  simp only [hc, RingHom.mem_range, a.surjective.exists, ← sq, b.injective.eq_iff, e.fix]

end Model

theorem exists_cm (hd : d.Prime) (tc : IsTotallyComplex k) {e : SimpleTraceFormula.LocalCyclicExtension (pl k hP) (pl k' hP) d} (o : Over C e) :
    ∃ (l l' : Fld) (_ : NumberField l) (_ : NumberField l') (_ : IsCMField l) (_ : IsCMField l') (s' σ' η' : _) (C' : CycExt l l' d s' σ' η')
      (e' : SimpleTraceFormula.LocalCyclicExtension (pl l hP) (pl l' hP) d) (m : Same e e'), (AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso m.a ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso m.b) ∧ Over C' e' ∧
      (PolarisedDeformation.pt l P hP).W = (PolarisedDeformation.pt k P hP).W ∧ (PolarisedDeformation.pt l' P hP).W = (PolarisedDeformation.pt k' P hP).W ∧
      (∀ c, Cu c → wc (PolarisedDeformation.pt l P hP) c = wc (PolarisedDeformation.pt k P hP) (pull (x := PolarisedDeformation.pt l P hP) m.a.toRingHom c)) ∧
      ∀ c, Cu c → wc (PolarisedDeformation.pt l' P hP) c = wc (PolarisedDeformation.pt k' P hP) (pull (x := PolarisedDeformation.pt l' P hP) m.b.toRingHom c) := by
  have ex : (PolarisedDeformation.pt k P hP).IsExt (PolarisedDeformation.pt k' P hP) e.ι := ⟨o.cont, fun a b h => (o.ext a).trans (congrArg _ (Subtype.ext h))⟩
  have ne : ¬ AutomorphyLiftingStatement.loc k P ≤ Gal k' := fun h => hd.ne_one <| e.ord.symm.trans <| orderOf_eq_one_iff.2 <| RingEquiv.ext fun t => (e.fix t).2 <|
    (tr.eqv (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt k' P hP) ⟨C.le, rfl⟩ (le_antisymm (le_inf inf_le_left h) (inf_le_inf_left _ (Gal_anti C.le))) ex).surjective t
  obtain ⟨l, l', n, n', cm, cm', D, D', s', σ', η', C'⟩ := Model.exists_step C hP hd ne
  have : NumberField (k ⊔ l : Fld) := { to_finiteDimensional := inferInstance }
  have : NumberField (k' ⊔ l' : Fld) := { to_finiteDimensional := inferInstance }
  obtain ⟨a, ha⟩ := Model.ident_sup hP D
  obtain ⟨b, hb⟩ := Model.ident_sup hP D'
  obtain ⟨e', m, rfl, rfl, ex'⟩ := ha.move hb ⟨C.le, rfl⟩ ⟨C'.le, rfl⟩ ⟨sup_le_sup C.le C'.le, rfl⟩ e ex
  refine ⟨l, l', n, n', cm, cm', s', σ', η', C', e', m, ⟨ha.tp, hb.tp⟩, ⟨?_, ex'.1, fun t => ex'.2 t ⟨t, C'.le t.2⟩ rfl⟩, ha.W, hb.W, ha.wc, hb.wc⟩
  obtain ⟨mem, -, one, -, -, spl, -⟩ := AutomorphicTensorProduct.places _ _ _ _ _ _ C' hd (pl l hP)
  have un : und C'.le (pl l' hP) = pl l hP := (AutomorphicTensorProduct.placeBelow_eq_iff₃ ..).2 (Ideal.ext fun _ => Iff.rfl)
  obtain ⟨w, h⟩ := one.1 fun h => by
    obtain ⟨-, j, hj⟩ := (spl _ un).2.2.2 h
    have eq := WeilDeligneTheory.F.Ex.uniq hj ((WeilDeligneTheory.F.isExt_iff (x := PolarisedDeformation.pt l P hP) (y := PolarisedDeformation.pt l' P hP) C'.le).1 ex')
    exact hd.ne_one (e'.ord.symm.trans (orderOf_eq_one_iff.2 (RingEquiv.ext fun t => (e'.fix t).2
      ⟨j.symm t, (RingHom.congr_fun eq _).symm.trans (j.apply_symm_apply t)⟩)))
  rwa [Finset.mem_singleton.1 (h.le ((mem _).2 un))]

end ArtinSoluble.X.CyclicBaseChange₂
