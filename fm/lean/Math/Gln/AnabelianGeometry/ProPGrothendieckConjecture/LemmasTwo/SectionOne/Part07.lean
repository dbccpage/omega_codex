import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroupNormalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)

theorem isLocallyConstant_algEquiv_apply₆ {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] (y : L) : IsLocallyConstant fun σ : L ≃ₐ[k] L => σ y := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (k⟮y⟯.fixingSubgroup : Set (L ≃ₐ[k] L)), ?_, ?_, fun τ h => ?_⟩
  · have : FiniteDimensional k k⟮y⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    exact (IntermediateField.fixingSubgroup_isOpen k⟮y⟯).preimage (continuous_const.mul continuous_id)
  · simp
  · have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h y (mem_adjoin_simple_self k y)
    have e : σ ((σ⁻¹ * τ) y) = τ y := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    exact e.symm.trans (congrArg σ this)

section
variable {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] (π : E →* (Ω ≃ₐ[K] Ω)) (ι : Ω →+* PadicAlgCl p)
def lfP : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := PairsOverPlace π ι
  one_mem' := fun y => by simp
  mul_mem' {a b} h k := fun y => by
    show ι (π (a.1 * b.1) y) = (a.2 * b.2) (ι y)
    rw [map_mul, AlgEquiv.mul_apply, h, k, AlgEquiv.mul_apply]
  inv_mem' {a} h := fun y => a.2.injective (by
    show a.2 (ι (π a.1⁻¹ y)) = a.2 (a.2⁻¹ (ι y))
    rw [← h, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one]; rfl)
theorem isClosed_pairsOverPlace [Algebra.IsAlgebraic K Ω] (c : Continuous π) : IsClosed (lfP π ι : Set (E × padicAbsGaloisGroup p)) := by
  have : (lfP π ι : Set (E × padicAbsGaloisGroup p)) = ⋂ y, {z | ι (π z.1 y) = z.2 (ι y)} := by ext z; simp [lfP, PairsOverPlace]
  rw [this]
  refine isClosed_iInter fun y => ?_
  have h := ((isLocallyConstant_algEquiv_apply₆ (k := K) y).comp_continuous (c.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply₆ (k := ℚ_[p]) (ι y)).comp_continuous (continuous_snd (X := E)))
  exact isOpen_compl_iff.1 (h {w | ι w.1 = w.2}ᶜ)
omit [TopologicalSpace E] in
theorem isOpen_map_snd_pairsOverPlace [NumberField K] [IsAlgClosure K Ω] (s : Surjective π) : IsOpen ((lfP π ι).map (MonoidHom.snd E (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  obtain ⟨b, hb⟩ := fg_top ℚ K
  let f : K →+* PadicAlgCl p := ι.comp (algebraMap K Ω)
  have : Finite (f '' b) := (b.finite_toSet.image f).to_subtype
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (f '' b)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (H₁ := (adjoin ℚ_[p] (f '' b)).fixingSubgroup) (fun σ h => ?_) (IntermediateField.fixingSubgroup_isOpen _)
  obtain ⟨τ, hτ⟩ := AbsoluteGenusZero.f0_res (K := K) ι σ.toRingEquiv fun a => CurveTowers.em_eq (k := ℚ) ((σ.toRingEquiv : _ →+* _).comp f) f (fun c => by simp)
    (fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (subset_adjoin _ _ ⟨z, hz, rfl⟩)) (hb.ge trivial : a ∈ _)
  obtain ⟨e, rfl⟩ := s τ
  exact ⟨(e, σ), hτ, rfl⟩
end
variable {p : ℕ} [Fact p.Prime]
theorem range_conj_eq_cyc_conj {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (c : Multiplicative ℤ_[p] →ₜ* Q) (q : Q) : (Set.range fun t => q * c t * q⁻¹) = Cyc (q * c (ofAdd 1) * q⁻¹) :=
  let e := (MulAut.conj q).toMonoidHom.comp c.toMonoidHom
  have he : Continuous e := show Continuous fun t => q * c t * q⁻¹ by fun_prop
  Set.Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he t) (cyc_le_of_isClosed_of_mem (D := e.range) (isCompact_range he).isClosed ⟨ofAdd 1, rfl⟩)
variable {n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : CuspidalExtension.Mx (cy p K Ω) 0 (n + 3) P E)
theorem exists_cusp_class_preserving_pairs_over_place (p2 : p ≠ 2) (ι : Ω →+* PadicAlgCl p) : ∃ (A : Subgroup (E × padicAbsGaloisGroup p)) (κ : E × padicAbsGaloisGroup p →* MulAut P), IsClosed (A : Set (E × padicAbsGaloisGroup p)) ∧ ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι ∧
    IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p))) ∧ (∀ q, (X.j q, 1) ∈ A) ∧ (∀ z q, X.j (κ z q) = z.1 * X.j q * z.1⁻¹) ∧ (∀ z, Continuous (κ z)) ∧
    MarksRaisedToCyclotomicPower p (κ.comp A.subtype) (·.1.2) fun i => X.S.c i (ofAdd 1) := by
  obtain ⟨m, ka, ko⟩ := AbsoluteGenusZero.cuspidalActionExists_of_layersGenusZero AbsoluteGenusZero.layersGenusZero_holds p n K Ω P E X p2
  let V : Subgroup E :=
    { carrier := {e | ∀ a, AbsoluteGenusZero.SameCuspClass ⊤ ((m e).1.2.2 a) a}
      one_mem' := fun a => by rw [map_one]; exact .rfl
      mul_mem' := fun {x y} h k a => by rw [map_mul]; exact (h _).trans (k a)
      inv_mem' := fun {x} h a => by
        have := h ((m x).1.2.2.symm a)
        rw [Equiv.apply_symm_apply] at this
        rw [map_inv]; exact this.symm }
  have Vo : IsOpen (V : Set E) := by
    convert ko ⊤ .top using 1
    exact Set.ext fun e => ⟨fun h => ⟨AbsoluteGenusZero.CuspidalAut.mp_top, h⟩, fun h => h.2⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  have cl := isClosed_pairsOverPlace X.π.toMonoidHom ι X.π.continuous
  have pj : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  refine ⟨lfP X.π.toMonoidHom ι ⊓ V.comap (MonoidHom.fst _ _), (MonoidHom.fst _ _).comp ((AbsoluteGenusZero.CuspidalAut X.S).subtype.comp (m.comp (MonoidHom.fst _ _))),
    cl.inter ((V.isClosed_of_isOpen Vo).preimage continuous_fst), fun _ h => h.1,
    isOpen_image_inter_of_isOpen_map (f := MonoidHom.snd E (padicAbsGaloisGroup p)) continuous_snd cl (isOpen_map_snd_pairsOverPlace _ ι X.surj) (Vo.preimage continuous_fst), fun q => ⟨fun y => ?_, fun a => ⟨q, trivial, Subtype.ext (funext fun t => ?_)⟩⟩,
    fun z => (ka z.1).1, fun z => (m z.1).2.1, fun e c => ?_⟩
  · exact congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) (pj q)
  · have := (m (X.j q)).2.2.2 a t
    rw [(ka _).2, pj, map_one, Units.val_one, one_mul] at this
    refine this.symm.trans (X.inj (((ka _).1 _).trans ?_))
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  · obtain ⟨y, -, hy⟩ := e.2.2 (AbsoluteGenusZero.standardCusp X.S c)
    have := (m e.1.1).2.2.2 (AbsoluteGenusZero.standardCusp X.S c) 1
    have ch : cy p K Ω (X.π e.1.1) = padicCyclotomicChar e.1.2 := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => e.2.1 y).symm
    rw [(ka _).2, ch, mul_one] at this
    exact ⟨y, _, ⟨(X.S.c c).toMonoidHom, (X.S.c c).continuous, rfl, rfl⟩, this.trans (congrArg (fun a : AbsoluteGenusZero.Cusp₂ X.S => a.1 (padicCyclotomicChar e.1.2 : ℤ_[p]ˣ)) hy)⟩
theorem exists_mulAut_hom_of_conj_stable {D N A : Type} [Group D] [Group N] [Group A] (J : D →* A) (i : Injective J) (f : N →* A) (h : ∀ z d, ∃ d', J d' = f z * J d * (f z)⁻¹) :
    ∃ κ : N →* MulAut D, ∀ z d, J (κ z d) = f z * J d * (f z)⁻¹ := by
  choose F hF using h
  exact ⟨MonoidHom.mk' (fun z => ⟨⟨F z, F z⁻¹, fun d => i (by simp [hF, mul_assoc]), fun d => i (by simp [hF, mul_assoc])⟩, fun a b => i (by simp [hF, mul_assoc])⟩)
    fun a b => MulEquiv.ext fun d => i (by show J (F _ _) = J (F _ (F _ _)); simp [hF, mul_assoc]), hF⟩
theorem exists_genus_zero_surfaceGroup_of_markSys {D : Type} [Group D] [TopologicalSpace D] [Pf D] {g m l : ℕ} {a b : Fin g → D} {z : Fin m → D} (ms : CuspedSurfaceGroupWeights.MarkSys p a b z) (pro : ProP p D) (hg : g = 0) (hm : l = m) :
    ∃ T : CuspidalExtension.ProPSurfaceGroup p 0 l D, ∀ j, T.c j (ofAdd 1) = z (j.cast hm) := by
  subst hg hm
  choose e he h1 using fun j => (CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p pro (z j)).imp fun _ h => And.intro h.1 h.2.1
  obtain rfl : (fun j => e j (ofAdd 1)) = z := funext h1
  refine ⟨⟨a, b, fun j => ⟨e j, he j⟩, fun U => ?_, ms.2.2.1, ms.2.2.2⟩, fun _ => rfl⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.toSubgroup.one_mem
  obtain ⟨n, hn⟩ := pro W.toSubgroup W.isOpen inferInstance
  exact exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out (hn ▸ Subgroup.index_dvd_of_le hW)
omit [NumberField K] [IsAlgClosure K Ω] [Pf P] [Pf E] in
theorem exists_eq_mk_one_of_mem_pairsOverPlace {ι : Ω →+* PadicAlgCl p} {z} (m : z ∈ PairsOverPlace X.π.toMonoidHom ι) (o : z.2 = 1) : ∃ q, z = (X.j q, 1) :=
  ((X.ex z.1).1 (AlgEquiv.ext fun y => ι.injective ((m y).trans (congrArg (fun s : padicAbsGaloisGroup p => s (ι y)) o)))).imp fun _ h => Prod.ext h.symm o
omit [NumberField K] [IsAlgClosure K Ω] in
theorem lc_vertex_group_of_cm {ι : Ω →+* PadicAlgCl p} {A : Subgroup (E × padicAbsGaloisGroup p)} {κ : A →* MulAut P} {k : ℕ} (G : CuspidalGraphOfGroups P k (n + 3)) (cl : IsClosed (A : Set (E × padicAbsGaloisGroup p))) (sb : ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι)
    (op : IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p)))) (jA : ∀ q, (X.j q, 1) ∈ A) (hκ : ∀ z q, X.j (κ z q) = z.1.1 * X.j q * z.1.1⁻¹) (rg : G.Rig)
    (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (v) (hD : IsClosed (G.D v : Set P)) {𝓙} (k₀ : IntermediateField ℚ_[p] (Qb p)) (fd : FiniteDimensional ℚ_[p] k₀)
    (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓙 fun (σ : Qb p ≃ₐ[k₀] Qb p) (c : G.D v → G.D v) => ∃ e : A, ⇑σ = e.1.2 ∧ ∀ d, (c d).1 = κ e d) : IsLocalCurveAction X ι 𝓙 Subtype.val := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  let j := (X.j.toMonoidHom.prod 1).codRestrict A jA
  let r := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp A.subtype
  have ji : Injective j := fun _ _ e => X.inj (congrArg (·.1.1) e)
  have jκ : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => Subtype.ext (Prod.ext (hκ e q) (by simp [j]))
  obtain ⟨c1, c2, c3, -⟩ := vertexGroup_normalizer_spec ji jκ ((X.j.continuous.prodMk continuous_const).subtype_mk _) G v hD rg nat _ rfl
  have nm := mem_normalizer_map_iff ji jκ (G.D v)
  generalize Subgroup.normalizer ((G.D v).map j : Set A) = N at c1 c2 c3 nm
  obtain ⟨κ', h'⟩ := exists_mulAut_hom_of_conj_stable (X.j.toMonoidHom.comp (G.D v).subtype) (X.inj.comp Subtype.val_injective) ((MonoidHom.fst _ _).comp (N.map A.subtype).subtype)
    (by rintro ⟨_, e, m, rfl⟩ d; exact ⟨⟨κ e d, ((nm e).1 m d).1 d.2⟩, hκ e d⟩)
  obtain ⟨F, _, _, _, M, C, θ, h, mc, H⟩ := cm
  refine ⟨N.map A.subtype, κ', cl.isClosedEmbedding_subtypeVal.isClosedMap _ c1, by rintro _ ⟨e, -, rfl⟩; exact sb e.2, ?_, fun z => ⟨?_, ?_⟩, h', k₀, fd, F, _, _, ‹_›, M, C, θ, h, mc, ?_⟩
  · have := isOpen_image_inter_of_isOpen_map (f := r) (continuous_snd.comp continuous_subtype_val) (A := ⊤) isClosed_univ
      (by rw [← MonoidHom.range_eq_map, MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map]; exact op) c3
    rw [Subgroup.coe_top, Set.univ_inter] at this
    exact Subgroup.isOpen_mono (H₁ := (N ⊔ j.range).map r) (H₂ := (N.map A.subtype).map (MonoidHom.snd _ _))
      (Subgroup.map_le_iff_le_comap.2 (sup_le (fun e m => ⟨_, ⟨e, m, rfl⟩, rfl⟩) (by rintro _ ⟨q, rfl⟩; exact one_mem ((N.map A.subtype).map (MonoidHom.snd _ _))))) this
  · rintro ⟨⟨e, m, rfl⟩, o⟩
    obtain ⟨q, hq⟩ := exists_eq_mk_one_of_mem_pairsOverPlace X (sb e.2) o
    exact ⟨⟨q, (c2 q).1 ((Subtype.ext hq : e = j q) ▸ m)⟩, hq⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨j d, (c2 _).2 d.2, rfl⟩, rfl⟩
  · rintro s σ _ a ⟨⟨_, e, m, rfl⟩, -, b, rfl⟩
    exact H s σ _ a ⟨e, b, fun d => X.inj ((h' _ d).trans (hκ e d).symm)⟩
end ProPGrothendieck.MotivicMarkedExtensions
