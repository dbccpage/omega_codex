import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ToralForms.BoundedLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.FrameLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈)
  {P : Type} [Fintype P] [DecidableEq P] (𝒦 : P → PField p) [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {N e : ℕ}

set_option maxHeartbeats 250000

theorem Tor.field_eq {K L : IntermediateField ℚ Qb} (h : K.fixingSubgroup = L.fixingSubgroup) : K = L :=
  (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans ((congrArg IntermediateField.fixedField h).trans (InfiniteGalois.fixedField_fixingSubgroup _))

def Tor.Small {F : Type} [NormedField F] (e : ℕ) (g : GL (Fin N) F) : Prop :=
  ((∀ a b, ‖g a b‖ ≤ 1) ∧ (IsOfFinOrder g → g = 1)) ∧ ∀ k, ∃ y, ‖y‖ = 1 ∧ y ^ e = g.1 k k

theorem Tor.small (E : PField p) [FiniteDimensional ℚ_[p] E] (he : 0 < e) : ∃ J : OpenSubgroup (GL (Fin N) E), ∀ g ∈ J, Small e g := by
  have key (F : Type) [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (h : ∃ x : F, 1 < ‖x‖) :
      ∃ J : OpenSubgroup (GL (Fin N) F), ∀ g ∈ J, Small e g := let _ : NontriviallyNormedField F := ⟨h⟩; exists_small N F he
  have := FiniteDimensional.complete ℚ_[p] E
  obtain ⟨x, h⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  exact key E ⟨⟨_, E.algebraMap_mem x⟩, h.trans_eq (norm_algebraMap' (PadicAlgCl p) x).symm⟩

theorem Tor.Small.of_map {F E : Type} [NormedField F] [NormedField E] (i : F ≃+* E) (c : Continuous i) (g : GL (Fin N) F)
    (h : Small e (g.map i.toRingHom)) : Small e g := by
  refine ⟨⟨fun a b => norm_le i c (h.1.1 a b), fun t => (map_eq_one_iff (GeneralLinearGroup.map i.toRingHom)
    (Units.map_injective (Matrix.map_injective i.injective))).1 (h.1.2 (MonoidHom.isOfFinOrder _ t))⟩, fun k => ?_⟩
  obtain ⟨y, n, q⟩ := i.surjective.exists.1 (h.2 k)
  exact ⟨y, (norm_le i c n.le).antisymm ((inv_le_one₀ (norm_pos_iff.2 fun z => by simp [z] at n)).1 (norm_inv y ▸ norm_le i c (by simp [n]))),
    i.injective ((map_pow ..).trans q)⟩

theorem toralAt_twist {B : Base p} {f : Z.Form} (le : f.G ≤ B.E) {v} (h : Fam.ToralAt f v e) {χ} (hχ : Fam.HasWt B f.G χ 0)
    (pow : ∀ i ∈ f.G, i ∈ v.I → χ i ^ e = 1) : Fam.ToralAt (Fam.twist B f χ) v e := by
  have t : f.IsTwist B.ι χ (Fam.twist B f χ) := Classical.epsilon_spec ((Z.PadicHeckeCharacter.exists_twist (B := B.toZ) f hχ).imp fun _ => And.left)
  generalize Fam.twist B f χ = f' at t
  obtain ⟨K, φ, x, o, s, k, i⟩ := f'
  obtain rfl : K = f.K := Tor.field_eq t.field
  obtain ⟨-, ν, c, w, q⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 hχ
  obtain ⟨η, m, al, z, av⟩ := w.exists_hecke (K := f.K) c
  replace av := av.congr q
  obtain rfl : 0 = m := (C.Zeta.emb_onto f.K).injective_comp_right z
  obtain ⟨P, hP⟩ := f.exists_isCusp
  obtain ⟨P', hQ⟩ := Z.Form.exists_isCusp ⟨f.K, φ, x, o, s, k, i⟩
  obtain ⟨hn, eq⟩ := t.cusp hP av hQ
  obtain ⟨n, _⟩ := φ
  obtain rfl : f.f.n = n := hn
  obtain rfl := eq_of_heq eq
  obtain ⟨a, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨V, par, N, dg, ex⟩ := h
  obtain ⟨Y, hN, hY⟩ := Z.Form.TwistParameter.tw P (f.pl v) L (Z.Form.FC.unit η (x - f.x))
  obtain ⟨W, iso, WN, Wρ⟩ := Z.Form.TwistParameter.exists_iso (((Z.Form.FC.unit η (x - f.x)).loc (f.pl v)).comp (a (LocalCorrespondence.lf (f.pl v))))
    (Z.Form.FC.iso_symm ((Z.Form.TwistParameter.par_iff L hP).1 par)) Y hN hY
  suffices ∀ u, LocalCorrespondence.LF.deg u = 0 → W.ρ u ^ e = 1 from
    ⟨W, (Z.Form.TwistParameter.par_iff L hQ (w := f.pl v)).2 iso, WN.trans N, fun u => (congrArg IsDiag (Wρ u)).mpr ((dg u).smul _), this⟩
  have key : ∀ y, ‖y.1‖ = 1 → (η.loc (f.pl v) y : ℂ) ^ e = 1 := (Z.PadicHeckeCharacter.recip_surj (K := f.K) (v := v)).forall.2 fun w n => B.ι.injective <| by
    obtain ⟨j, c⟩ := Z.PadicHeckeCharacter.exists_compatible_embedding B.ι
    obtain ⟨μ, rc, eμ⟩ := av.exists_rChar c al
    obtain ⟨hI, hG⟩ := (WeilDeligneTheory.weil.ker _ w.1 w.2).1.1 (Tor.deg_zero.1 ((Z.PadicHeckeCharacter.norm_recip w).symm.trans n))
    have l : ((μ w).1 : PadicAlgCl p) = j.symm (η.loc _ (Z.PadicHeckeCharacter.recip f.K v w)) := (rc.loc v.ideal v.isMaximal w).trans
      ((congrArg _ (Finset.prod_eq_one fun _ _ => zpow_zero _)).trans (mul_one _))
    rw [map_pow, _root_.map_one, ← pow w hG hI, ← eμ w hG, l, c _ (Z.PadicHeckeCharacter.algebraic al _ _)]; rfl
  intro u d
  have n := (L.1 _).2.1 u
  rw [d, zpow_zero] at n
  rw [Wρ, _root_.smul_pow, ex u d, MonoidHom.comp_apply, Z.Form.FC.unit_loc, mul_pow, key _ n, n]; simp

variable {Q 𝒦} in
theorem Tor.exists_local {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] (X : Frame Q K 𝒦) (J : ∀ v, OpenSubgroup (GL (Fin N) (𝒦 v)))
    (int : ∀ v, ∀ g ∈ J v, ∀ a b, ‖g a b‖ ≤ 1) : ∃ I : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K)), (∀ w, I w ≤ RamanujanSelberg.KO w N) ∧
      (∀ w, IsOpen (I w).carrier) ∧ (∀ w ∈ tame p K, RamanujanSelberg.KO w N ≤ I w) ∧ ∀ v g, g ∈ I (X.pl v) ↔ g.map (X.iso v).toRingHom ∈ J v := by
  let φ (v) := GeneralLinearGroup.map (n := Fin N) (X.iso v).toRingHom
  let W : Subgroup (FiniteAdelicGeneralLinear₂ K N) := ⨅ v, ((J v).1.comap (φ v)).comap (cpt (X.pl v))
  have m (w g) : Cl.jH w g ∈ W ↔ ∀ v, φ v (cpt (X.pl v) (finitePlaceInclusion₂ w g)) ∈ J v := Subgroup.mem_iInf
  have o : IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N)) := by
   rw [Subgroup.coe_iInf]
   exact isOpen_iInter_of_finite fun v => ((J v).isOpen.preimage (f := φ v)
    (Continuous.units_map _ (continuous_id.matrix_map (X.homeo v).continuous))).preimage (Cl.continuous_cpt _)
  have I {v g} (h : φ v g ∈ J v) (a b) : ‖g.1 a b‖ ≤ 1 := norm_le (X.iso v) (X.homeo v).continuous (int v _ h a b)
  refine ⟨fun w => RamanujanSelberg.KO w N ⊓ W.comap (Cl.jH w), fun _ => inf_le_left, fun w => Cl.isOpen_maximalCompact₆.inter (o.preimage (AdelicRules.continuous_localEmbedding₅ w)),
    fun w t g h => ⟨h, (m w g).2 fun v => by simp [AdelicRules.cpt_jF_of_ne (Cl.pl_ne_of_mem_tame X t v)]⟩,
    fun v g => ⟨fun h => AdelicRules.component_localEmbedding₃ g ▸ (m _ g).1 h.2 v, fun h => ⟨RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge (SymplecticTransfer.mem_integralGLSubgroup.2 ⟨I h, I (g := g⁻¹) (inv_mem h :)⟩), (m _ g).2 fun u => ?_⟩⟩⟩
  obtain rfl | n := eq_or_ne u v
  exacts [by rwa [AdelicRules.component_localEmbedding₃], by simp [AdelicRules.cpt_jF_of_ne (X.pl.injective.ne n)]]

theorem exists_toral_level (𝒱 : Weight N) (he : 0 < e) : ∃ J : ∀ v, OpenSubgroup (GL (Fin N) (𝒦 v)),
    (∀ v, ∀ g ∈ J v, (∀ a b, ‖g a b‖ ≤ 1) ∧ (IsOfFinOrder g → g = 1)) ∧
    ∀ (K : IntermediateField ℚ Qb) [NumberField K] [Algebra k K] (X : Frame Q K 𝒦) (f : Z.Form) (S : Set (RamanujanSelberg.Pl K)), S.Finite →
      ArtinGalois.Z.HasWeights₂ f K (fun _ => 𝒱.wt) → (∀ v : QPlace, v.char = p → Fam.ToralAt f v e) → (∀ v ∉ above p S, f.Unr v) →
      ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (η : _), (∀ a : FiniteAdelicGeneralLinear₂ K N, part (tame p K)ᶜ a ∈ U ↔ ∀ v, a.map (X.π v) ∈ J v) ∧
        (X.level 𝒱 hU 1).IsStd p S 1 ∧ IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η ∧ ¬ Exact (X.level 𝒱 hU 1).IsCo η := by
  choose J hJ using fun v => Tor.small (N := N) (𝒦 v) he
  refine ⟨J, fun v g m => (hJ v g m).1, fun K _ _ X f S _ wt tor unr => ?_⟩
  have := X.totallyComplex
  obtain ⟨I, le, o, big, mem⟩ := Tor.exists_local X J fun v g m => (hJ v g m).1.1
  have sm (v g) (m : g ∈ I (X.pl v)) : Tor.Small e g := .of_map (X.iso v) (X.homeo v).continuous g (hJ v _ ((mem v g).1 m))
  obtain ⟨C, vec⟩ : ∃ C : Cl.Cu (complexTwistedRep X.emb 𝒱 0) f, ∀ v, ∃ y ≠ 0, ∀ g ∈ I (X.pl v), C.ρ (finitePlaceInclusion₂ (X.pl v) g) y = y := by
    obtain rfl : f.K = K := Tor.field_eq wt.1
    obtain rfl : f.f.n = N := wt.2.1
    obtain ⟨c⟩ := cuspClasses f _ X.emb 𝒱 0 (by simpa using wt)
    have vec (v) : ∃ y ≠ 0, ∀ g ∈ I (X.pl v), c.ρ (finitePlaceInclusion₂ (X.pl v) g) y = y := by
      obtain ⟨u, hu⟩ : ∃ u, f.pl u = X.pl v := C.Zeta.place_surjective_of_field f.K (X.pl v)
      refine Tor.exists_vector c (tor u ((CentralCharacterReciprocity.mem_tame ((CentralCharacterReciprocity.under_iff (v := u) (w := X.pl v)).2 hu)).not_left.1 (Cl.pl_notMem_tame X v))) hu _ (le _) (o _) fun g m k => ?_
      exact ((sm v g m).2 k).imp fun _ h => ⟨h.1, h.2.symm⟩
    refine ⟨⟨c.H, c.ρ, c.irr, c.smooth, c.adm, c.cl, ?_, ?_, ?_, (C.Zeta.place_surjective_of_field f.K).forall.2 fun v => ⟨v, rfl, c.unr v⟩, ?_⟩, vec⟩
    · rw [Cl.eulerAt_self]; exact c.image
    · rw [Cl.eulerAt_self]; exact c.ker
    · rw [Cl.eulerAt_self]; exact c.smul
    · rw [Cl.eulerAt_self]
      exact fun w x h ϖ u j l => (eq_or_ne x 0).elim (by simp +contextual) fun n => (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans ((c.sph w x n h).2 ϖ u j l)
  obtain ⟨v, -⟩ := X.emb.symm (Classical.arbitrary _)
  obtain ⟨x, x0, U, st, hU, I', l, m, full⟩ := Tor.exists_level C.irr C.smooth I le o (mem_of_superset (Cl.eventually_tame X) big) (X.pl v) fun g m => (sm v g m).1.2
  obtain ⟨η, h⟩ := C.exists_class (Cl.fits_one X 𝒱 hU) (Cl.twists_one X 𝒱 _) x0 st
  have M {T : Set (RamanujanSelberg.Pl K)} {a} : part T a ∈ U ↔ ∀ w ∈ T, cpt w a ∈ I' w := (m _).trans <| forall_congr' fun w => by
    rw [AdelicRules.cpt_part]; split_ifs with h
    exacts [(imp_iff_right h).symm, iff_of_true (one_mem _) h.elim]
  refine ⟨U, hU, η, fun a => ?_, ⟨fun u k w => le w (l w ((m u).1 k w)), fun T u k => M.2 fun w _ => (m u).1 k w, fun a k => ⟨⟨_, M.2 fun w t => ?_⟩, rfl, rfl⟩,
    .const 1, fun u e => congrArg ((1 : ℂ_[p]) • ·) (Cl.rep_tame X 𝒱 fun v => by rw [← e, AdelicRules.cpt_part, if_neg (Cl.pl_notMem_tame X v)])⟩, h⟩
  · rw [M, ← X.range_place, Set.forall_mem_range]
    refine forall_congr' fun v => ?_
    rw [(l _).antisymm (full _ (vec v)), mem, show a.map (X.π v) = (cpt (X.pl v) a).map (X.iso v).toRingHom from Units.ext (Matrix.ext fun i j => X.π_eq v (a.1 i j))]
  obtain ⟨v, u, e⟩ := C.unr w
  refine full w ((e.1 (unr v ?_)).imp fun _ h => ⟨h.1, fun g m => h.2 g (le w m)⟩) (big w t.1 (k w))
  rintro (c | ⟨w', s, u'⟩)
  exacts [(CentralCharacterReciprocity.mem_tame u).1 t.1 c, t.2 (HeightOneSpectrum.ext (u'.trans u.symm) ▸ s)]

end ArtinSoluble.L.Op
