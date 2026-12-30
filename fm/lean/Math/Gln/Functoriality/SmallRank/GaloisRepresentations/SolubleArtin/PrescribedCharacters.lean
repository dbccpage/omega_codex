import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace PrescribedCharacters

theorem xh : FiniteOrderCharactersWithComponents := fun K _ T χ hT => by
  let ξ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w) := fun w => if w ∈ T then χ w else 1
  have hc : ∀ v, Continuous (ξ v) := fun v => by
    by_cases h : v ∈ T
    · simpa [ξ, h] using (hT v h).1
    · simp only [ξ, h, if_false]; exact continuous_const
  have hf : ∀ v, ∃ n, 0 < n ∧ ∀ a, ξ v a ^ n = 1 := fun v => by
    by_cases h : v ∈ T
    · obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hT v h).2
      exact ⟨n, n0, fun a => by
        simp only [ξ, h, if_true]
        exact DFunLike.congr_fun e a⟩
    · exact ⟨1, one_pos, fun a => by simp [ξ, h]⟩
  obtain ⟨μ, f, e⟩ := AutomorphicTensorProduct.TensorLocalData.glob_S T ξ hc hf
  exact ⟨μ, f, AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order f, fun w hw => by rw [e w hw]; simp [ξ, hw]⟩

theorem isOfFinOrder_of_isArt {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (h : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) :
    IsOfFinOrder η.χ := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨r, r0, hr⟩ := finOrd hN h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨r, r0, MonoidHom.ext fun x => by
    rw [MonoidHom.pow_apply, a.pow (cont_fin hN h) r hr x, MonoidHom.one_apply]⟩

theorem artin_realTrivial_iff {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (h : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) :
    RealTrivial χ ↔ Fin0 η := by
  have fo := isOfFinOrder_of_isArt h a
  obtain ⟨N, hN, h⟩ := h
  have hc := cont_fin hN h
  constructor
  · intro R
    refine ⟨fo, fun x => ?_⟩
    have h1 : ∀ w, η.re w (x.1 w) = 1 := fun w => by
      obtain ⟨c, φ, c1, c2, c3⟩ := conj_ex' k w
      have e1 := (a.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc w).1 c c1
      have e2 := (a.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc w).2
      rw [R φ c c3] at e1
      rcases lt_or_gt_of_ne (Units.ne_zero (x.1 w)) with y | y
      · have e3 : x.1 w = (-1) * (-(x.1 w)) := by simp
        rw [e3, map_mul, e1, e2 _ (by simpa using y), one_mul]
      · exact e2 _ y
    have h2 : ∀ w z, η.co w z = 1 := fun w z => by
      show η.χ _ = 1
      rw [a]
      exact (hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k hc).2 _
    rw [UnitaryWhittaker.ArchimedeanExponentAgreement.hecke_inf η x]
    simp [h1, h2]
  · intro f φ c e
    obtain ⟨v, -, t⟩ := real_glob ClassFieldsTheory.classFieldTheory_of_reciprocity.gr φ c e
    have := F.hecke_spec hc _ c t
    rw [← a, f.2] at this
    exact inv_eq_one.1 this.symm

theorem artin_eq_local_reciprocity {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (h : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) (P hP) (g : Gal k)
    (w : (PolarisedDeformation.pt k P hP).W) (e : (g : G) = w) : χ g = η.loc (PolarisedDeformation.pt k P hP).v (weilReciprocityMap (PolarisedDeformation.pt k P hP) w) := by
  obtain ⟨N, hN, h⟩ := h
  rw [η.loc_apply, a]
  exact (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (cont_fin hN h) (PolarisedDeformation.pt k P hP).v P hP (PolarisedDeformation.pt k P hP).ov w g _ e (isConcentratedAt_localIdeleInclusion _ _)).symm

theorem art : ArtinReciprocityForCharacters := fun k _ => by
  refine ⟨fun χ h => ?_, fun η hη => ?_, fun χ η h a => ⟨artin_realTrivial_iff h a, fun P hP g w e => artin_eq_local_reciprocity h a P hP g w e⟩⟩
  · obtain ⟨N, hN, h'⟩ := id h
    obtain ⟨η, a⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity (cont_fin hN h')
    exact ⟨η, a, isOfFinOrder_of_isArt h a⟩
  · obtain ⟨r, r0, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 hη
    obtain ⟨χ, N, hN, h, a⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf η r0 (fun x => by
      simpa using DFunLike.congr_fun hr x)
    exact ⟨χ, ⟨N, hN, h⟩, a⟩
end PrescribedCharacters
end SolubleTowers
end
end
section
open NumberField Filter WithZero
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace PrescribedCharacters
open ClassFieldsTheory.LT (O unit_iff card_q)
variable {x : Pt}
def ord (a : x.Kˣ) : ℤ := log (Valued.v (a : x.K))
theorem v_ne (a : x.Kˣ) : Valued.v (a : x.K) ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
theorem exp_ord (a : x.Kˣ) : exp (ord a) = Valued.v (a : x.K) := exp_log (v_ne a)
theorem ord_mul (a b : x.Kˣ) : ord (a * b) = ord a + ord b := by
  rw [ord, Units.val_mul, map_mul, log_mul (v_ne a) (v_ne b)]; rfl
theorem ord_of {a : x.Kˣ} {n : ℤ} (h : Valued.v (a : x.K) = exp n) : ord a = n := by rw [ord, h, log_exp]
def unr (x : Pt) (z : ℂˣ) : Chr x := MonoidHom.mk' (fun a => z ^ (-ord a)) fun a b => by
  rw [ord_mul, neg_add, zpow_add]
theorem unr_apply (z : ℂˣ) (a : x.Kˣ) : unr x z a = z ^ (-ord a) := rfl
theorem cont_of (χ : Chr x) (h : ∀ a : x.Kˣ, Valued.v ((a : x.K) - 1) ≤ exp (-1 : ℤ) → χ a = 1) : Continuous χ := by
  refine continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) ?_)
  have o : IsOpen {y : x.K | Valued.v (y - 1) ≤ exp (-1 : ℤ)} :=
    (WeilDeligneTheory.F.open_le x.v (-1)).preimage (continuous_sub_right 1)
  filter_upwards [(o.preimage Units.continuous_val).mem_nhds (by simp)] with a ha
  exact (h a ha).symm
theorem lt_one {a : x.K} (h : Valued.v a ≤ exp (-1 : ℤ)) : Valued.v a < 1 :=
  h.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
theorem v_one {a : x.K} (h : Valued.v (a - 1) ≤ exp (-1 : ℤ)) : Valued.v a = 1 := by
  have := Valuation.map_add_eq_of_lt_right (Valued.v (R := x.K)) (x := a - 1) (y := 1) (by
    rw [map_one]; exact lt_one h)
  simpa using this
theorem unr_cont (z : ℂˣ) : Continuous (unr x z) := cont_of _ fun a h => by
  rw [unr_apply, ord_of (n := 0) (by rw [exp_zero]; exact v_one h)]; simp
theorem unr_fin {z : ℂˣ} (h : IsOfFinOrder z) : IsOfFinOrder (unr x z) := by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by
    rw [MonoidHom.pow_apply, unr_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, e]; simp⟩
def uh (π a : x.Kˣ) : x.Kˣ := a * π ^ ord a
theorem unitPart_mul (π a b : x.Kˣ) : uh π (a * b) = uh π a * uh π b := by
  rw [uh, uh, uh, ord_mul, zpow_add]; exact mul_mul_mul_comm _ _ _ _
theorem valuation_unitPart₂ {π : x.Kˣ} (h : Valued.v (π : x.K) = exp (-1 : ℤ)) (a : x.Kˣ) : Valued.v (uh π a : x.K) = 1 := by
  rw [uh, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← exp_ord, ← exp_zsmul, ← exp_add]
  simp
abbrev LocalResidueField (x : Pt) : Type := IsLocalRing.ResidueField (O x)
def rs (a : x.Kˣ) (h : Valued.v (a : x.K) = 1) : LocalResidueField x := IsLocalRing.residue (O x) ⟨a, h.le⟩
theorem residueOfUnit_eq_residue (r : O x) (a : x.Kˣ) (h : Valued.v (a : x.K) = 1) (e : (a : x.K) = (r : x.K)) :
    rs a h = IsLocalRing.residue (O x) r := congrArg _ (Subtype.ext e)
theorem residueOfUnit_ne_zero (a : x.Kˣ) (h : Valued.v (a : x.K) = 1) : rs a h ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((unit_iff (x := x)).2 h)
def tH {π : x.Kˣ} (h : Valued.v (π : x.K) = exp (-1 : ℤ)) : x.Kˣ →* (LocalResidueField x)ˣ :=
  MonoidHom.mk' (fun a => Units.mk0 _ (residueOfUnit_ne_zero (uh π a) (valuation_unitPart₂ h a))) fun a b => Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, rs]
    rw [← map_mul]
    exact congrArg _ (Subtype.ext (by simp [unitPart_mul])))
theorem tH_val {π : x.Kˣ} (h : Valued.v (π : x.K) = exp (-1 : ℤ)) {a : x.Kˣ} (e : Valued.v (a : x.K) = 1) :
    (tH h a : LocalResidueField x) = rs a e := by
  have : uh π a = a := by rw [uh, ord_of (n := 0) (by rw [exp_zero]; exact e)]; simp
  show rs (uh π a) (valuation_unitPart₂ h a) = _
  simp only [rs]
  exact congrArg _ (Subtype.ext (congrArg Units.val this))
theorem tH_one {π : x.Kˣ} (h : Valued.v (π : x.K) = exp (-1 : ℤ)) {a : x.Kˣ}
    (e : Valued.v ((a : x.K) - 1) ≤ exp (-1 : ℤ)) : tH h a = 1 := by
  refine Units.ext ?_
  rw [tH_val h (v_one e), Units.val_one, rs, ← sub_eq_zero, ← map_one (IsLocalRing.residue (O x)), ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff]
  exact (lt_one e).ne
theorem ex_unif (x : Pt) : ∃ π : x.Kˣ, Valued.v (π : x.K) = exp (-1 : ℤ) := by
  obtain ⟨hW, hd, -, -⟩ := WeilDeligneTheory.weil.phi x
  exact ⟨weilReciprocityMap x ⟨_, hW⟩, by rw [(WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1.val, show deg x.k x.P _ = -1 from hd]⟩
theorem tame_ex (x : Pt) {l : ℕ} (l0 : 0 < l) (hl : l ∣ x.q - 1) : ∃ τ : Chr x, Continuous τ ∧ IsOfFinOrder τ ∧
    ∃ b : x.Kˣ, Valued.v (b : x.K) = 1 ∧ orderOf (τ b) = l := by
  obtain ⟨π, hπ⟩ := ex_unif x
  have : Finite (LocalResidueField x) := Nat.finite_of_card_ne_zero (by rw [card_q]; have := ClassFieldsTheory.LT.two_le x; omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (LocalResidueField x)ˣ)
  have hp := Complex.isPrimitiveRoot_exp l l0.ne'
  let ζ : ℂˣ := Units.mk0 _ (hp.ne_zero l0.ne')
  have oζ : orderOf ζ = l := by
    rw [← orderOf_units]; exact hp.eq_orderOf.symm
  have og : orderOf g = x.q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, card_q]
  let φ : (LocalResidueField x)ˣ →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := ζ) (by rw [oζ, og]; exact hl)
  have φg : φ g = ζ := monoidHomOfForallMemZpowers_apply_gen hg _
  refine ⟨φ.comp (tH hπ), cont_of _ fun a e => by simp [tH_one hπ e], ?_, ?_⟩
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (LocalResidueField x)ˣ, Nat.card_pos, MonoidHom.ext fun a => by
      rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]⟩
  · obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (g : LocalResidueField x)
    have v1 : Valued.v (r : x.K) = 1 := (unit_iff (x := x)).1
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hr]; exact g.ne_zero))
    have r0 : (r : x.K) ≠ 0 := fun e => by rw [e, map_zero] at v1; exact zero_ne_one v1
    let b : x.Kˣ := Units.mk0 (r : x.K) r0
    have vb : Valued.v (b : x.K) = 1 := v1
    have : tH hπ b = g := Units.ext ((tH_val hπ vb).trans ((residueOfUnit_eq_residue r b vb rfl).trans hr))
    refine ⟨b, vb, ?_⟩
    rw [MonoidHom.comp_apply, this, φg, oζ]
end PrescribedCharacters
end SolubleTowers
end
end
section
open NumberField Filter WithZero
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem xH : FiniteOrderCharactersWithComponents := PrescribedCharacters.xh
theorem art : ArtinReciprocityForCharacters := PrescribedCharacters.art
theorem xG (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) : GaloisCharactersWithGivenValues := fun K _ T z u l hz hu l0 hl => by
  have rc := (WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1
  obtain ⟨τ, c1, c2, b, vb, ob⟩ := PrescribedCharacters.tame_ex (ptV K u) l0 (by
    rw [(WeilDeligneTheory.weil.phi (ptV K u)).2.2.2]; exact hl)
  obtain ⟨ξ, ξu, ξv⟩ : ∃ ξ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w), ξ u = τ ∧ ∀ v, v ≠ u → ξ v = PrescribedCharacters.unr _ (z v) :=
    ⟨fun w => if h : w = u then h ▸ τ else PrescribedCharacters.unr _ (z w), by simp, fun v h => by simp [h]⟩
  obtain ⟨η, f, -, e⟩ := hX K (insert u T) ξ (fun w hw => by
    by_cases h : w = u
    · subst h; rw [ξu]; exact ⟨c1, c2⟩
    · rw [ξv w h]; exact ⟨PrescribedCharacters.unr_cont _, PrescribedCharacters.unr_fin (hz w (Finset.mem_of_mem_insert_of_ne hw h))⟩)
  obtain ⟨χ, fl, a⟩ := (hA K).2.1 η f.1
  obtain ⟨hR, hl'⟩ := (hA K).2.2 χ η fl a
  refine ⟨χ, fl, hR.2 f, fun P hP hv g hg => ?_, fun P hP hv => ?_⟩
  · have hne : (PolarisedDeformation.pt K P hP).v ≠ u := fun h => hu (h ▸ hv)
    have e2 : lch η (PolarisedDeformation.pt K P hP).v = PrescribedCharacters.unr _ (z (PolarisedDeformation.pt K P hP).v) :=
      (e _ (Finset.mem_insert_of_mem hv)).trans (ξv _ hne)
    have e3 := DFunLike.congr_fun e2 (weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hg⟩)
    rw [hl' P hP g ⟨g, hg⟩ rfl]
    refine e3.trans ?_
    have e4 : PrescribedCharacters.ord (x := ptV K (PolarisedDeformation.pt K P hP).v) (weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hg⟩) = deg K P g :=
      PrescribedCharacters.ord_of (rc.val (PolarisedDeformation.pt K P hP) ⟨g, hg⟩)
    rw [PrescribedCharacters.unr_apply, e4]
  · subst hv
    obtain ⟨w, hw⟩ := rc.surj (PolarisedDeformation.pt K P hP) b
    have d0 : deg K P w = 0 := by
      have h1 : exp (deg K P w) = 1 := (rc.val (PolarisedDeformation.pt K P hP) w).symm.trans
        ((congrArg (fun y => Valued.v (y : (PolarisedDeformation.pt K P hP).K)) (congrArg Units.val hw)).trans vb)
      exact exp_injective (h1.trans exp_zero.symm)
    have m := (WeilDeligneTheory.weil.ker (PolarisedDeformation.pt K P hP) w w.2).1.1 d0
    refine ⟨⟨w, m.2⟩, m.1, ?_⟩
    rw [hl' P hP ⟨w, m.2⟩ w rfl, hw]
    have e2 : lch η (PolarisedDeformation.pt K P hP).v = τ := (e _ (Finset.mem_insert_self _ _)).trans ξu
    have e3 := DFunLike.congr_fun e2 b
    rw [← ob, ← e3]
    rfl
end SolubleTowers
end
end
