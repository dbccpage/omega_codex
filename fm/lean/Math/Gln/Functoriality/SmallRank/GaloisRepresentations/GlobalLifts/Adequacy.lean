import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom ez um)
open EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect
variable {l : ℕ} [Fact l.Prime]

lemma eb_eq_modCyclotomicCharacter (g : G) : eb l g = (modCyclotomicCharacter l g : ZMod l) := rfl

lemma mem_gal_cyclotomic_of_modCyclotomic_eq_one {g : G} (h : eb l g = 1) : g ∈ Gal (cyc l) := mem_cyc.2 (Units.ext h)

lemma eb_eq_one_of_mem_Gal_cyc {g : G} (h : g ∈ Gal (cyc l)) : eb l g = 1 := by rw [eb_eq_modCyclotomicCharacter, mem_cyc.1 h]; rfl

theorem sl_in {F L : Fld} {r : Rep 2 (ZMod l)} (hl : 5 ≤ l) (hFL : F ≤ L) (un : UnramIn l L) (res : IsBigResidualCyclotomicDet F r) :
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal L ⊓ Gal (cyc l), r g = s) := by
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  have odd : l ≠ 2 := by omega
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rw [ZMod.ringChar_zmod_n]; exact odd)
  have a0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 a a0)
  obtain ⟨g, gI, gu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
  have gL : g ∈ Gal L := un P hP lP gI
  have gd : (r g).val.det = a := by
    rw [res.det g (hL gL)]; show ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) = a; rw [gu, hu]; rfl
  have sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F :=
    fun P hP hl g hg => hL (un P hP hl hg)
  have sl : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ InertiaImageClosure l r :=
    d2 hl (fun s hs h hh => by
      obtain ⟨t, ht, rfl⟩ := res.full s hs
      exact Hi_conj hm sp ht hh) (h := r g) (Subgroup.subset_closure ⟨P, g, hP, lP, gI, rfl⟩) fun c hc => ha ⟨c, by
        rw [← gd, hc, Matrix.det_smul]; simp [pow_two]⟩
  intro s hs
  obtain ⟨g, gL, rfl⟩ := Hi_lift hmL (fun P hP hl => un P hP hl) (sl s hs)
  exact ⟨g, ⟨gL, mem_gal_cyclotomic_of_modCyclotomic_eq_one (by rw [← res.det g (hL gL)]; exact hs)⟩, rfl⟩

theorem inertia_preserves_SL2 : UnramifiedExtensionKeepsSLTwo := by
  intro l _ F L r hl fd gal un res
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti gal.1 hg
  have sl := sl_in hl gal.1 un res
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  obtain ⟨N, fN, hN⟩ := res.fz.2
  refine ⟨⟨⟨hmL, N, fN, fun g hg => hN g ⟨hL hg.1, hg.2⟩⟩, fun g hg => res.det g (hL hg), fun s hs => ?_⟩, sl, ?_⟩
  · obtain ⟨g, hg, e⟩ := sl s hs; exact ⟨g, hg.1, e⟩
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨v, hv⟩ := unitsToZMod_surjective (-1 : (ZMod l)ˣ)
  obtain ⟨i, iI, iv⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP v
  have iL : i ∈ Gal L := un P hP lP iI
  have ie : eb l i = -1 := by
    show ((um l (ez l i) : (ZMod l)ˣ) : ZMod l) = -1; rw [iv, hv]; rfl
  have hs : (sw l * (r i)⁻¹).val.det = 1 := by
    have h1 : (r i).val.det * ((r i)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [res.det i (hL iL), ie] at h1
    rw [Units.val_mul, Matrix.det_mul]
    have h2 : (sw l).val.det = -1 := by simp [sw, Matrix.det_fin_two]
    rw [h2]
    simpa using h1
  obtain ⟨t, ⟨tL, tc⟩, ht⟩ := sl _ hs
  refine ⟨t * i, mul_mem tL iL, ?_, ?_⟩
  · rw [eb_eq_modCyclotomicCharacter, map_mul, mem_cyc.1 tc, one_mul, ← eb_eq_modCyclotomicCharacter, ie]
  · rw [hmL _ tL _ iL, ht]
    simp [sw, Matrix.trace_fin_two]

def fd (i : ZMod l →+* kl l) : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l) :=
  (Matrix.GeneralLinearGroup.map i).comp dl

lemma dual_dual₂ {A : Type} [CommRing A] (g : GL (Fin 2) A) : dl (dl g) = g := by
  apply Units.ext
  show (((dl g)⁻¹).val)ᵀ = g.val
  rw [← map_inv]
  show (((g⁻¹)⁻¹).val)ᵀᵀ = g.val
  simp

lemma det_dual_eq_one {A : Type} [CommRing A] {g : GL (Fin 2) A} (h : g.val.det = 1) : (dl g).val.det = 1 := by
  have h1 : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  show (((g⁻¹).val)ᵀ).det = 1
  rw [Matrix.det_transpose]
  rwa [h, one_mul] at h1

theorem adequate_conj_SL2 : AdequacyOfBigResidualImage := by
  refine ⟨5, fun l _ L R r hl res ⟨i, X, hX⟩ => ?_⟩
  have hr : ∀ g ∈ Gal L, red R g = X * fd i (r g) * X⁻¹ := fun g hg => Units.ext (hX g hg)
  have key : red R '' (Gal L ⊓ Gal (cyc l) : Subgroup G) = (fun g => X * g * X⁻¹) ''
      (ResidualImage.H0 false 2 (iterateFrobenius (kl l) l 1) : Set (GL (Fin 2) (kl l))) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fd i (r g), ResidualImage.mem_specialLinear_iff.2 ⟨?_, fun a b => ResidualImage.mem_frobeniusFixedSubfield₂.2 ?_⟩, (hr g hg.1).symm⟩
      · have : ((fd i (r g)).val).det = i (dl (r g)).val.det := by
          rw [RingHom.map_det]; rfl
        rw [this, det_dual_eq_one, map_one]
        rw [res.det g hg.1]; exact eb_eq_one_of_mem_Gal_cyc hg.2
      · show i _ ^ l ^ 1 = i _
        rw [pow_one, ← map_pow, ZMod.pow_card]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨d, e⟩ := ResidualImage.mem_specialLinear_iff.1 hy
      choose n hn using fun a b => EllipticTateModule.InertiaUnipotent.fq (e a b)
      let s : Matrix (Fin 2) (Fin 2) (ZMod l) := Matrix.of fun a b => n a b
      have hs : i.mapMatrix s = y.val := by ext a b; simp [s, hn]
      have ds : s.det = 1 := i.injective (by rw [RingHom.map_det, hs, d, map_one])
      let u := Matrix.GeneralLinearGroup.mkOfDetNeZero s (ds ▸ one_ne_zero)
      obtain ⟨g, hg, e⟩ := res.full (dl u) (det_dual_eq_one ds)
      have gc : g ∈ Gal (cyc l) := mem_gal_cyclotomic_of_modCyclotomic_eq_one (by rw [← res.det g hg, e]; exact det_dual_eq_one ds)
      refine ⟨g, ⟨hg, gc⟩, ?_⟩
      have : fd i (dl u) = y := Units.ext (by
        show (Matrix.GeneralLinearGroup.map i (dl (dl u))).val = y.val
        rw [dual_dual₂]; exact hs)
      rw [hr g hg, e, this]
  have ad : Adequate (red R '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) :=
    key ▸ TameTaylorWilesSystems.Ad.adequate_conj _ X (GaloisComparison.adequate_of _ (EllipticTateModule.InertiaUnipotent.sl2 (k := kl l) hl).1)
  have hom : IsHom (Gal L ⊓ Gal (cyc l)) (red R) := fun a ha b hb => by
    rw [hr _ (mul_mem ha.1 hb.1), hr a ha.1, hr b hb.1, res.fz.1 a ha.1 b hb.1, map_mul]; group
  have ir := AutomorphicRepresentationsGL.irr_of_adequate hom ad
  exact ⟨⟨ir, ad, fun h => by omega⟩, fun V hV => ir V fun h hh => hV h hh.1⟩
end TotallyRealModularity.SLTwoPerfect
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect
section grp
variable {K : Type} [Group K]

lemma der_le (N : Subgroup K) [N.Normal] [h : Group.IsSolvable (K ⧸ N)] : ∃ n, derivedSeries K n ≤ N := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 h
  refine ⟨n, fun x hx => ?_⟩
  have : (QuotientGroup.mk' N) x ∈ derivedSeries (K ⧸ N) n := by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N)]
    exact ⟨x, hx, rfl⟩
  rw [hn, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff x).1 this

lemma sol_of (N : Subgroup K) [N.Normal] {n : ℕ} (h : derivedSeries K n ≤ N) : Group.IsSolvable (K ⧸ N) := by
  refine (Group.isSolvable_def _).2 ⟨n, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N), Subgroup.map_eq_bot_iff]
  rwa [QuotientGroup.ker_mk']

lemma der_anti {m n : ℕ} (h : m ≤ n) : derivedSeries K n ≤ derivedSeries K m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ?_ ih
    rw [derivedSeries_succ]
    exact Subgroup.commutator_le_left _ _

lemma comm_self (H : Subgroup K) : ⁅H, H⁆ ≤ H :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

def dS (H : Subgroup K) : ℕ → Subgroup K
  | 0 => H
  | n + 1 => ⁅dS H n, dS H n⁆

lemma derivedSeries_le (H : Subgroup K) (n : ℕ) : dS H n ≤ H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (comm_self _).trans ih

lemma dS_le_derivedSeries (H : Subgroup K) (n : ℕ) : dS H n ≤ derivedSeries K n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact Subgroup.commutator_mono ih ih

lemma le_map_derivedSeries_of_perfect {A : Type} [Group A] (f : K →* A) (H : Subgroup K) (S : Subgroup A) (p : S ≤ ⁅S, S⁆) (h : S ≤ H.map f)
    (n : ℕ) : S ≤ (dS H n).map f := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine p.trans ?_
    show _ ≤ Subgroup.map f ⁅dS H n, dS H n⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih
end grp

lemma fix {L : Fld} [FiniteDimensional ℚ L] (H : Subgroup G) (h : Gal L ≤ H) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ Gal E = H := by
  have o : IsOpen (H : Set G) := Subgroup.isOpen_mono h (isOpen_Gal L)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, Subgroup.isClosed_of_isOpen _ o⟩ : ClosedSubgroup G)
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by change IsOpen (Gal _ : Set G); rwa [e]), e⟩

lemma gal_le {E K : Fld} (h : Gal K ≤ Gal E) : E ≤ K := fun x hx => by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rintro ⟨g, hg⟩
  exact mem_Gal.1 (h hg) x hx

lemma cc_mem {K : Fld} (hK : TR K) {c : G} (h : IsComplexConjugation₄ c) : c ∈ Gal K := by
  obtain ⟨φ, hφ⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ?_
  have := hK.2
  have := hK.1
  have := nf K
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩

lemma tr_of {B : Fld} (fB : FiniteDimensional ℚ B) (h : ∀ c, IsComplexConjugation₄ c → c ∈ Gal B) : TR B := by
  have := nf B
  refine ⟨fB, ⟨fun v => ?_⟩⟩
  obtain ⟨φ, hφ⟩ := exists_ext B v.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  have m := h c ⟨φ, hc⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have := hc (x : Qb)
  rw [mem_Gal.1 m _ x.2, hφ] at this
  exact this.symm

variable {l : ℕ} [Fact l.Prime]

def GaloisSubgroupProduct (F L X : Fld) (gL : GalOver F L) (gX : GalOver F X) : Subgroup G where
  carrier := {x | x ∈ Gal F ∧ ∃ h ∈ Gal L, h⁻¹ * x ∈ Gal X}
  one_mem' := ⟨one_mem _, 1, one_mem _, by simp [one_mem]⟩
  mul_mem' := by
    rintro x y ⟨xF, h, hL, hx⟩ ⟨yF, k, kL, hy⟩
    have kF := Gal_anti gL.1 kL
    refine ⟨mul_mem xF yF, h * k, mul_mem hL kL, ?_⟩
    have := mul_mem (gX.2 k⁻¹ (inv_mem kF) _ hx) hy
    convert this using 1; group
  inv_mem' := by
    rintro x ⟨xF, h, hL, hx⟩
    have hF := Gal_anti gL.1 hL
    refine ⟨inv_mem xF, h⁻¹, inv_mem hL, ?_⟩
    have := gX.2 h hF _ (inv_mem hx)
    convert this using 1; group

theorem solB : IntersectionSolubleTotallyReal₂ := by
  intro l _ F F₁ T L X r hl tr s1 sT fL fX gL gX res resL hg hc
  obtain ⟨-, -, n1, q1⟩ := s1
  obtain ⟨-, -, n2, q2⟩ := sT
  have := fL
  have LH : Gal L ≤ GaloisSubgroupProduct F L X gL gX := fun h hh => ⟨Gal_anti gL.1 hh, h, hh, by simp [one_mem]⟩
  have XH : Gal X ≤ GaloisSubgroupProduct F L X gL gX := fun x hx => ⟨Gal_anti gX.1 hx, 1, one_mem _, by simpa using hx⟩
  obtain ⟨B, fB, eB⟩ := fix _ LH
  have HF : Gal B ≤ Gal F := fun x hx => (eB ▸ hx : x ∈ GaloisSubgroupProduct F L X gL gX).1
  have nB : ((Gal B).subgroupOf (Gal F)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf, eB] at hx ⊢
    obtain ⟨-, h, hL, e⟩ := hx
    have gF := g.2
    refine ⟨mul_mem (mul_mem gF x.2) (inv_mem gF), g * h * (g : G)⁻¹, gL.2 g gF h hL, ?_⟩
    have := gX.2 g gF _ e
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group⟩
  obtain ⟨m1, d1⟩ := der_le ((Gal F₁).subgroupOf (Gal F))
  obtain ⟨m2, d2⟩ := der_le ((Gal T).subgroupOf (Gal F))
  let rK : Gal F →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun g => r g) fun a b => res.fz.1 a a.2 b b.2
  let f := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod l)).comp rK
  have hf : derivedSeries (Gal F) (max m1 m2 + 1) ≤ f.ker := by
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have hS : Sg l ≤ ((Gal L).subgroupOf (Gal F)).map rK := fun s hs => by
    obtain ⟨g, hg', e⟩ := resL.full s (mem_SL2Subgroup.1 hs)
    exact ⟨⟨g, Gal_anti gL.1 hg'⟩, hg', e⟩
  have key : derivedSeries (Gal F) (max m1 m2 + 1) ≤ (Gal B).subgroupOf (Gal F) := fun x hx => by
    obtain ⟨y, yd, ey⟩ := le_map_derivedSeries_of_perfect rK _ (Sg l) (perf hl) hS (max m1 m2 + 1) (show rK x ∈ Sg l from hf hx)
    have yL := derivedSeries_le _ _ yd
    have zd := mul_mem (inv_mem (dS_le_derivedSeries _ _ yd)) hx
    have z1 := d1 (der_anti (by omega) zd)
    have z2 := d2 (der_anti (by omega) zd)
    have rz : r (y⁻¹ * x : Gal F).1 = 1 := by
      show rK (y⁻¹ * x) = 1
      rw [map_mul, map_inv, ey, inv_mul_cancel]
    obtain ⟨h, hL, e⟩ := hg _ ⟨z1, z2⟩ rz
    rw [Subgroup.mem_subgroupOf, eB]
    refine ⟨x.2, y * h, mul_mem yL hL, ?_⟩
    convert e using 1
    show ((y : G) * h)⁻¹ * (x : G) = h⁻¹ * ((y : G)⁻¹ * (x : G))
    group
  exact ⟨B, ⟨gal_le HF, fB, nB, sol_of _ key⟩, tr_of fB fun c cc => eB ▸ ⟨cc_mem tr cc, hc c cc⟩,
    gal_le (eB ▸ LH), gal_le (eB ▸ XH), fun g h => (eB ▸ h : g ∈ GaloisSubgroupProduct F L X gL gX).2⟩
end TotallyRealModularity.SLTwoPerfect
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup
open EllipticTateModule (IsOpenKernelHom)
open PolarisedDeformation (integralCyclotomicChar)
noncomputable section
namespace TotallyRealModularity.Kb
section
variable {A B : Type} [CommRing A] [CommRing B]
def Lo (z : A) : GL (Fin 2) A :=
  ⟨!![1, 0; z, 1], !![1, 0; -z, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
lemma Lo_conj (z b : A) (a d : Aˣ) : (Lo z * Up a d b * (Lo z)⁻¹).val 0 0 = a - b * z ∧
    (Lo z * Up a d b * (Lo z)⁻¹).val 0 1 = b := by
  have : (Lo z * Up a d b * (Lo z)⁻¹).val = !![1, 0; z, 1] * !![(a : A), b; 0, (d : A)] * !![1, 0; -z, 1] := rfl
  rw [this]; simp [sub_eq_add_neg]
lemma map_Lo (f : A →+* B) {z : A} (h : f z = 0) : map f (Lo z) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lo, h]
lemma map_Up (f : A →+* B) {a d : Aˣ} {b : A} {v : GL (Fin 2) B} (h0 : f a = v.val 0 0)
    (h1 : f b = v.val 0 1) (h2 : v.val 1 0 = 0) (h3 : f d = v.val 1 1) : map f (Up a d b) = v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]
lemma unip_sq (Y : GL (Fin 2) A) (b : A) : ((Y * Up 1 1 b * Y⁻¹).val - 1) ^ 2 = 0 := by
  have e : (Y * Up 1 1 b * Y⁻¹).val - 1 = Y.val * !![0, b; 0, 0] * Y⁻¹.val := by
    have : (Up 1 1 b).val = !![0, b; 0, 0] + 1 := by simp [Matrix.one_fin_two]
    rw [Units.val_mul, Units.val_mul, this, mul_add, add_mul, mul_one, Units.mul_inv, add_sub_cancel_right]
  have z : (!![0, b; 0, 0] : Matrix _ _ A) ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e, Units.conj_pow, z]; simp
def sg (A : Type) [CommRing A] : ℤˣ →* Aˣ := Units.map (Int.castRingHom A).toMonoidHom
@[simp] lemma coe_sign_unit (u : ℤˣ) : (sg A u : A) = ((u : ℤ) : A) := rfl
lemma intCast_unit_mul_self (A : Type) [CommRing A] (u : ℤˣ) : ((u : ℤ) : A) * ((u : ℤ) : A) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)} {φ τ : G}

lemma smz {f : G → ℤ_[l]} (h : Continuous f) (n : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, (l : ℤ_[l]) ^ n ∣ f g - f 1 := by
  have p : (0 : ℝ) < (l : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  obtain ⟨N, a, b⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    (h.continuousAt (x := 1) (Metric.closedBall_mem_nhds _ p))
  exact ⟨N, a, fun g hg => Ideal.mem_span_singleton.1
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 (b hg)))⟩

structure IsEquivariantInertiaCharacter (F : Fld) (P : Ideal Zb) (t : G → ℤ_[l]) : Prop where
  add : ∀ a ∈ Ine P ⊓ Gal F, ∀ b ∈ Ine P ⊓ Gal F, t (a * b) = t a + t b
  conj : ∀ g ∈ loc F P, ∀ a ∈ Ine P ⊓ Gal F, t (g * a * g⁻¹) = (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val * t a
  sm : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → (l : ℤ_[l]) ^ n ∣ t g

lemma IsEquivariantInertiaCharacter.mq {t : G → ℤ_[l]} (h : IsEquivariantInertiaCharacter F P t) {B : Type} [CommRing B] (j : ℤ_[l] →+* B) {n : ℕ}
    (hn : (l : B) ^ n = 0) (c : B) (f : G → Multiplicative B) (e : ∀ g, f g = .ofAdd (c * j (t g))) :
    IsHom (Ine P ⊓ Gal F) f ∧ Sm (Ine P ⊓ Gal F) f ∧ ∀ g ∈ Ine P ⊓ Gal F, ∃ b : ℕ, f g ^ l ^ b = 1 := by
  refine ⟨fun a x b y => by simp [e, h.add a x b y, mul_add], (h.sm n).imp fun N h => ⟨h.1, fun g a b => ?_⟩,
    fun g _ => ⟨n, by rw [e, ← ofAdd_nsmul]; simp [hn]⟩⟩
  obtain ⟨w, hw⟩ := h.2 g a b
  simp [e, hw, hn]

lemma tch (K : TameTaylorWilesSystems.Away l F P) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) : ∃ t : G → ℤ_[l], IsEquivariantInertiaCharacter F P t ∧ t τ = 1 := by
  have := K.2.1
  obtain ⟨t, ht⟩ := WeilDeligneTheory.exists_kummer_character₃ K.2.2
  have T : IsEquivariantInertiaCharacter F P t := ⟨fun a x b _ => ht.add K.2.2 x.1 b, fun g _ a x => ht.conj K.2.2 g x.1, fun n =>
    (smz ht.cont n).imp fun N h => ⟨h.1, fun g _ b => by simpa [ht.one] using h.2 g b⟩⟩
  have ap : ∀ n : ℕ, ∀ g ∈ Ine P ⊓ Gal F, ∃ i : ℤ, (l : ℤ_[l]) ^ n ∣ i * t τ - t g := fun n g hg => by
    obtain ⟨a, b, c⟩ := T.mq (Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n})) (n := n) (by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _) 1 _ fun _ => rfl
    obtain ⟨i, hi⟩ := hτ.2 _ _ a b c g hg
    refine ⟨i, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
    simp only [← ofAdd_zsmul, one_mul] at hi
    simpa using hi
  have t0 : t τ ≠ 0 := fun z => by
    obtain ⟨σ, a, b⟩ := ht.ne F K.1
    refine b (PadicInt.ext_of_toZModPow.1 fun n => ?_)
    obtain ⟨i, w, hi⟩ := ap n σ a
    rw [z, mul_zero, zero_sub, neg_eq_iff_eq_neg] at hi
    rw [hi, map_zero, map_neg, map_mul, neg_eq_zero, map_pow, map_natCast, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]
  have dv : ∀ g ∈ Ine P ⊓ Gal F, t τ ∣ t g := fun g hg => by
    obtain ⟨i, hi⟩ := ap (t τ).valuation g hg
    have : t τ ∣ (l : ℤ_[l]) ^ (t τ).valuation := by
      conv_lhs => rw [PadicInt.unitCoeff_spec t0]
      exact Units.mul_left_dvd.2 dvd_rfl
    simpa using dvd_sub (dvd_mul_left (t τ) i) (this.trans hi)
  choose! u hu using dv
  refine ⟨u, ⟨fun a x b y => mul_left_cancel₀ t0 ?_, fun g x a y => mul_left_cancel₀ t0 ?_, fun n => ?_⟩,
    mul_left_cancel₀ t0 (by rw [← hu τ hτ.1, mul_one])⟩
  · rw [mul_add, ← hu _ x, ← hu _ y, ← hu _ (mul_mem x y), T.add a x b y]
  · rw [mul_left_comm, ← hu _ y, ← hu _ (cI x y), T.conj g x a y]
  · refine (T.sm ((t τ).valuation + n)).imp fun N h => ⟨h.1, fun g a b => ?_⟩
    have := h.2 g a b
    rw [hu g a, pow_add] at this
    nth_rw 2 [PadicInt.unitCoeff_spec t0] at this
    rw [mul_assoc, Units.dvd_mul_left] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))).1 this

def padicIntToCoeffRing (E : Cf l) : ℤ_[l] →+* OE E := ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict _
  fun z => mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
    change ‖algebraMap ℚ_[l] (Ql l) z‖ ≤ 1
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _⟩
def jA (A : CompleteNoetherianLocalAlgebra E) : ℤ_[l] →+* A.R := (algebraMap (OE E) A.R).comp (padicIntToCoeffRing E)
lemma algebraMap_cyclotomic_eq (A : CompleteNoetherianLocalAlgebra E) (g : G) : algebraMap _ A.R (integralCyclotomicChar E g) = jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val := rfl
lemma residue_padicIntMap (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) (z : ℤ_[l]) : rr A (jA A z) = i (PadicInt.toZMod z) := by
  obtain ⟨w, hw⟩ : (l : ℤ_[l]) ∣ z - z.zmodRepr := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]; exact z.sub_zmodRepr_mem
  rw [sub_eq_iff_eq_add.1 hw]; simp
lemma natCast_pow_quotient_eq_zero (A : CompleteNoetherianLocalAlgebra E) (n : ℕ) : (l : A.R ⧸ maximalIdeal A.R ^ n) ^ n = 0 := by
  rw [← map_natCast (md A n), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (l_mem A) n
lemma ovr (i : ZMod l →+* kl l) (h : IsOpenKernelHom (loc F P) s) : Over E (loc F P) (push i s) :=
  ⟨IsHom.push _ h.1, smooth_push_of_smooth _ (smooth_of_openKernel h), fun g _ a b => ⟨((s g).val a b).val, by
    rw [map_natCast, ← map_natCast i, ZMod.natCast_zmod_val]; rfl⟩⟩

lemma det_of (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (A : CompleteNoetherianLocalAlgebra E) {r : Rep 2 A.R} (h : IsHom (loc F P) r)
    (c : Cont (loc F P) (maximalIdeal A.R) r) (e : jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ).val * (r φ).val.det = 1)
    (eI : ∀ g ∈ Ine P ⊓ Gal F, (r g).val.det = 1) : KhareWintenbergerLifts.Det E (loc F P) r := fun g hg => by
  have := A.complete
  have := K.2.1
  refine haus_eq (I := maximalIdeal A.R) fun n => Ideal.Quotient.eq.1 ?_
  obtain ⟨N, a, b⟩ := continuous_iff_smooth_mod_pow.1 c n
  obtain ⟨N', a', b'⟩ := smz (f := fun g => (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val)
    (Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)) n
  let f : G → (A.R ⧸ maximalIdeal A.R ^ n)ˣ := fun g =>
    Units.map ((md A n).comp (jA A)).toMonoidHom (WeilDeligneTheory.padicCyclotomicCharacter₃ l g) * det (push (md A n) r g)
  have v : ∀ g, (f g).val = md A n (jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val * (r g).val.det) := fun g => by
    simp [f, push, RingHom.map_det]
  have := det_eq K.1 K.2.1 hφ (f := f) (f' := fun _ => 1)
    (fun x hx y hy => by simp only [f, IsHom.push (md A n) h x hx y hy, map_mul]; ac_rfl)
    (fun _ _ _ _ => by simp) ⟨N ⊔ N', fd_sup a a', fun g x y => Units.ext ?_⟩ ⟨N, a, fun _ _ _ => rfl⟩
    (Units.ext (by rw [v, e]; simp))
    (fun σ x => Units.ext (by rw [v, eI σ x, WeilDeligneTheory.epsH_eq_one_of_mem_inertia K.2.2 x.1]; simp)) g hg
  · rw [algebraMap_cyclotomic_eq, ← v, this]; simp
  · obtain ⟨w, hw⟩ := b' g (Gal_sup_le_right y)
    simp [f, b g x (Gal_sup_le_left y), sub_eq_iff_eq_add.1 hw, natCast_pow_quotient_eq_zero]

lemma tri (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (i : ZMod l →+* kl l)
    (hs : IsOpenKernelHom (loc F P) s) (d : ∀ g ∈ loc F P, eb l g * (s g).val.det = 1) {δ : G → ℤˣ} (hδ : IsOpenKernelHom (loc F P) δ)
    (e : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = ((δ g : ℤ) : ZMod l))
    (A : CompleteNoetherianLocalAlgebra E) (c b : A.R) (hc : rr A c = i ((s τ).val 0 1)) (hb : rr A b = i ((s φ).val 0 1)) :
    ∃ r, IsLift E (loc F P) (push i s) (maximalIdeal A.R) r ∧ KhareWintenbergerLifts.Det E (loc F P) r ∧
      (∃ a a', r φ = Up a a' b) ∧ (∃ a a', r τ = Up a a' c) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ∃ x, r g = Up (sg _ (δ g)) (sg _ (δ g)) x) ∧
      ((s τ).val 0 1 = 0 → ∀ g ∈ Ine P ⊓ Gal F, (s g).val 0 1 = 0) := by
  obtain ⟨t, T, t1⟩ := tch K hτ
  have f1 := B.frob_loc K.1 K.2.1 hφ
  have d1 : ∀ g ∈ loc F P, eb l g * (s g).val 1 1 = (δ g : ℤ) := fun g hg => by
    have := d g hg
    rw [Matrix.det_fin_two, (e g hg).1, (e g hg).2] at this
    linear_combination ((δ g : ℤ) : ZMod l) * this - eb l g * (s g).val 1 1 * intCast_unit_mul_self (ZMod l) (δ g)
  have d2 : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = (δ g : ℤ) := fun g hg => by
    simpa [eb_eq_one_of_Away_of_mem_Ine K hg] using d1 g (ile hg)
  obtain ⟨m1, m2, m3⟩ := T.mq PadicInt.toZMod (n := 1) (by simp) ((δ τ : ℤ) * (s τ).val 0 1) _ fun _ => rfl
  have key := eq_on_inertia_of_eq_at_generator hτ (f := fun g => Multiplicative.ofAdd (((δ g : ℤ) : ZMod l) * (s g).val 0 1))
    (fun x hx y hy => by
      simp only [← ofAdd_add, hs.1 x (ile hx) y (ile hy), hδ.1 x (ile hx) y (ile hy), Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two, (e x (ile hx)).2, d2 y hy, Int.cast_mul]
      congr 1
      linear_combination ((δ y : ℤ) : ZMod l) * (s y).val 0 1 * intCast_unit_mul_self (ZMod l) (δ x) +
        ((δ x : ℤ) : ZMod l) * (s x).val 0 1 * intCast_unit_mul_self (ZMod l) (δ y))
    m1 ((smooth_of_openKernel hs).imp fun N h => ⟨h.1, fun g x y => by simp [h.2 g (ile x) y]⟩) m2
    (fun g _ => ⟨1, by rw [← ofAdd_nsmul]; simp⟩) m3 (by simp [t1])
  replace key : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 0 1 =
      (δ g : ℤ) * ((δ τ : ℤ) * (s τ).val 0 1 * PadicInt.toZMod (t g)) := fun g hg => by
    rw [← Multiplicative.ofAdd.injective (key g hg), ← mul_assoc, intCast_unit_mul_self, one_mul]
  let α : Rep 2 A.R := fun g => Up (sg _ (δ g)) (sg _ (δ g)) ((δ g : ℤ) * ((δ τ : ℤ) * c * jA A (t g)))
  let q : A.Rˣ := Units.map (jA A).toMonoidHom (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ)
  have hq : (q : A.R) = jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ).val := rfl
  obtain ⟨r, a1, a2, a3⟩ := ext_lift K hφ (ovr i hs) A (α := α) (Φ := Up (sg _ (δ φ)) (sg _ (δ φ) * q⁻¹) b)
    (fun x hx y hy => by
      simp only [α, Up_mul, hδ.1 x (ile hx) y (ile hy), map_mul, T.add x hx y hy, map_add]
      congr 1; simp; ring)
    (continuous_iff_smooth_mod_pow.2 fun n => by
      obtain ⟨N, a, b⟩ := T.sm n
      obtain ⟨N', a', b'⟩ := smooth_of_openKernel hδ
      refine ⟨N ⊔ N', fd_sup a a', fun g x y => ?_⟩
      obtain ⟨w, hw⟩ := b g x (Gal_sup_le_left y)
      have z := b' g (ile x) (Gal_sup_le_right y)
      exact map_Up _ (by simp [z]) (by simp [hw, natCast_pow_quotient_eq_zero]) (by simp) (by simp [z]))
    (fun σ x => by
      have : δ (φ * σ * φ⁻¹) = δ σ := by
        rw [hδ.1 _ (mul_mem f1 (ile x)) _ (inv_mem f1), hδ.1 _ f1 _ (ile x), AutomorphyLiftingStatement.IsHom.inv hδ.1 f1,
          mul_inv_cancel_comm]
      simp only [α, this, T.conj φ f1 σ x, map_mul, ← hq]
      refine (upperTriangular_conj_scalarUnipotent (by simp) ?_).symm
      simp only [Up_val, Units.val_mul]
      simp
      linear_combination (-((δ φ : ℤ) : A.R) * ((δ σ : ℤ) * ((δ τ : ℤ) * c * jA A (t σ)))) * q.mul_inv)
    (fun σ x => map_Up _ (by simp [push, (e σ (ile x)).2]) (by simp [push, key σ x, hc, residue_padicIntMap A i])
      (by simp [push, (e σ (ile x)).1]) (by simp [push, d2 σ x]))
    (map_Up _ (by simp [push, (e φ f1).2]) (by simp [push, hb]) (by simp [push, (e φ f1).1]) (by
      have h1 := congrArg i (d1 φ f1)
      have h2 := congrArg (rr A) q.mul_inv
      rw [map_mul, eb_eq_toZMod_epsH, ← residue_padicIntMap A i, ← hq] at h1
      rw [map_mul, map_one] at h2
      simp only [push, map_intCast, Units.val_mul, coe_sign_unit, map_mul] at h1 ⊢
      change _ = i _
      linear_combination (-rr A (q⁻¹ : A.Rˣ)) * h1 + i ((s φ).val 1 1) * h2))
  refine ⟨r, a1, det_of K hφ A a1.1 a1.2 ?_ fun g x => ?_, ⟨_, _, a2⟩, 
    ⟨sg _ (δ τ), sg _ (δ τ), (a3 τ hτ.1).trans ?_⟩,
    fun g x => ⟨_, a3 g x⟩, fun z g x => by simp [key g x, z]⟩
  · rw [a2, ← hq, Matrix.det_fin_two]; simp
    linear_combination ((q : A.R) * (q⁻¹ : A.Rˣ)) * intCast_unit_mul_self A.R (δ φ) + q.mul_inv
  · rw [a3 g x, Matrix.det_fin_two]; simp [α, intCast_unit_mul_self]
  · simp only [α, t1, map_one, mul_one, ← mul_assoc, intCast_unit_mul_self, one_mul]
end TotallyRealModularity.Kb
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.Kb
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma glift (X : GL (Fin 2) (ZMod l)) : ∃ Y : GL (Fin 2) ℤ_[l], map PadicInt.toZMod Y = X := by
  let m : Matrix (Fin 2) (Fin 2) ℤ_[l] := Matrix.of fun a b => ((X.val a b).val : ℤ_[l])
  have e : (PadicInt.toZMod (p := l)).mapMatrix m = X.val := by ext a b; simp [m]
  have u : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra c
    have h : m.det ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by rwa [PadicInt.ker_toZMod]
    rw [RingHom.mem_ker, RingHom.map_det, e] at h
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero h
  exact ⟨u.unit, Units.ext e⟩

lemma isLift_conj {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E} {ρb ρb' : Rep 2 (kl l)} {r : Rep 2 A.R}
    (h : IsLift E H ρb (maximalIdeal A.R) r) (Y : GL (Fin 2) A.R)
    (e : ∀ g, cj (map (rr A) Y) ρb g = ρb' g) : IsLift E H ρb' (maximalIdeal A.R) (cj Y r) := by
  obtain ⟨a, b, c⟩ := lift_iff.1 h
  exact lift_iff.2 ⟨fun x hx y hy => by simp [cj, a x hx y hy, mul_assoc], continuous_iff_smooth_mod_pow.2 fun n =>
    (continuous_iff_smooth_mod_pow.1 b n).imp fun N h => ⟨h.1, fun g x y => by
      have := h.2 g x y
      simp only [push, cj, map_mul, map_inv] at this ⊢
      rw [this, mul_one, mul_inv_cancel]⟩,
    fun g hg => by rw [← e, cj, cj, map_mul, map_mul, map_inv, c g hg]⟩

theorem locB : KhareWintenbergerLifts.T.SteinbergLocalFamily := by
  rintro l _ E F P i s R ρ hl K fd hs d U ⟨X, δ, hδ, e, g₀, m₀, n₀⟩
  have := K.1
  have := K.2.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  obtain ⟨τ, hτ⟩ := exists_inertia_generator K
  have f1 := B.frob_loc K.1 K.2.1 hφ
  obtain ⟨Y, hY⟩ := glift X
  let S := mvPowerSeriesCompleteLocal fd (Fin 3)
  let x : Fin 3 → S.R := fun k => MvPowerSeries.X k
  have x0 : ∀ k, rr S (x k) = 0 := fun k => by
    rw [← RingHom.mem_ker, ker_residueMap]; exact X_max fd k
  let n := ((cj X s τ).val 0 1).val
  let b := ((cj X s φ).val 0 1).val
  have hc : rr S (n + x 0) = i ((cj X s τ).val 0 1) := by
    rw [map_add, x0, add_zero, map_natCast, ← map_natCast i, ZMod.natCast_zmod_val]
  obtain ⟨r, a1, a2, ⟨u, u', a3⟩, ⟨v, v', a4⟩, a5, a6⟩ := tri (s := cj X s) K hφ hτ i
    ⟨fun x hx y hy => by simp [cj, hs.1 x hx y hy, mul_assoc],
      hs.2.imp fun _ h => ⟨h.1, fun g hg => by simp [cj, h.2 g hg]⟩⟩
    (fun g hg => by rw [← d g hg]; congr 1; exact Matrix.det_units_conj X _) hδ e S (n + x 0) (b + x 1) hc
    (by rw [map_add, x0, add_zero, map_natCast, ← map_natCast i, ZMod.natCast_zmod_val])
  have cu : IsUnit (n + x 0) := by
    by_contra c
    have h : n + x 0 ∈ RingHom.ker (rr S) := by rwa [ker_residueMap]
    rw [RingHom.mem_ker, hc, map_eq_zero] at h
    exact n₀ (a6 h g₀ m₀)
  have hX : map (rr S) (map (jA S) Y) = map i X := by
    rw [← hY]; ext a b; exact residue_padicIntMap S i _
  let W := (map (jA S) Y)⁻¹ * Lo (x 2)
  obtain ⟨f, hf, -⟩ := U.2 S (cj W r) (isLift_conj a1 W fun g => by
    simp only [W, map_mul, map_inv, hX, map_Lo _ (x0 2), cj, push]; group)
  have M : ∀ g ∈ loc F P, ∀ a b, f ((cj (map (jA R) Y) ρ g).val a b) = (Lo (x 2) * r g * (Lo (x 2))⁻¹).val a b :=
    fun g hg a b => by
      have h1 : map (f : R.R →+* S.R) (map (jA R) Y) = map (jA S) Y := by
        ext a b : 2; exact f.commutes _
      have h2 := hf g hg
      have : map (f : R.R →+* S.R) (cj (map (jA R) Y) ρ g) = Lo (x 2) * r g * (Lo (x 2))⁻¹ := by
        simp only [push, cj, W] at h2
        simp only [cj, map_mul, map_inv, h1, h2]; group
      exact congrArg (fun u => u.val a b) this
  refine ⟨(fun y : PolarisedDeformation.Pt S => y.comp f) '' Set.univ, PolarisedDeformation.ca1.girr_image_comp f (PolarisedDeformation.ca2.ps_irr fd _), ?_, ?_, ?_⟩
  · refine (by simp : (4 : ℕ) = Nat.card (Fin 3) + 1) ▸ card_add_one_le_krullDim fd R f (fun a ha => by_contra fun c => ?_)
      fun Q hQ le h => xx_le_iff_X_mem.2 ?_
    · obtain ⟨y, hy⟩ := PolarisedDeformation.ca2.ps_pt fd (Fin 3) (s := f a) c
      exact hy (PolarisedDeformation.ca2.mem_van.1 ha _ ⟨y, trivial, rfl⟩)
    have k : ∀ a (w y : S.R) k, IsUnit w → f a = w * x k → x k ∈ Q := fun a w _ k hw e =>
      (Q.unit_mul_mem_iff_mem hw).1 (e ▸ h a (e ▸ Ideal.mul_mem_left _ _ (X_mem_variablesIdeal₂ k)))
    obtain ⟨p, hp⟩ := a5 τ hτ.1
    have t1 := M τ (ile hτ.1)
    intro j; fin_cases j
    · exact k (_ - n) 1 0 0 isUnit_one (by rw [map_sub, t1, a4, (Lo_conj ..).2]; simp)
    · exact k (_ - b) 1 0 1 isUnit_one (by rw [map_sub, M φ f1, a3, (Lo_conj ..).2]; simp)
    · have : (v : S.R) = (δ τ : ℤ) := congrArg (fun u => u.val 0 0) (a4.symm.trans hp)
      exact k ((δ τ : ℤ) - _) _ 0 2 cu (by rw [map_sub, t1, a4, (Lo_conj ..).1, this]; simp)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine PolarisedDeformation.ca2.mem_van.2 ?_
    rintro _ ⟨y, -, rfl⟩
    have h1 : f (ρ g).val.det = (r g).val.det := by
      rw [← Matrix.det_units_conj W, AlgHom.map_det]
      exact congrArg (fun u => u.val.det) (hf g hg)
    rw [AlgHom.comp_apply, map_sub, map_mul, h1, f.commutes, a2 g hg, map_one, sub_self, map_zero]
  · rintro _ ⟨y, -, rfl⟩ g hg h1
    have h2 : δ g = 1 := (Int.units_eq_one_or _).resolve_right fun z => by
      have := (e g (ile hg)).2
      rw [h1, z] at this
      exact nz hl (n := 2) (by omega) (by omega) (by simp at this; push_cast; linear_combination this)
    obtain ⟨p, hp⟩ := a5 g hg
    have h3 := congrArg (y : S.R →+* Ql l).mapMatrix (unip_sq W p)
    rw [h2, map_one] at hp
    rw [← hp, map_pow, map_sub, map_one, map_zero, ← cj, ← hf g (ile hg)] at h3
    exact h3
end TotallyRealModularity.Kb

namespace TotallyRealModularity.KhareWintenbergerLifts
theorem inertiaDichotomy_holds : T.LocalResidualDichotomy := Kb.localResidualDichotomy_holds
theorem locB : T.SteinbergLocalFamily := Kb.locB
end TotallyRealModularity.KhareWintenbergerLifts
end
end
