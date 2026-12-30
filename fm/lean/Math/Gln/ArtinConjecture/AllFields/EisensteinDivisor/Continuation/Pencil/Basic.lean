import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.VersalAdjugate
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.SchurReduction
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing SelmerMatrixPencil
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {Λ R ι : Type} [CommRing Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {𝓔 : Eis Λ S.U₀} {m : ℕ}

omit [DecidableEq ι] in
theorem SelmerMatrixPencil.presents_localHom {A A' : Type} [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A'] (φ : A →+* A') [IsLocalHom φ]
    {ρ : MatRep F.G (Fin m) A} (hρ : ρ.IsRep A S.set) {B : Matrix ι ι A} {u} (h : Presents (ρ.H1 A S.set (S.set \ E.P)) B u) :
    Presents ((ρ.map φ).H1 A' S.set (S.set \ E.P)) (B.map φ) fun t => (u t).map φ := by
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap A A') := ‹_›
  exact (hρ.base A').presents_H1_extend A' S.isLevel.1 (IsBalanced.xi F.le S.isLevel).stable (h.base_symbol A')

theorem SelmerMatrixPencil.coordAt_of_isCoord {x : Λ} (h : IsCoord ![x]) {𝔶 : Ideal Λ} [pr : 𝔶.IsPrime] (hx : x ∈ 𝔶) : CoordAt 𝔶 ![x] := by
  obtain ⟨_, h1, h2⟩ := h
  refine ConeAux.smooth_mono (𝔶 := maximalIdeal Λ) ⟨inferInstance, ?_⟩ (le_maximalIdeal pr.ne_top) hx
  let e : Λ ≃+* Localization.AtPrime (maximalIdeal Λ) :=
    (IsLocalization.atUnits Λ (maximalIdeal Λ).primeCompl fun _ h => not_not.1 h).toRingEquiv
  have mem : ∀ (k : ℕ) x, e x ∈ maximalIdeal _ ^ k ↔ x ∈ maximalIdeal Λ ^ k := fun k x => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]; exact Ideal.apply_mem_of_equiv_iff (f := e)
  have mem1 := mem 1
  simp only [pow_one] at mem1
  refine ⟨.of_ringEquiv e, fun i => (mem1 _).2 (h1 i), fun c hc i => ?_⟩
  rw [← e.apply_symm_apply (c i), mem1]
  refine h2 (fun i => e.symm (c i)) ((mem 2 _).1 ?_) i
  simp only [map_sum, map_mul, e.apply_symm_apply]; exact hc

namespace Pencil
variable (Pn : Pencil 𝓔 m)
include Pn

theorem full : S.Full :=
  ⟨E.P_nonempty.imp fun w h => ⟨h, Pn.f1 w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, Pn.f1 w (E.Pbar_subset_pPlaces h)⟩, Pn.l1⟩

theorem hypU : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full Pn.full

theorem J_le {𝔶 : Ideal Λ} : 𝓔.J ≤ 𝔶 ↔ (p : Λ) ∈ 𝔶 ∧ 𝓔.L ∈ 𝔶 ∧ 𝓔.L' ∈ 𝔶 := by rw [ConeAux.J_le, Pn.p_eq]

omit Pn in
theorem _root_.ArtinAllFields.EisensteinContinuation₃.SelmerMatrixPencil.p_dvd_q : p ∣ F.q := F.q_spec.elim fun _ h => h.2 ▸ dvd_pow_self p h.1.ne'

theorem M_apply (g i l) : Pn.M g i l = of Pn.A (S.toCl g) * algebraMap Pn.A _ (Pn.ρ g i l) := by rw [Pn.M_eq]; rfl

theorem isRep : Pn.M.IsRep (Iwasawa Pn.A S.LevelClassGroup) S.set := by
  have : Pn.M = (Pn.ρ.map (algebraMap _ _)).twist ((univChar Pn.A S.LevelClassGroup).comp (ArtinSoluble.toCl F.G S.set).toMonoidHom) :=
    MonoidHom.ext Pn.M_eq
  rw [this]
  refine (Pn.rep.localHom _).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := adicCont_univChar S.LevelClassGroup (maximalIdeal Pn.A) (PComplete.mem_maximalIdeal p _) n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

instance : IsCNL (Iwasawa Pn.A S.LevelClassGroup) := isCompleteNoetherianLocal_iwasawa₃

instance : PerfectField (ResidueField (Iwasawa Pn.A S.LevelClassGroup)) :=
  .of_ringEquiv (.ofBijective (ResidueField.map (algebraMap Pn.A _)) ⟨RingHom.injective _, residue_surjective.forall.2 fun x =>
    ⟨residue _ (aug _ _ x), by
      rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact fun h => by simpa using h.map (aug Pn.A S.LevelClassGroup)⟩⟩)

theorem M₁_eq_smul (g) : Pn.M₁ g = padicIntHom p (Iwasawa Pn.A S.LevelClassGroup) (F.ε g) • Pn.M g := by
  rw [Pn.M₁_eq, ← map_padicIntHom₂ (algebraMap Pn.A (Iwasawa Pn.A S.LevelClassGroup)), algebraMap_smul]

theorem exists_Δ : ∃ Δ : Iwasawa Pn.A S.LevelClassGroup →+ Iwasawa Pn.A S.LevelClassGroup,
    (∀ x y, Δ (x * y) = x * Δ y + y * Δ x + F.q * Δ x * Δ y) ∧ (∀ a, Δ (algebraMap Pn.A _ a) = 0) ∧
    (∀ g, Δ (of Pn.A (S.toCl g)) = algebraMap Pn.A _ (padicIntHom p Pn.A (F.dε g)) * of Pn.A (S.toCl g)) ∧
    ∀ (R : Type) [CommRing R] (z : Iwasawa Pn.A S.LevelClassGroup →+* R), (p : R) = 0 → IsTw F.σ z fun x => z (Δ x) :=
  exists_tw Pn.A p_dvd_q F.dε (fun g hg => mul_left_cancel₀ F.cast_q_ne_zero (by
    have := F.ε_eq g
    rw [S.has_ε g hg, Units.val_one] at this
    linear_combination -this)) fun g h => by rw [F.dε_mul, F.ε_eq]; ring

def Δ : Iwasawa Pn.A S.LevelClassGroup →+ Iwasawa Pn.A S.LevelClassGroup := Pn.exists_Δ.choose
theorem Δ_mul (x y) : Pn.Δ (x * y) = x * Pn.Δ y + y * Pn.Δ x + F.q * Pn.Δ x * Pn.Δ y := Pn.exists_Δ.choose_spec.1 x y
@[simp] theorem Δ_algebraMap (a) : Pn.Δ (algebraMap Pn.A _ a) = 0 := Pn.exists_Δ.choose_spec.2.1 a
theorem Δ_of (g) : Pn.Δ (of Pn.A (S.toCl g)) = algebraMap Pn.A _ (padicIntHom p Pn.A (F.dε g)) * of Pn.A (S.toCl g) :=
  Pn.exists_Δ.choose_spec.2.2.1 g
theorem isTw_Δ (z : Iwasawa Pn.A S.LevelClassGroup →+* R) (hp : (p : R) = 0) : IsTw F.σ z fun x => z (Pn.Δ x) :=
  Pn.exists_Δ.choose_spec.2.2.2 R z hp

def tw : Iwasawa Pn.A S.LevelClassGroup →+* Iwasawa Pn.A S.LevelClassGroup where
  toFun x := x + F.q * Pn.Δ x
  map_one' := by rw [← map_one (algebraMap Pn.A _), Δ_algebraMap, mul_zero, add_zero]
  map_mul' x y := by rw [Δ_mul]; ring
  map_zero' := by simp
  map_add' x y := by rw [map_add]; ring

theorem tw_apply (x) : Pn.tw x = x + F.q * Pn.Δ x := rfl
@[simp] theorem tw_algebraMap (a) : Pn.tw (algebraMap Pn.A _ a) = algebraMap Pn.A _ a := by simp [tw_apply]
theorem tw_of (g) : Pn.tw (of Pn.A (S.toCl g)) = algebraMap Pn.A _ (padicIntHom p Pn.A (F.ε g)) * of Pn.A (S.toCl g) := by
  simp only [tw_apply, Δ_of, F.ε_eq, map_add, map_mul, map_one, map_natCast]; ring

instance : IsLocalHom Pn.tw := ⟨fun _ h => (isUnit_or_isUnit_of_isUnit_add h).resolve_right fun h =>
  PComplete.mem_maximalIdeal p (Iwasawa Pn.A S.LevelClassGroup) (isUnit_of_dvd_unit ((Nat.cast_dvd_cast p_dvd_q).mul_right _) h)⟩

theorem M_tw : Pn.M.map Pn.tw = Pn.M₁ := MonoidHom.ext fun g => Matrix.ext fun i l => by
  rw [Pn.M₁_eq, MatRep.map_apply, Matrix.map_apply, Matrix.smul_apply, M_apply, map_mul, tw_of, tw_algebraMap, Algebra.smul_def, mul_assoc]

theorem isRep₁ : Pn.M₁.IsRep (Iwasawa Pn.A S.LevelClassGroup) S.set := Pn.M_tw ▸ Pn.isRep.localHom _

omit [Fintype ι] [DecidableEq ι] in
theorem map_tw (B : Matrix ι ι (Iwasawa Pn.A S.LevelClassGroup)) : B.map Pn.tw = B + F.q • B.map Pn.Δ :=
  Matrix.ext fun i l => by simp [tw_apply]

theorem exists_der (a : S.U₀) : ∃ d : Derivation ℤ (Iwasawa Pn.A S.LevelClassGroup) (Iwasawa Pn.A S.LevelClassGroup), (∀ x, d (algebraMap Pn.A _ x) = 0) ∧
    ∀ (R : Type) [CommRing R] (z : Iwasawa Pn.A S.LevelClassGroup →+* R), (p : R) = 0 → IsTw (S.kummerClass a) z fun x => z (d x) := by
  obtain ⟨η, hη, e⟩ := SelmerMatrixPencil.exists_lift Pn.hypU a
  obtain ⟨d, h1, h2, -, h⟩ := exists_tw Pn.A (dvd_zero p) η hη.2 (by simpa using hη.1)
  rw [funext e] at h
  exact ⟨.mk' d.toIntLinearMap fun x y => show d (x * y) = x * d y + y * d x by simp [h1], h2, h⟩

def der (a : S.U₀) : Derivation ℤ (Iwasawa Pn.A S.LevelClassGroup) (Iwasawa Pn.A S.LevelClassGroup) := (Pn.exists_der a).choose
@[simp] theorem der_algebraMap (a x) : Pn.der a (algebraMap Pn.A _ x) = 0 := (Pn.exists_der a).choose_spec.1 x
theorem isTw_der (a : S.U₀) (z : Iwasawa Pn.A S.LevelClassGroup →+* R) (hp : (p : R) = 0) : IsTw (S.kummerClass a) z fun x => z (Pn.der a x) :=
  (Pn.exists_der a).choose_spec.2 R z hp

theorem isTw_eis (a : S.U₀) (z : Λ →+* R) (hp : (p : R) = 0) : IsTw (S.kummerClass a) (z.comp Pn.f) fun x => z (𝓔.der a (Pn.f x)) :=
  ⟨⟨by simp, by simp, by simp⟩, fun x => zero_dvd_iff.1 (by simpa only [map_natCast, hp] using map_dvd z (Pn.der_const a x)),
    fun g => (SelmerMatrixPencil.dvd_iff.1 (Pn.der_chr a g) R z hp).trans (by rw [map_mul, map_natCast]; rfl)⟩

theorem der_f (z : Λ →+* R) (hp : (p : R) = 0) (a x) : z (𝓔.der a (Pn.f x)) = z (Pn.f (Pn.der a x)) :=
  (Pn.isTw_eis a z hp).unique (Pn.isTw_der a _ hp) hp x

theorem der_eq_Δ (z : Iwasawa Pn.A S.LevelClassGroup →+* R) (hp : (p : R) = 0) {a : S.U₀} (h : S.kummerClass a = F.σ) (x) : z (Pn.der a x) = z (Pn.Δ x) :=
  (Pn.isTw_der a z hp).unique (h ▸ Pn.isTw_Δ z hp) hp x

theorem tw_M {ξ} {z : Iwasawa Pn.A S.LevelClassGroup →+* R} {d} (h : IsTw ξ z d) (g i l) : d (Pn.M g i l) = (ξ g).val * z (Pn.M g i l) := by
  rw [M_apply, h.der.2.1, h.const, h.chr, map_mul]; ring

theorem exists_matrix : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) (Iwasawa Pn.A S.LevelClassGroup)) (u : _),
    Presents (Pn.M.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B u :=
  let ⟨k, B, u, _, h, _⟩ := Pn.isRep.exists_square (IsBalanced.xi F.le S.isLevel); ⟨k, B, u, h⟩

theorem isDomain : IsDomain Λ := have := Pn.smooth.1; RegularLocalRings.isDomain Λ

theorem prime_p : Prime (p : Λ) := by
  have := ConeAux.coord_prime Pn.smooth
  rw [ConeAux.ideal_cons, ConeAux.ideal_nil, sup_bot_eq] at this
  obtain ⟨_, -, h⟩ := Pn.smooth
  exact (Ideal.span_singleton_prime fun e => h 1 (by simp [e]) 0 isUnit_one).1 this

omit [Fintype ι] [DecidableEq ι] in
theorem map_add_smul (B B' : Matrix ι ι (Iwasawa Pn.A S.LevelClassGroup)) : B.map Pn.f + 𝓔.q • B'.map Pn.f = (B + F.q • B').map Pn.f :=
  Matrix.ext fun i l => by simp [Pn.q_eq]

variable {B : Matrix ι ι (Iwasawa Pn.A S.LevelClassGroup)} {u : Place p × Place p → Matrix (Fin m) ι (Iwasawa Pn.A S.LevelClassGroup)}

theorem det₁ (h : Presents (Pn.M₁.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B u) : Associated (B.map Pn.f).det 𝓔.L₁ := by
  have := Pn.isDomain
  rw [← Ideal.span_singleton_eq_span_singleton, Pn.L₁_eq, MatRep.selmerDetIdeal, h.symbolIdeal_eq, Ideal.map_span, Set.image_singleton,
    RingHom.map_det]; rfl

variable (h : Presents (Pn.M.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B u) {y : Point Λ} {Z : Set F.G}
include h

theorem det₂ : Associated (B.map Pn.f).det 𝓔.L := by
  have := Pn.isDomain
  rw [← Ideal.span_singleton_eq_span_singleton, Pn.L_eq, MatRep.selmerDetIdeal, h.symbolIdeal_eq, Ideal.map_span, Set.image_singleton,
    RingHom.map_det]; rfl

omit [DecidableEq ι] in
theorem presents₁ : Presents (Pn.M₁.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) (B + F.q • B.map Pn.Δ) fun t => (u t).map Pn.tw := by
  rw [← Pn.M_tw, ← Pn.map_tw]; exact presents_localHom _ Pn.isRep h

omit [DecidableEq ι] in
theorem corank_eq (y : Point Λ) : Pn.corank y = Module.finrank y.k (LinearMap.ker ((B.map Pn.f).map y.f).mulVecLin) :=
  ((h.base_symbol (y.comap Pn.f).k).equiv (y.comap Pn.f).k).finrank_eq.symm

omit [DecidableEq ι] in
theorem rank_add_corank (y : Point Λ) : ((B.map Pn.f).map y.f).rank + Pn.corank y = Fintype.card ι := by
  rw [Pn.corank_eq h]; exact (LinearMap.finrank_range_add_finrank_ker _).trans (by simp)

theorem versal_of_span (hp : (p : Λ) ∈ y.ker) (v : Pn.VersalAt S y Z) {U : Type} (a : U → S.U₀)
    (sp : ∀ x ∈ S.homs y.k, (∀ g ∈ Z, x g = 0) → (∀ v, Wild v → ∀ g ∈ Dec v, x g = 0) →
      x ∈ Submodule.span y.k (Set.range fun i g => ((S.kummerClass (a i) g).val : y.k))) :
    Versal y.f (fun i => 𝓔.der (a i)) (B.map Pn.f) ((B.map Pn.Δ).map Pn.f) := by
  have p0 : (p : y.k) = 0 := by simpa using hp
  have : CharP (y.comap Pn.f).k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  obtain ⟨s, hs⟩ := exists_sigma Pn.hypU
  have V := IsVersal.matrix Pn.isRep v h (fun i => Pn.der (a i)) (fun i g => (S.kummerClass (a i) g).val)
    (fun i g => Matrix.ext (Pn.tw_M (Pn.isTw_der (a i) (y.comap Pn.f).f p0) g))
    (fun x hx h0 => sp x hx (fun g hg => h0 g (.inl hg)) fun v hv g hg => h0 g (.inr ⟨v, hv, hg⟩)) (Pn.der s) (B' := B.map Pn.Δ)
    (fun g i l => SelmerMatrixPencil.dvd_iff.2 fun R _ z hp => by rw [map_mul, Gal.sigma, map_natCast, ← hs]; exact Pn.tw_M (Pn.isTw_der s z hp) g i l)
    fun i l => SelmerMatrixPencil.dvd_iff.2 fun R _ z hp => Pn.der_eq_Δ z hp hs _
  have e : ∀ a (B : Matrix ι ι _), ((B.map Pn.f).map (𝓔.der a)).map y.f = ((B.map (Pn.der a)).map Pn.f).map y.f :=
    fun a B => Matrix.ext fun _ _ => Pn.der_f y.f p0 a _
  intro C C' h1 h2 h3 h4 h5
  simp only [e] at h5
  exact V C C' h1 h2 h3 h4 h5

theorem versal (hp : (p : Λ) ∈ y.ker) (v : Pn.VersalAt S y Z) : Versal y.f 𝓔.der (B.map Pn.f) ((B.map Pn.Δ).map Pn.f) :=
  have p0 : (p : y.k) = 0 := by simpa using hp
  have : CharP y.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  Pn.versal_of_span h hp v id fun _ hx _ h0 => mem_span_kummerClass Pn.hypU p0 hx (torsion_of_wild Pn.full Pn.deep hx h0)

theorem presents (le : 𝓔.J ≤ y.ker) (v : Pn.VersalAt S y Z) (corank : Pn.corank y ≤ 2) :
    𝓔.Presents y.ker (B.map Pn.f) ((B.map Pn.Δ).map Pn.f) := by
  have hp := (Pn.J_le.1 le).1
  have := Pn.smooth.1
  have ass : ∀ {a b : Λ}, Associated a b → ∃ s ∉ y.ker, ∃ s' ∉ y.ker, s * a = s' * b := fun ⟨c, e⟩ =>
    ⟨c, (c.isUnit.map y.f).ne_zero, 1, by simp, by rw [← e]; ring⟩
  refine ⟨inferInstance, by rw [Pn.p_eq]; exact coordAt_of_isCoord Pn.smooth hp, le, ass (Pn.det₂ h),
    ass (by rw [Pn.map_add_smul]; exact Pn.det₁ (Pn.presents₁ h)), (Pn.versal h hp v).of_ker_le _ Ideal.mk_ker.le, fun v hv li => ?_⟩
  let φ : Λ ⧸ y.ker →+* y.k := y.f.kerLift
  let := φ.toAlgebra
  have : FaithfulSMul (Λ ⧸ y.ker) y.k := (faithfulSMul_iff_algebraMap_injective _ _).2 y.f.kerLift_injective
  have le : Submodule.span y.k (Set.range fun i => algebraMap _ y.k ∘ v i) ≤ LinearMap.ker ((B.map Pn.f).map y.f).mulVecLin :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => funext fun j =>
      (φ.map_mulVec ((B.map Pn.f).map (Ideal.Quotient.mk _)) (v i) j).symm.trans (by rw [hv]; exact φ.map_zero))
  have := Submodule.finrank_mono le
  rw [finrank_span_eq_card (linearIndependent_algebraMap_comp_iff.2 li), ← Pn.corank_eq h, Fintype.card_fin] at this
  omega

end Pencil
end ArtinAllFields.EisensteinContinuation₃
