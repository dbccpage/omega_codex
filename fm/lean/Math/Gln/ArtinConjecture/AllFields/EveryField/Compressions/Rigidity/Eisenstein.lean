import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.ThetaLift
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.EisensteinClass.CapProduct
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.EisensteinClass.CharacterProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.NeatStabilisers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev}

namespace EisensteinClass
open ZetaThetaLift ZetaThetaLift.RankOneTorus
open scoped RankOneChains.LatticeCoefficients
variable {n q : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {T : Set (Pl K)}

theorem htpy_of {M P : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup P] [Module R P] [DifferentialGrading P] (hM : IsDifferentialGraded R M) (hP : IsDifferentialGraded R P) {e} {f g : M →ₗ[R] P} (hf : Deg e f)
    (hg : Deg e g) (h : M →ₗ[R] P) (eq : ∀ x, f x - g x = d (h x) + h (d x)) : Htpy R e f g := by
  obtain ⟨G, hG⟩ := hM.exists_glue fun n => hP.part (n + e + 1) ∘ₗ h
  refine ⟨G, fun n x m => by rw [hG n x m, ← add_assoc]; exact hP.part_mem _ _, hM.induct (fun n x m => ?_) fun x y a b => ?_⟩
  · rw [← hP.part_self (sub_mem (hf m) (hg m)), eq, hG n x m, hG _ _ (hM.d_mem m), show n - 1 + e + 1 = n + e by omega]; simp [hP.d_part]
  · simp only [map_add]; rw [add_sub_add_comm, a, b]; abel

theorem mem_cong {g : GA K 1} : g ∈ cong 1 K 1 ↔ IsSUnit ∅ g.det := by
  simpa only [Lc.part_univ, IsSUnit, ← exp_nu, WithZero.exp_eq_one, Set.mem_univ, Set.notMem_empty, not_false_eq_true] using part_mem_iff (S := .univ) (a := g)

variable [Algebra ℤ_[p] R] {H : Hyp n R X T} {Z : Module.End R H.low.Ch} (ok : H.Ok 1) (hZ : Deg 0 Z)

include ok hZ in
theorem exists_caps [NeZero q] (all : H.𝓘.all = ∅) (c : ZMod q →+* R) {ι : Type} (τ : ι → Chr q K) (sm : ∀ a, IsLocallyConstant (τ a ∘ part T))
    (un : ∀ a t, ∃ g : GA K 1, IsSUnit ∅ g.det ∧ τ a (part T (X.cls g)) = t) (l : List ι) : ∃ C : Module.End R (X.one T (1 : (Af K)ˣ →* Rˣ)).Ch,
      (∀ x, mass R X T (C (d x)) = 0) ∧ (∀ ℓ s, mass R X T (C (RankOneChains.gen X T 1 ℓ s)) = word (fun a (v : SubspaceFlagVertex K 1) => lg X T c (τ a) (X.emb v.g)) l s) ∧
      ∀ (i : ℤ) ω, VanishesInOneEnd H Z (i + l.length) ω → VanishesInOneEnd H Z i (C ω) := by
  induction l with
  | nil => exact ⟨1, RankOneChains.mass_d X ok.1, fun ℓ s => by rw [word]; exact RankOneChains.mass_gen X ok.1 ℓ s, by simp⟩
  | cons a l ih =>
    obtain ⟨C, bd, gen, dies⟩ := ih
    obtain ⟨C', bd', gen', dies'⟩ := exists_cap c (τ a) (sm a) (un a) ok all hZ
    refine ⟨C * C', fun x => by simpa [bd'] using bd (C' x), fun ℓ s => ?_, fun i ω h => dies _ _ (dies' _ _ (by rw [add_assoc]; exact h))⟩
    simp only [Module.End.mul_apply, gen', map_smul, gen]
    obtain _ | ⟨x, _ | ⟨y, s⟩⟩ := s <;> cases l <;> simp [word]

variable (H) in
def Eis (Z : Module.End R H.low.Ch) : Prop := ∃ e : H.low.Ch →ₗ[R] (H.edge 1 false).Ch,
  IsHom (deg K * n : ℕ) e ∧ Htpy R (deg K * n : ℕ) (inc _ (H.high 1 {false}) ∘ₗ e) 0 ∧ Htpy R 0 (H.aug false ∘ₗ e) Z

include ok hZ in
theorem VanishesInOneEnd.eis {ω} (h : VanishesInOneEnd H Z (deg K * n : ℕ) ω) {r : R} (dv : mass R X T ω ∣ r) : Eis H (r • Z) := by
  obtain ⟨r, rfl⟩ := dv
  obtain ⟨e, he, ⟨a, ha⟩, b, hb⟩ := h
  have A := RankOneChains.isDifferentialGraded_low_chains H
  have he : IsHom (deg K * n : ℕ) ⇑(r • e) := ⟨fun _ _ m => X.valid_rel.isDifferentialGraded₂.smul_mem r (he.deg m), by simp [Sys.d_smul, he.comm]⟩
  have M : (H.edge 1 false).IsMap (H.high 1 {false}) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => by rwa [List.map_id]⟩
  refine ⟨_, he, htpy_of (g := 0) A X.valid_sys.isDifferentialGraded₂ (((M.isHom X.valid_rel X.valid_sys).comp he).cast (add_zero _)).deg (fun _ _ _ => zero_mem _) (r • a) (by simp [ha, Sys.d_smul]),
    htpy_of A A (((FrameConstruction.hom_aug ok false).comp he).cast (add_neg_cancel _)).deg (fun _ _ m => A.smul_mem _ (hZ m)) (r • FrameConstruction.tot H ∘ₗ b) fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, show H.aug false = FrameConstruction.tot H ∘ₗ H.endMap 1 false from rfl, hb, map_add, FrameConstruction.tot_tmul, Sys.d_smul, (FrameConstruction.hom_tot ok).comm]
  module

def Pure (q : ℕ) (T : Set (Pl K)) : Prop := ∀ u : Kˣ, IsSUnit T (princ u) → (∃ y, y ^ q = part T (princ u)) → ∃ a, a ^ q = u

theorem Pure.back {L : Type} [Field L] [NumberField L] {f f'} {g : Pl K → Pl L} (s : Sh.FixedFieldPlaces.Same f f' g) (h : Pure q (g '' T)) : Pure q T := by cases s; simpa using h

set_option maxHeartbeats 800000 in
theorem main (X : Side p K) : ∃ c : ℕ, ∀ (j : ℕ) T, Pure (p ^ j) T → ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ j = 0 →
    ∀ (n) (κ : X.KroneckerData R) (H : Hyp n R X T), H.Ok 1 → H.𝓘.all = ∅ → Eis H ((p : R) ^ c • X.zeta T (kernel κ n n) 1 H.low) := by
  have t N : Kron.IsTest .univ (cong p K N : Set (GA K N)) := by constructor <;> first | exact Lc.isOpen_cong | exact Lc.isCompact_cong | simp
  have gd N := X.coset_good (t N).isOpen le_rfl
  obtain ⟨u, unit, free⟩ := EisensteinClass.exists_units K
  have rk : (deg K - 1 : ℤ) = NumberField.Units.rank K := (Nat.cast_sub Fintype.card_pos).symm
  generalize NumberField.Units.rank K = r at u unit free rk
  have m1 a : X.emb (RankOneMeasure.scale₃ (u a)) ∈ cong 1 K 1 := EpsilonCharacter.nat_mem X (a := rat (RankOneMeasure.scale₃ (u a))) <| mem_cong.2 <| by
    rw [show (rat (RankOneMeasure.scale₃ (u a))).det = princ (RankOneMeasure.scale₃ (u a)).det from Matrix.GeneralLinearGroup.map_det .., RankOneMeasure.det_scalar₂]
    simpa [-map_prod] using unit fun i => if i = a then 1 else 0
  obtain ⟨m, m0, mem⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ a, X.emb (RankOneMeasure.scale₃ (u a) ^ m) ∈ cong p K 1 :=
    ⟨_, Pol.relIndex_ne (t 1).isOpen (Lc.isCompact_cong (p := 1)), fun a => by rw [map_pow]; exact Subgroup.pow_relIndex_mem _ (m1 a)⟩
  have := finite_ray X (t 1)
  obtain ⟨c, dv⟩ : ∃ c : ℕ, (X.emb.range ⊔ cong p K 1).index * (-m : ℤ_[p]) ^ r ∣ p ^ c :=
    ⟨_, (PadicInt.unitCoeff_spec (by simp [m0, Subgroup.index_ne_zero_of_finite])).dvd.trans (Units.mul_left_dvd.2 dvd_rfl)⟩
  refine ⟨c, fun j T pure R _ _ nil n κ H ok all => ?_⟩
  have := NeZero.mk ok.pos
  have hZ := (ZetaThetaLift.exists_zeta κ ok 1).1.deg
  choose τ dual using exists_dual (q := p ^ j) (fun a => part T (princ (u a))) fun e h => free _ e (pure _ (fun v _ => unit e v id) (by simpa only [map_prod, map_zpow] using h))
  have cs : ZMod (p ^ j) →+* R := ZMod.castHom (ringChar.dvd (R := R) (by simpa using nil)) R
  obtain ⟨C, bd, gen, dies⟩ := exists_caps ok hZ all cs τ (fun a => (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      rw [← map_mul_left_nhds_one, Filter.eventually_map]
      filter_upwards [Sh.FixedFieldPlaces.pows_nhds ok.lev.1 (p ^ j)] with b ⟨y, e⟩
      exact Multiplicative.toAdd.injective (by simp [← e, -Nat.cast_pow]))
    (fun a t => ⟨_, mem_cong.1 (pow_mem (m1 a) t.toAdd.val), Multiplicative.toAdd.injective (by simp [X.cls_emb, RankOneMeasure.det_scalar₂, dual])⟩) (List.finRange r).reverse
  have off N : congruenceAwayFromPlaces p N T ≤ cong p K N := Subgroup.map_le_iff_le_comap.2 fun _ => Lc.part_mem_cong _
  have sm : IsLastVectorLevel X T (1 : (Af K)ˣ →* Rˣ) (cong p K 1) := ⟨(t 1).isOpen, Lc.cong_anti (one_dvd p), off 1, fun _ _ => rfl⟩
  obtain ⟨F, l, top⟩ := exists_top R X T (t 1) (gd 1)
  obtain ⟨z, mz, dz, val⟩ := exists_cube X sm ok.1 mem (m := m) (t := fun a v => lg X T cs (τ a) (X.emb v.g))
    (fun a b v => by simp [lg, show ∀ γ : GeneralLinearOver K 1, (γ • v).g = γ * v.g from fun _ => rfl, X.cls_emb, RankOneMeasure.det_scalar₂, dual, apply_ite cs, add_comm]) (mass R X T ∘ₗ C) gen
  refine (dies _ (Sys.map _ _ id (av X T 1 (cong p K 1)) (forgetBaseVertices R X T _ (F [1]))) ?_).eis ok hZ
    ((top (mass R X T ∘ₗ C ∘ₗ Sys.map _ _ id (av X T 1 (cong p K 1))) (fun x => ?_) (fun g x => ?_) z (rk ▸ mz) dz).trans ?_)
  · obtain ⟨e, he, ⟨a, -, ha⟩, b, -, hb⟩ := CompressionRigidity.down κ ok sm (sup_le (Subgroup.map_le_iff_le_comap.2 fun _ => RankOneTorus.levi_mem) (off _)) (t _) (gd _) l
    rw [← (push_real sm ok.1 l).2, List.length_reverse, List.length_finRange, ← rk]
    have V : (line X T (1 : (Af K)ˣ →* Rˣ)).Valid := valid_line
    have dv : d ((line X T (1 : (Af K)ˣ →* Rˣ)).of [1] 1) = 0 := by rw [V.d_of trivial]; simp [ArtinSoluble.Z.K.cob]
    have mv : (line X T (1 : (Af K)ˣ →* Rˣ)).of [1] 1 ∈ DifferentialGrading.X 0 := AddSubgroup.subset_closure ⟨[1], 1, trivial, rfl, rfl⟩
    generalize (line X T (1 : (Af K)ˣ →* Rˣ)).of [1] 1 = v at dv mv
    obtain ⟨i, hi⟩ : ∃ i : H.low.Ch →ₗ[R] _, ∀ x, i x = x ⊗ₜ[R] v := ⟨(TensorProduct.mk R _ _).flip v, fun _ => rfl⟩
    have I : IsHom 0 i := ⟨fun _ x m => hi x ▸ KunnethModels.tmul_mem m mv rfl, fun x => by rw [hi, hi, d_tmul_leibniz X.valid_sys V.isDifferentialGraded₂, dv, TensorProduct.tmul_zero, add_zero]⟩
    refine ⟨e ∘ₗ i, (he.comp I).cast (by simp), ⟨a ∘ₗ i, fun x => by simpa [I.comm] using ha (i x)⟩, b ∘ₗ i, fun x => ?_⟩
    have := eq_add_of_sub_eq (hb (i x))
    rw [I.comm] at this
    simpa only [LinearMap.comp_apply, hi, TensorProduct.map_tmul] using this
  · simp only [LinearMap.comp_apply, ← ((isMap_average sm ok.1).isHom rankOneFibre_valid X.valid_sys).comm, bd]
  · simp only [LinearMap.comp_apply, (one_smul R _).symm.trans (chr_smul_map_av_shift sm ok.1 g x)]
    exact RankOneChains.LatticeCoefficients.gen_ext X ok.1 (mass R X T ∘ₗ C ∘ₗ RankOneChains.tr X T 1 g) (mass R X T ∘ₗ C) (by simp [RankOneChains.tr_gen X ok.1, gen]) _
  · simp only [LinearMap.comp_apply] at val ⊢
    simpa [val] using map_dvd (algebraMap ℤ_[p] R) dv
end EisensteinClass

theorem exists_eis (dp : S.IsDeep) (hS : S.Large) : ∃ c : ℕ, ∀ j : ℕ, ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ j = 0 →
    ∀ (n) (κ : D.X.KroneckerData R) (H : Hyp n R D.X (D.lev S m)), H.Ok 1 → H.𝓘.all = ∅ → ∃ e : H.low.Ch →ₗ[R] (H.edge 1 false).Ch,
      IsHom (deg D.K * n : ℕ) e ∧ Htpy R (deg D.K * n : ℕ) (inc _ (H.high 1 {false}) ∘ₗ e) 0 ∧
        Htpy R 0 (H.aug false ∘ₗ e) ⇑((p : R) ^ c • D.X.zeta (D.lev S m) (kernel κ n n) 1 H.low) :=
  (EisensteinClass.main D.X).imp fun _ h j => by
    filter_upwards [(BaseChange₃.hypU_of_full hS.toFull).units_st j, Sh.FixedFieldPlaces.ae_same D, Sh.FixedFieldPlaces.placeToStage_lev D S] with m u s e
    exact h j _ (.back s (by rw [e]; exact u))

end ArtinAllFields.EF.Rat.CompressionRigidity
