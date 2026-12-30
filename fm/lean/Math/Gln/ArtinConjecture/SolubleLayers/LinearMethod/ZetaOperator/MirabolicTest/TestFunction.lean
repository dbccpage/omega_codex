import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.EulerProduct
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.FrameLevels
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.MirabolicTest
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole)
open Loc AdelicRules
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {X : Frame Q K 𝒦} {𝒱 : Weight N} {A : Aux p K} {𝔫 : RamanujanSelberg.Pl K → ℕ}
  {U U' U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {hU' : IsNeat U'} {S T : Set (RamanujanSelberg.Pl K)} {w : RamanujanSelberg.Pl K} {a : FiniteAdelicGeneralLinear₂ K N}

open Classical in
variable (A 𝔫 U w) in
def fac : Subgroup (GL (Fin N) (w.adicCompletion K)) := if w ∈ tame p K \ A.S then K1 w N (𝔫 w) else U.comap (Cl.jH w)

variable (A 𝔫 U) in
def lev : Subgroup (FiniteAdelicGeneralLinear₂ K N) := ⨅ w, (fac A 𝔫 U w).comap (cpt w)

theorem mem_lev : a ∈ lev A 𝔫 U ↔ ∀ w, cpt w a ∈ fac A 𝔫 U w := Subgroup.mem_iInf

theorem part_lev : part T a ∈ lev A 𝔫 U ↔ ∀ w ∈ T, cpt w a ∈ fac A 𝔫 U w := mem_lev.trans <| forall_congr' fun w => by
  by_cases m : w ∈ T <;> simp [m]

variable (X 𝒱 A U hU') in
structure IsBig : Prop where
  std : (X.level 𝒱 hU' 1).IsStd p A.S 1
  le : U ≤ U'
  ge : ∀ u ∈ U', part (tame p K \ A.S) u = 1 → u ∈ U

section
variable (std : (X.level 𝒱 hU 1).IsStd p T 1)
include std

theorem fac_spec (w) : IsOpen (fac A 𝔫 U w).carrier ∧ fac A 𝔫 U w ≤ RamanujanSelberg.KO w N := by
  rw [fac]; split_ifs
  exacts [⟨isOpen_K1, K1_le⟩, ⟨hU.isOpen.preimage (continuous_localEmbedding₅ w), fun g m => by simpa only [component_localEmbedding₃] using std.le (finitePlaceInclusion₂ w g) m w⟩]

theorem lev_std (free : ∃ w ∉ tame p K, ∀ u ∈ U, IsOfFinOrder (cpt w u) → cpt w u = 1) (fin : S.Finite) (sub : A.S ⊆ S) (out : ∀ w ∉ S, 𝔫 w = 0) :
    ∃ h : IsNeat (lev A 𝔫 U), (X.level 𝒱 h 1).IsStd p S 1 := by
  obtain ⟨v, t, free⟩ := free
  have full (w) (m : w ∈ tame p K \ S) : fac A 𝔫 U w = RamanujanSelberg.KO w N := by rw [fac, if_pos ⟨m.1, fun k => m.2 (sub k)⟩, out w m.2, K1_zero]
  exact ⟨isNeat_of_isLevel (R := ℤ) (ϰ := 1) (mem_cofinite.1 (inter_mem (Cl.eventually_tame X) fin.compl_mem_cofinite))
    ⟨fac A 𝔫 U, ⊤, fun w => ⟨(fac_spec std w).1, (fac_spec std w).2, isOpen_univ⟩, fun w m => full w (not_not.1 m),
      ⟨v, fun g m => by rw [fac, if_neg fun k => t k.1] at m; simpa only [component_localEmbedding₃] using free (finitePlaceInclusion₂ v g) m⟩, fun _ => mem_lev, fun _ _ => rfl⟩,
    fun u k w => (fac_spec std w).2 (mem_lev.1 k w), fun T u k => part_lev.2 fun w _ => mem_lev.1 k w,
    fun a k => ⟨⟨_, part_lev.2 fun w t => (full w t).ge (k w)⟩, rfl, rfl⟩, .const 1,
    fun u e => congrArg ((1 : ℂ_[p]) • ·) (Cl.rep_tame X 𝒱 fun v => by rw [← e, cpt_part, if_neg (Cl.pl_notMem_tame X v)])⟩

theorem lev_new (sub : ∀ w, 𝔫 w ≠ 0 → w ∈ tame p K \ A.S) (aux : 𝔫 A.q' = 0) : IsNew A 𝔫 (lev A 𝔫 U) := by
  refine ⟨sub, aux, fun u m w => ?_, fun T u k => part_lev.2 fun w _ => mem_lev.1 k w, fun x h => part_lev.2 fun w m => by rw [fac, if_pos m]; exact h w m⟩
  have := mem_lev.1 m w
  by_cases z : 𝔫 w = 0
  · rw [z, K1_zero]; exact (fac_spec std w).2 this
  · rwa [fac, if_pos (sub w z)] at this

theorem lev_wild : part (tame p K)ᶜ a ∈ lev A 𝔫 U ↔ part (tame p K)ᶜ a ∈ U := by
  refine Iff.trans (part_lev.trans (forall_congr' fun w => ?_)) ⟨Cl.mem_of_parts (K := K) (Subgroup.isClosed_of_isOpen _ hU.isOpen), fun h w => std.prod {w} _ h⟩
  by_cases m : w ∈ (tame p K)ᶜ
  · rw [fac, if_neg fun k => m k.1, ← localEmbedding_cpt_eq_part, cpt_part, if_pos m]; exact imp_iff_right m
  · rw [part_part, Set.singleton_inter_of_notMem m, part_empty]; exact iff_of_true (absurd · m) U.one_mem

theorem lev_big (free : ∃ w ∉ tame p K, ∀ u ∈ U, IsOfFinOrder (cpt w u) → cpt w u = 1) : ∃ (U' : _) (h : IsNeat U'), IsBig X 𝒱 A (lev A 𝔫 U) h := by
  obtain ⟨h, s⟩ := lev_std (A := A) (𝔫 := fun _ => 0) std free A.finite le_rfl fun _ _ => rfl
  refine ⟨_, h, s, fun u m => mem_lev.2 fun w => ?_, fun u m e => mem_lev.2 fun w => ?_⟩ <;> have := mem_lev.1 m w <;> rw [fac] at this ⊢ <;> split_ifs at this ⊢ with k
  exacts [K1_zero.ge (K1_le this), this, by rw [← (cpt_part u).trans (if_pos k), e, map_one]; exact one_mem _, this]
end

variable (A 𝔫 U) in
def test (R : Type) [CommRing R] : AdelicMatrix K N → R := (Δ 𝔫).indicator (A.fn (U := U) 1)

theorem val_test : Subtype.val ∘ test A 𝔫 U (Witt p) = test A 𝔫 U ℂ_[p] := by
  rw [test, test, ← Set.indicator_comp_of_zero rfl]
  exact congrArg _ ((Aux.map_fn (A := A) (algebraMap (Witt p) ℂ_[p]) (U := U) 1).trans (by rw [MonoidHom.comp_one]))

variable (big : IsBig X 𝒱 A U hU') (new : IsNew A 𝔫 U)
include new

theorem IsNew.bi {u v} (a : u ∈ U) (b : v ∈ U) (x : AdelicMatrix K N) : u.val * x * v.val ∈ Δ 𝔫 ↔ x ∈ Δ 𝔫 := forall₂_congr fun w _ => by
  rw [Matrix.map_mul, Matrix.map_mul, ← val_cpt, ← val_cpt, mul_mul_mem_mirabolic_iff (new.le₁ u a w) (new.le₁ v b w)]

include big

theorem IsBig.bi {u v} (a : u ∈ U) (b : v ∈ U) (x : AdelicMatrix K N) : test A 𝔫 U' ℂ_[p] (u.val * x * v.val) = test A 𝔫 U' ℂ_[p] x :=
  Set.indicator_eq_indicator (new.bi a b x) ((StandardTests.fn_mul big.std ⟨u, big.le a⟩ ⟨v, big.le b⟩ x).trans (by simp only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul]; rfl))

variable (fin : S.Finite) (out : ∀ w ∉ S, 𝔫 w = 0)
include fin out

theorem IsBig.isReg (R : Type) [CommRing R] [Algebra (Witt p) R] : IsReg A.cut A.S (test A 𝔫 U' R) := by
  have r : IsReg A.cut A.S (A.fn (1 : U' →* Rˣ)) := StandardTests.isReg (L := (⟨U', hU', 1⟩ : Level K N R Unit))
    ⟨big.std.le, big.std.prod, fun a h => let ⟨u, e, _⟩ := big.std.full a h; ⟨⟨u.1, u.2⟩, e, rfl⟩, .const 1, fun _ _ => (one_smul R _).symm⟩
  have n {x} (h : test A 𝔫 U' R x ≠ 0) := (Set.indicator_apply_ne_zero.1 h).2
  have o : IsClopen (Δ (N := N) 𝔫) := by
    simp only [Δ, Set.setOf_forall]
    exact (fin.subset (t := {w | 𝔫 w ≠ 0}) fun w => not_imp_comm.1 (out w)).isClopen_biInter fun w _ => isClopen_mirabolicMonoid.preimage (continuous_id.matrix_map (continuous_ev w))
  refine ⟨r.finite, r.sub, (LocallyConstant.indicator ⟨_, r.smooth⟩ o).2,
    fun x => Set.indicator_eq_indicator (forall₂_congr fun w n => by rw [map_pr, if_pos (new.sub w n).1]) (r.off_p x),
    r.compact.imp fun _ c => ⟨c.1, fun x => c.2 x ∘ n⟩, fun x => r.unit x ∘ n, r.supp, A.q', A.notMem, fun y y0 => StandardTests.IsKilledAway.kill ?_⟩
  obtain ⟨per, I, _, v, e, d, hv, z⟩ := StandardTests.fq A (1 : U' →* Rˣ) y0
  have inv {v} (m : v ∈ StandardTests.line A.q' y) (x) : x + v ∈ Δ 𝔫 ↔ x ∈ Δ 𝔫 := forall₂_congr fun w n => by
    have h : w ≠ A.q' := fun e => n (e ▸ new.aux)
    rw [StandardTests.ev_add, show v.map (AdelicRules.ev w) = 0 by obtain ⟨t, rfl⟩ := m; exact Matrix.ext fun i j => show AdelicRules.ev w (t i * (_ * y j)) = 0 by simp [h], add_zero]
  refine ⟨fun v m => (per m).imp fun n h x => Set.indicator_eq_indicator (inv (nsmul_mem m _) x) (h x), I, _, v, e, d, hv, fun x => ?_⟩
  by_cases m : x ∈ Δ 𝔫 <;> simp [test, Set.indicator, inv (hv _), m, z]

theorem IsBig.isTest {χ} {t : Pole p (Idx F N) → _} (tw : IsTwist p A.S χ) (h : X.IsVec (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) χ t) :
    X.IsTest (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) A.cut A.S χ (test A 𝔫 U' ℂ_[p]) t := by
  have m {u} (m : u ∈ U') (e : part (tame p K) u = 1) := big.ge u m (by rw [Set.diff_eq_compl_inter, ← part_part, e, MonoidHom.map_one])
  have h' : X.IsVec (X.level 𝒱 hU' 1) (X.level 𝒱 hU' 1) χ t := ⟨h.null, fun u v a b α => by
    simpa only [(Cl.fits_one X 𝒱 hU).right, (Cl.fits_one X 𝒱 hU').right] using h.eqv ⟨u.1, m u.2 a⟩ ⟨v.1, m v.2 b⟩ a b α⟩
  refine ⟨big.isReg new fin out _, tw, h.null, fun u v x α => ?_⟩
  have e := (h'.isTest big.std big.std rfl tw).eqv ⟨u.1, big.le u.2⟩ ⟨v.1, big.le v.2⟩ x α
  simp only [(Cl.fits_one X 𝒱 hU).right, (Cl.fits_one X 𝒱 hU').right] at e ⊢
  by_cases k : x ∈ Δ 𝔫
  · rw [test, Set.indicator_of_mem k, Set.indicator_of_mem ((new.bi u.2 v.2 x).2 k)]; exact e
  · rw [big.bi new u.2 v.2, test, Set.indicator_of_notMem k, mul_zero, zero_smul, zero_smul]

end ArtinSoluble.L.Op.MirabolicTest
