import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.KatzScalars
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.HeckePolynomials
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (StageIndex₂ StageUltrafilter₃)
open ArtinAllFields.Cx (Af unif princ IsSUnit)
open Sh (Oper StageRingProduct)
open MC.MainConjecturePropagation
variable {p : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) (S : F.Lev) {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)]

abbrev Off : Type := {v : TamePrime F // v.1 ∉ S.primes}
def sc (a : StageRingProduct R) : D.Ops 1 S R := fun i => algebraMap _ _ (a i)
abbrev frobeniusSection (v : F.Prime) : S.H := S.sec (S.toCl (Gal.frob v))

variable {S}

theorem ae₂ {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := Pat.StageUltrafilter₃.of_forall fun _ => h

theorem exists_off (dp : S.IsDeep) {w} (h : w ∉ ArtinAllFields.Cx.wild p D.K) : ∃ v : Off S, ∀ᶠ m in ArtinSoluble.NatHyperfilter, D.pl v.1.1 m = w ∧ w ∉ D.lev S m := by
  obtain ⟨v, e, -⟩ := D.existsUnique_prime fun _ => w
  have t : ¬ Gal.Wild v := fun k => e.exists.elim fun m e => h (e ▸ (D.stagePlace_wild v m).1.2 k)
  have o : v ∉ S.primes := fun k => by
    obtain ⟨m, rfl, l⟩ := (e.and (Sh.FixedFieldPlaces.le_depth D ((dp _ (S.mem_primes.1 k)).resolve_left t) (open Sh _root_.ArtinAllFields.Cx in depth p w + 1))).exists
    omega
  exact ⟨⟨⟨v, t⟩, o⟩, (e.and (D.mem_lev S v)).mono fun m k => ⟨k.1, k.1 ▸ mt k.2.1 o⟩⟩

section
variable {𝓞 : Type*} {M ι : Type} [Ring 𝓞] [Algebra A 𝓞] [AddCommGroup M] [Module A M] {V : Set ι} {w : ι → Aˣ} (f : 𝓞 →ₐ[A] Module.End A M) (t : ι → 𝓞) {e : 𝓞}
  (h : IsCut V (fun v => f (t v)) w (f e))
include h

theorem IsCut.hecke' {v} (n : v ∉ V) {a} (k : (w v).1 = a) : f (t v * e) = f (algebraMap A _ (-a) * e) := by
  simp only [map_mul, f.commutes, ← k]; exact h.hecke v n

theorem IsCut.cut' (Z) : ∃ s, f (e * Z * e) = f (algebraMap A _ s * e) := by simp only [map_mul, f.commutes]; exact h.cut _

theorem IsCut.scal (nil : ∀ v, IsNilpotent ((w v).1 - 1)) {Z c} (s : OnEig V (fun v => f (t v)) (f Z) c) : f (e * algebraMap A _ c * e) = f (e * Z * e) := by
  simp only [map_mul, f.commutes]
  exact LinearMap.ext fun z => congrArg (f e) (s (f e z) fun v n => ⟨w v, nil v, LinearMap.congr_fun (h.hecke v n) z⟩).symm
end

variable [∀ j, Algebra ℤ_[p] (R j)] (y : Sh.Datum 1 (StageRingProduct R) S)

def Rel (Z Z' : D.Ops 1 S R) : Prop := ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, act D.X (D.lev S i.2) (D.stageCharacter₂ y i) (Z i) = act D.X (D.lev S i.2) (D.stageCharacter₂ y i) (Z' i)

structure Cuts (ψ : ∀ i : StageIndex₂, (Af D.K)ˣ →* (R i.1)ˣ) (e : D.Ops 1 S R) : Prop where
  sec : KatzOperator.IsSec D (y.δ 0) ψ
  glob : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, KatzOperator.IsGlob p (D.lev S i.2) (D.stageCharacter₂ y i 0) (ψ i)
  isCut : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsCut (D.lev S i.2) (fun v => act D.X (D.lev S i.2) (D.stageCharacter₂ y i) (Oper.hecke D.X _ v 1)) (fun v => ψ i (unif v)) (act D.X (D.lev S i.2) (D.stageCharacter₂ y i) (e i))

variable {y}

theorem exists_word [IsLocalRing A] {H : StageIndex₂ → Type 1} [∀ i, Ring (H i)] {Q V J : Type} [CommRing Q] (σ : Q → ∀ i, H i) (x : Q →+* A) (t : V → ∀ i, H i) {b : V → A} {n : ℕ} (l) {r : Q}
    (a : J → Q) (v : J → V) (one : r * n = 1) (hb : ∀ v, residue A (b v) = -1) (ha : ∀ j, residue A (x (a j)) = residue A (x (-1))) :
    ∃ e u, (e, u) ∈ hk σ x t b ∧ IsUnit u ∧ ∀ i, e i = word n (σ r i) (fun j => σ (a j) i * t (v j) i) l := by
  refine ⟨word n (σ r) (fun j => σ (a j) * t (v j)) l, word n (x r) (fun j => x (a j) * b (v j)) l,
    word_pair (scalar_mem_hk r) fun j => (hk σ x t b).mul_mem (scalar_mem_hk (a j)) (hecke_mem_hk (v j)), isUnit_of_map_unit (residue A) _ ?_, fun i => map_word (Pi.evalRingHom H i)⟩
  simp only [map_word, RingHom.map_mul, ha, hb, RingHom.map_neg, RingHom.map_one, neg_mul_neg, mul_one]
  rw [word_one (by simpa only [RingHom.map_mul, map_natCast, RingHom.map_one] using congr(residue A (x $one)))]
  exact isUnit_one

structure IsPatchedTopCohomology (x : StageRingProduct R →+* A) {ι : Type 1} (M : ∀ i : StageIndex₂, ModuleCat.{0} (R i.1)) (H : ι → ∀ i : StageIndex₂, Module.End (R i.1) (M i)) (Y : ArtinAllFields.OperatorCalculus.Cx A) (o : ι → End Y) : Prop where
  congr : ∀ (c : Vec Y 0) Z Z', (∀ᶠ i in StageUltrafilter₃, H Z i = H Z' i) → c.val (o Z) = c.val (o Z')
  vec : ∀ I : ∀ i : StageIndex₂, Ideal (R i.1), (∀ a : StageRingProduct R, (∀ᶠ i in StageUltrafilter₃, a i ∈ I i) → x a = 0) → ∀ (m : ∀ i : StageIndex₂, M i →ₗ[R i.1] R i.1 ⧸ I i) (z : ∀ i, M i), (∀ᶠ i in StageUltrafilter₃, m i (z i) = 1) →
    ∃ val : ι → A, (∃ c : Vec Y 0, ∀ Z, c.val (o Z) = val Z) ∧ ∀ Z Z' (a : StageRingProduct R), (∀ᶠ i in StageUltrafilter₃, m i (H Z i (z i)) = a i • m i (H Z' i (z i))) → val Z = x a * val Z'

theorem isPat_homology_zero_patF {x : StageRingProduct R →+* A} (ae : Sh.FactorsThroughGerm x) {ι : Type 1} (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (top : ∀ i, (Y i).d 0 (0 + 1) = 0) (f : ι → ∀ i, Y i ⟶ Y i) :
    IsPatchedTopCohomology x (fun i => (Y i).homology 0) (fun Z i => Sh.OperatorProjectors.hAlg 0 (Y i) (f Z i)) ((Sh.patchingFunctor x).obj Y) fun Z => (Sh.patchingFunctor x).map (X := Y) (Y := Y) (f Z) :=
  ⟨fun c Z Z' => patched_val_congr_of_eventually top ae c (f Z) (f Z'), fun _ k m z o => (patched_vector_val_of_eventually_eq top k m z o).elim fun c q => ⟨_, ⟨c, fun _ => rfl⟩, fun Z Z' => q (f Z) (f Z')⟩⟩

variable (y) in
set_option maxHeartbeats 600000 in
theorem isPat_ocx_oop {x : StageRingProduct R →+* A} (ae : Sh.FactorsThroughGerm x) :
    IsPatchedTopCohomology x (fun i => StageHomologyZero D.X (D.lev S i.2) (D.stageCharacter₂ y i)) (fun (Z : D.Ops 1 S R) i => act D.X (D.lev S i.2) (D.stageCharacter₂ y i) (Z i)) (D.patchedFlagComplex x ⊥ y) fun Z => D.patchedOperatorEnd x ⊥ Z y := by
  have h := isPat_homology_zero_patF ae (fun i : StageIndex₂ => Sh.functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅) (fun i => last D.X (D.lev S i.2) (D.stageCharacter₂ y i))
    fun (Z : D.Ops 1 S R) i => (Z i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅
  rw [show (⊥ : ℕ → Set (ArtinAllFields.Cx.Pos D.K)) = fun _ => ∅ from rfl]
  delta Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex StageHomologyZero
  exact h

seal Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex StageHomologyZero act word

theorem exists_cuts (ok : y.Ok) (full : S.Full) [IsLocalRing A] {x : StageRingProduct R →+* A} {b : Off S → A} (hb : ∀ v, residue A (b v) = -1)
    (sm : ∀ a c : StageRingProduct R, (∀ᶠ i in StageUltrafilter₃, IsNilpotent (a i - c i)) → residue A (x a) = residue A (x c)) :
    ∃ ψ e u, (e, u) ∈ hk (sc D S) x (fun v : Off S => D.hecke 1 S R v.1.1 1) b ∧ IsUnit u ∧ Cuts D y ψ e := by
  obtain ⟨ψ, h⟩ := KatzOperator.exists_sec D ok 0
  have g := h.isGlob ok full
  obtain ⟨n, J, _, l, u, nd, out, cut⟩ := exists_cut D.X
  choose v hv using fun j => exists_off D ok.deep (out j)
  choose r hr using fun i : StageIndex₂ => (IsUnit.natCast_of_isNilpotent_of_coprime (ok.ring i.1).nil (hp.1.coprime_iff_not_dvd.2 nd)).exists_left_inv
  obtain ⟨e, w, m, un, ev⟩ := exists_word (sc D S) x (fun v : Off S => D.hecke 1 S R v.1.1 1) (n := n) l (r := r) (fun j i => -((ψ i (unif (u j)))⁻¹).1) v (funext hr) hb
    fun j => sm _ _ (g.mono fun i g => by
      simpa only [neg_sub', Pi.neg_apply, Pi.one_apply, inv_one, Units.val_one] using (mem_nilradical.1 (inv_sub_mem (I := nilradical (R i.1)) (b := 1) (g.nil (unif (u j))))).neg)
  refine ⟨ψ, e, w, m, un, h, g, ?_⟩
  filter_upwards [g, ae₂ (eventually_all.2 hv)] with i g hv
  have := (ok.ring i.1).isLocal
  rw [ev]
  simp only [sc, Sh.Num.hecke, fun j => (hv j).1]
  exact cut _ _ _ _ _ g (hr i) fun j => (hv j).2

theorem eventually_chrs_princ_eq (ok : y.Ok) (u : StageIndex₂ → D.Kˣ) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (D.stageCharacter₂ y i 0 (ArtinAllFields.Cx.part (D.lev S i.2) (princ (u i)))).1 = (y.δ 0 (D.lim S fun m => princ (u (i.1, m)))).1 i := by
  filter_upwards [D.isChr ok, D.chrs_eq_delta_lim ok fun i => princ (u i)] with i a b using congrArg Units.val (((a 0).at_ _).trans (b 0))

theorem rel_unit (ok : y.Ok) (full : S.Full) {a} (m : a ∈ S.U) : Rel D y (sc D S (y.δ 0 a).1) (sc D S 1) := by
  obtain ⟨u, su, rfl⟩ := D.exists_units full (Set.empty_subset _) m fun _ h => h.elim
  obtain ⟨ψ, h⟩ := KatzOperator.exists_sec D ok 0
  filter_upwards [h.isGlob ok full, eventually_chrs_princ_eq D ok fun i => u i.2] with i g e
  refine (AlgHom.commutes _ _).trans (.trans (LinearMap.ext fun z => ?_) (AlgHom.commutes _ _).symm)
  have := Module.mem_annihilator.1 ((isRep D.X g).1 (Ideal.subset_span ⟨u i.2, by simpa only [Set.diff_empty] using su i.2, congrArg (· - 1) e⟩)) z
  rwa [sub_smul, sub_eq_zero] at this

theorem units_le (ok : y.Ok) {I : ∀ i : StageIndex₂, Ideal (R i.1)} (h : ∀ a ∈ S.U, ∀ i, (y.δ 0 a).1 i - 1 ∈ I i) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, KatzOperator.RankOneIdeal (D.lev S i.2) (D.stageCharacter₂ y i 0) ≤ I i := by
  have (i : StageIndex₂) : Nonempty {u : D.Kˣ // IsSUnit (D.lev S i.2) (princ u)} := ⟨1, ((ArtinAllFields.Cx.GlobalReciprocity.SU (D.lev S i.2)).comap princ).one_mem⟩
  have k : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ u : {u : D.Kˣ // IsSUnit (D.lev S i.2) (princ u)}, (D.stageCharacter₂ y i 0 (ArtinAllFields.Cx.part (D.lev S i.2) (princ u.1))).1 - 1 ∈ I i :=
    Pat.los fun u => (eventually_chrs_princ_eq D ok fun i => (u i).1).mono fun i e => by
      rw [e]; exact h _ (S.mem_U.2 (((D.isLimCl S).unram _ (.of_forall fun m => (u (i.1, m)).2)).symm.trans ((D.isLimCl S).princ _))) i
  exact k.mono fun i k => Ideal.span_le.2 fun _ ⟨u, m, e⟩ => e ▸ k ⟨u, m⟩

variable {D} {x : StageRingProduct R →+* A} {e Z Z' : D.Ops 1 S R}

theorem Rel.val (h : Rel D y Z Z') (ae : Sh.FactorsThroughGerm x) (c : Vec (D.patchedFlagComplex x ⊥ y) 0) : c.val (D.patchedOperatorEnd x ⊥ Z y) = c.val (D.patchedOperatorEnd x ⊥ Z' y) :=
  (isPat_ocx_oop D y ae).congr c Z Z' h

namespace Cuts
variable {ψ : ∀ i : StageIndex₂, (Af D.K)ˣ →* (R i.1)ˣ} (h : Cuts D y ψ e) {v : F.Prime}
include h

theorem frob (n : v ∉ S.primes) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, D.pl v i.2 ∉ D.lev S i.2 ∧ (ψ i (unif (D.pl v i.2))).1 = (y.δ 0 (frobeniusSection S v)).1 i := by
  have f := (D.isLimCl S).frob v.place (mt S.mem_primes.2 n) _ (Sh.FixedFieldPlaces.isFrob_frob v)
  rw [F.prime_place] at f
  rw [frobeniusSection, ← f]
  exact (ae₂ ((D.mem_lev S v).mono fun _ k => mt k.1 n)).and (h.sec.lim fun i => unif (D.pl v i.2))

theorem hecke (n : v ∉ S.primes) : Rel D y (D.hecke 1 S R v 1 * e) (sc D S (-(y.δ 0 (frobeniusSection S v)).1) * e) :=
  (h.isCut.and (h.frob n)).mono fun i k => IsCut.hecke' (act D.X _ (D.stageCharacter₂ y i)) (Oper.hecke D.X _ · 1) k.1 k.2.1 k.2.2

theorem cut (Z) : ∃ s, Rel D y (e * Z * e) (sc D S s * e) :=
  Filter.skolem.1 (h.isCut.mono fun i k => IsCut.cut' (act D.X _ (D.stageCharacter₂ y i)) (Oper.hecke D.X _ · 1) k (Z i)) |>.imp fun _ => id

theorem scal {c : StageRingProduct R} (s : ∀ᶠ i in StageUltrafilter₃, Scal (D.stageCharacter₂ y i) (Z i) (c i)) : Rel D y (e * sc D S c * e) (e * Z * e) :=
  (h.isCut.and (h.glob.and s)).mono fun i k => IsCut.scal (act D.X _ (D.stageCharacter₂ y i)) (Oper.hecke D.X _ · 1) k.1 (fun _ => k.2.1.nil _) k.2.2

theorem exists_vec (κ : ∀ j, D.X.KroneckerData (R j)) (kill : ∀ a : StageRingProduct R, (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, a i ∈ KatzOperator.RankOneIdeal (D.lev S i.2) (D.stageCharacter₂ y i 0)) → x a = 0) :
    ∃ val : D.Ops 1 S R → A, (∃ c : Vec (D.patchedFlagComplex x ⊥ y) 0, ∀ Z, c.val (D.patchedOperatorEnd x ⊥ Z y) = val Z) ∧ ∀ v ∉ S.primes, ∀ k Z,
      val (Z * D.hecke 1 S R v k) = x (cf (y.δ 0 (frobeniusSection S v)).1 k) * val Z ∧ val (D.hecke 1 S R v k * Z) = x (cf (y.δ 0 (frobeniusSection S v)).1 k) * val Z := by
  obtain ⟨m, k⟩ := Filter.skolem.1 ((h.glob.and h.isCut).mono fun i k => exists_pair k.1 (κ i.1) k.2)
  obtain ⟨z, k⟩ := Filter.skolem.1 k
  obtain ⟨val, c, q⟩ := (isPat_ocx_oop D y (x := x) fun a h => kill a (h.mono fun i e => by rw [e]; exact zero_mem _)).vec _ kill m z (k.mono fun _ h => h.1)
  refine ⟨val, c, fun v n j Z => ⟨q _ _ _ ?_, q _ _ _ ?_⟩⟩ <;> filter_upwards [k, h.frob n] with i k f <;>
    rw [show cf (y.δ 0 (frobeniusSection S v)).1 j i = cf ((y.δ 0 (frobeniusSection S v)).1 i) j from map_coeff_one_sub_mul_X (Pi.evalRingHom (fun i : StageIndex₂ => R i.1) i) _ j, ← f.2]
  exacts [(k.2 _ f.1 j (Z i)).1, (k.2 _ f.1 j (Z i)).2]

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters.Cuts
