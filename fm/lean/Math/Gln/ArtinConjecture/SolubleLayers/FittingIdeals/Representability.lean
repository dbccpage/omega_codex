import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.DirectedSets
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.ContinuousLifts
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.BigCohenMacaulay
noncomputable section
namespace ArtinSoluble.R
open Lift Function Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {𝔫 : Ideal A} {n : ℕ}
  {lam : ℤ_[p]ˣ} {T : D.Tower} {d : Dir (D.Adm n)}

structure Lift.IsDir (T : D.Tower) (d : Dir (D.Adm n)) : Prop where
  n_eq : T.n = n
  mem : ∀ L, L ∈ d.set ↔ T.Mem L.L

theorem Lift.isDir (h : T.n = n) : IsDir T (T.dir : Dir (D.Adm n)) := by
  subst h; exact ⟨rfl, fun _ => Tower.mem_dir⟩

theorem Lift.exists_dir (T : D.Tower) : ∃ d : Dir (D.Adm T.n), IsDir T d := ⟨_, isDir rfl⟩

theorem Lift.exists_forbid (n : ℕ) {w : Place p} (hw : w ∉ D.pR) : ∃ T : D.Tower, T.n = n ∧ w ∈ T.Φ := by
  refine ⟨⟨n, w.prime D.Kc, (w.isPrimeSet_prime _).mono D.setting_le_conjugationFixedField,
    (w.isPrimeSet_prime _).stable _ D.conjugation_mem_conjugationFixedField, ?_, ?_⟩, rfl, w.mem_prime_self _⟩ <;>
    rintro _ ⟨g, hg, rfl⟩ H
  · exact hw (.inl (by simpa using H))
  · exact hw (.inr ((D.R_primeSet.stable.smul_mem_iff (D.basicData_Kc_le_F hg)).1 H))

variable (C : Pair (D.frame n lam) 𝔫) (hp : (p : A) ∈ 𝔫)
  (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a)
include C hp hk

theorem Lift.bounds (hd : IsDir T d) :
    (∃ (I : Iota T lam 𝔫 ((C.X.tensor (A ⧸ 𝔫)).ρV d)) (e : _) (B₀ : _), T.Bot B₀ ∧
      ∀ B ≤ B₀, T.Bot B → I.Full e B) ∧ (∀ m, (C.X.fn d).IsExact (𝔫 ^ m) 𝔫) ∧
      ∀ L ∈ d.set, Injective ((C.X.tensor (A ⧸ 𝔫)).d0.ker.of d L) := by
  obtain ⟨rfl, m⟩ := hd
  obtain rfl : d = T.dir := by
    obtain ⟨s, _, _⟩ := d
    obtain rfl : s = T.dir.set := Set.ext fun L => (m L).trans Tower.mem_dir.symm
    rfl
  exact ⟨⟨C.iota hp, (C.iota hp).exists_full hk⟩,
    fun m => C.X.fn_isExact _ 𝔫 C.goodX.g0.flat C.goodX.g1.flat C.goodX.g2.flat
      fun E _ _ k => C.acyclic hp hk E k, fun L hL => (C.restriction_injective_h0_residue_tensor hp).of_injective hL⟩

namespace Pair

theorem lam_eq_one (hl : lam ≠ -1) (h𝔫 : 𝔫 ≠ ⊤) : lam = 1 := by
  obtain ⟨d, hd⟩ : ∃ d : Dir (D.Adm n), _ := exists_dir (D.fullTower n)
  obtain ⟨I, e, B, hB, F⟩ := (bounds C hp hk hd).1
  exact Iota.lam_eq_one hl hB (fun _ b => F _ b.le b.bot) h𝔫

theorem subtowerLimitMap_bijective_of_nilpotent {T' : D.Tower} {d' : Dir (D.Adm n)} (hd : IsDir T d) (hd' : IsDir T' d')
    (l : d.set ⊆ d'.set) {E : Type} [AddCommGroup E] [Module A E] (k : Nil 𝔫 E) :
    Bijective ((C.X.tensor E).d0.ker.subtowerLimitMap l) := by
  obtain ⟨⟨-, e, -⟩, ex, -⟩ := bounds C hp hk hd
  obtain ⟨⟨-, e', -⟩, ex', inj⟩ := bounds C hp hk hd'
  refine Cplx.subtowerLimitMap_bijective_of_residue l ex ex' ?_ k
  have i : Injective ((C.X.tensor (A ⧸ 𝔫)).d0.ker.subtowerLimitMap l) :=
    (injective_iff_map_eq_zero _).2 fun v => Sys.lim_induction v fun L hL x H => by
      rw [Sys.subtowerLimitMap_of _ _ hL] at H
      rw [(injective_iff_map_eq_zero _).1 (inj L (l hL)) x H, map_zero]
  have := CA.bijective_of_injective hk (Pi.basisFun _ (ZMod p)) (Pi.basisFun _ _)
    ((e'.toLinearMap ∘ₗ (C.X.tensor (A ⧸ 𝔫)).d0.ker.subtowerLimitMap l ∘ₗ
      e.symm.toLinearMap).extendScalarsOfSurjective (S := A ⧸ 𝔫) Ideal.Quotient.mk_surjective)
    (e'.injective.comp (i.comp e.symm.injective))
  exact ⟨i, fun v => let ⟨x, hx⟩ := this.2 (e' v); ⟨e.symm x, e'.injective hx⟩⟩

theorem exists_lift [IsAdicComplete 𝔫 A] (hl : lam ≠ -1) :
    ∃ V : MatRep D.GK (ZMod p) A, Main.IsLift D 𝔫 V ∧
      (∀ (T : D.Tower) d, IsDir T d → Nonempty (C.X.Represents d 𝔫 V)) ∧
      ∀ T : D.Tower, T.n = n → ∀ m : ℕ, ∃ L, T.Mem L ∧
        ∀ g : D.GK, (g : 𝔾 p) ∈ L.U → ∀ i j, (V g - 1) i j ∈ 𝔫 ^ m := by
  obtain ⟨d₀, h₀⟩ : ∃ d : Dir (D.Adm n), _ := exists_dir (D.fullTower n)
  obtain ⟨⟨I, e, B, hB, F⟩, ex, -⟩ := bounds C hp hk h₀
  obtain ⟨V, ⟨R⟩, red⟩ := Cplx.exists_represents ex e
  have rep : ∀ (T : D.Tower) d, IsDir T d → Nonempty (C.X.Represents d 𝔫 V) := fun T d hd =>
    have l : d.set ⊆ d₀.set := fun L _ => (h₀.mem L).2 (Tower.mem_iff.2 ⟨L.adm, fun _ h => h.elim⟩)
    ⟨R.restrict l (C.subtowerLimitMap_bijective_of_nilpotent hp hk hd h₀ l)⟩
  have lay : ∀ T : D.Tower, T.n = n → ∀ m : ℕ, ∃ L, T.Mem L ∧
      ∀ g : D.GK, (g : 𝔾 p) ∈ L.U → ∀ i j, (V g - 1) i j ∈ 𝔫 ^ m := by
    intro T hT m
    obtain ⟨d, hd⟩ : ∃ d : Dir (D.Adm n), IsDir T d := hT ▸ exists_dir T
    obtain ⟨L, hL, H⟩ := (rep T d hd).some.exists_layer m
    exact ⟨L.L, (hd.mem L).1 hL, fun g hg => H g (C.goodX.g0.fix L g hg)⟩
  have one : ∀ T : D.Tower, T.n = n → ∀ g : D.GK, (∀ L, T.Mem L → (g : 𝔾 p) ∈ L.U) → V g = 1 := by
    intro T hT g hg
    ext i j
    refine (IsHausdorff.eq_iff_smodEq (I := 𝔫)).2 fun m => ?_
    obtain ⟨L, hL, H⟩ := lay T hT m
    simpa [SModEq.sub_mem] using H g (hg L hL) i j
  refine ⟨V, ⟨fun m => ?_, fun g hg => one (D.fullTower n) rfl g fun L _ => L.N_le hg, ?_,
    fun g i j => ?_⟩, rep, lay⟩
  · obtain ⟨L, -, H⟩ := lay (D.fullTower n) rfl m
    exact Filter.mem_of_superset ((L.U.isOpen.preimage continuous_subtype_val).mem_nhds L.U.one_mem) H
  · rintro g ⟨w, hw, hg⟩
    obtain ⟨T, hT, m⟩ := exists_forbid n hw
    exact one T hT g fun L hL => (Tower.mem_iff.1 hL).2 w m ⟨hg, g.2⟩
  · have inj : Injective (D.act g) := LeftInverse.injective (g := D.act (g : 𝔾 p)⁻¹) fun j => by
      rw [← D.act_mul (inv_mem (D.K_le_F g.2)) (D.K_le_F g.2)]; simp
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj i
    rw [← Ideal.Quotient.eq, red, Iota.act_eq hl hB fun _ b => F _ b.le b.bot]
    simp [Setting.PermutationModuleBar, D.V_apply, inj.eq_iff, Pi.single_apply]

end Pair
end ArtinSoluble.R
