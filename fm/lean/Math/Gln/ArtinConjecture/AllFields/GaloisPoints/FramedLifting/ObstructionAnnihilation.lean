import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.TateDual
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.HochschildObstruction
import Gln.ArtinConjecture.AllFields.Selmer.Statements
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble DiscreteCohomology Dual
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n a t : ℕ} {R : Type} [CommRing R] {S T : F.Lev}
  {ρ : F.G →* Mat n R}

variable (ρ) in
def ad : Representation R F.G (Mat n R) where
  toFun g := LinearMap.mulLeftRight R (ρ g, ρ g⁻¹)
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc]

theorem ad_apply (g m) : ad ρ g m = ρ g * m * ρ g⁻¹ := rfl

theorem IsLocallyConstantOfLevel.inv (h : IsLocallyConstantOfLevel S.set ρ) : IsLocallyConstantOfLevel S.set fun g => ρ g⁻¹ :=
  (h.comp (·⁻¹)).congr fun g => (Matrix.inv_eq_right_inv (rep_mul_inv ρ g)).symm

theorem IsLocallyConstantOfLevel.ad (h : IsLocallyConstantOfLevel S.set ρ) : IsLocallyConstantOfLevel S.set (ad ρ) := h.comp₂ h.inv fun a b => LinearMap.mulLeftRight R (a, b)

theorem exists_poly (l : R) (y : Mat n R) : ∃ η : Fin (n + 1) → R, l • y = ∑ a, η a • (y - 1) ^ a.1 := by
  cases n with
  | zero => exact ⟨fun _ => l * y 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩
  | succ n => exact ⟨Matrix.vecCons l (Matrix.vecCons l 0), by simp [Fin.sum_univ_succ, smul_sub]⟩

variable {ρ' : Representation ℤ F.G (Mat n R →+ ZMod (p ^ a))} (sρ : IsLocallyConstantOfLevel S.set ρ) (hB : IsDual (ad ρ) ρ' AddMonoidHom.eval)
include sρ hB

theorem solv_of_kill (le : S ≤ T) (fresh : ∀ w ∈ T.primes \ S.primes, Fresh w S)
    (kill : ∀ y ∈ Z1S ρ' S.set, (∀ w ∈ T.primes \ S.primes, ∀ l : R, y (frob w) (l • ρ (frob w)) = 0) → t • y ∈ B1 ρ' ⊤) :
    Solv S T ρ t := by
  intro f u e o
  have sT : IsLocallyConstantOfLevel T.set ρ := sρ.mono le
  have out : ∀ w ∈ T.primes \ S.primes, w.place ∉ S.set := fun w hw => mt S.mem_primes.2 (fresh w hw).notMem
  have hτ : ∀ w ∈ T.primes \ S.primes, ρ (tau w) = 1 ∧ ρ (tau w)⁻¹ = 1 := fun w hw => by
    have := sρ.eq_one ⟨_, out w hw, tau_mem_I (fresh w hw).deep⟩
    exact ⟨this, by rw [← rep_mul_inv ρ (tau w), this, one_mul]⟩
  have new : ∀ v : T.primes, v.1 ∉ S.primes → v.1 ∈ T.primes \ S.primes := fun v h => Finset.mem_sdiff.2 ⟨v.2, h⟩
  have sc : Sm₂ T.set fun g h => f g h * ρ (g * h)⁻¹ := o.sm.comp₂ (sT.inv.mul T.isLevel.stable) (· * ·)
  have hc : (fun g h => f g h * ρ (g * h)⁻¹) ∈ Z2 (ad ρ) ⊤ := ⟨sc.smoothOn _, fun g h l _ _ _ => by
    simpa only [ad_apply, add_mul, mul_inv_rev, map_mul, mul_assoc, rep_mul_inv'] using
      congrArg (· * ρ (g * h * l)⁻¹) (o.mul g h l)⟩
  have loc : ∀ v : T.primes, ∃ U : F.G → Mat n R, SmoothOn v.1.place.D U ∧
      (∀ g h : F.G, ↑g ∈ v.1.place.D → ↑h ∈ v.1.place.D → f g h * ρ (g * h)⁻¹ = ad ρ g (U h) - U (g * h) + U g) ∧
      (∀ h g, U g * ρ g = u ⟨v.1, h⟩ g) ∧ ∀ h, U (tau v.1) = e ⟨v.1, h⟩ := fun v => by
    by_cases h : v.1 ∈ S.primes
    · refine ⟨_, ((o.auxiliary_property₂ ⟨v.1, h⟩).comp₂ sT.inv (· * ·)).smoothOn _, fun a b ha hb => ?_, fun _ g => by simp [mul_assoc],
        fun h' => ((Finset.mem_sdiff.1 h').2 h).elim⟩
      simp only [o.frame ⟨v.1, h⟩ a ha b hb, ad_apply, add_mul, sub_mul, mul_inv_rev, map_mul, mul_assoc, rep_mul_inv']
    have h' := new v h
    obtain ⟨U, s, h1, h2⟩ := exists_triv hB.left (fresh _ h') (sρ.ad.trivialOn (out _ h')) (Z2_anti le_top hc)
      (e := e ⟨v.1, h'⟩) (by
        simpa only [ad_apply, sub_mul, mul_inv_rev, map_mul, mul_assoc, rep_mul_inv, hτ _ h', mul_one, one_mul] using
          congrArg (· * ρ (frob v.1)⁻¹) (o.chart ⟨v.1, h'⟩))
    exact ⟨U, s, h2, fun h' => (h h').elim, fun _ => h1⟩
  choose U sU hU hUu hUe using loc
  obtain ⟨k, s1, s2, hk, hL⟩ := AppS.smul_obstruction (E.complex.mono F.le) T.isLevel (isReps T) hB (fun _ => sT.ad.trivialOn)
    (fun v => if v.1 ∈ S.primes then B1 (ad ρ) v.1.place.D
      else Z1 (ad ρ) v.1.place.D ⊓ (R ∙ ρ (frob v.1)).comap (LinearMap.proj (tau v.1)))
    (fun v => by
      split_ifs with h
      · exact ⟨le_rfl, B1_le_Z1 hB.left.smooth⟩
      refine ⟨le_inf (B1_le_Z1 hB.left.smooth) fun k ⟨m, hm⟩ => ?_, inf_le_left⟩
      simp [hm _ (tau_mem (fresh _ (new v h)).deep.not_wild), ad_apply, hτ _ (new v h)]) t
    (fun y hy o => by
      have := fun w hw => of_orth hB.left (fresh w hw) (sρ.ad.trivialOn (out w hw)) hB (Z1_anti le_top hy.1) (R ∙ ρ (frob w))
        fun h h1 h2 => o ⟨w, (Finset.mem_sdiff.1 hw).1⟩ h (by rw [if_neg (fresh w hw).notMem]; exact ⟨h1, h2⟩)
      exact kill y (mem_cocycles_of_tau_eq_zero (fun w hw => ArtinSoluble.R.ModelComparison₂.dual_unram hB (fun h => hw (S.isLevel.2 h)) (sρ.ad.trivialOn hw)) hy
        fun w hw => ⟨(fresh w hw).deep, (this w hw).1⟩)
        fun w hw l => (this w hw).2 _ (Submodule.mem_span_singleton.2 ⟨l, rfl⟩) (by simp [ad_apply, mul_assoc]))
    hc (fun _ => sc.unram _) U sU hU
  refine ⟨_, (IsLocallyConstantOfLevel.of s1 s2).comp₂ sT (· * ·), fun g h => ?_, fun v => ?_, fun w => ?_⟩
  · simpa only [ad_apply, add_mul, sub_mul, smul_mul_assoc, mul_inv_rev, map_mul, mul_assoc, rep_inv_mul', rep_inv_mul, mul_one]
      using congrArg (· * ρ (g * h)) (hk g h)
  · have := hL ⟨v.1, primes_subset.2 le v.2⟩
    rw [if_pos v.2] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, fun g hg => eq_add_of_sub_eq' ?_⟩
    simpa only [Pi.sub_apply, Pi.smul_apply, ad_apply, sub_mul, smul_mul_assoc, mul_assoc, rep_inv_mul, mul_one,
      hUu ⟨v.1, primes_subset.2 le v.2⟩ v.2] using congrArg (· * ρ g) (hm g hg)
  · have := hL ⟨w.1, (Finset.mem_sdiff.1 w.2).1⟩
    rw [if_neg (fresh _ w.2).notMem] at this
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 this.2
    refine (exists_poly l (ρ (frob w.1))).imp fun η h => ?_
    dsimp only at hl ⊢
    rw [← h, hl, (hτ _ w.2).1, mul_one, ← hUe ⟨w.1, (Finset.mem_sdiff.1 w.2).1⟩ w.2]
    exact (add_sub_cancel _ _).symm

omit sρ hB in
theorem exists_lev (S : F.Lev) (Q : Finset F.Prime) : ∃ T : F.Lev, T.primes = Q ∪ S.primes := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨S, by simp⟩
  | insert w Q _ ih => exact ih.elim fun T h => ⟨T.add w.place, by simp [Fld.Lev.primes_add, h]⟩

variable [Algebra ℤ_[p] R] (tors : ∀ x : R, p ^ a • x = 0) {b : R}
  (hs : ∀ y : Mat n R, b • y ∈ Submodule.span R (ρ '' {g | F.ε g = 1})) (ht : F.q * b ^ 3 ∣ t) {𝒮 : Set F.Prime} (h𝒮 : IsFrobeniusDense 𝒮)
include tors hs ht h𝒮

theorem exists_prime {y} (hy : y ∈ Z1S ρ' S.set) (h : t • y ∉ B1 ρ' ⊤) :
    ∃ w ∈ 𝒮, Fresh w S ∧ ∃ l : R, y (frob w) (l • ρ (frob w)) ≠ 0 := by
  let ε : F.G →* R := (algebraMap ℤ_[p] R).toMonoidHom.comp ((Units.coeHom _).comp F.ε)
  have hε : ∀ g, ε g = algebraMap ℤ_[p] R (F.ε g) := fun _ => rfl
  have one : ∀ g, F.ε g = 1 → ε g = 1 := fun g h => by simp [hε, h]
  have dual : ∀ g Z m, ρ' g Z m = Z (act ρ ε g m) := fun g Z m => by
    rw [ArtinSoluble.R.ModelComparison₂.dual_apply hB, ← map_pmul hB.left.torsion hB.tors, pmul_eq_smul hB.left.torsion, ad_apply, inv_inv, act, hε,
      algebraMap_smul]; rfl
  have co : IsCo ρ ε y := fun g h m => by rw [hy.1.2 g h trivial trivial, AddMonoidHom.add_apply, dual]
  have sε : IsLocallyConstantOfLevel S.set ε := (PoitouTate₃.ev_tw (M := R) ⟨a, tors⟩).exists.imp fun U hU u hu g => by
    rw [map_mul, show ε u = 1 from ?_, mul_one]
    rcases hu with hu | ⟨w, hw, hu⟩
    · rw [hε, Algebra.algebraMap_eq_smul_one, ← pmul_eq_smul ⟨a, tors⟩]; exact hU u hu 1
    · exact one _ (Place.eps_eq_one_of_mem_I (fun h => hw (S.isLevel.2 h)) hu)
  have s : IsLocallyConstantOfLevel S.set fun g => ε g = 1 ∧ ∃ l : R, y g (l • ρ g) ≠ 0 :=
    sε.comp₂ ((sm_of_mem_Z1S hy).comp₂ sρ fun Z m => ∃ l : R, Z (l • m) ≠ 0) fun e P => e = 1 ∧ P
  refine (h𝒮 S {g | ε g = 1 ∧ ∃ l : R, y g (l • ρ g) ≠ 0} ⟨s.isLocallyConstant {P | P}, ?_,
    fun g hg u hu => (s.unr hu g).mpr hg, ?_⟩).imp fun w h => ⟨h.1, h.2.1, h.2.2.2⟩
  · rintro g ⟨hg, l, hl⟩ k
    have e : ε k * ε k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact ⟨by rw [map_mul, map_mul, hg, mul_one, e], ε k⁻¹ * l, by rwa [co.conj hg, ← mul_assoc, e, one_mul]⟩
  by_contra h0
  obtain ⟨z, hz⟩ := Function.ne_iff.1 F.σ_ne_zero
  have u : IsUnit (F.dε z) := not_not.1 fun h => hz (RingHom.mem_ker.1 (PadicInt.ker_toZMod.ge h))
  have d : ε z - 1 ∣ F.q := by
    rw [hε, F.ε_eq, map_add, map_one, add_sub_cancel_left, map_mul, map_natCast, (u.map _).mul_right_dvd]
  obtain ⟨Z, hZ⟩ := co.kill (Γ := F.ε.ker) one hs
    (fun g h => by rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (F.ε g), inv_mul_cancel])
    (fun g hg l => not_not.1 fun h => h0 ⟨g, ⟨one g hg, l, h⟩, hg⟩) ((mul_dvd_mul_right d _).trans ht)
  refine h ⟨Z, fun g _ => AddMonoidHom.ext fun m => ?_⟩
  rw [AddMonoidHom.sub_apply, dual, ← hZ, Nat.cast_smul_eq_nsmul, map_nsmul]; rfl

omit hB in
theorem exists_solv [Finite R] : ∃ T, S ≤ T ∧ (∀ w ∈ T.primes \ S.primes, w ∈ 𝒮 ∧ Fresh w S) ∧ Solv S T ρ t := by
  have tM : ∀ m : Mat n R, p ^ a • m = 0 := fun m => Matrix.ext fun i j => tors _
  obtain ⟨ρ', hB⟩ := exists_dual (ρ := ad ρ) ⟨inferInstance, sρ.ad.smooth, a, tM⟩ tM
  have := finite_Z1S hB.right S.isLevel.1
  choose w h1 h2 l hl using fun y : {y : Z1S ρ' S.set // t • y.1 ∉ B1 ρ' ⊤} => exists_prime sρ hB tors hs ht h𝒮 y.1.2 y.2
  obtain ⟨T, hT⟩ := exists_lev S (Set.finite_range w).toFinset
  have le : S ≤ T := primes_subset.1 (hT ▸ Finset.subset_union_right)
  have new : ∀ v, v ∈ T.primes \ S.primes ↔ v ∈ Set.range w := fun v => by
    rw [hT, Finset.union_sdiff_right, Finset.mem_sdiff, Set.Finite.mem_toFinset, and_iff_left_iff_imp]
    rintro ⟨y, rfl⟩; exact (h2 y).notMem
  have fresh : ∀ v ∈ T.primes \ S.primes, v ∈ 𝒮 ∧ Fresh v S := fun v hv => by
    obtain ⟨y, rfl⟩ := (new v).1 hv; exact ⟨h1 y, h2 y⟩
  exact ⟨T, le, fresh, solv_of_kill sρ hB le (fun v hv => (fresh v hv).2) fun y hy h0 => not_not.1 fun h =>
    hl ⟨⟨y, hy⟩, h⟩ (h0 _ ((new _).2 ⟨_, rfl⟩) _)⟩

end ArtinAllFields.Gal.Framed
