import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeRankDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.LocalCharacterField
open Filter Topology Function _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc IsLocalRing Op.EulerCycleRatio.RatioDeterminant
open ArtinSoluble (QPlace GQ)
variable {p n : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O]

section
variable {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] {v : Pl K}

theorem ev_self (u) : evU v (Top.idele v u) = u := Units.ext (Top.ev_idele_self v u)
theorem part_self (u) : Cx.part {v} (Top.idele v u) = Top.idele v u := by simp [Top.PrincipalSeries₂.part_idele]
theorem idele_eq (u) : Top.idele v u = ArtinSoluble.L.Op.idele v u := by rw [← part_self, part_eq, ev_self]
theorem tendsto_idele (v : Pl K) : Tendsto (Top.idele v) (𝓝 1) (𝓝 1) :=
  ((ArtinSoluble.L.Op.AdelicRules.continuous_idele v).congr fun u => (idele_eq u).symm).tendsto' 1 1 (map_one _)

def weilAbsoluteValue (P : QPlace) (g : GQ) : ℝ := (GaloisComparison.qq ⊥ P.ideal : ℝ) ^ WeilDeligneTheory.deg ⊥ P.ideal g

theorem norm_recip {P} (w : (ArtinSoluble.Z.PadicHeckeCharacter.pt K P).W) : ‖(ArtinSoluble.Z.PadicHeckeCharacter.recip K P w).1‖ = weilAbsoluteValue P w := by
  obtain ⟨-, f, -, q, d, -⟩ := WeilDeligneTheory.weil.sub (ArtinSoluble.Z.PadicHeckeCharacter.pt ⊥ P) (ArtinSoluble.Z.PadicHeckeCharacter.pt K P) ⟨bot_le, rfl⟩
  replace q : (LocalCorrespondence.lf (ArtinSoluble.C.Zeta.pl K P)).q = GaloisComparison.qq ⊥ P.ideal ^ f := (WeilDeligneTheory.weil.phi (ArtinSoluble.Z.PadicHeckeCharacter.pt K P)).2.2.2.symm.trans q
  rw [ArtinSoluble.Z.PadicHeckeCharacter.norm_recip, q, Nat.cast_pow, ← zpow_natCast, ← zpow_mul]
  exact congrArg _ (d _ w.2).symm

theorem exists_norm (v : Pl K) : ∃ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.1‖ = Ideal.absNorm v.asIdeal := by
  obtain ⟨x, e⟩ := v.valuedAdicCompletion_surjective K (.exp 1)
  refine ⟨.mk0 x fun z => WithZero.exp_ne_zero (e.symm.trans (by simp [z])), (NumberField.FinitePlace.norm_def v x).trans ?_⟩
  rw [e, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]; exact zpow_one (Ideal.absNorm v.asIdeal : ℝ)

variable [Algebra ℤ_[p] O]

theorem eps_map (a : (Af K)ˣ) : eps p .univ O a = Units.map (algebraMap ℤ_[p] O).toMonoidHom (eps p .univ ℤ_[p] a) := by simp [eps]

theorem eps_tame (X : Side p K) (e : O →+* ℂ) (t : v ∉ wild p K) (u) : e (eps p .univ O (Top.idele v u)) = ‖u.1‖ := by
  have := X.totallyComplex
  have a : (EpsilonCharacter.ideleAbsoluteValue (Top.idele v u) : ℝ) = ‖u.1‖ := by
    rw [EpsilonCharacter.cast_absv_real_eq_finprod_norm, finprod_eq_single _ v fun w ne => by rw [Top.ev_idele_of_ne ne, norm_one], Top.ev_idele_self]
  have k (φ : ℤ_[p] →+* ℂ) (x : ℤ_[p]) (r : ℚ) (h : (x : ℚ_[p]) = r) : φ x = r := by
    have : x * r.den = r.num := PadicInt.ext (by push_cast [h]; exact_mod_cast r.mul_den_eq_num)
    rw [Rat.cast_def, eq_div_iff (by simp)]; simpa using congrArg φ this
  rw [← a]
  refine k (e.comp (algebraMap _ O)) (eps p .univ ℤ_[p] (Top.idele v u)) _ ?_
  rw [EpsilonCharacter.eps_eq, Top.PrincipalSeries₂.part_idele, if_pos (Set.mem_univ _), EpsilonCharacter.nm_eq_one_of_part_wild_eq_one (by rw [Top.PrincipalSeries₂.part_idele, if_neg t]), one_mul]

def turn (X : Side p K) (v : Pl K) (i : Fin n) : Fin n := if v ∈ X.P then i.rev else i

theorem turn_turn (X : Side p K) (v) : Involutive (turn (n := n) X v) := fun i => by unfold turn; split_ifs <;> simp

theorem turn_wt (X : Side p K) (v) (i : Fin (n + 1)) : (((turn X v i).rev : ℕ) - (turn X v i : ℕ) : ℤ) = (if v ∈ X.P then 1 else -1) * (2 * i.1 - n) := by
  unfold turn; split_ifs <;> simp only [Fin.val_rev] <;> omega

variable (X : Side p K) (δ : Fin (n + 1) → (Af K)ˣ →* Oˣ) (e : O →+* ℂ)

theorem unweightedCharacter_turn (i u) : Sh.PatchedCuspForms.unweightedCharacter X δ (fun _ i => i) v (turn X v i) u =
    δ i (Top.idele v u) * eps p .univ O (Top.idele v u) ^ ((if v ∈ X.P then 1 else -1) * (2 * i.1 - n) : ℤ) := by
  rw [← turn_wt, ← congrArg δ (turn_turn X v i)]; rfl

theorem mu_turn (i u) : TupleDescent.mu (Sh.PatchedCuspForms.smooth X δ (fun _ i => i) e v) (turn X v i) u =
    e (δ i (Top.idele v u)) * (e (eps p .univ O (Top.idele v u)) / ‖u.1‖) ^ ((if v ∈ X.P then 1 else -1) * (2 * i.1 - n) : ℤ) := by
  have z (x : Oˣ) (k : ℤ) : e ↑(x ^ k) = e x ^ k := map_zpow (e.toMonoidHom.comp (Units.coeHom O)) x k
  have ne : (‖u.1‖ : ℂ) ≠ 0 := by simp
  rw [TupleDescent.mu, Sh.PatchedCuspForms.smooth_apply, unweightedCharacter_turn, ← turn_wt, Units.val_mul, map_mul, z, div_zpow, zpow_sub₀ ne, zpow_natCast, zpow_natCast]
  field_simp

theorem mu_tame (t : v ∉ wild p K) (i u) : TupleDescent.mu (Sh.PatchedCuspForms.smooth X δ (fun _ i => i) e v) (turn X v i) u = e (δ i (Top.idele v u)) := by
  rw [mu_turn, eps_tame X e t, div_self (by simp), one_zpow, mul_one]

theorem unlinked_wild (inj : Injective e) (nu : ¬ IsUnit (p : O)) (w : v ∈ wild p K) : Unlinked (Sh.PatchedCuspForms.smooth X δ (fun _ i => i) e v) := fun i k _ => by
  obtain ⟨u, hu⟩ := exists_norm v
  obtain ⟨f, q⟩ := EpsilonCharacter.absNorm_wild w
  have lt := NumberField.HeightOneSpectrum.one_lt_absNorm v
  generalize Ideal.absNorm v.asIdeal = N at *
  have ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have := inj.isDomain e
  refine ⟨u, fun h => ?_⟩
  simp only [TupleDescent.mu, Sh.PatchedCuspForms.smooth_apply, hu, Complex.ofReal_natCast, zpow_natCast] at h
  generalize Sh.PatchedCuspForms.unweightedCharacter X δ _ v i u = a, Sh.PatchedCuspForms.unweightedCharacter X δ _ v k u = b at h
  rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ ne) (pow_ne_zero _ ne)] at h
  replace h : a * (N : O) ^ (i.1 + k.rev) = b * N ^ (k.1 + i.rev + 1) := inj (by simp only [map_mul, map_pow, map_natCast]; linear_combination h)
  have le {a b : Oˣ} {r s : ℕ} (h : a * (N : O) ^ r = b * N ^ s) : r ≤ s := (pow_dvd_pow_iff (a := (N : O)) (fun z => ne (by rw [← map_natCast e, z, map_zero]))
    (by rwa [q, Nat.cast_pow, isUnit_pow_iff (by rintro rfl; simp [q] at lt)])).1 (Units.dvd_mul_left.1 (Dvd.intro_left _ h))
  have := (le h).antisymm (le h.symm)
  simp only [Fin.val_rev] at this; omega

variable (p O) in
theorem p_mem [IsLocalRing O] [Module.Finite ℤ_[p] O] : (p : O) ∈ maximalIdeal O := map_natCast (algebraMap ℤ_[p] O) p ▸
  (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal O))).ge PadicInt.p_nonunit
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} (fx : ∀ w ∈ S, w.IsFixed)
include fx

theorem at_weil [Algebra ℤ_[p] O] {P} (m : un 𝔫 P ∈ lv 𝔫 S) {u : (AdelicSymplecticBasics.Fv 𝔫.fld (un 𝔫 P))ˣ} {w : (ArtinSoluble.Z.PadicHeckeCharacter.pt 𝔫.fld P).W} (e : ArtinSoluble.Z.PadicHeckeCharacter.recip 𝔫.fld P w = u) :
    ArtinSoluble.ofAbsGaloisRat p w ∈ (ArtinSoluble.Place.ofQ p P).D ⊓ F.G ∧ lc 𝔫 S (Top.idele _ u) = S.loc (.ofQ p P) (ArtinSoluble.ofAbsGaloisRat p w) ∧
      eps p .univ O (Top.idele _ u) = Units.map (algebraMap ℤ_[p] O).toMonoidHom (ArtinSoluble.eps p (ArtinSoluble.ofAbsGaloisRat p w)) := by
  obtain ⟨d, l, r⟩ := of_weil 𝔫 fx m (e.trans (ev_self u).symm)
  rw [part_self] at l r
  exact ⟨⟨d, (weil 𝔫 w).2⟩, l, by rw [eps_map, eps_eq 𝔫 r]; rfl⟩

theorem lc_dense (j : ℕ) (x : S.H) : ∃ a y, y ^ p ^ j = x / lc 𝔫 S a := by
  obtain ⟨a, rfl⟩ := 𝔫.lim_surjective S x
  let U := (powMonoidHom (p ^ j) : S.H →* S.H).range
  have := U.quotient_finite_of_isOpen (ArtinSoluble.IsFiniteZpModule.isOpen_range_pow S.H j)
  have k (a b : ℕ → (Af 𝔫.K)ˣ) : (𝔫.lim S a : S.H ⧸ U) = 𝔫.lim S b ↔ ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ y, y ^ p ^ j = Cx.part (𝔫.lev S 0) (a m / b m) := by
    rw [QuotientGroup.eq_iff_div_mem, ← MonoidHom.map_div]
    exact (Sh.FixedFieldPlaces.lim_pow 𝔫 S j _).trans (eventually_congr (.of_forall fun m => by rw [show 𝔫.lev S m = 𝔫.lev S 0 from lev_eq 𝔫 fx m, Pi.div_apply]))
  obtain ⟨c, e⟩ := (Ultrafilter.eventually_exists_iff (f := ArtinSoluble.NatHyperfilter) (P := fun c m => (𝔫.lim S fun _ => a m : S.H ⧸ U) = c)).1 (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨n, rfl⟩ := e.exists
  exact ⟨a n, QuotientGroup.eq_iff_div_mem.1 ((k a fun _ => a n).2 (e.mono fun m e => eventually_const.1 ((k _ _).1 e)))⟩

variable [IsLocalRing O] [IsNoetherianRing O] (pm : (p : O) ∈ maximalIdeal O) {χ ψ : S.H →* O} (sm : ∀ x, χ x - ψ x ∈ maximalIdeal O)
include pm sm

theorem eq_of_lc (h : ∀ a, χ (lc 𝔫 S a) = ψ (lc 𝔫 S a)) (x) : χ x = ψ x := by
  refine sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le (Ideal.mem_iInf.2 fun j => ?_))
  obtain ⟨a, y, e⟩ := lc_dense 𝔫 fx j x
  rw [← eq_div_iff_mul_eq'.1 e, χ.map_mul, ψ.map_mul, h, ← sub_mul, χ.map_pow, ψ.map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right j.le_succ (SModEq.sub_mem.1 ((SModEq.sub_mem.2 (sm y)).pow_pow_add_one pm j)))

theorem eq_of_idele {v} (h : ∀ u, χ (lc 𝔫 S (Top.idele v u)) = ψ (lc 𝔫 S (Top.idele v u))) (g) : χ (S.loc (pr 𝔫 v).place g) = ψ (S.loc (pr 𝔫 v).place g) := by
  obtain ⟨V, e, m⟩ : ∃ V, (∀ a, lc 𝔫 S (Cx.part {v} a) = S.part V (lc 𝔫 S a)) ∧ ∀ u : S.primes, u.1 = pr 𝔫 v → u ∈ V :=
    ⟨_, fun a => 𝔫.lim_part S (fun _ => {v}) fun _ => a, fun u e => Eventually.of_forall fun m => by rw [e]; exact pl_pr_eq_self 𝔫 v m⟩
  have : S.part V (S.loc (pr 𝔫 v).place g) = S.loc (pr 𝔫 v).place g := S.ext_proj fun u => by
    rw [S.proj_part, ite_eq_left_iff, S.loc_place]; exact fun n => (S.proj_incl_of_ne (mt (m u) n) _).symm
  rw [← this]
  refine eq_of_lc 𝔫 fx pm (χ := χ.comp (S.part V : S.H →* S.H)) (ψ := ψ.comp (S.part V : S.H →* S.H)) (fun _ => sm _) (fun a => ?_) _
  have := h (evU v a)
  rwa [idele_eq, ← part_eq, e] at this

end ArtinAllFields.EF.MC.TupleDescent.LocalCharacterField
