import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.KernelAtQ
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Topology
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.Cx.Lc
open ArtinAllFieldsProofs.ChartPrincipalSeriesMap (pQ adelicPermMatrix weylElementAtPrimes)
open ArtinSoluble.Z.K.Ad (val val_eq)
open WithZero (exp)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {g : ι → Gen K}
variable {R : Type} [CommRing R] {N : ℕ}

variable (p g R) in
abbrev op (a : GA K N) : Module.End R (GA K N ⧸ iwQ p N g →₀ R) := ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) a

theorem op_ext (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsTame (LocalPowerUnitsAt p g j)) {a b : GA K N}
    (h : ∀ j, evG (g j).w a = evG (g j).w b) : op p g R a = op p g R b :=
  LinearMap.ext fun c => Finsupp.mapDomain_injective qsplit_injective (by
    rw [op, op, mapDomain_qsplit_hecke_eq_tensorHecke inj hU, mapDomain_qsplit_hecke_eq_tensorHecke inj hU, show tensorHeckeOperator (p := p) (R := R) (g := g) a = tensorHeckeOperator b by simp only [tensorHeckeOperator, h]])

theorem op_mul (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsDeep R (LocalPowerUnitsAt p g j)) {a b : GA K N}
    (ha : ∀ j, evG (g j).w a ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j)) (hb : ∀ j, evG (g j).w b ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j)) :
    op p g R (a * b) = op p g R b * op p g R a :=
  LinearMap.ext fun c => Finsupp.mapDomain_injective qsplit_injective (by
    have hT := fun j => (hU j).toIsTame
    rw [Module.End.mul_apply, op, op, op, mapDomain_qsplit_hecke_eq_tensorHecke inj hT, mapDomain_qsplit_hecke_eq_tensorHecke inj hT, mapDomain_qsplit_hecke_eq_tensorHecke inj hT, tensorHeckeOperator, tensorHeckeOperator, tensorHeckeOperator, ← Module.End.mul_apply, productTensorOperator_mul]
    congr 2
    funext j
    rw [map_mul, ArtinAllFields.Loc.hecke_mul_of_mem_monomials (hU j) (ha j) (hb j)]; rfl)

theorem mono_diag (t : Fin N → (Af K)ˣ) (j : ι) : evG (g j).w (ArtinAllFields.Cx.diag t) ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j) := by
  rw [localMatrix_diag]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_diag _

theorem op_one : op p g R (1 : GA K N) = 1 := ArtinAllFields.Loc.hecke_eq_one_of_mem (one_mem _)

def torOp (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsDeep R (LocalPowerUnitsAt p g j)) :
    (Fin N → (Af K)ˣ) →* Module.End R (GA K N ⧸ iwQ p N g →₀ R) where
  toFun t := op p g R (ArtinAllFields.Cx.diag t)
  map_one' := by rw [map_one]; exact op_one
  map_mul' s t := by rw [mul_comm s, map_mul, op_mul inj hU (mono_diag t) (mono_diag s)]

theorem localMatrix_adelicPermMatrix (v : Pl K) (σ : Equiv.Perm (Fin N)) : evG v (adelicPermMatrix N σ) = ArtinAllFields.Loc.perm σ⁻¹ := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  change ev v (σ.permMatrix (Af K) i k) = if i = σ⁻¹ k then 1 else 0
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite (ev v), Equiv.eq_symm_apply]

theorem localMatrix_weylElementAtPrimes_of_injective (inj : Function.Injective fun j => (g j).w) (σ : ι → Equiv.Perm (Fin N)) (j : ι) :
    evG (g j).w (weylElementAtPrimes N g σ) = ArtinAllFields.Loc.perm (σ j)⁻¹ := by
  have key : ∀ l : List ι, l.Nodup → evG (g j).w (l.map fun k => part {(g k).w} (adelicPermMatrix N (σ k))).prod =
      if j ∈ l then ArtinAllFields.Loc.perm (σ j)⁻¹ else 1 := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro nd
      rw [List.nodup_cons] at nd
      rw [List.map_cons, List.prod_cons, map_mul, ih nd.2, evalGL_part, localMatrix_adelicPermMatrix]
      by_cases e : j = a
      · subst e; simp [nd.1]
      · rw [if_neg (by simpa using inj.ne e), one_mul]
        simp [e]
  rw [weylElementAtPrimes, key _ (Finset.nodup_toList _), if_pos (by simp)]

theorem exists_zpow {v : Pl K} {x π : (Af K)ˣ} (hx : part {v} x = x) (hπ : part {v} π = π) (eπ : val v π.val = exp (-1)) :
    ∃ n : ℤ, IsSUnit ∅ (x / π ^ n) := by
  have hne : val v x.val ≠ 0 := (x.isUnit.map (val v)).ne_zero
  refine ⟨-WithZero.log (val v x.val), fun w _ => ?_⟩
  have zp : ∀ (w : Pl K) (n : ℤ), val w (π ^ n : (Af K)ˣ).val = val w π.val ^ n := fun w n => by
    have := congrArg Units.val (map_zpow (Units.map (val w).toMonoidHom) π n)
    exact this.trans (Units.val_zpow_eq_zpow_val _ _)
  rcases eq_or_ne w v with rfl | n
  · rw [div_eq_mul_inv, ← zpow_neg, Units.val_mul, map_mul, zp, eπ, neg_neg, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]
    conv_lhs => arg 1; rw [← WithZero.exp_log hne]
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have e1 : val w x.val = 1 := by rw [← hx, valuation_part, if_neg (by simpa using n)]
    have e2 : val w π.val = 1 := by rw [← hπ, valuation_part, if_neg (by simpa using n)]
    rw [div_eq_mul_inv, ← zpow_neg, Units.val_mul, map_mul, zp, e1, e2, one_zpow, one_mul]

theorem localComponent_mem_units {v : Pl K} {x : (Af K)ˣ} (hx : IsSUnit ∅ x) : evU v x ∈ ArtinAllFields.Loc.units (v.adicCompletion K) := by
  rw [ArtinAllFields.Loc.IwahoriGroup₂.mem_units]
  have h1 : val v x.val = 1 := hx v (Set.notMem_empty _)
  rw [val_eq] at h1
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h1.le) (Valued.toNormedField.one_le_norm_iff.2 ?_)
  exact h1.ge

theorem isSUnit_singleIdele {v : Pl K} {u : (v.adicCompletion K)ˣ} (hu : u ∈ ArtinAllFields.Loc.units (v.adicCompletion K)) : IsSUnit ∅ (ui v u) := fun w _ => by
  rw [val_eq, ← val_evalUnits]
  rcases eq_or_ne w v with rfl | n
  · rw [localComponent_singleIdele]
    rw [ArtinAllFields.Loc.IwahoriGroup₂.mem_units] at hu
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hu.le) (Valued.toNormedField.one_le_norm_iff.1 hu.ge)
  · rw [localComponent_singleIdele_of_ne n]; simp

variable {η : ι → Polynomial R} {I : Ideal R}

theorem pow_sub_one_mem (hp : (p : R) ∈ I) {z : R} (hz : z - 1 ∈ I) : ∀ d : ℕ, z ^ p ^ d - 1 ∈ I ^ (d + 1)
  | 0 => by simpa using hz
  | d + 1 => by
    have hd := pow_sub_one_mem hp hz d
    have h1 : z ^ p ^ d - 1 ∈ I := Ideal.pow_le_self (by omega) hd
    have hs : ∑ i ∈ Finset.range p, (z ^ p ^ d) ^ i ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h1 hp ⊢
      rw [map_natCast] at hp
      simp only [map_sub, map_one, sub_eq_zero] at h1
      simp only [map_sum, map_pow] at h1 ⊢
      simp [h1, hp]
    rw [pow_succ p d, pow_mul, ← geom_sum_mul, mul_comm, pow_succ I (d + 1)]
    exact Ideal.mul_mem_mul hd hs

theorem pow_depth_eq_one (h : IsChart p g η I) (j : ι) {u : Rˣ} (hu : (u : R) - 1 ∈ I) : u ^ p ^ depth p (g j).w = 1 := by
  refine Units.ext (sub_eq_zero.1 ?_)
  have := Ideal.pow_le_pow_right (Nat.le_succ _) (pow_sub_one_mem h.p_mem hu (depth p (g j).w))
  rw [h.deep j, Ideal.mem_bot] at this
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact this

theorem norm_eq_one (h : IsChart p g η I) (j : ι) : (Ideal.absNorm (g j).w.asIdeal : R) = 1 := by
  have h0 : (p : R) ^ depth p (g j).w = 0 := by
    have := Ideal.pow_mem_pow h.p_mem (depth p (g j).w)
    rwa [h.deep j, Ideal.mem_bot] at this
  have h1 : 1 ≤ Ideal.absNorm (g j).w.asIdeal := Nat.one_le_iff_ne_zero.2 fun e => (g j).w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  obtain ⟨c, hc⟩ : p ^ depth p (g j).w ∣ Ideal.absNorm (g j).w.asIdeal - 1 :=
    (pow_dvd_pow p (Nat.div_le_self _ _)).trans pow_padicValNat_dvd
  have e : Ideal.absNorm (g j).w.asIdeal = p ^ depth p (g j).w * c + 1 := by omega
  rw [e]; push_cast; rw [h0]; simp

variable [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem tame_of_chart (X : Side p K) (h : IsChart p g η I) (hδ : ∀ i a, (δ i a : R) - 1 ∈ I) : Tame p X g δ where
  inj := h.inj
  notMem j m := (h.valid j).tame (X.nonempty.2.1 m)
  deep j := ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep h j
  chi j t ht := by
    rw [localTorusCharacterAtPrime_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨u, -, e⟩ := ht i
    rw [← e, powMonoidHom_apply, map_pow, map_pow]
    exact pow_depth_eq_one h j (hδ i _)
  eps j x := by
    have hw := (h.valid j).tame
    have hxp : part {(g j).w} (ui (g j).w x) = ui (g j).w x := by rw [← ui_evU_eq_part_singleton, localComponent_singleIdele]
    refine ⟨?_, ?_⟩
    · have : part X.P (ui (g j).w x) = 1 := by
        rw [← hxp, part_part, Set.inter_singleton_eq_empty.2 fun m => hw (X.nonempty.2.1 m), part_empty]
      simp [_root_.ArtinAllFields.Cx.eps, this]
    · have hu0 : part {(g j).w} (unif (g j).w) = unif (g j).w := by rw [unif, part_part, Set.inter_self]
      obtain ⟨n, hn⟩ := exists_zpow hxp hu0 (by rw [valuation_unif, if_pos rfl])
      have htc : NumberField.IsTotallyComplex K := X.totallyComplex
      have e1 : _root_.ArtinAllFields.Cx.eps p X.Pᶜ R (unif (g j).w) = 1 := Units.ext (by
        simpa [norm_eq_one h j] using eps_unif (R := R) (T := X.Pᶜ) hw fun m => hw (X.nonempty.2.1 m))
      have e2 : _root_.ArtinAllFields.Cx.eps p X.Pᶜ R (part (wild p K)ᶜ (ui (g j).w x / unif (g j).w ^ n)) = 1 :=
        eps_unit X.Pᶜ (wild p K) le_rfl fun v _ => hn v (Set.notMem_empty _)
      rw [map_div, map_zpow, ← hxp, ← hu0, part_part, part_part, Set.inter_singleton_of_mem (show (g j).w ∈ (wild p K)ᶜ from hw), hxp, hu0,
        map_div, map_zpow, e1, one_zpow, div_one] at e2
      exact e2

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
