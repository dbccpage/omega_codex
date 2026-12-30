import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.ChartLevel
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace ArtinAllFieldsProofs.DiamondOperatorTwists
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem unitComponent_part_singleton {v w : Pl K} (x : (Af K)ˣ) : Top.PrincipalSeries₂.cu v (part {w} x) = if v = w then Top.PrincipalSeries₂.cu v x else 1 := by
  simpa using Top.PrincipalSeries₂.unitComponent_part (T := {w}) (v := v) x

theorem unit_iff (v : Pl K) (x : (Af K)ˣ) : Top.PrincipalSeries₂.cu v x ∈ Loc.units (v.adicCompletion K) ↔ ArtinSoluble.Z.K.Ad.val v x.val = 1 := by
  rw [Loc.IwahoriCompletions.mem_units, ArtinSoluble.Z.K.Ad.val_eq, Top.PrincipalSeries₂.unitComponent_val₂]
  constructor <;> intro e
  · exact ((Loc.IwahoriCompletions.norm_le_one v).1 e.le).eq_of_not_lt (mt (Loc.IwahoriCompletions.norm_lt_one v).2 e.not_lt)
  · exact ((Loc.IwahoriCompletions.norm_le_one v).2 e.le).eq_of_not_lt (mt (Loc.IwahoriCompletions.norm_lt_one v).1 e.not_lt)

theorem exists_idele (v : Pl K) (u : (v.adicCompletion K)ˣ) : ∃ x : (Af K)ˣ, part {v} x = x ∧ Top.PrincipalSeries₂.cu v x = u := by
  obtain ⟨X, hX⟩ := exists_lift (N := 1) (fun _ : Unit => v) (fun a b _ => Subsingleton.elim a b) fun _ => Loc.diag fun _ => u
  refine ⟨part {v} (Matrix.GeneralLinearGroup.det X), ?_, ?_⟩
  · exact Top.PrincipalSeries₂.unitComponent_ext fun w => by rw [unitComponent_part_singleton, unitComponent_part_singleton]; split_ifs <;> simp_all
  rw [unitComponent_part_singleton, if_pos rfl]
  refine Units.ext (((ArtinSoluble.Z.K.Ad.ev v).map_det X.val).trans ?_)
  have := congrArg (fun y : GL (Fin 1) (v.adicCompletion K) => y.val) (hX ())
  refine (congrArg Matrix.det this).trans ?_
  simp [Loc.ApartmentLocalization.diag_val]

variable (g) in
abbrev localTauUnit (j : ι) : (Fld (wp g) j)ˣ := Top.PrincipalSeries₂.cu (wp g j) (g j).τ

section chart
variable (h : IsChart p g η I)
include h

theorem tau_unit (j : ι) : localTauUnit g j ∈ Loc.units (Fld (wp g) j) :=
  (unit_iff _ _).2 ((h.valid j).τ_unit _ (Set.notMem_empty _))

theorem tau_gen (j : ι) (u : (Fld (wp g) j)ˣ) (hu : u ∈ Loc.units (Fld (wp g) j)) :
    ∃ k : ℤ, ∃ y ∈ Loc.units (Fld (wp g) j), u = localTauUnit g j ^ k * y ^ p := by
  obtain ⟨x, hx, rfl⟩ := exists_idele (wp g j) u
  have sx : IsSUnit ∅ x := fun v _ => (unit_iff v x).1 (by
    rcases eq_or_ne v (wp g j) with rfl | ne
    · exact hu
    · rw [← hx, unitComponent_part_singleton, if_neg ne]; exact one_mem _)
  obtain ⟨k, y, hy⟩ := (h.valid j).τ_gen x sx
  rw [hx] at hy
  have e := congrArg (Top.PrincipalSeries₂.cu (wp g j)) hy
  rw [map_mul, map_pow, map_pow] at e
  refine ⟨k, Top.PrincipalSeries₂.cu (wp g j) y, ?_, by simpa using e⟩
  have : Top.PrincipalSeries₂.cu (wp g j) y ^ p ∈ Loc.units (Fld (wp g) j) := by
    rw [show Top.PrincipalSeries₂.cu (wp g j) y ^ p = (localTauUnit g j ^ k)⁻¹ * Top.PrincipalSeries₂.cu (wp g j) x from eq_inv_mul_of_mul_eq e.symm]
    exact mul_mem (inv_mem (pow_mem (tau_unit h j) k)) hu
  rw [Loc.IwahoriCompletions.mem_units] at this ⊢
  simp only [Units.val_pow_eq_pow_val, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out (p := p.Prime)).ne_zero).1 this

theorem tau_mem_iff (j : ι) (k : ℤ) : localTauUnit g j ^ k ∈ Loc.powUnits (Fld (wp g) j) (ord p g j) ↔ (ord p g j : ℤ) ∣ k :=
  zpow_mem_iff (tau_unit h j) (exists_pow_mul (tau_unit h j) (tau_gen h j) _) (Loc.relIndex_powUnits _ (ord_dvd' j)) k

theorem tau_gen_ord (j : ι) {u : (Fld (wp g) j)ˣ} (hu : u ∈ Loc.units (Fld (wp g) j)) :
    ∃ k < ord p g j, (localTauUnit g j ^ k)⁻¹ * u ∈ Loc.powUnits (Fld (wp g) j) (ord p g j) := by
  obtain ⟨k, y, hy, rfl⟩ := exists_pow_mul (tau_unit h j) (tau_gen h j) (depth p (g j).w) u hu
  have pos : 0 < ord p g j := pow_pos (Fact.out (p := p.Prime)).pos _
  refine ⟨(k % (ord p g j : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos k (by exact_mod_cast pos : (0 : ℤ) < ord p g j)
    omega
  · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast pos.ne'))]
    rw [← mul_assoc, ← zpow_neg, ← zpow_add, show -(k % (ord p g j : ℤ)) + k = k - k % (ord p g j : ℤ) by ring]
    exact mul_mem ((tau_mem_iff h j _).2 Int.dvd_self_sub_emod) (Loc.mem_powUnits.2 ⟨y, hy, rfl⟩)

end chart

variable (g) in
def tt (q : ι × Fin N) : Fin N → (Af K)ˣ := Pi.mulSingle q.2 (g q.1).τ
variable (g) in
def xx (q : ι × Fin N) : Fin N → (Af K)ˣ := Pi.mulSingle q.2 (g q.1).ϖ

theorem cu_mulSingle_apply (h : IsChart p g η I) (q : ι × Fin N) {a : (Af K)ˣ} (ha : part {wp g q.1} a = a) (k : ι) (i : Fin N) :
    Top.PrincipalSeries₂.cu (wp g k) ((Pi.mulSingle q.2 a : Fin N → (Af K)ˣ) i) = if (k, i) = q then Top.PrincipalSeries₂.cu (wp g k) a else 1 := by
  obtain ⟨j, i'⟩ := q
  rcases eq_or_ne i i' with rfl | ne
  · rcases eq_or_ne k j with rfl | ne
    · simp
    · rw [Pi.mulSingle_eq_same, if_neg (by simp [ne]), ← ha, unitComponent_part_singleton, if_neg (fun e => ne (h.inj e))]
  · simp [ne]

variable (g) in
def ta (a : ι × Fin N → ℕ) : Fin N → (Af K)ˣ := ∏ q, tt g q ^ a q

theorem cu_ta_eq_tauL_pow (h : IsChart p g η I) (a : ι × Fin N → ℕ) (k : ι) (i : Fin N) : Top.PrincipalSeries₂.cu (wp g k) (ta g a i) = localTauUnit g k ^ a (k, i) := by
  rw [ta, Finset.prod_apply, map_prod, Finset.prod_eq_single (k, i)]
  · rw [Pi.pow_apply, map_pow, tt, cu_mulSingle_apply h (k, i) (h.valid k).τ_at, if_pos rfl]
  · intro q _ ne
    rw [Pi.pow_apply, map_pow, tt, cu_mulSingle_apply h q (h.valid q.1).τ_at, if_neg ne.symm, one_pow]
  · simp

theorem diag_mem_iff {t : Fin N → (Af K)ˣ} : diag t ∈ ProductLocalLevel (wp g) (lvU p N g) ↔
    ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (t i) ∈ Loc.powUnits (Fld (wp g) j) (ord p g j) := by
  rw [mem_productLocalLevel_iff]
  refine forall_congr' fun j => ?_
  rw [atPlace_diag_eq_localDiag]
  refine ⟨fun hm i => ?_, fun hm => Loc.ApartmentLocalization.diag_mem_iwahori hm (tameU j)⟩
  obtain ⟨u, hu, e⟩ := ((Loc.mem_iwahori_iff₇ (tameU j)).1 hm).2.2 i
  rw [Loc.ApartmentLocalization.diag_val, Matrix.diagonal_apply_eq] at e
  exact (Units.ext e : Top.PrincipalSeries₂.cu (wp g j) (t i) = u) ▸ hu

theorem L_translate {x : GA K N} (hx : ∀ a ∈ ProductLocalLevel (wp g) (lvU p N g), x⁻¹ * a * x ∈ ProductLocalLevel (wp g) (lvU p N g)) (a : GA K N) :
    L p N R g x (Finsupp.single (a : GA K N ⧸ _) 1) = Finsupp.single ((a * x : GA K N) : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1 := by
  have : MulAction.orbit (ProductLocalLevel (wp g) (lvU p N g)) (x : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) = {(x : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g))} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hx _ (inv_mem b.2))
  rw [L, Loc.hecke_single₂, this, finsum_mem_singleton, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem diag_normal {t : Fin N → (Af K)ˣ} (ht : ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (t i) ∈ Loc.units (Fld (wp g) j)) :
    ∀ a ∈ ProductLocalLevel (wp g) (lvU p N g), (diag t)⁻¹ * a * diag t ∈ ProductLocalLevel (wp g) (lvU p N g) := by
  intro a ha
  rw [mem_productLocalLevel_iff] at ha ⊢
  intro j
  have := diag_conj (tameU (p := p) j) (t := fun i => (Top.PrincipalSeries₂.cu (wp g j) (t i))⁻¹) (fun i => inv_mem (ht j i)) (ha j)
  rw [map_mul, map_mul, map_inv, atPlace_diag_eq_localDiag]
  simpa [map_inv, ← Pi.inv_def] using this

variable (N R) in
abbrev Tor : Type := MonoidAlgebra R (Fin N → (Af K)ˣ)

variable (N R g) in
def DD (q : ι × Fin N) : Tor (K := K) N R := MonoidAlgebra.of R _ (tt g q)
variable (N g η) in
def TwistedDiamondValue (q : ι × Fin N) : Tor (K := K) N R := 1 + Polynomial.aeval (MonoidAlgebra.of R _ (xx g q) - 1) (η q.1)
variable (p N g η) in
def cc (q : ι × Fin N) : Tor (K := K) N R := DD N R g q * TwistedDiamondValue N g η q ^ (ord p g q.1 - 1)
variable (p N g η) in
def twNorm : Tor (K := K) N R := ∏ q : ι × Fin N, ∑ k ∈ range (ord p g q.1), cc p N g η q ^ k
variable (p N R g) in
def diamondNorm : Tor (K := K) N R := ∏ q : ι × Fin N, ∑ k ∈ range (ord p g q.1), DD N R g q ^ k

section chart
variable (h : IsChart p g η I)
include h

theorem EE_sub_one_mem_map {M : Ideal R} (le : I ≤ M) (q : ι × Fin N) : TwistedDiamondValue N g η q - 1 ∈ M.map (algebraMap R (Tor (K := K) N R)) := by
  rw [TwistedDiamondValue, add_sub_cancel_left, Polynomial.aeval_eq_sum_range]
  refine sum_mem fun k _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (le (h.coeff _ _)))

theorem twistedDiamondValue_pow_ord (q : ι × Fin N) : TwistedDiamondValue N g η q ^ ord p g q.1 = 1 := by
  have := Top.StageAnnihilator.pow_sub_one_mem (p := p) (M := I.map (algebraMap R (Tor (K := K) N R)))
    (by simpa using Ideal.mem_map_of_mem (algebraMap R (Tor (K := K) N R)) h.p_mem) (EE_sub_one_mem_map h le_rfl q) (depth p (g q.1).w)
  rwa [← Ideal.map_pow, h.deep, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this

theorem alg_diamond_pow_ord (q : ι × Fin N) : alg h (DD N R g q ^ ord p g q.1) = 1 := by
  rw [DD, ← map_pow, alg_of]
  refine Loc.hecke_eq_one_of_mem (diag_mem_iff.2 fun j i => ?_)
  rw [Pi.pow_apply, map_pow, tt, cu_mulSingle_apply h _ (h.valid q.1).τ_at]
  split_ifs with e
  · obtain rfl : q.1 = j := by rw [← e]
    have := (tau_mem_iff h q.1 _).2 (dvd_refl _)
    rwa [zpow_natCast] at this
  · rw [one_pow]; exact one_mem _

theorem alg_twNorm (q : ι × Fin N) : alg h (twNorm p N g η * (DD N R g q - TwistedDiamondValue N g η q)) = 0 := by
  have pos : 0 < ord p g q.1 := pow_pos (Fact.out (p := p.Prime)).pos _
  have ee : DD N R g q - TwistedDiamondValue N g η q = TwistedDiamondValue N g η q * (cc p N g η q - 1) := by
    rw [cc, mul_sub, mul_left_comm, ← pow_succ', Nat.sub_add_cancel pos, twistedDiamondValue_pow_ord h, mul_one, mul_one]
  have c1 : alg h (cc p N g η q ^ ord p g q.1 - 1) = 0 := by
    rw [cc, mul_pow, ← pow_mul, mul_comm (_ - 1), pow_mul, twistedDiamondValue_pow_ord h, one_pow, mul_one, map_sub, alg_diamond_pow_ord h, map_one, sub_self]
  rw [ee, twNorm, ← Finset.mul_prod_erase _ _ (mem_univ q)]
  rw [show ∀ a b e c : Tor (K := K) N R, a * b * (e * (c - 1)) = b * e * ((c - 1) * a) from fun a b e c => by ring, mul_geom_sum,
    map_mul, c1, mul_zero]

theorem twNorm_sub_mem {M : Ideal R} (le : I ≤ M) : twNorm p N g η - diamondNorm p N R g ∈ M.map (algebraMap R (Tor (K := K) N R)) := by
  refine Ideal.Quotient.eq.1 ?_
  rw [twNorm, diamondNorm, map_prod, map_prod]
  refine prod_congr rfl fun q _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [cc, map_pow, map_pow, map_mul, map_pow, show Ideal.Quotient.mk _ (TwistedDiamondValue N g η q) = 1 from (Ideal.Quotient.eq.2 (EE_sub_one_mem_map h le q)).trans (map_one _),
    one_pow, mul_one]

theorem weyl_semiconjBy_diamond (σ : ι → Equiv.Perm (Fin N)) (q : ι × Fin N) :
    SemiconjBy (W p N R g h.inj σ) (alg h (DD N R g q)) (alg h (DD N R g (q.1, σ q.1 q.2))) := by
  rw [DD, DD, alg_of, alg_of]
  refine W_diag h σ fun j i => ?_
  rw [tt, tt, cu_mulSingle_apply h q (h.valid q.1).τ_at, cu_mulSingle_apply h (q.1, σ q.1 q.2) (h.valid q.1).τ_at]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · rw [← e]
  · obtain ⟨a, b⟩ := q
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, (σ j).injective e⟩

theorem weyl_semiconjBy_torusGenerator (σ : ι → Equiv.Perm (Fin N)) (q : ι × Fin N) :
    SemiconjBy (W p N R g h.inj σ) (alg h (MonoidAlgebra.of R _ (xx g q))) (alg h (MonoidAlgebra.of R _ (xx g (q.1, σ q.1 q.2)))) := by
  rw [alg_of, alg_of]
  refine W_diag h σ fun j i => ?_
  rw [xx, xx, cu_mulSingle_apply h q (h.valid q.1).ϖ_at, cu_mulSingle_apply h (q.1, σ q.1 q.2) (h.valid q.1).ϖ_at]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · rw [← e]
  · obtain ⟨a, b⟩ := q
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, (σ j).injective e⟩

theorem weyl_semiconjBy_twistedDiamondValue (σ : ι → Equiv.Perm (Fin N)) (q : ι × Fin N) :
    SemiconjBy (W p N R g h.inj σ) (alg h (TwistedDiamondValue N g η q)) (alg h (TwistedDiamondValue N g η (q.1, σ q.1 q.2))) := by
  simp only [TwistedDiamondValue, map_add, map_one]
  refine (SemiconjBy.one_right _).add_right ?_
  induction η q.1 using Polynomial.induction_on' with
  | add f f' hf hf' => simp only [map_add]; exact hf.add_right hf'
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, map_sub, map_one]
    exact (show SemiconjBy _ (algebraMap R _ r) (algebraMap R _ r) from (Algebra.commutes r _).symm).mul_right
      (((weyl_semiconjBy_torusGenerator h σ q).sub_right (SemiconjBy.one_right _)).pow_right k)

theorem W_twNorm (σ : ι → Equiv.Perm (Fin N)) : Commute (W p N R g h.inj σ) (alg h (twNorm p N g η)) := by
  let F (q : ι × Fin N) : Tor (K := K) N R := ∑ k ∈ range (ord p g q.1), cc p N g η q ^ k
  let π : ι × Fin N ≃ ι × Fin N := ⟨fun q => (q.1, σ q.1 q.2), fun q => (q.1, (σ q.1).symm q.2), fun q => by simp, fun q => by simp⟩
  have hF (q : ι × Fin N) : SemiconjBy (W p N R g h.inj σ) (alg h (F q)) (alg h (F (π q))) := by
    simp only [F, π, Equiv.coe_fn_mk, map_sum]
    induction range (ord p g q.1) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      refine SemiconjBy.add_right ?_ ih
      simp only [cc, map_pow, map_mul]
      exact ((weyl_semiconjBy_diamond h σ q).mul_right ((weyl_semiconjBy_twistedDiamondValue h σ q).pow_right _)).pow_right _
  have (s : Finset (ι × Fin N)) : SemiconjBy (W p N R g h.inj σ) (alg h (∏ q ∈ s, F q)) (alg h (∏ q ∈ s, F (π q))) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, map_mul, map_mul]
      exact (hF a).mul_right ih
  have := this univ
  rw [Equiv.prod_comp π F] at this
  exact this

theorem diamondNorm_apply (f : ChartLevelModule p N R g) (b : GA K N) :
    alg h (diamondNorm p N R g) f (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) = proj p N R g f (b : GA K N ⧸ ChartIntermediateLevel N g) := by
  suffices e : Finsupp.lapply (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) ∘ₗ alg h (diamondNorm p N R g) =
      Finsupp.lapply (b : GA K N ⧸ ChartIntermediateLevel N g) ∘ₗ proj p N R g from LinearMap.congr_fun e f
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H a =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lapply_apply, proj_single]
  have hd : diamondNorm p N R g = ∑ k ∈ Fintype.piFinset fun q : ι × Fin N => range (ord p g q.1), MonoidAlgebra.of R _ (ta g k) := by
    rw [diamondNorm, Finset.prod_univ_sum]
    simp only [DD, ta, map_prod, map_pow]
  have hu (k : ι × Fin N → ℕ) : ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (ta g k i) ∈ Loc.units (Fld (wp g) j) := fun j i => by
    rw [cu_ta_eq_tauL_pow h]; exact pow_mem (tau_unit h j) _
  simp only [hd, map_sum, LinearMap.sum_apply, Finsupp.finset_sum_apply, alg_of, L_translate (diag_normal (hu _)), Finsupp.single_apply]
  by_cases hab : (a : GA K N ⧸ ChartIntermediateLevel N g) = b
  · rw [if_pos hab]
    have m := (mem_productLocalLevel_iff (wp g) (lvT N g)).1 (QuotientGroup.eq.1 hab)
    choose t ht hb using fun j => exists_diag_mul (tameU (p := p) j) (isTame_localUnits j) (m j)
    choose k hk1 hk2 using fun q : ι × Fin N => tau_gen_ord h q.1 (ht q.1 q.2)
    have mem : (diag (ta g k))⁻¹ * (a⁻¹ * b) ∈ ProductLocalLevel (wp g) (lvU p N g) := by
      refine (mem_productLocalLevel_iff (wp g) (lvU p N g)).2 fun j => ?_
      rw [map_mul, map_inv, atPlace_diag_eq_localDiag]
      have e : (Loc.diag fun i => Top.PrincipalSeries₂.cu (wp g j) (ta g k i))⁻¹ = Loc.diag (fun i => (localTauUnit g j ^ k (j, i))⁻¹ * t j i) * (Loc.diag (t j))⁻¹ := by
        rw [← map_inv, ← map_inv, ← map_mul]
        congr 1; funext i
        simp [cu_ta_eq_tauL_pow h]
      rw [e, mul_assoc]
      exact mul_mem (Loc.ApartmentLocalization.diag_mem_iwahori (fun i => hk2 (j, i)) (tameU j)) (hb j)
    rw [Finset.sum_eq_single k]
    · exact if_pos (QuotientGroup.eq.2 (by simpa [mul_assoc] using mem))
    · intro k' hk' ne
      refine if_neg fun e => ne (funext fun q => ?_)
      have e' : diag ((ta g k)⁻¹ * ta g k') ∈ ProductLocalLevel (wp g) (lvU p N g) := by
        have := mul_mem mem (inv_mem (QuotientGroup.eq.1 e))
        simpa [mul_assoc, map_mul, map_inv] using this
      have e'' := diag_mem_iff.1 e' q.1 q.2
      rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, cu_ta_eq_tauL_pow h, cu_ta_eq_tauL_pow h, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
        tau_mem_iff h] at e''
      have h1 : k' q < ord p g q.1 := mem_range.1 (Fintype.mem_piFinset.1 hk' q)
      have h2 : k q < ord p g q.1 := hk1 q
      simp only [Prod.mk.eta] at e''
      have := Int.eq_zero_of_abs_lt_dvd e'' (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · intro hk
      exact (hk (Fintype.mem_piFinset.2 fun q => mem_range.2 (hk1 q))).elim
  · rw [if_neg hab]
    refine sum_eq_zero fun k _ => if_neg fun e => hab ?_
    have le : diag (ta g k) ∈ ChartIntermediateLevel N g := (mem_productLocalLevel_iff (wp g) (lvT N g)).2 fun j => by
      rw [atPlace_diag_eq_localDiag]; exact Loc.ApartmentLocalization.diag_mem_iwahori (hu k j) (isTame_localUnits j)
    refine QuotientGroup.eq.2 ?_
    have := mul_mem le (le_chartIntermediateLevel (QuotientGroup.eq.1 e))
    simpa [mul_assoc] using this

end chart
end ArtinAllFieldsProofs.DiamondOperatorTwists
