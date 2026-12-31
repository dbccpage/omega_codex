import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.CentreAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.ComplexChoices
open Gal LocusDeterminant IsLocalRing
open scoped ArtinAllFields.EF.RankInduction₂.Fr
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {b : ℕ} {S : D.K.Lev} (𝔱 : ComplexChoices W D) (u : 𝔱.V.ι)

structure IsChi (χ : Dec (𝔱.V.idx u).1.1 → Ser (OO W) Unit) : Prop where
  chr : IsChar χ
  eq : ∀ (S : D.K.Lev) (g : Dec (𝔱.V.idx u).1.1) a, S.loc (𝔱.V.idx u).1.1.place g.1 = 𝔱.𝔫.toH S a →
    letI := (Polynomial.eval₂RingHom ((algebraMap _ (Ser (OO W) Unit)).comp (((Pat.ultraLimitHom W).comp (Pi.constRingHom _ _)).comp (𝔱.j u))) (Ser.X _ ())).toAlgebra
    χ g = An.characterPow (𝔱.V.s u) (Ser (OO W) Unit) (𝔱.V.π u a.val)

local instance isCNL_ser_unit₂ : ArtinSoluble.CA.IsCNL (Ser (OO W) Unit) := Rep.isCompleteNoetherianLocal_series_of_finite ..
theorem p_mem_line : (p : Ser (OO W) Unit) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
local instance pComplete_line : ArtinSoluble.PComplete p (Ser (OO W) Unit) := .of_mem _ p_mem_line

variable (S) in
theorem exists_isChi : ∃ χ ∈ small (Ser (OO W) Unit) (𝔱.V.idx u).1.1.H, (𝔱.IsChi u fun g => χ (ab _ g)) ∧ (∀ h, Ser.const (OO W) (χ h).1 = 1) ∧
    ∀ a, χ (S.proj (pr S (𝔱.V.idx u).1) (𝔱.𝔫.toH S a)) =
      𝔱.V.wp 𝔱.𝔫.X u ((algebraMap _ (Ser (OO W) Unit)).comp ((Fr.const W).comp (𝔱.j u))) (Ser.X _ ()) a := by
  obtain ⟨χ, sm, e⟩ := exists_chi S 𝔱.V u ((algebraMap _ (Ser (OO W) Unit)).comp ((Fr.const W).comp (𝔱.j u))) (Ser.X _ ())
  have z : ∀ h, Ser.const (OO W) (χ h).1 = 1 := by
    refine small_ext 𝔱.𝔫 (v := pr S (𝔱.V.idx u).1) (𝔱.V.idx u).1.2 (IsScal.p_mem (O := OO W)) ((Ser.const (OO W)).toMonoidHom.comp ((Units.coeHom _).comp χ)) 1
      (fun h => by simpa using Ser.mem_max_iff.1 (mem_small.1 sm h)) (by simp) fun a => ?_
    have := map_dvd (Ser.const (OO W)) (e a ▸ 𝔱.V.dvd_wp 𝔱.𝔫.X u ((algebraMap _ (Ser (OO W) Unit)).comp ((Fr.const W).comp (𝔱.j u))) (Ser.X _ ()) a)
    rwa [map_mul, SerAux.const_X, mul_zero, zero_dvd_iff, map_sub, sub_eq_zero, map_one] at this
  refine ⟨χ, sm, ⟨⟨by simp, (isCont p_mem_line ((Units.coeHom _).comp χ) (mem_small.1 sm)).comp (map_continuous (ab _)), fun g t => ?_⟩, fun T g a k => ?_⟩, z, e⟩
  · obtain ⟨k, pos, o⟩ := (χ.isOfFinOrder (cl_eq g ▸ t.2)).exists_pow_eq_one
    have : IsDomain (Ser (OO W) Unit) := have : IsDomain (MvPowerSeries Unit (OO W)) := NoZeroDivisors.to_isDomain _
      (Ser.exists_equiv (O := OO W) (σ := Unit)).choose.toMulEquiv.isDomain
    have e := geom_sum_mul (χ (ab _ g)).1 k
    rw [← Units.val_pow_eq_pow_val, o, Units.val_one, sub_self, mul_eq_zero, sub_eq_zero] at e
    exact e.resolve_left fun e => by simpa [z, pos.ne'] using congrArg (Ser.const (OO W)) e
  · have := congrArg Units.val (e a)
    rwa [← loc_eq_toH_of_mem _ (T.mem_primes.1 (wild_mem T _)) k, loc_eq, S.proj_incl (v := pr S (𝔱.V.idx u).1), An.Places.val_wp] at this

variable {𝔱 u} in
theorem IsChi.unique {χ χ'} (h : 𝔱.IsChi u χ) (h' : 𝔱.IsChi u χ') (g) : χ g = χ' g :=
  (dense_weil 𝔱.𝔫 (pr (wildLev _) (𝔱.V.idx u).1) (𝔱.V.idx u).1.2).induction (fun g ⟨a, e⟩ => (h.eq _ g a e).trans (h'.eq _ g a e).symm) (h.chr.cont.isClosed_eq h'.chr.cont) g

theorem existsUnique_chi : ∃! χ, 𝔱.IsChi u χ := let ⟨_, _, h, _⟩ := 𝔱.exists_isChi (wildLev _) u; ⟨_, h, fun _ k => funext (k.unique h)⟩

variable {𝔱 u} in
theorem IsChi.const {χ} (h : 𝔱.IsChi u χ) (g) : Ser.const (OO W) (χ g) = 1 := let ⟨_, _, k, z, _⟩ := 𝔱.exists_isChi (wildLev _) u; h.unique k g ▸ z _

theorem exists_line (𝔣 : Frame W n S) : ∃ κ : Ser (OO W) Unit →+* OO 𝔣.Λ, κ (Ser.X _ ()) = Fr.const _ (.X 𝔣.w) ∧
    (∀ c, κ (algebraMap _ _ (Fr.const W c)) = Fr.const _ (algebraMap W _ c)) ∧ ∀ r, 𝔣.ι (κ r) = Ser.ev _ (fun _ => (uT (OO W) D.K n).w) r := by
  obtain ⟨κ, x, c⟩ : ∃ κ : Ser (OO W) Unit →+* OO 𝔣.Λ, κ (Ser.X _ ()) = Fr.const _ (.X 𝔣.w) ∧
      ∀ c, κ (algebraMap _ _ (Pat.ultraLimitHom W c)) = Pat.ultraLimitHom _ (MvPowerSeries.C ∘ c) := by
    obtain ⟨e, c, x⟩ := Fr.exists_ser W (Fin 𝔣.r)
    exact ⟨e.symm.toRingHom.comp (Ser.ev (OO W) fun _ : Unit => Ser.X (OO W) 𝔣.w).toRingHom,
      e.symm_apply_eq.2 ((Ser.ev_X (fun _ => Ser.X_mem _) _).trans (x _).symm), fun _ => e.symm_apply_eq.2 ((AlgHom.commutes ..).trans (c _).symm)⟩
  let f : Ser (OO W) Unit →ₐ[OO W] 𝕋 (OO W) D.K n := ⟨𝔣.ι.comp κ, fun r => by
    obtain ⟨r, rfl⟩ : ∃ a, Pat.ultraLimitHom W a = r := by apply Sh.Tot.ultralimit_surjective
    exact (congrArg 𝔣.ι (c r)).trans (𝔣.scalar r)⟩
  exact ⟨κ, x, fun _ => c _, AlgHom.congr_fun (Ser.hom_ext f _ fun _ =>
    ((congrArg 𝔣.ι x).trans ((𝔣.ι_X _).trans (congrArg _ 𝔣.var_w))).trans (Ser.ev_X (a := fun _ => (uT (OO W) D.K n).w) (fun _ => Ser.X_mem _) _).symm)⟩

variable {𝔱 u} (n S) in
theorem IsChi.ofΛ {χ} (h : 𝔱.IsChi u χ) (g) : (𝔱.fr n S).ofΛ (𝔱.chiΛ n S u (ab _ g)) = Ser.ev _ (fun _ => (uT (OO W) _ n).w) (χ g) := by
  obtain ⟨ψ, sm, k, -, e⟩ := 𝔱.exists_isChi S u
  obtain ⟨κ, x, c, i⟩ := exists_line (𝔱.fr n S)
  obtain ⟨sm', e'⟩ := 𝔱.chiΛ_spec n S u
  rw [h.unique k, ← i]
  refine congrArg (𝔱.fr n S).ι (small_ext 𝔱.𝔫 (v := pr S (𝔱.V.idx u).1) (𝔱.V.idx u).1.2 ?_
    ((Fr.const _).toMonoidHom.comp ((Units.coeHom _).comp (𝔱.chiΛ n S u))) (κ.toMonoidHom.comp ((Units.coeHom _).comp ψ)) (fun h => ?_) (fun h u => ?_) (fun a => ?_) _)
  · simpa using map_nonunit (Fr.const (𝔱.fr n S).Λ) _ (LocusDeterminant.p_mem _)
  · simpa using map_nonunit (Fr.const (𝔱.fr n S).Λ) _ (mem_small.1 sm' h)
  · exact mem_small.1 sm h (.of_map (Ser.ev (OO W) fun _ : Unit => (uT (OO W) D.K n).w) _ (by simpa [i] using u.map (𝔱.fr n S).ι))
  · have : ArtinSoluble.PComplete p (OO (𝔱.fr n S).Λ) := .of_mem (maximalIdeal _) (by simpa using map_nonunit (Fr.const (𝔱.fr n S).Λ) _ (LocusDeterminant.p_mem _))
    change Fr.const _ (𝔱.chiΛ n S u _).1 = κ (ψ _).1
    rw [e, e', An.Places.map_wp, An.Places.map_wp, x]
    exact congrArg (fun j => (𝔱.V.wp 𝔱.𝔫.X u j _ a).1) (RingHom.ext fun _ => (c _).symm)

theorem _root_.ArtinAllFields.EF.RankInduction₂.LocusDeterminant.eq_of_pow {R : Type} [CommRing R] [IsLocalRing R] (f : ℤ_[p] →+* R) (hp : IsUnit (p : R)) {M : ℕ} (ne : M ≠ 0) {x y : R}
    (e : x ^ M = y ^ M) (u : IsUnit y) (r : residue R x = residue R y) : x = y := by
  have m : IsUnit (M : R) := by
    rw [← map_natCast f, PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map f).mul (hp.pow _)
  have := geom_sum₂_mul x y M
  rwa [e, sub_self, IsUnit.mul_right_eq_zero, sub_eq_zero] at this
  simpa only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, map_pow, r, geom_sum₂_self, map_natCast] using m.mul (u.pow (M - 1))

section
variable {O R : Type} [CommRing O] [IsScal p O] [CommRing R]

theorem _root_.ArtinAllFields.EF.RankInduction₂.LocusDeterminant.map_line {σ τ : Type} (f : Ser O σ →ₐ[O] Ser O τ) {w} (m : w ∈ maximalIdeal _) (r : Ser O Unit) :
    f (Ser.ev O (fun _ => w) r) = Ser.ev O (fun _ => f w) r :=
  AlgHom.congr_fun (Ser.hom_ext (f.comp (Ser.ev O fun _ => w)) _ fun _ => by
    rw [AlgHom.comp_apply, Ser.ev_X fun _ => m, Ser.ev_X fun _ u => m (.of_map f _ u)]) r

theorem _root_.ArtinAllFields.EF.RankInduction₂.LocusDeterminant.data_det (f : 𝒰 O D.K n →+* R) (k : sols O n S ≤ RingHom.ker f) {v : WildPrime D.K} {g : Dec v.1} {q} (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) (r : Ser O Unit) :
    f (data O _ n ((-1) ^ (n + 1) * (uT O _ n).rev q (n + 1) - Ser.ev O (fun _ => (uT O _ n).w) r * ∏ i, (uT O _ n).δ v g i)) =
      (toMat (f ∘ (uS O D.K n).t) (((uS O _ n).c v g).y.map f)).det - f (Ser.ev O (fun _ => (uS O _ n).w) r) * ∏ i, f ((uS O _ n).δ v g i) := by
  have w : data O D.K n (uT O _ n).w = (uS O _ n).w := congrArg (·.w) (map_data (O := O) (F := D.K) (n := n))
  have d (i) : data O D.K n ((uT O _ n).δ v g i) = (uS O _ n).δ v g i := congrArg (·.δ v g i) (map_data (O := O) (F := D.K) (n := n))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_prod, data_rev e f k, d, map_line (data O D.K n) (w := (uT O _ n).w) (Ser.X_mem _), w]

theorem _root_.ArtinAllFields.EF.RankInduction₂.LocusDeterminant.det_locus {𝔠 : Cond D.K} (f : 𝒰 O D.K n →+* R) (k : 𝔠.all O n S ≤ RingHom.ker f) {v : WildPrime D.K} {g : Dec v.1} {q}
    (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) {r : Ser O Unit} (c : Ser.const O r = 1) :
    f (data O _ n ((-1) ^ (n + 1) * (uT O _ n).rev q (n + 1) - Ser.ev O (fun _ => (uT O _ n).w) r * ∏ i, (uT O _ n).δ v g i)) = 0 := by
  have z {r} (h : 𝔠.Eqn O (uS O D.K n).toLoc r) : r ∈ RingHom.ker f := k (Ideal.mem_sup_right (Ideal.subset_span h))
  have := Ser.sub_mem (Ser.ev O fun _ : Unit => (uS O D.K n).w) ((Algebra.ofId _ _).comp (Ser.const O)) (I := RingHom.ker f) (fun _ => by
    rw [Ser.ev_X fun _ => by exact Ser.X_mem _, AlgHom.comp_apply, SerAux.const_X, map_zero, sub_zero]; exact z .w) r
  rw [RingHom.sub_mem_ker_iff, AlgHom.comp_apply, c, map_one, map_one] at this
  rw [data_det f (le_sup_left.trans k) e, this, one_mul, sub_eq_zero, FlaggedLoci.det_tri _ (u := up v.1) (by exact fun i j o => z (.tri v g i j o))]
  exact Fintype.prod_congr _ _ fun i => (RingHom.sub_mem_ker_iff f).1 (z (.chr v g i))

theorem _root_.ArtinAllFields.EF.RankInduction₂.LocusDeterminant.block_det (hb : b + 2 * D.b ≤ n) (f : 𝒰 O D.K n →+* R) (k : blockTriangularIdeal O D n b S ≤ RingHom.ker f) {v : DistinguishedWildPrimes D} {g : Dec v.1.1} {q}
    (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) {r : Ser O Unit}
    (h : f (data O _ n ((-1) ^ (n + 1) * (uT O _ n).rev q (n + 1) - Ser.ev O (fun _ => (uT O _ n).w) r * ∏ i, (uT O D.K n).δ v.1 g i)) = 0) :
    f (blockMap O D n b (((uB O D).c v g).det - Ser.ev O (fun _ => (uB O D).w) r * ∏ i, (uB O D).δ v g i)) = 0 := by
  rw [data_det f (le_sup_left.trans k) e, sub_eq_zero] at h
  have a := det_mul_prod_eq_block_det_mul_prod hb (uS O D.K n).toLoc f (fun _ h => k (Ideal.mem_sup_right (Ideal.subset_span h))) v g
  have u : IsUnit (∏ i, f ((uS O D.K n).δ v.1 g i)) := IsUnit.prod_univ_iff.2 fun i => .map f <| not_not.1 fun m : 1 + Ser.X O _ ∈ maximalIdeal _ =>
    (Ideal.add_mem_iff_left _ (Ser.X_mem _)).1 m isUnit_one
  have w : blockMap O D n b (uB O D).w = (uS O _ n).w := congrArg (·.w) (map_blockMap (O := O) hb)
  rw [h, mul_right_comm, u.mul_left_inj, ← map_blockMap hb] at a
  simp only [map_sub, map_mul, map_prod, map_line (blockMap O D n b) (w := (uB O D).w) (Ser.X_mem _), w, sub_eq_zero, AlgHom.map_det]
  exact a.symm
end

variable {𝔱 u} {χ : Dec (𝔱.V.idx u).1.1 → Ser (OO W) Unit} (h : 𝔱.IsChi u χ) {𝔶 : Ideal (𝒰 (OO W) D.K n)} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S)
  (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n) (g : Dec (𝔱.V.idx u).1.1) {m : ℕ}
include h y hS U hb

theorem IsChi.det_family {q : TamePrime D.K} (hq : q.1 ∉ S.primes) (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) :
    (-1) ^ (n + 1) * (uT (OO W) _ n).rev q (n + 1) - Ser.ev _ (fun _ => (uT (OO W) _ n).w) (χ (cond (𝔱.V.s u) g g⁻¹)) * ∏ i, (uT (OO W) _ n).δ _ g i ∈
      𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m := by
  simp only [family, Ideal.mem_iInf]
  rintro R _ _ f ⟨-, k, val, H, -⟩ - J -
  have dp := Setting.Cls.Level.isDeep ⟨S, hS⟩
  have at_ := U.at_of_std (𝔠 := blk D b) ⟨fun _ _ _ => rfl, nofun⟩
  have hp : IsUnit (p : R) := not_not.1 fun a => (U.p_mem at_).1 (by simpa using J.le (show (p : 𝕋 _ _ n) ∈ (maximalIdeal R).comap f by simpa using a))
  obtain ⟨c, C⟩ := 𝔱.centre_crit dp hb k
  have pw := eq_of_pow ((f.comp (𝔱.fr n S).ofΛ).comp (algebraMap _ _)) hp 𝔱.𝔫.clNo_ne
    (H.centre_wild dp C (by simpa using hp.pow c) hq (𝔱.small_centre n S) e) (((Units.isUnit _).map _).map _)
  have d (i) : f ((𝔱.fr n S).ofΛ ((𝔱.fr n S).y.δ i (S.loc (𝔱.V.idx u).1.1.place g.1))) = f ((uT _ _ n).δ _ g i) :=
    (RingHom.sub_mem_ker_iff f).1 (k (Ideal.mem_sup_left ((𝔱.fr n S).δ _ g i)))
  simp only [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Units.val_mul, Units.coe_prod, (𝔱.fr n S).ofΛ.map_mul, f.map_mul, map_prod, d, chiAll_loc, h.ofΛ] at pw
  suffices a : (-1) ^ (n + 1) * (uT (OO W) _ n).rev q (n + 1) - Ser.ev _ (fun _ => (uT (OO W) _ n).w) (χ (cond (𝔱.V.s u) g g⁻¹)) * ∏ i, (uT (OO W) _ n).δ _ g i ∈
      hecke ((blk D b).locus 𝔶 S) by
    rw [← J] at a
    simp only [RingHom.mem_ker, Ideal.mem_comap, map_sub, map_mul, map_pow, map_neg, map_one, map_prod] at a ⊢
    exact sub_eq_zero.2 (pw (Ideal.Quotient.eq.2 a))
  exact Ideal.Quotient.eq_zero_iff_mem.1 (det_locus (Ideal.Quotient.mk _) ((U.nice at_).ge.trans Ideal.mk_ker.ge) e (h.const _)) |> Ideal.mem_comap.2

theorem IsChi.det_local {V} (hV : IsLocal V (ordinaryBlockComponent (OO W) D)) (H : Into (𝔱.family n b S (hecke ((blk D b).locus 𝔶 S))) V 𝔶 b S m) :
    ((uB (OO W) D).c (𝔱.V.idx u) g).det - Ser.ev _ (fun _ => (uB (OO W) D).w) (χ (cond (𝔱.V.s u) g g⁻¹)) * ∏ i, (uB (OO W) D).δ (𝔱.V.idx u) g i ∈ V m := by
  obtain ⟨q, hq, e⟩ := exists_mark S g.1 S.primes
  have r := hV.ribbon U hb
  have l : _ ≤ galois V 𝔶 b S m := le_sat r.prime
  rw [← show blockMap (OO W) D n b (uB _ D).w = (uS _ _ n).w from congrArg (·.w) (map_blockMap (O := OO W) hb)] at r
  rw [← hV.toIsRibbon.comap_eq r (U.comap_blockMap hb ⟨fun _ _ _ => rfl, nofun⟩ id nofun) (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l)) le_rfl,
    Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact block_det hb _ ((le_sup_left.trans l).trans Ideal.mk_ker.ge) (v := 𝔱.V.idx u) e (Ideal.Quotient.eq_zero_iff_mem.2 (H (h.det_family y hS U hb g hq e)))

end ArtinAllFields.EF.RankInduction₂.ComplexChoices
