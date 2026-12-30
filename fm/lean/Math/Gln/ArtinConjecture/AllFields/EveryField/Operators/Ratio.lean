import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.EigenfunctionalSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.RatioFormula
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Existence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
open Filter Topology Function ArtinAllFields.Cx ArtinAllFields.Cx.Lc IsLocalRing
open ArtinSoluble (QPlace Place ofAbsGaloisRat toAbsoluteGalois GQ)
open MC (𝕆 Ints)
open scoped MC
open ArtinSoluble.L.Op.Cl (algebraicIdeleCharacter)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {K F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} {B : ArtinSoluble.L.Base p} {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O]

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] {χ : G →* Oˣ}

include hp in
theorem one_of_fin (h : IsOfFinOrder χ) : MC.Val.One χ := fun g => by
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_eq_zero_iff _).2 (ArtinSoluble.PComplete.mem_maximalIdeal p O))
  obtain ⟨e, m, nd, o⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.orderOf_pos.ne' p hp.out.ne_one
  obtain ⟨g, rfl⟩ : ∃ a, a ^ m = g := by
    obtain ⟨f, rfl⟩ := ArtinSoluble.IsFiniteZpModule.exists_zpow g
    obtain ⟨u, e⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 nd))).exists_right_inv
    exact ⟨f (.ofAdd u), by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, e]⟩
  exact (iterateFrobenius (ResidueField O) p e).injective (by simpa [iterateFrobenius_def, o, ← pow_mul, mul_comm] using congrArg (fun χ : G →* Oˣ => residue O (χ g)) (pow_orderOf_eq_one χ))

theorem pow_order (χ : G →* Oˣ) (g) : (χ g).1 ^ orderOf χ = 1 := congrArg (· g |>.1) (pow_orderOf_eq_one χ)
end

theorem approx (fx : ∀ w ∈ S, w.IsFixed) {O' : Type} [CommRing O'] [ArtinSoluble.CA.IsCNL O'] [ArtinSoluble.PComplete p O'] (f : O →+* O') [IsLocalHom f] (θ : MC.𝔸 O S.LevelClassGroup) {χ : S.LevelClassGroup →* O'ˣ}
    (h : MC.Val.One χ) : Approx (lv 𝔫 S) (fun la u => ∃ i : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup, la = (if rc 𝔫 S · / i.2 ∈ i.1 then 1 else 0) ∧ u = (ArtinSoluble.Iwasawa.proj i.1 θ).coeff ↑i.2) f
      (fun a => χ (rc 𝔫 S a)) (MC.evAt χ (MC.measureRingMap f θ)) := fun e => by
  have : IsLocalHom (algebraMap O' (𝕆 O')) := ((local_hom_TFAE (algebraMap O' (𝕆 O'))).out 1 3).2 MC.𝕆.maximalIdeal_eq.ge
  have pm := ArtinSoluble.PComplete.mem_maximalIdeal p (𝕆 O')
  have ct := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (χ := (Units.map (algebraMap O' (𝕆 O')).toMonoidHom).comp χ) pm fun g => Ideal.Quotient.eq.1 (h.map _ g)
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (χ := χ) (ArtinSoluble.PComplete.mem_maximalIdeal p O') (fun g => Ideal.Quotient.eq.1 (h g)) e
  have I : (maximalIdeal O' ^ e).map (algebraMap O' (𝕆 O')) = maximalIdeal _ ^ e := by rw [MC.𝕆.maximalIdeal_eq, Ideal.map_pow]
  have _ := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  refine ⟨S.LevelClassGroup ⧸ U.toSubgroup, ‹_›, fun b => χ b.out, fun b => (if rc 𝔫 S · / b.out ∈ U then 1 else 0), (ArtinSoluble.Iwasawa.proj U θ).coeff,
    fun b => ⟨?_, (U, b.out), rfl, by simp⟩, fun x => ?_, Ideal.Quotient.eq.2 (I.ge (Ideal.Quotient.eq.1 ?_))⟩
  · have c := isClassFn 𝔫 fx U b.out
    exact ⟨c.1.comp (if · then 1 else 0), fun x u => if_congr (c.2 x u).to_iff rfl rfl, fun x u h => if_congr (c.3 x u h).to_iff rfl rfl⟩
  · have k (b : S.LevelClassGroup ⧸ U.toSubgroup) : rc 𝔫 S x / b.out ∈ U ↔ ↑(rc 𝔫 S x) = b := (QuotientGroup.eq_iff_div_mem (N := U.toSubgroup)).symm.trans (by simp)
    simpa [k, apply_ite f, sub_mul, ← Units.val_mul] using Ideal.mul_mem_right (χ (rc 𝔫 S x : S.LevelClassGroup ⧸ U.toSubgroup).out).1 _ (hU _ ((k _).2 rfl))
  rw [MC.evAt, Pt.ofChr_eq_eval _ _ pm ct, ArtinSoluble.Iwasawa.mk_eval _ _ _ _ e U fun g m => I.le (by simpa using Ideal.mem_map_of_mem (algebraMap O' (𝕆 O')) (hU g m)),
    ArtinSoluble.Iwasawa.evalMod, MC.Val.level_eq, MC.Val.rs, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Algebra.smul_def, map_mul, mul_comm]; rfl

theorem det_eq {R C : Type} [CommRing R] [Nontrivial R] [CommRing C] (e : R →+* C) (M : Matrix (Fin n) (Fin n) R) (c : C) :
    (1 - c • M.map e).det = ∑ i ∈ .range (n + 1), e (M.charpolyRev.coeff i) * c ^ i := by
  rw [← Polynomial.eval₂_eq_sum_range' e (by rw [← M.reverse_charpoly]; exact (Polynomial.reverse_natDegree_le _).trans_lt (by simp)), Matrix.charpolyRev,
    ← Polynomial.coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext; simp [mul_comm c]

theorem isCriticalRigidDominant_of_lt {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {𝒱 : ArtinSoluble.L.Loc.Weight (n + 1)} (wt : ∀ i, 𝒱.wt i = n - 2 * i.1) {t : ℤ} (lt : n < t) (s) :
    IsCriticalRigidDominant 𝒱 (fun σ : ArtinSoluble.L.Op.AllEmbeddings 𝒦 => (if ArtinSoluble.L.side σ.2 = s then (20 * (n + 1) ^ 2 + 1 : ℤ) else -1) * t) s := by
  have b i : -n ≤ 𝒱.wt i ∧ 𝒱.wt i ≤ n := by rw [wt]; omega
  have pos : 0 ≤ ((n : ℤ) + 1) ^ 2 * t := mul_nonneg (sq_nonneg _) (by omega)
  refine ⟨fun σ i => ?_, fun σ σ' i i' e => (mul_le_mul_of_nonneg_left (?_ : _ ≤ 2 * t) (by positivity)).trans ?_⟩
  · split_ifs with e <;> simp only [e, iff_true, iff_false, not_le] <;> linarith [b i]
  · split_ifs <;> linarith [b i']
  · rw [if_pos e]; push_cast; linarith [b i]

variable [ι : Ints p O]

def ideleCharacter (χ : S.LevelClassGroup →* Oˣ) : (Af 𝔫.fld)ˣ →* O := (Units.coeHom O).comp (χ.comp (rc 𝔫 S))

theorem valuesAt_of [Fact (7 ≤ p)] [Algebra (Witt p) O] (fx : ∀ w ∈ S, w.IsFixed) {X} {x : ArtinSoluble.MatRep F.G (Fin (n + 1)) O} {θ} {ψ : S.LevelClassGroup →* Oˣ} {a : Pl 𝔫.fld → ℕ → O}
    (det : ∀ v (c : ℂ_[p]), (1 - c • (x (Gal.frob (pr 𝔫 v))).map ι.e).det = ∑ i ∈ .range (n + 1 + 1), ι.e (a v i) * c ^ i) (rg : ∀ v i, ι.e (a v i) ∈ B.ι.range)
    (rg' : ∀ g, ι.e (ψ g) ∈ B.ι.range) (V : Vals (fun (q : {η : S.LevelClassGroup →* Oˣ // IsOfFinOrder η ∧ MC.Tame X ∅ η}) t => B.ι (lval fun v : {v // v ∉ lv 𝔫 S} =>
      invFun B.ι (factor (n + 1) (fun v n => ideleCharacter 𝔫 ψ (unif v) ^ n * a v n) (ideleCharacter 𝔫 q.1) t.2 v))) fun q => MC.evAt (ψ * q.1) θ) : MC.ValuesAt B X S x θ ψ := by
  obtain ⟨l, l0, C, V⟩ := V
  refine ⟨l, l0, fun n ζ => C (n, ζ), fun η fin tame => ?_⟩
  obtain ⟨y, e, V⟩ := V ⟨η, fin, tame⟩
  rw [← e]
  refine ⟨y.2, (eventually_far.1 (V.and (far_char (O := O) (sd 𝔫) le_rfl))).mono fun m h ζ r => ?_⟩
  obtain ⟨⟨ne, eq⟩, ε, hε, eε⟩ := h ζ r
  refine ⟨_ ∘ (primes 𝔫 fx).symm, _, fun c => ⟨ne_zero_of_map (ne c), (primes 𝔫 fx).symm.hasProd_iff.2 (hasProd_inv_lval_of_ne_zero (ne_zero_of_map (ne c)))⟩, fun v => ?_, eq⟩
  obtain ⟨v, rfl⟩ := (primes 𝔫 fx).surjective v
  rw [Function.comp, Equiv.symm_apply_apply]
  refine (invFun_eq (B.ι.range.sum_mem fun i _ => mul_mem (pow_mem ?_ _) (mul_mem (pow_mem (eε _ ▸ hε.range _ _) _) ?_))).trans (.trans ?_ (det v _).symm)
  · exact mem_range_of_pow B.ι fin.orderOf_pos.ne' (show ι.e (η _) ^ _ = B.ι 1 by rw [← map_pow, pow_order, map_one, map_one])
  · simp only [map_mul, map_pow]; exact mul_mem (pow_mem (rg' _) _) (rg _ _)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ideleCharacter, cyclotomicTwistIdele, MonoidHom.comp_apply, eps_eq 𝔫 (rc_unif 𝔫 fx v.2), rc_unif 𝔫 fx v.2, evZ, MonoidHom.mul_apply, Units.val_mul, map_mul, map_pow, Units.coeHom_apply,
    show (primes 𝔫 fx v).1 = pr 𝔫 v from rfl]
  ring

variable {𝔫} {𝔨 : MC.GlobalChoices₂ B} (𝔬 : MC.FieldChoices 𝔨 𝔫) [Algebra ℤ_[p] O] [Algebra (Witt p) O] {Q : F.Lev} {δ : Fin (n + 1) → Q.H →* Oˣ} {x : ArtinSoluble.MatRep F.G (Fin (n + 1)) O} {θ : MC.Sys F O}

set_option maxHeartbeats 800000 in
theorem occurs [Fact (7 ≤ p)] (eig : 𝔬.raw.IsEig δ x θ) (md : MC.Mod (𝔬.X ⊔ Q) S) : letI := 𝔬.alg
    Occurs 𝔬.𝔰 (sd 𝔫) (lv 𝔫 Q) (lv 𝔫 S) (fun i => (δ i).comp (lc 𝔫 Q)) (fun v => (x (Gal.frob (pr 𝔫 v))).charpolyRev.coeff)
      fun la u => ∃ i : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup, la = (if rc 𝔫 S · / i.2 ∈ i.1 then 1 else 0) ∧ u = (ArtinSoluble.Iwasawa.proj i.1 (θ S)).coeff ↑i.2 := by
  let _ := 𝔬.alg
  obtain ⟨d, -, H⟩ := eig
  have le := le_sup_right.trans md.le
  refine occurs_of 𝔬.𝔰 (sd 𝔫) (T := lv 𝔫 Q) (S := lv 𝔫 S) (𝔫.isLev Q 0) (𝔫.lev_mono Q le 0) (fun i : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup => isClassFn 𝔫 md.fixed i.1 i.2) _ d fun j => ?_
  obtain ⟨y, H⟩ := H j
  have nil : IsNilpotent (p : Sh.TruncatedStageRing O j) := ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (ArtinSoluble.PComplete.mem_maximalIdeal p O) _)⟩
  have ne := 𝔬.nonempty_cyc _ nil
  refine ⟨ne.some.1, y, ne.some.2, 𝔬.isGlobal nil ne.some (𝔫.isLev S 0).1 (𝔫.lev_mono _ (le_sup_left.trans md.le) 0), fun w c => ?_⟩
  have := H (w.map fun b => (⟨pr 𝔫 b.1, isFixed_place_pr 𝔫 _, fun m => b.1.2 ((mem_level_iff₂ 𝔫 md.fixed).2 (S.mem_primes.2 (le (Q.mem_primes.1 m))))⟩, b.2))
    (c.map fun c => ⟨S, c.1.1, c.1.2, c.2⟩) (Option.forall_mem_map.2 fun _ _ => md)
  cases c <;> simp only [List.map_map, comp_def, pl_pr_eq_self, MC.FieldChoices.raw, dif_pos ne, Option.map, Option.elim] at this ⊢ <;> exact this

set_option maxHeartbeats 800000 in
theorem hasValues [MC.Fits p O] (eig : 𝔬.raw.IsEig δ x θ) (le : F ≤ K) {d : ℕ} (d0 : d ≠ 0) {χ₀}
    (sides : WildLevelCharacter.HasSides B K (fun b => (if b = 𝔨.s then (20 * (n + 1) ^ 2 + 1 : ℤ) else -1) * d) χ₀) {ψ₀ : F.G →* Oˣ} (has : ∀ S : F.Lev, S.Has ψ₀)
    (eψ : ∀ g, ι.e (ψ₀ g) = algebraMap _ _ (χ₀ (Fld.res le g))) (one : ∀ g, residue O (ψ₀ g) = 1) {e : ℕ} (alg : ∀ w ∈ ArtinSoluble.pPlaces p, ∀ g ∈ w.I ⊓ F.G, ∀ i,
      ((δ i (Q.loc w g)).1 * algebraMap ℤ_[p] O ↑(ArtinSoluble.eps p g ^ ((if w ∈ E.P then 1 else -1) * (2 * i.1 - n) : ℤ))) ^ p ^ e = 1)
    (int : ∀ g i, ∃ a, algebraMap (PadicAlgCl p) _ a = ι.e ((x g).charpolyRev.coeff i)) : MC.HasValues B ψ₀ 𝔬.X.set (𝔬.X ⊔ Q) x θ := fun S md => by
  let _ := 𝔬.alg
  have := Fact.mk B.seven_le
  have : IsWittCompatible p O := ⟨MC.Fits.e_witt⟩
  have fx := md.fixed
  have eι : 𝔨.Q.ι = B.ι := RingHom.ext 𝔨.j_eq
  have rg a : algebraMap (PadicAlgCl p) _ a ∈ B.ι.range := ⟨𝔨.Q.j.symm a, by rw [← 𝔨.j_eq, RingEquiv.apply_symm_apply]; rfl⟩
  have int g i : ι.e ((x g).charpolyRev.coeff i) ∈ B.ι.range := (int g i).elim fun a e => e ▸ rg a
  have wd P : un 𝔫 P ∈ wild (p * 𝔬.𝔰.j) 𝔫.fld ↔ P.char = p ∨ P.char = 𝔨.j := by rw [MayerVietoris₅.wild_mul, 𝔬.j_eq, Set.mem_union, un_mem_wild_iff_char_eq 𝔫 hp.out, un_mem_wild_iff_char_eq 𝔫 𝔨.prime.1]
  have mX {P : QPlace} (h : (P.char = p ∨ P.char = 𝔨.j) ∨ P.char = 𝔨.l) : Place.ofQ p P ∈ 𝔬.X := (𝔬.mem_X _).2 ⟨_, by simpa [or_assoc] using h, char_ofQ P⟩
  have mS {P} h := (un_mem_level_iff 𝔫 fx).2 ((le_sup_left.trans md.le) (@mX P h))
  have hS : 𝔬.𝔰.IsModulus (lv 𝔫 S) := ⟨(𝔫.isLev S 0).1, (un_surjective 𝔫).forall.2 fun P h => mS (.inl ((wd P).1 h)), fun h => by
    obtain ⟨P, e⟩ := QPlace.exists_char_eq 𝔨.prime.2
    have ne := 𝔨.ne
    rcases (wd P).1 (h (mS (.inr e))) with k | k <;> simp [← e, k] at ne⟩
  obtain ⟨𝒱, wt⟩ := ArtinSoluble.L.Loc.Weight.exists_wt n.succ_pos (fun i => n - 2 * i.1) fun a b (h : a.1 < b.1) => by dsimp only; omega
  have lQ := le_sup_right.trans md.le
  obtain ⟨m, m0, V⟩ := (occurs 𝔬 eig md).vals hS (𝔫.isLev Q 0) (𝔫.lev_mono Q lQ 0) (isClassical 𝔫 𝔬.𝔰 (fun w h => fx w (lQ h)) (congrFun wt) alg) fun _ _ _ => eι ▸ int _ _
  refine ⟨m, m0, (eventually_gt_atTop n).mono fun a lt O' _ _ _ ι' f _ he root χ fin => ?_⟩
  rw [eι] at V
  have he' a : ι'.e (f a) = ι.e a := DFunLike.congr_fun he a
  let _ := (f.comp (algebraMap (Witt p) O)).toAlgebra
  have sj : Surjective S.toCl := ArtinSoluble.toCl_surjective _ _
  have o₁ := MC.Val.One.map (χ := S.desc ψ₀) (sj.forall.2 fun g => by rw [S.desc_toCl (has S), one]) f
  have e₁ g : ι'.e ((Units.map f.toMonoidHom).comp (S.desc ψ₀) (S.toCl g)) = algebraMap _ _ (χ₀ (Fld.res le g)) := (he' _).trans (by rw [S.desc_toCl (has S), eψ])
  generalize (Units.map f.toMonoidHom).comp (S.desc ψ₀) = ψ at o₁ e₁
  have o : MC.Val.One (ψ ^ a * χ) := fun g => by simp [o₁ g, one_of_fin fin g]
  have hk (χ : S.LevelClassGroup →* O'ˣ) : IsHeckeCharacterUnramifiedOff (lv 𝔫 S) (ideleCharacter 𝔫 χ) := ⟨by simp [ideleCharacter, rc_princ], by simp +contextual [ideleCharacter, rc_unram 𝔫 fx]⟩
  have ev g : ι'.e ((ψ ^ a * χ) g) = ι'.e (ψ g) ^ a * ι'.e (χ g) := by simp
  have rg' : ∀ g, ι'.e ((ψ ^ a * χ) g) ∈ B.ι.range := sj.forall.2 fun g => by
    rw [ev, e₁]; exact mul_mem (pow_mem (rg _) _) (mem_range_of_pow B.ι fin.orderOf_pos.ne' (show _ = B.ι 1 by rw [← map_pow, pow_order, map_one, map_one]))
  refine valuesAt_of 𝔫 fx (a := fun v i => f ((x (Gal.frob (pr 𝔫 v))).charpolyRev.coeff i)) (fun v => det_eq (ι'.e.comp f) (x _)) (fun _ _ => by rw [he']; exact int _ _) rg'
    (V O' f he root (ideleCharacter 𝔫 (ψ ^ a * χ)) (fun σ => (if ArtinSoluble.L.side σ.2 = 𝔨.s then (20 * (n + 1) ^ 2 + 1 : ℤ) else -1) * (d * a)) ⟨fun _ => o _, ?_⟩ (hk _) ?_ (fun _ _ => rg' _)
      {η : S.LevelClassGroup →* O'ˣ // IsOfFinOrder η ∧ MC.Tame 𝔬.X.set ∅ η} (ideleCharacter 𝔫 ·.1) _ (fun q => ⟨hk _, ⟨_, q.2.1.orderOf_pos.ne', fun _ => pow_order q.1 _⟩, fun u => ?_⟩)
      fun q => approx 𝔫 fx f (θ S) (χ := ψ ^ a * χ * q.1) fun g => by rw [MonoidHom.mul_apply, Units.val_mul, map_mul, o, one_of_fin q.2.1, mul_one])
  · filter_upwards [eventually_eq_algebraicCharacter 𝔫 𝔬.𝔰 fx 𝔬.π_eq le sides (ι'.e.toMonoidHom.comp ((Units.coeHom _).comp ψ)) e₁, rc_pow 𝔫 fx fin.orderOf_pos.ne'] with u h ⟨g, k⟩
    refine (ev (rc 𝔫 S u)).trans ?_
    rw [show ι'.e (ψ (rc 𝔫 S u)) = _ from h, k, map_pow, Units.val_pow_eq_pow_val, pow_order, map_one, mul_one]
    simp only [ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, Units.coe_prod, ArtinSoluble.L.Loc.algHom_apply, zpow_mul, zpow_natCast, Finset.prod_pow]
  · simpa only [𝔬.s_eq, Pi.add_def, Pi.zero_apply, add_zero] using
      isCriticalRigidDominant_of_lt (𝒦 := fun v : B.PrimesAboveP F.K => v.K) (congrFun wt) (t := d * a) (mod_cast lt.trans_le (Nat.le_mul_of_pos_left _ d0.bot_lt)) 𝔨.s
  rw [← Sh.FixedFieldPlaces.prod_part u (hS.1.subset hS.2.le), map_prod]
  refine Finset.prod_eq_one ((un_surjective 𝔫).forall.2 fun P h => ?_)
  rw [Set.Finite.mem_toFinset] at h
  obtain ⟨w, r⟩ := ArtinSoluble.Z.PadicHeckeCharacter.recip_surj (K := 𝔫.fld) (v := P) (evU (un 𝔫 P) u)
  obtain ⟨D, -, r⟩ := of_weil 𝔫 fx (hS.2.le h) r
  exact congrArg Units.val ((congrArg q.1 r).trans (q.2.2.triv _ (mX (.inl ((wd P).1 h))) _ D))

theorem algebraic {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (f : A →+* O) (P : MC.Rep p n A) (g i) :
    ∃ a, algebraMap (PadicAlgCl p) _ a = ι.e (((P.map f).rep F g).charpolyRev.coeff i) := by
  obtain ⟨M, e⟩ : ∃ M : Matrix _ _ A, (P.map f).rep F g = M.map f := by
    rw [MC.Rep.rep, MC.asHom]; split_ifs with h
    exacts [⟨Gal.toMat P.t (P.x g), by rw [h.choose_spec, Gal.map_toMat]; rfl⟩, ⟨1, by simp⟩]
  have : (M.map f).charpolyRev = Polynomial.mapRingHom f M.charpolyRev := by
    rw [Matrix.charpolyRev, Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]; congr 2; exact Matrix.ext (by simp)
  rw [e, this, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact ArtinSoluble.Z.PadicHeckeCharacter.exists_coe ((IsIntegral.of_finite ℤ_[p] (M.charpolyRev.coeff i)).map_of_comp_eq (algebraMap ℤ_[p] (PadicAlgCl p)) (ι.e.comp f)
    (RingHom.ext fun a => (LocallyAlgebraicSpan.embedding_map_padicInt (f.comp (algebraMap ℤ_[p] A)) a).symm))

variable (𝔨 n K) in
theorem _root_.ArtinAllFields.EF.Op.exists_ground [B.Over K.G] (h : ArtinSoluble.IsFixedField K.G) : ∃ 𝔤 : MC.Ground B K, 𝔤.t = 𝔨.s ∧ (∀ w, w ∈ 𝔤.X ↔ ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q) ∧
    ∀ F (h : F ≤ K) (𝔫 : Sh.Num F) (𝔬 : MC.FieldChoices 𝔨 𝔫) (A O : Type) [CommRing A] [ArtinSoluble.CA.IsCNL A] [Algebra ℤ_[p] A] [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O]
      [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [MC.Fits p O] (f : A →+* O) (Q : F.Lev) (P : MC.Rep p n A) (δ : _ → Q.H →* Oˣ) θ, MC.IsTuple Q P →
      (∀ w ∈ ArtinSoluble.pPlaces p, ∀ g ∈ w.D ⊓ F.G, ∀ i, δ i (Q.loc w g) = (P.map f).δ w g i) →
      𝔬.raw.IsEig δ ((P.map f).rep F) θ → MC.HasValues B (𝔤.chr O h) 𝔤.X.set (𝔬.X ⊔ Q) ((P.map f).rep F) θ := by
  obtain ⟨X, mX⟩ : ∃ X : K.Lev, ∀ w, w ∈ X ↔ ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q := ⟨⟨{w | ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q}, ⟨by simp [ArtinSoluble.IsStable],
    ([p, 𝔨.j, 𝔨.l].finite_toSet.image Filter.Germ.const).subset (Set.image_subset_iff.2 fun _ ⟨q, m, e⟩ => ⟨q, m, e.symm⟩)⟩, fun _ m => ⟨p, by simp, m⟩⟩, fun _ => .rfl⟩
  obtain ⟨d, d0, ψ, has, one, sides⟩ := WildLevelCharacter.exists_psi B K fun b => if b = 𝔨.s then (20 * (n + 1) ^ 2 + 1 : ℤ) else -1
  obtain ⟨P, e⟩ := QPlace.exists_char_eq 𝔨.prime.2
  refine ⟨⟨h, 𝔨.s, X, fun w m => ((mX w).1 m).imp fun _ => (·.2), ⟨.ofQ p P, (mX _).2 ⟨_, by simp [e], char_ofQ P⟩,
    fun m => by simpa [← e, ofQ_wild.1 m] using 𝔨.ne⟩, ψ, has, one⟩, rfl, mX, fun F le 𝔫 𝔬 A O _ _ _ _ _ _ _ _ ι _ f Q P δ θ tu nb eig => ?_⟩
  have := tu.finite
  obtain ⟨e, alg⟩ := tu.alg
  simp only [show X.set = 𝔬.X.set from Set.ext fun w => (mX w).trans (𝔬.mem_X w).symm]
  refine hasValues 𝔬 eig le d0 sides (fun S => (MC.Val.has_res (S := Gal.wildLev K) (ψ := (Units.map ι.unr.toMonoidHom).comp ψ) le fun g m => by simp [has g m]).mono S.isLevel.2)
    (fun _ => ι.e_unr _) (fun g => Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ ?_ (ArtinSoluble.PComplete.mem_maximalIdeal p O))) (e := e) (fun w hw g m i => ?_) (algebraic f P)
  · simpa [MC.Ground.chr] using map_dvd ι.unr (one (Fld.res le g))
  · rw [nb w hw g ⟨w.I_le_D m.1, m.2⟩, (padicIntHom_unique (algebraMap ℤ_[p] O)).trans (padicIntHom_unique (f.comp (algebraMap ℤ_[p] A))).symm, ← f.map_one, ← (alg w g m).2 hw i, map_pow, map_mul]; rfl

end ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
