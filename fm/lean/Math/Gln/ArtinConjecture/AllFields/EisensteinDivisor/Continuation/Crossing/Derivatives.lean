import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Derivations
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']
  (σ : Spot Th S j) {v : S.primes} {i : Fin (n + 2)}
open Sheet (rat)

variable (v i) in
def gap (g : F.G) : σ.Λ := σ.π (σ.u i (S.loc v.1.place g) - σ.u j.succ (S.loc v.1.place g))

theorem gap_eq (g) : gap σ v i g = σ.π (σ.δ.chr (S.emb i (S.loc v.1.place g))) - σ.π (σ.δ.chr (S.emb j.succ (S.loc v.1.place g))) := by simp [gap, Spot.u]

theorem der_gap (lt : i < j.succ) {g} (hg : g ∈ Dec v.1) (a : S.U₀) :
    (S.kummerClass a g = 0 → (p : σ.Λ) ∣ σ.eis.der a (gap σ v i g)) ∧ (S.kummerClass a g = 1 → IsUnit (σ.eis.der a (gap σ v i g))) := by
  have e := S.artin_loc (S.mem_primes.1 v.2) g hg
  have d := dvd_sub (σ.der_eq a i _ g e) (σ.der_eq a j.succ _ g e)
  rw [if_neg lt.not_ge, if_pos le_rfl, add_zero, ← sub_sub, ← map_sub, ← gap_eq] at d
  refine ⟨fun h => by simpa [h] using d, fun h => not_not.1 fun (n : _ ∈ maximalIdeal σ.Λ) => ?_⟩
  rw [h, ZMod.val_one, Nat.cast_one, one_mul] at d
  have := IsLocalHom.of_surjective _ σ.onto
  exact (Submodule.sub_mem_iff_right _ n).1 (Ideal.mem_of_dvd _ d (map_natCast σ.π p ▸ map_nonunit σ.π _ (PlainPoints.p_mem σ))) ((Units.isUnit _).map σ.π)

theorem coll_eq (deep : Deep v.1) : (σ.coll v i).map σ.π = .span {gap σ v i (frob v.1), gap σ v i (tau v.1)} :=
  le_antisymm (Ideal.map_le_iff_le_comap.2 (ContinuationLifting.coll_le_of_deep deep (Ideal.subset_span (.inr rfl)) (Ideal.subset_span (.inl rfl))))
    (Ideal.span_le.2 (Set.pair_subset (Ideal.mem_map_of_mem _ (ContinuationLifting.coll_le.1 le_rfl _ (frob_mem _)))
      (Ideal.mem_map_of_mem _ (ContinuationLifting.coll_le.1 le_rfl _ (tau_mem deep.not_wild)))))

theorem up_deep (deep : Deep v.1) : up v.1 = false := by
  rw [← F.prime_place v.1, ← Bool.not_eq_true, Mx.up_prime]; exact fun h => deep.not_wild (E.P_subset h)

theorem selIdeal_le [PComplete p A] [IsDomain R] {ρ : MatRep F.G (Fin m) A} (hρ : ρ.IsRep A S.set) (deep : Deep v.1) (f : A →+* R) {e} (ne : e ≠ 0)
    (h : ∀ g ∈ ({tau v.1, frob v.1} : Set _), ρ.map f g *ᵥ e = e) : ρ.selmerDetIdeal A S.set (S.set \ E.P) ≤ RingHom.ker f := by
  let _ := f.toAlgebra
  obtain ⟨k, B, u, P, eq⟩ := exists_selmerMatrix hρ
  obtain ⟨u, s, H⟩ := exists_arrowsBy hρ P
  obtain ⟨x, ⟨z, -, hs⟩, -⟩ := (H R).2 0 (Pi.single v.1 e) ⟨zero_mem _, fun w _ _ g hg => by
    obtain rfl | n := eq_or_ne w v.1
    · rw [Pi.single_eq_same]
      exact (((hρ.base R).cobd e).eq_on_D (K := F.K) ((ρ.base R).cocycles A S.set).zero_mem deep.marked.toIsOver
        (sub_eq_zero.2 (h _ (.inl rfl))) (sub_eq_zero.2 (h _ (.inr rfl))) hg).symm
    · simp [n]⟩
  obtain ⟨w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_locDeg F false).trans_ne
    (right_ne_zero_of_mul (index_eq F ▸ Subgroup.FiniteIndex.index_ne_zero)))
  rw [Finset.mem_filter, mem_wildLev] at hw
  rw [eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, f.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨x.1, fun o => ne (funext fun i => ?_), z⟩
  have : 0 = x.2 i := by simpa [o, mvec, show w ≠ v from fun e => deep.not_wild (e ▸ hw.1)] using congrFun (hs w (hw.1.mem S) hw.2) i
  simpa [o, mvec, ← this] using congrFun (hs v v.2 (up_deep deep)) i

theorem toMat_chart (t η) (y : Mat m R) : toMat t (1 + orderPolyShift t η y) = 1 + ∑ a, η a • (toMat t y - 1) ^ a.1 := by
  have e (y) : toMatLin t y = toMat t y := rfl
  have pow (k : ℕ) : toMat t (opow t (y - 1) k) = (toMat t y - 1) ^ k := by
    induction k with
    | zero => exact toMat_one t
    | succ k ih => rw [show opow t (y - 1) (k + 1) = triangularAlgebraMul t (opow t (y - 1) k) (y - 1) from pow_succ (Ot.of t (y - 1)) k,
      toMat_orderMul, ih, ← e (_ - _), map_sub, e, e, toMat_one, pow_succ]
  rw [← e, orderPolyShift, map_add, map_sum]; simp only [map_smul]; simp only [e, pow, toMat_one]

theorem exists_eigen [IsDomain R] {P : GPt F m A} (h : IsLocPt b S P) (std : b.ψ = 0) {f : A →+* R} {δ} (c : (P.map f).HasChars b S δ) (deep : Deep v.1) (i) :
    ∃ e ≠ 0, ∀ g ∈ ({tau v.1, frob v.1} : Set _), (P.map f).mat g *ᵥ e = (δ (S.emb i (S.loc v.1.place g))).1 • e := by
  have one : b.deg v = 1 := by simp [Frame.deg, std]
  set r := (δ (S.emb i (S.loc v.1.place (frob v.1)))).1
  set X := (P.map f).mat (frob v.1)
  have : X.charpoly.eval r = 0 := by rw [c.roots v v.2 deep, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r])
  obtain ⟨e, ne, z⟩ := exists_mulVec_eq_zero_iff.2 (X.eval_charpoly r ▸ this)
  have z : X *ᵥ e = r • e := Eq.symm <| by simpa [sub_mulVec, sub_eq_zero] using z
  have pow (k : ℕ) : (X - 1) ^ k *ᵥ e = (r - 1) ^ k • e := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, z, one_mulVec]; module
  refine ⟨e, ne, ?_⟩
  rintro g (rfl | rfl); swap; exact z
  have : ((P.map f).x (tau v.1)).y = 1 + orderPolyShift (P.map f).t ((P.map f).η v) ((P.map f).x (frob v.1)).y := by
    simp [h.chart v deep, one, Matrix.map_add, map_orderPolyShift, GPt.map]
  rw [c.chart v v.2 deep, one, GPt.mat, this, toMat_chart]
  simp only [toMat_one, add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, add_smul, one_smul, Finset.sum_smul, mul_smul, pow_one]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ (pow a))

theorem derivs [IsLocalRing R] (h : σ.Λ →+* R) (hp : (p : R) = 0) {x} (hx : x = σ.δ.map (h.comp σ.π)) (le : ∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker x) {ℓ}
    (hℓ : ℓ = rat x j.castSucc j.succ) (z : ℓ S.zeta = 0) (z' : ℓ S.zeta' = 0) :
    ∃ c c' : R, c ∣ ∏ i ∈ .Iio j.castSucc, rat x i j.succ S.zeta ∧ ∀ (a : S.U₀), ∀ η ∈ S.homs ℤ_[p], (∀ g, S.kummerClass a g = PadicInt.toZMod (η g)) →
      h (σ.eis.dL a) = c * ℓ (S.zetaMul η) ∧ h (σ.eis.der a σ.eis.L') = c' * ℓ (S.zetaMul η) + c * ℓ (S.zetaMul (F.dε * η)) := by
  subst hℓ hx
  have near := Sh.near_low σ.eis_le σ.sp1
  have := near.pComplete
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  set K := ⨆ i, (S.GlobalCharacterIdeal O i).map σ.δ
  obtain ⟨c, hc, e⟩ : ∃ c, Iwasawa.aug σ.B _ c ∣ ∏ i ∈ .Iio j.castSucc, rat σ.δ i j.succ S.zeta ∧
      σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _)) - c * (rat σ.δ j.castSucc j.succ).taylor S.zeta ∈ K.map (algebraMap σ.B _) := by
    obtain ⟨c, hc⟩ := σ.katz.reduce S (.refl S)
    have e := hc (((σ.δ.pull (head S (j + 1 + 1) _)).germ S.LevelClassGroup).pull (S.divTw S _))
      (by rw [Sheet.divTw_fst, Sh.head_trunc]; exact (near.iwasawa S.LevelClassGroup).over (Pt.centre_map_le _ _))
    simp only [Sheet.divTw_mulTw, Sh.rat_head _ (show j.1 + 1 + 1 ≤ n + 2 by omega)] at e
    rw [Sheet.divTw_fst, Sheet.map_pt, Fin.prod_univ_castSucc, ← mul_assoc, Sh.head_trunc] at e
    refine ⟨_, ?_, Ideal.map_mono ?_ e⟩
    · rw [map_mul, ((c.isUnit.map _).map _).mul_left_dvd, map_prod]
      exact dvd_of_eq <| Finset.prod_bij (fun i _ => i.castLE (by omega)) (fun i _ => Finset.mem_Iio.2 i.2) (by simp)
        (fun i m => ⟨⟨i, Fin.lt_def.1 (Finset.mem_Iio.1 m)⟩, by simp⟩) fun _ _ => Pt.aug_taylor ..
    simp only [Ideal.map_iSup, iSup_le_iff, Sh.map_IU_pull_eq_castLE _ PlainPoints.lle]
    exact fun _ => le_iSup (fun i => (S.GlobalCharacterIdeal O i).map σ.δ) _
  refine ⟨h (σ.π (Iwasawa.aug σ.B _ c)), h (σ.π (S.int c F.dε)), (map_dvd (h.comp σ.π) hc).trans (dvd_of_eq (map_prod ..)), fun a η m k => ?_⟩
  obtain ⟨f, rfl⟩ := Sh.exists_cls m
  have tw : Sh.IsTwistingDerivation (j + 1) (h.comp σ.π) (fun x => h (σ.eis.der a (σ.π x))) f σ.δ := .of_chr ⟨by simp, by simp⟩ fun i t => by
    obtain ⟨g, hg⟩ := toCl_surjective _ _ (S.art t)
    have := map_dvd h (σ.der_eq a i t g hg.symm)
    simpa only [map_natCast, hp, zero_dvd_iff, map_add, apply_ite h, map_mul, map_zero, SelmerMatrixPencil.map_padicInt_eq_toZMod_val hp, ← hg, k, Sh.cls, Fin.le_def, Fin.val_succ,
      RingHom.comp_apply] using this
  have kill {x y} (e : Ideal.Quotient.mk K x = Ideal.Quotient.mk K y) : h (σ.eis.der a (σ.π x)) = h (σ.eis.der a (σ.π y)) := by
    simpa [sub_eq_zero] using (iSup_le (fun i => tw.map_IU_le_firstOrderComap (Ideal.map_le_iff_le_comap.2 (le i))) (Ideal.Quotient.eq.1 e)).2
  obtain ⟨d, d'⟩ := tw.rat_zeta (BaseChange₃.hypU_of_full σ.large.toFull) (a := j.castSucc) (c := j.succ) (by simp) le_rfl
  have q : (F.q : R) = 0 := let ⟨k, pos, e⟩ := F.q_spec; by simp [e, hp, pos.ne']
  simp only [show ∀ i l μ, rat (σ.δ.map (h.comp σ.π)) i l μ = h (σ.π (rat σ.δ i l μ)) from fun _ _ _ => rfl] at z z' ⊢
  rw [Eis.dL, σ.L_eq, σ.L'_eq, kill (Sheet.aug_congr e), kill (Sheet.int_congr e Fld.Lev.isFn_dε), Fld.Lev.int_dε_mul, ← Fld.Lev.apply_zetaMul Fld.Lev.isFn_dε]
  simp [d, d', z, z', q]

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
