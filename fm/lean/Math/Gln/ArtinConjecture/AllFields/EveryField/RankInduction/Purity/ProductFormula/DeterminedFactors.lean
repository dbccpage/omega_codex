import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.PointExtensionality
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.TranscendentalRoots
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.SeparatingPrimes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k k' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] [Field k'] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
open Polynomial hiding C

theorem ideal_le {𝔠 : Cond D.K} {Z} (le : Z ⊆ 𝔠.zero) : Cond.ideal (OO W) { zero := Z } (uS (OO W) D.K n).toLoc ≤ 𝔠.ideal (OO W) (uS (OO W) D.K n).toLoc :=
  Ideal.span_mono fun r h => by
    induction h with
    | w => exact .w
    | tri _ _ _ _ h => exact .tri _ _ _ _ h
    | chr => exact .chr ..
    | tors _ _ _ h => exact .tors _ _ _ h
    | zero j h => exact .zero j (le h)
    | cut _ _ _ _ h => exact h.choose_spec.1.elim
    | _ => contradiction

theorem far_summand (y : IsBase A 𝔶) (C : Cut n) {wt} (std : Cond.Std { wt, zero := {C.edge} } n b) (no : ∀ v, ∀ i ≤ C.k, wt v (C.c + i) = none) :
    ∀ᶠ S in far A, summand (Cond.locus { wt, zero := {C.edge} } 𝔶 S) C.c C.k = Cond.locus {} (summand 𝔶 C.c C.k) S := by
  have ⟨l, e, ne⟩ : C.c + C.k ≤ n ∧ (∀ j < n, j ∈ ends C.c C.k → j = C.edge) ∧ ∀ j < C.k, C.c + j ≠ C.edge := by
    have := C.sum
    cases h : C.first <;> simp only [Cut.c, Cut.edge, ends, h, cond, Set.mem_setOf_eq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  filter_upwards [y.summand_locus l, y.eventually_isUnobstructed] with S h U
  refine (h _ (U.at_of_std std) rfl e).trans (locus_congr (le_antisymm (Ideal.span_mono fun r h => ?_) (ideal_le (Set.empty_subset _))))
  induction h with
  | w => exact .w
  | tri _ _ _ _ h => exact .tri _ _ _ _ h
  | chr => exact .chr ..
  | tors _ _ _ h => exact .tors _ _ _ h
  | zero j h => exact (ne j j.2 h).elim
  | wt v _ i _ h => cases (no v i i.is_le).symm.trans h
  | cut _ _ _ _ h => exact h.choose_spec.1.elim
  | _ => contradiction

theorem rev_eq (g : 𝕋 (OO W) D.K n →+* k) (v i) : g ((uT _ _ n).rev v i) = ((Qat g v).comp (X - 1)).coeff (revAt (n + 1) i) :=
  (Fr.map_rev g (P := uT _ D.K n) (P' := (uT _ D.K n).map g) (v := v) (fun _ => rfl) i).trans (coeff_reflect ..)

theorem coprime_of {R : Type} [CommRing R] (j : R →+* k) {P Q : k[X]} (mo : P.Monic) (int : ∀ i, j.IsIntegralElem ((P.comp (X - 1)).coeff i))
    (h : ∀ (K : Type) [Field K] (φ : k →+* K) x, (φ.comp j).IsIntegralElem x → (Q.map φ).eval x ≠ 0) : IsCoprime P Q := by
  let := j.toAlgebra
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k (AlgebraicClosure k) _ _).2 fun x => imp_iff_not_or.1 fun z => ?_
  have m := (mo.comp_X_sub_C 1).map (algebraMap k (AlgebraicClosure k))
  have e : ((P.comp (X - .C 1)).map (algebraMap k _)).eval (x + 1) = 0 := by simpa [aeval_comp] using z
  have := (IsIntegral.of_aeval_monic_of_isIntegral_coeff (R := R) (x := x + 1) m (fun d => by rw [m.natDegree_eq_zero.1 d] at e; simp at e) (e ▸ isIntegral_zero)
    fun i => by rw [coeff_map]; exact IsIntegral.algebraMap (int i)).sub isIntegral_one
  simpa using h _ (algebraMap k _) _ this

variable (C) in
theorem comps {R : Type} [CommRing R] (s : 𝒰 (OO W) D.K n →+* R) : (s.comp (C.data₃ _ _).toRingHom).comp (C.in₀ _ _).toRingHom = s.comp (data _ _ _).toRingHom ∧
    (s.comp (C.data₃ _ _).toRingHom).comp (C.in₁ _ _).toRingHom = (s.comp (C.constituentSubMap _ _).toRingHom).comp (data _ _ _).toRingHom ∧
    (s.comp (C.data₃ _ _).toRingHom).comp (C.in₂ _ _).toRingHom = (s.comp (C.other _ _).toRingHom).comp (data _ _ _).toRingHom :=
  have ⟨a, b, c⟩ := C.data₃_comp (O := OO W) (D := D)
  ⟨congr(s.comp ($a).toRingHom), congr(s.comp ($b).toRingHom), congr(s.comp ($c).toRingHom)⟩

theorem charZero (s : 𝒰 (OO W) D.K n →+* k) (h : (p : 𝒰 (OO W) D.K n) ∉ RingHom.ker s) : CharZero k :=
  charZero_of_injective_ringHom (f := (s.comp (algebraMap (OO W) _)).comp (padicIntHom p (OO W))) <| by
    generalize RingHom.comp _ (padicIntHom p (OO W)) = f
    rw [RingHom.mem_ker, map_natCast] at h
    refine (injective_iff_map_eq_zero f).2 fun x z => by_contra fun ne => ?_
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at z
    exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ h) z

theorem within (𝔣 : Frame W n S) (j) : Within (D := D) S.primes (𝔣.var j) := by
  have x := 𝔣.ι_X j
  rcases e : 𝔣.var j with _ | ⟨v, i⟩ | ⟨v, i⟩
  · trivial
  swap; exact 𝔣.mem j v i e
  by_contra no
  rw [show ultraLimitHom 𝔣.Λ (fun _ => .X j) = 0 from Ideal.mem_bot.1 (𝔣.inj.le (by rw [Ideal.mem_comap, x, e]; exact η_mem no i)), RingHom.map_zero] at x
  obtain ⟨d, -, h⟩ := Ser.exists_tan (.id (OO W) (𝕋 (OO W) D.K n)) fun _ => 1
  exact zero_ne_one (d.map_zero.symm.trans ((congrArg d x).trans (h _)))

variable (𝔱 C) in
theorem forced (y : IsBase A 𝔶) (y' : SimpleAt A (summand 𝔶 C.c' C.k')) {wt} (std : Cond.Std { wt, zero := {C.edge} } n b) (no : ∀ v, ∀ i ≤ C.k', wt v (C.c' + i) = none) :
    ∀ᶠ S in high A, ∀ (k : Type) [Field k] (s : 𝒰 (OO W) D.K n →+* k), RingHom.ker s = Cond.locus { wt, zero := {C.edge} } 𝔶 S →
      RingHom.ker (s.comp (C.other _ _).toRingHom) = Cond.locus {} (summand 𝔶 C.c' C.k') S ∧
      ∀ (g : C.𝕋₃ (OO W) D.K →+* k) j, C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g → g.comp (C.in₀ _ _).toRingHom = s.comp (data _ _ n).toRingHom →
        (∀ v : TamePrime D.K, v.1 ∈ S.primes → Qat (g.comp (C.in₁ _ _).toRingHom) v = Qat ((s.comp (C.data₃ _ _).toRingHom).comp (C.in₁ _ _).toRingHom) v) →
        (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j → g = s.comp (C.data₃ _ _).toRingHom := by
  obtain ⟨V, fin, few⟩ := exists_finite_eventually_pt_eq 𝔱.𝔫 y'
  have su := far_summand (b := b) (wt := wt) y C.flip
  rw [(flip_c C).1, (flip_c C).2.2] at su
  filter_upwards [few, high_le (su std no), high_le y.eventually_isUnobstructed, high_le far_isLevel,
    high_le ((fin.preimage (f := fun v : TamePrime D.K => v.1) Subtype.val_injective.injOn).eventually_all.2 fun v _ => far_root C y v)] with S few su U ⟨_, dp⟩ root k _ s ke
  have a := U.at_of_std std
  have all := (U.nice a).ge.trans ke.ge
  have ko : RingHom.ker (s.comp (C.other _ _).toRingHom) = Cond.locus {} (summand 𝔶 C.c' C.k') S := by
    rw [← su, ← ke]; exact Ideal.ext fun r => (other_eq C s (all (w_mem _ _)) r).congr_left
  refine ⟨ko, fun g j hg e₀ q oc => ?_⟩
  have hf : C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker (s.comp (C.data₃ _ _).toRingHom) := by
    refine le_trans (sup_le_sup_right (sup_le_sup (Ideal.map_mono bot_le) (Ideal.map_mono ?_)) _) (C.prod_le ((tIdeal_le (by exact rfl) S).trans all))
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_comap, show data (OO W) D.K C.k' (uT _ _ _).w = (uS _ _ _).w from congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := C.k')),
      show C.other (OO W) D.K (uS _ _ _).w = 0 from congrArg (·.w) (C.map_other (O := OO W) (D := D))]
    exact Ideal.zero_mem _
  obtain ⟨f₀, f₁, f₂⟩ := comps C s
  generalize s.comp (C.data₃ _ _).toRingHom = f at hf f₀ f₁ f₂ q ⊢
  rw [← f₀] at e₀
  have eι : (g.comp (C.in₂ _ _).toRingHom).comp (𝔱.fr C.k' S).ι = (f.comp (C.in₂ _ _).toRingHom).comp (𝔱.fr C.k' S).ι := RingHom.ext fun r => by
    obtain ⟨e, h⟩ := (𝔱.fr C.k' S).exists_equiv
    simp only [RingHom.comp_apply, h]; exact eq_within hg hf e₀ q (within _) _
  refine eq_of_Q hg hf e₀ fun v => if m : v.1 ∈ S.primes then q v m else (Q_iff hg hf e₀).2 ?_
  have back {P Q : k[X]} (h : P.comp (X - 1) = Q.comp (X - 1)) : P = Q := taylor_injective (-1 : k) (by simpa [taylor_apply, sub_eq_add_neg] using h)
  refine back (Polynomial.ext fun i => ?_)
  rw [← revAt_invol (N := C.k' + 1) (i := i), ← rev_eq, ← rev_eq]
  refine occurs_eq oc eι (few _ k _ (by rw [f₂, ← ko]; rfl) j) (fun v m i => ?_) m _
  have co : IsCoprime (Qat (g.comp (C.in₂ _ _).toRingHom) v) (Qat (f.comp (C.in₁ _ _).toRingHom) v) := by
    refine coprime_of (s.comp (C.other _ _).toRingHom) (Q_monic ..) (fun i => ?_) fun K _ φ x int => ?_
    · have := occurs_int dp oc m.2 (revAt (C.k' + 1) i)
      rw [rev_eq, revAt_invol, eι, f₂] at this
      exact this.of_comp.of_comp
    have ke := (RingHom.ker_comp_of_injective s φ.injective).trans ke
    have := charZero (φ.comp s) fun z => (U.p_mem a).1 (ke.le z)
    rw [f₁, ← Summands₂.Q_map]; exact root v m.1 _ a rfl K (φ.comp s) ke x int
  have deg (P : Dat D.K C.k' k) : (P.Q v).natDegree = C.k' + 1 :=
    (natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _)).trans (natDegree_X_pow _)
  rw [rev_eq, rev_eq, eq_of_monic_of_dvd_of_natDegree_le (q := Qat (f.comp (C.in₂ _ _).toRingHom) v) (Q_monic ..) (Q_monic ..)
    (co.dvd_of_dvd_mul_left (by rw [← Q_mul hf, ← e₀]; exact (parts hg).2.dvd v)) (by rw [deg, deg])]

theorem forced_edgeDivisor (y : ∀ c k, c + k ≤ n → SimpleAt A (summand 𝔶 c k)) (y' : SimpleAt A 𝔶) (hb : b + 2 * D.b ≤ C.k ∨ n < b) : ∀ᶠ S in high A,
    ∀ (k : Type) [Field k] (s : 𝒰 (OO W) D.K n →+* k) (g : C.𝕋₃ (OO W) D.K →+* k) j, RingHom.ker s = (edgeDivisor D (C.c + b) C.edge).locus 𝔶 S →
    C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g → (∀ a, g (C.in₀ _ _ a) = s (data _ _ n a)) →
    (∀ v i, v.1 ∈ S.primes → g (C.in₁ _ _ ((uT _ _ _).a v i)) = s (C.data₃ _ _ (C.in₁ _ _ ((uT _ _ _).a v i)))) →
    (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j → g = s.comp (C.data₃ _ _).toRingHom ∧
      ∀ 𝔞 : LevelAlphabet 𝔱 S, 𝔞.Only (g.comp (C.in₂ _ _).toRingHom) (𝔞.val (summand 𝔶 C.c' C.k') (s.comp (C.other _ _).toRingHom)) := by
  have := C.sum
  have : D.N = 2 * D.b + 1 := rfl
  have : C.c = 0 ∧ C.c' = C.k + 1 ∨ C.c = C.k' + 1 ∧ C.c' = 0 := by cases h : C.first <;> simp [Cut.c, Cut.c', h]
  replace y := y C.c' C.k' (by omega)
  filter_upwards [y.2, ProductFormula₂.forced 𝔱 C y'.1 y (b := C.c + b) (wt := (blk D (C.c + b)).wt) ⟨fun _ _ _ => rfl, nofun⟩ fun _ i l => if_neg (by omega)] with S si h k _ s g j ke pr e q oc
  obtain rfl := (h k s ke).2 g j pr (RingHom.ext e) (fun v m => congrArg (X ^ (C.k + 1) + poly ·) (funext fun i => q v i m)) oc
  exact ⟨rfl, fun 𝔞 => by rw [(comps C s).2.2]; exact only_val 𝔞 (si _ _) (h k s ke).1⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
