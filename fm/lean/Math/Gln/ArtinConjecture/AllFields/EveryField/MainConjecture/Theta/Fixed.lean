import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

theorem val_htpy {A : Type} [CommRing A] {Y : ArtinAllFields.OperatorCalculus.Cx A} {d} (y : RankInduction₂.Vec Y d) {f : Y ⟶ Y} (h : ArtinAllFields.OperatorCalculus.Htpy f 0) : y.val f = 0 := by
  obtain ⟨h⟩ := h
  rw [RankInduction₂.Vec.val, h.comm, dNext_eq _ (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (d - 1) d by simp)]
  simpa [y.cyc] using LinearMap.congr_fun y.cocyc ((h.hom d (d - 1)).hom y.v)

theorem vec_of_over {A A' : Type} [CommRing A] [CommRing A'] {φ : A →+* A'} {κ : Type 1} {Y Y' t t' d} (h : Sh.PatchedBaseChange.IsOver (κ := κ) φ 0 Y Y' t t') (y : RankInduction₂.Vec Y d) :
    ∃ y' : RankInduction₂.Vec Y' d, ∀ Z, y'.val (t' Z) = φ (y.val (t Z)) := by
  obtain ⟨-, m, u, sq⟩ := h
  obtain ⟨l, e⟩ : ∃ l : _ →ₗ[A'] A', ∀ v, l (m.f d v) = φ (y.ℓ v) := (u d).lift (φ.toSemilinearMap.comp y.ℓ)
  refine ⟨⟨m.f d y.v, l, by rw [m.d, y.cyc, map_zero], LinearMap.ext ((u _).ext _ _ fun v => ?_), by rw [e, y.one, map_one]⟩, fun Z => (congrArg l (sq Z d _)).trans (e _)⟩
  rw [LinearMap.comp_apply, m.d, e]; exact (congrArg φ (LinearMap.congr_fun y.cocyc v)).trans φ.map_zero

theorem exists_lin {A K : Type} [CommRing A] [Field K] [NumberField K] {X : ArtinAllFields.Cx.Side p K} {L 𝒜 d} {π : Submodule A (ArtinAllFields.Cx.GA K n → A)} (y : RankInduction₂.Vec (Sh.functionChainComplex X L π 𝒜) d) :
    ∃ l : Oper n A X L →ₗ[A] A, (∀ Z, y.val (Z.on _ _) = l Z) ∧ ∀ Z, Z.Null → l Z = 0 := by
  by_cases s : X.IsSupp L 𝒜
  · exact ⟨⟨⟨fun Z => y.val (Z.1 ⟨A, π, 𝒜, s⟩), fun _ _ => y.ℓ.map_add _ _⟩, fun _ _ => y.ℓ.map_smul _ _⟩, fun _ => congrArg y.val (dif_pos s),
      fun _ ⟨h, _⟩ => val_htpy y ⟨h ⟨A, π, 𝒜, s⟩⟩⟩
  · exact ⟨0, fun _ => (congrArg y.val (dif_neg s)).trans y.ℓ.map_zero, fun _ _ => rfl⟩

variable {O O' : Type} [CommRing O] [IsCNL O] [PComplete p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [CommRing O'] [IsCNL O'] [Algebra ℤ_[p] O'] [Algebra (Witt p) O']
  {Q : F.Lev} {δ : Fin (n + 1) → Q.H →* Oˣ} {x : MatRep F.G (Fin (n + 1)) O} {θ : Sys F O} (fx : ∀ w ∈ Q, w.IsFixed)
  (sm : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) (h : 𝔬.raw.IsEig δ x θ)

theorem mem_of_st {a : O} {j} (h : algebraMap O (Sh.TruncatedStageRing O j) a = 0) : a ∈ maximalIdeal O ^ j := Ideal.pow_le_pow_right j.le_succ (Ideal.Quotient.eq_zero_iff_mem.1 h)

theorem isEig_zet_iff_isEig_raw (pm : (p : O') ∈ maximalIdeal O') {δ : Fin (n + 1) → Q.H →* O'ˣ} {x θ} : 𝔬.patchedTheta.IsEig δ x θ ↔ 𝔬.raw.IsEig δ x θ := by
  have key (a b : OperatorMeasure 𝔫) (e : a.X = b.X) (z : ∀ j (c : ThetaCoefficientIndex F), Mod (b.X ⊔ Q) c.S → (a.op (Sh.TruncatedStageRing O' j) n (𝔫.lev Q 0) c - b.op _ n _ c).Null) : a.IsEig δ x θ ↔ b.IsEig δ x θ := by
    unfold OperatorMeasure.IsEig; rw [e]
    refine exists_congr fun d => and_congr_right' (forall_congr' fun j => exists_congr fun y => forall₃_congr fun u c m => Eq.congr_left ?_)
    obtain ⟨l, hl, nul⟩ := exists_lin y
    rcases c with - | c; · simp only [Option.elim_none]
    rw [hl, hl, ← sub_eq_zero, ← map_sub, ← mul_sub, ← mul_one (_ * (_ - _))]
    exact nul _ ((z j c (m c rfl)).sandwich _ _)
  exact key _ _ rfl fun j c m => op_null 𝔬 (nil_st O' pm j) ⟨le_sup_left.trans m.1, m.2⟩ (𝔫.isLev Q 0) (𝔫.lev_mono _ (le_sup_right.trans m.1) 0)

include fx sm

variable (𝔫) in
theorem isChar (j) : ArtinAllFields.Cx.IsChar p (𝔫.lev Q 0) fun i => (Units.map (algebraMap O (Sh.TruncatedStageRing O j)).toMonoidHom).comp ((δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _))) := by
  have m := PComplete.mem_maximalIdeal p O
  refine ⟨𝔫.isLev Q 0, nil_st O m j, fun i => (smooth_hom _ ((pow_near 𝔫 fx (j + 1)).mono fun a ⟨y, e⟩ => ?_)).comp_continuous (ArtinAllFields.Cx.Lc.continuous_part _)⟩
  have := Iwasawa.pow_pow_sub_one_mem m (sm i y) (j + 1)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, e] at this
  exact Units.ext (Ideal.Quotient.eq.2 this)

include h

theorem isEig_map (f : O →+* O') [IsLocalHom f] (w : f.comp (algebraMap (Witt p) O) = algebraMap _ _) :
    𝔬.raw.IsEig (fun i => (Units.map f.toMonoidHom).comp (δ i)) (x.map f) fun S => measureRingMap f (θ S) := by
  obtain ⟨d, b, h⟩ := h
  refine ⟨d, b, fun j => ?_⟩
  obtain ⟨y, h⟩ := h j
  obtain ⟨φ, e⟩ : ∃ φ : Sh.TruncatedStageRing O j →+* Sh.TruncatedStageRing O' j, ∀ a, φ (algebraMap O _ a) = algebraMap O' _ (f a) :=
    ⟨Ideal.quotientMap _ f (Iwasawa.pow_le_comap (map_maximalIdeal_le f) _), fun _ => rfl⟩
  have ch := isChar 𝔫 fx sm j
  have : Sh.IsSt p (Sh.TruncatedStageRing O j) := (Sh.Datum.Small.ok (N := 0) (A := O) (S := Gal.wildLev F) (y := ⟨1, 0, 0⟩) ⟨nofun, nofun⟩
    Gal.wildLev_deep (PComplete.mem_maximalIdeal p O)).ring j
  refine (vec_of_over (Sh.PatchedBaseChange.isOver_ps (φ := φ) (δ' := fun i => (Units.map (algebraMap O' (Sh.TruncatedStageRing O' j)).toMonoidHom).comp
    (((Units.map f.toMonoidHom).comp (δ i)).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _)))) 𝔫.X (.inl rfl) ch fun _ _ => (e _).symm) y).imp fun y' k u c m => ?_
  obtain ⟨l, hl, nul⟩ := exists_lin y'
  have E := (k _).trans ((congrArg φ (h u c m)).trans (e _))
  have P (Z : Oper (n + 1) (Sh.TruncatedStageRing O j) 𝔫.X (𝔫.lev Q 0)) : Z.push φ (𝔫.lev Q 0) = Sh.Oper.pushHom φ subset_rfl Z := rfl
  have H (v i) : Sh.Oper.pushHom φ subset_rfl (Sh.Oper.hecke (N := n + 1) 𝔫.X (𝔫.lev Q 0) v i) = Sh.Oper.hecke _ _ v i := by
    by_cases m : v ∈ 𝔫.lev Q 0
    · simp only [Sh.Oper.hecke, if_pos m, map_zero]
    · exact Sh.Oper.push_hecke φ subset_rfl ch.lev ch.lev v m i
  have C (M : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (i) : (M.map f).charpolyRev.coeff i = f (M.charpolyRev.coeff i) := by
    simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]; rw [Matrix.charpoly_map, Polynomial.coeff_map]
  replace C (g i) : f ((x g).charpolyRev.coeff i) = (x.map f g).charpolyRev.coeff i := (C _ i).symm
  simp only [P, map_mul (Sh.Oper.pushHom _ _), map_list_prod (Sh.Oper.pushHom _ _), map_mul f, map_list_prod f, List.map_map, Function.comp_def, H, C] at E
  rcases c with - | c
  · simpa only [Option.elim_none, map_one] using E
  simp only [Option.elim_some, ThetaCoefficientIndex.of, coeff_measureRingMap_eq_map] at E ⊢
  have m := m c rfl
  rw [← E, ← P, hl, hl, eq_comm, ← sub_eq_zero, ← map_sub, ← mul_sub, ← mul_one (_ * (_ - _)), op_eq, op_eq, ← coeffReading_one (p := p) (Sh.TruncatedStageRing O j), ← coeffReading_one (p := p) (Sh.TruncatedStageRing O' j)]
  exact nul _ (((adm_fixed 𝔬 ⟨le_sup_left.trans m.1, m.2⟩ ch.lev (𝔫.lev_mono _ (le_sup_right.trans m.1) 0)).push ch.nil φ
    (RingHom.ext fun a => (e (algebraMap _ _ a)).trans (congrArg (algebraMap O' _) (RingHom.congr_fun w a))) _ _).sandwich _ _)

theorem hasPole : ∃ N, ∀ S, Mod (𝔬.X ⊔ Q) S → HasPole N (θ S) := by
  choose k z using fun e => exists_polar_htpy_on_flagged_zero 𝔬 _ (isChar 𝔫 fx sm e) e
  obtain ⟨d, -, h⟩ := h
  refine ⟨fun e => (k e).natAbs, fun S m e U o g i (l : i + (k e).natAbs < 0) => mem_of_st ?_⟩
  obtain ⟨y, h⟩ := h e
  replace h := h [] (some ⟨S, U, g, i⟩) (by rintro _ ⟨⟩; exact m)
  simp only [List.map_nil, List.prod_nil, one_mul, Option.elim_some] at h
  have := Iwasawa.charP_residueField O hp.1
  rw [ringChar.eq (ResidueField O) p] at o
  have P := raw_op_mem_polar (n := n) (c := ⟨S, U, g, i⟩) 𝔬 (Sh.TruncatedStageRing O e) ⟨le_sup_left.trans m.1, m.2⟩ (𝔫.isLev Q 0) (𝔫.lev_mono _ (le_sup_right.trans m.1) 0) (e := e) o (k := k e) (show i < k e by omega)
  rw [val_htpy y (z e _ P)] at h
  exact h.symm

theorem step_fixed {w} (l : 𝔬.X ⊔ Q ≤ S) (l' : S ≤ T) (ft : ∀ w ∈ T, w.IsFixed) (nw : w ∉ S.primes) (ins : T.primes = insert w S.primes) : Step x θ l' w := fun U c k e => by
  obtain ⟨e', o⟩ := IsFiniteZpModule.exists_pow_mem U
  have ch := isChar 𝔫 fx sm e
  obtain ⟨k₀, z⟩ := exists_polar_htpy_on_flagged_zero 𝔬 _ ch e'
  obtain ⟨d, -, h⟩ := h
  obtain ⟨y, h⟩ := h e
  obtain ⟨f, hf, -⟩ := exists_lin y
  have fw := ft w.place (T.mem_primes.1 (by simp [ins]))
  have fs : ∀ w ∈ S, w.IsFixed := fun w m => ft w (l' m)
  have a (U g k) := h [] (some ⟨T, U, g, k⟩) (by rintro _ ⟨⟩; exact ⟨l.trans l', ft⟩)
  have b (i g k) := h [(⟨w, fw, fun m => nw (le_iff.1 (le_sup_right.trans l) m)⟩, i)] (some ⟨S, U, g, k⟩) (by rintro _ ⟨⟩; exact ⟨l, fs⟩)
  simp only [List.map_nil, List.prod_nil, one_mul, List.map_singleton, List.prod_singleton, Option.elim_some, hf, op_eq, ThetaCoefficientIndex.of] at a b
  filter_upwards [eventually_gt_atTop (k - k₀).toNat] with N lt
  refine mem_of_st (.trans ?_ (val_htpy y (z _ ((adm_fixed 𝔬 (c := ⟨S, U, low l' c, k⟩) ⟨le_sup_left.trans l, fs⟩ ch.lev (𝔫.lev_mono _ (le_sup_right.trans l) 0)).euler ch.nil
    (mt (mem_fixed 𝔫 fs (pl_eq_pl_zero_of_isFixed 𝔫 fw)).1 nw) (m := N) (pow_fixed o _) (k := k) (by omega)))))
  simp only [hf, map_sub, map_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_)
  · have (a : ℕ → (Af 𝔫.K)ˣ) : 𝔫.limCl T a / c ∈ U.comap (low l').toMonoidHom (low l').continuous ↔ 𝔫.limCl S a / low l' c ∈ U := by rw [← low_limCl l', ← map_div]; rfl
    simp only [← a, this, show 𝔫.lev T 0 = insert (𝔫.pl w 0) (𝔫.lev S 0) by simp only [Sh.Num.lev, ins, Finset.coe_insert, Set.image_insert_eq]]
  obtain ⟨m, bn⟩ := (bin_lim 𝔫 ch.nil nw i t).exists
  rw [pl_eq_pl_zero_of_isFixed 𝔫 fw] at bn
  have (a : (Af 𝔫.K)ˣ) : 𝔫.limCl S (fun _ => a * unif (𝔫.pl w 0) ^ i) = 𝔫.limCl S (fun _ => a) * S.toCl (frob w) ^ i := by
    rw [← limCl_unif 𝔫 nw, ← map_pow, ← map_mul]; exact congrArg _ (funext fun m => by rw [← pl_eq_pl_zero_of_isFixed 𝔫 fw m]; rfl)
  rw [map_mul, ← b, map_smul, smul_eq_mul, ← padicIntHom_unique (algebraMap ℤ_[p] O)]
  exact congrArg₂ _ bn.symm (by simp only [this, div_div_eq_mul_div])

end ArtinAllFields.EF.MC.Th
