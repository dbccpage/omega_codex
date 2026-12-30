import Gln.GaussianModel.AllRanks.Complexes.FiniteComplexCubes
import Gln.GaussianModel.AllRanks.Complexes.NullClasses
import Gln.GaussianModel.AllRanks.Complexes.ClassBound
import Gln.GaussianModel.Ramanujan.Descent.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main

noncomputable section
namespace Grand
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Descent Filter Finset GradedComplexes
open Polynomial (aeval)
open scoped ENNReal ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r n : ℕ} {𝔸 : Axes 𝒜 r}

namespace GradedComplexes

section
variable {R : Type} [Ring R] [BigLength R] {X Y : 𝔸.Large R} {x y : Form 𝒜} {Z : Set (Form 𝒜)}

theorem kills_iff_src {g : G} {u : (𝔸.twist R g).obj X ⟶ Y} :
    Kills y u ↔ (𝔸.twist R g).map (X.times y.cen y.g) ≫ (Descent.swap y.g g X).hom ≫ (𝔸.twist R y.g).map u = 0 := by
  rw [GradedComplexes.Kills, Large.comp_times, ← Category.assoc, Descent.map_times]

theorem isIso_times (n : 𝔸.NoZero {x.x, y.x}) (h : 𝔸.NoZero (Form.x '' Z)) (k : ∀ z ∈ Z, (∀ (Y) (u : (𝔸.twist R x.g).obj X ⟶ Y), Kills (x * z) u → Kills (y * z) u) ∧
    ∃ w, X.times (y * z).cen (y * z).g = X.times x.cen x.g ≫ w) : IsIso (X.times x.cen x.g) := by
  obtain ⟨C, u, v, t, t', b⟩ : ∃ (C : _) (u : _ ⟶ C) (v : _), IsTri (X.times x.cen x.g) u ∧ IsTri u v ∧ v ≫ (X.times x.cen x.g)⟦(1 : ℤ)⟧' = 0 :=
    let ⟨C, u, v, t⟩ := Pretriangulated.distinguished_cocone_triangle (X.times x.cen x.g)
    ⟨C, u, v, ⟨_, t⟩, ⟨_, Pretriangulated.rot_of_distTriang _ t⟩, Pretriangulated.comp_distTriang_mor_zero₃₁ _ t⟩
  have a : Kills x u := kills_iff_src.2 (by simpa [Descent.swap] using (t.map (𝔸.twist R x.g)).zero)
  have two {z : Form 𝒜} (a : Kills z u) (b : v ≫ (X.times z.cen z.g)⟦(1 : ℤ)⟧' = 0) : C.Nil z :=
    .of_tri t' 1 (by rwa [pow_one, one_nsmul]) (by rw [pow_one, one_nsmul, Large.times_shift, reassoc_of% b, zero_comp])
  refine t.isIso_left.2 (Large.isZero_of_nil n (Set.forall_mem_insert.2 ⟨⟨x, rfl, two a b⟩, fun _ w =>
    ⟨y, w.symm, nil_of_noZero h fun z m => two ((k z m).1 _ _ (a.of_dvd (dvd_mul_right x z))) ?_⟩⟩))
  obtain ⟨w, e⟩ := (k z m).2
  rw [e, Functor.map_comp, reassoc_of% b, zero_comp]

end

theorem exists_rooted (L : 𝔸.Line) {g : G} (h : 𝔸.NoZero (Form.x '' {z : Form 𝒜 | z.g = g})) :
    ∃ m : ℕ, ∀ {K R : Type} [Field K] [Ring R] [Algebra K R] [BigLength R] (p : Polynomial K) (X : 𝔸.Large R),
      Sep p (fun z : {z : Form 𝒜 // z.g = g} => L.x * z.1.cen) (fun z => L.y * z.1.cen) (L.deg + g) X → Rooted L (p ^ m) X := by
  refine (exists_pow_eq_zero h).imp fun m nil K R _ _ _ _ p X ⟨τ, root, e⟩ => ?_
  replace e (z : Form 𝒜) (d : z.g = g) : τ ≫ X.times (L.x * z.cen) (L.deg + z.g) = X.times (L.y * z.cen) _ := by subst d; exact e ⟨z, rfl⟩
  have : IsIso (times L.x L.deg X) := by
    refine isIso_times (x := .of L.x L.x_mem) (y := .of L.y L.y_mem) L.noZero h fun z d => ⟨fun Y u k => kills_iff_src.2 ?_, ?_⟩
    · change (𝔸.twist R L.deg).map (X.times (L.y * z.cen) (L.deg + z.g)) ≫ _ = 0
      rw [← e z d, Functor.map_comp]
      exact (Category.assoc ..).trans ((_ ≫= kills_iff_src.1 k).trans comp_zero)
    · change ∃ w, X.times (L.y * z.cen) (L.deg + z.g) = times L.x L.deg X ≫ w
      rw [← e z d, Large.comp_times τ]
      exact ⟨_, (times_mul L.x_mem z.cen (add_comm ..) X =≫ _).trans (Category.assoc ..)⟩
  obtain ⟨τ', w⟩ : ∃ τ' : X ⟶ X, τ' ≫ times L.x L.deg X = times L.y L.deg X := ⟨_, (IsIso.eq_comp_inv _).1 rfl⟩
  refine ⟨this, τ', w, (map_pow ..).trans (nil R X _ fun z d => ?_)⟩
  have k : Kills (.of L.x L.x_mem * z) (τ' - τ.asHom) := (Preadditive.sub_comp ..).trans <| sub_eq_zero.2 <|
    show τ' ≫ times (L.x * z.cen) (L.deg + z.g) X = _ from
      .trans (by rw [times_mul L.x_mem z.cen (add_comm ..), reassoc_of% w, ← times_mul L.y_mem]) (e z d).symm
  replace k := (kills_mul.1 k).right (inv (times L.x L.deg X))
  rw [Category.assoc, IsIso.hom_inv_id (times L.x L.deg X), Category.comp_id, GradedComplexes.Kills, Preadditive.sub_comp, sub_eq_zero] at k
  rw [GradedComplexes.Kills, ← aeval_comm (k.trans (Large.comp_times τ)).symm p, aeval_comm (Large.comp_times τ).symm, root]; exact zero_comp

theorem apart_pow {K R : Type} [Field K] [Ring R] [Algebra K R] [BigLength R] {σ : Stability (𝔸.Mod R)} {c} {L : 𝔸.Line} (h : Gentle σ c L) {T T' : Finset K}
    (d : Disjoint T T') {A A' : 𝔸.Mod R} (a : Rooted L ((∏ t ∈ T, (.X - .C t)) ^ n) A.obj) (a' : Rooted L ((∏ t ∈ T', (.X - .C t)) ^ n) A'.obj) :
    h.line.Apart (n * (#T + #T')) A A' := by
  let P : Pencil (𝔸.Large R) := ⟨𝔸.twist R L.deg, times L.x L.deg, times L.y L.deg, times_comm _ _, times_comm _ _⟩
  have k (n) {E F : 𝔸.Mod R} (e : E ⟶ F) (z : P.Kills (.replicate n ((1, 0) : K × K)) e.hom) : h.line.Kills n e := by
    induction n generalizing F with
    | zero => exact ObjectProperty.hom_ext _ z
    | succ n ih =>
      rw [List.replicate_succ, Pencil.Kills, one_smul, zero_smul, add_zero] at z
      exact ih (e ≫ h.line.x F) z
  refine ⟨h.isIso_iff.2 a.isIso, h.isIso_iff.2 a'.isIso, fun f u g v e => k _ _ ?_⟩
  have l (T : Finset K) : (∏ t ∈ T, (.X - .C t : Polynomial K)) ^ n = ((n • T.1).toList.map (.X - .C ·)).prod := by
    simp [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [l] at a a'
  exact ((P.kills_of_ratio a f.hom).comp u.hom).coprime (m := (n • T'.1).toList) (by simp +contextual [List.Disjoint, Finset.disjoint_left.1 d])
    ((congrArg (P.Kills _ ·.hom) e).mpr ((P.kills_of_ratio a' g.hom).comp v.hom)) (by simp [mul_add])

theorem exists_chain [FineAxes 𝔸] (F : Fin n → G) {ζ} (null : (∏ i, .X (F i)) * ζ ∈ nullOn 𝔸 ∅) (g : G) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] :
    ∃ z : ℕ → 𝔸.Mod R → ℝ, (∀ E, z 0 E = (ζ • hilbert E) g) ∧ (∀ E, z n E = 0) ∧
      ∀ (i : Fin n) E, z (i + 1) E = z i E - z i ((FinPart.map (𝔸.twist R (F i))).obj E) := by
  obtain ⟨f, e⟩ : ∃ f : ℕ → G, ∀ i : Fin n, f i = F i := ⟨_, Fin.val_injective.extend_apply _ 0⟩
  obtain ⟨op, zero, succ⟩ : ∃ op : ℕ → Module.End (MvPolynomial G ℝ) (PolyFun G), op 0 = 1 ∧ ∀ i, op (i + 1) = -(op i * PolyFun.delta (f i)) :=
    ⟨Nat.rec 1 fun i o => -(o * PolyFun.delta (f i)), rfl, fun _ => rfl⟩
  have last (i P) : ∃ ξ : MvPolynomial G ℝ, op i P = (ξ * ∏ j ∈ range i, .X (f j)) • P := by
    induction i with
    | zero => exact ⟨1, by simp [zero]⟩
    | succ i ih =>
      obtain ⟨⟨ξ, a⟩, ζ, b⟩ := And.intro ih (P.exists_delta_eq (f i))
      refine ⟨-(ξ * (1 - .X (f i) * ζ)), ?_⟩
      rw [succ, LinearMap.neg_apply, Module.End.mul_apply, b, map_smul, a, smul_smul, ← neg_smul, prod_range_succ]; exact congrArg (· • P) (by ring)
  refine ⟨fun i E => (ζ • op i (hilbert E)) g, by simp [zero], fun E => ?_, fun i E => by simp only [hilbert_twist]; simp [succ, e, PolyFun.delta, smul_sub]⟩
  obtain ⟨ξ, k⟩ := last n (hilbert E)
  simp only [k, prod_range, e, smul_smul]
  rw [mul_comm ζ, mul_assoc ξ, mul_smul, null _ (isClass_hilbert E nofun), smul_zero]; rfl

theorem exists_descent [FineAxes 𝔸] (L : Fin n → 𝔸.Line) {ζ} (null : (∏ i, .X (L i).deg) * ζ ∈ nullOn 𝔸 ∅) (g : G) (m : Fin n → ℕ) (M : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ η : ℕ → ℝ, (∀ l, 0 < η l) ∧ ∀ {K R : Type} [Field K] [Ring R] [Algebra K R] [Algebra ℚ R] [BigLength R] (X : Cube n ⥤ 𝔸.Mod R) (T : Fin n → Bool → Finset K)
      (ρ : ℕ → ℕ), ‖X.obj .corner‖ ≤ M → (∀ i, Disjoint (T i true) (T i false)) → (∀ (j : Fin n) (i : ℕ), j < i → #(T j true) + #(T j false) ≤ ρ i) →
      (∀ v i b, v.side i = some b → Rooted (L i) ((∏ t ∈ T i b, (.X - .C t)) ^ m i) (X.obj v).obj) →
      (∀ (i : Fin n) u v (f : u ⟶ v), Cube.Step i u v → ‖cone (X.map f)‖ ≤ η (ρ i)) → (ζ • hilbert (X.obj .corner)) g ≤ δ := by
  have : NeZero r := ⟨FineAxes.ne_zero 𝔸⟩
  obtain ⟨⟨v, ex⟩, w, gentle⟩ := And.intro (eventually_standard 𝔸 ∅) (exists_gentle L)
  obtain ⟨s, l⟩ : ∃ s : Scale r, v + w ≤ s.v := ⟨⟨1 / 10, by simp, le_rfl, 0, _⟩, le_rfl⟩
  obtain ⟨c, hc, gentle⟩ := gentle s (by omega)
  obtain ⟨a, ha, bound⟩ := exists_abs_le 𝔸 ζ g
  have := s.one_le_C
  obtain ⟨d, ⟨d0, d1⟩, hd⟩ : ∃ d ∈ Set.Ioc (0 : ℝ) 1, d * (a * s.C * (s.C * |M| + n)) ≤ δ := by
    obtain ⟨d, p, l⟩ := exists_pos_mul_lt pos (a * s.C * (s.C * |M| + n))
    exact ⟨min d 1, ⟨by positivity, min_le_right ..⟩, by grw [min_le_left]; linarith⟩
  have w := weight_pos c n d0
  refine ⟨fun l => d / weight c n d (univ.sup m * l) / s.C, fun _ => div_pos (div_pos d0 (w _)) (by positivity), fun {K R} _ _ _ _ _ X T ρ size dis card root near => ?_⟩
  obtain ⟨σ, st, -⟩ := ex s (by omega) R
  replace gentle := gentle R σ st
  obtain ⟨z, zero, last, next⟩ := exists_chain _ null g R
  let Y i b (E : 𝔸.Mod R) := Rooted (L i) ((∏ t ∈ T i b, (.X - .C t)) ^ m i) E.obj
  have up i b j E (k : Y i b E) : Y i b ((gentle j).line.up.obj E) := Rooted.twist k (L j).deg
  have sep i A B (k : Y i true A) (k' : Y i false B) := apart_pow (gentle i) (dis i) k k'
  have her i b := (gentle i).hereditary (K := K) ((∏ t ∈ T i b, (.X - .C t)) ^ m i)
  have add : TriAdditive (z 0) := fun _ _ _ t => by simp [zero, hilbert_additive t]
  have first E : |z 0 E| ≤ a * s.C * σ.mass E := by grw [zero, bound, st.norm_le, mul_assoc]
  obtain ⟨cost, -, small, H⟩ := descent hc ⟨d0, d1⟩ (by positivity) (fun i => (gentle i).line) _ (univ.sup m * ρ ·)
    (fun j i l => Nat.mul_le_mul (le_sup (f := m) (mem_univ j)) (card j i l)) Y her up sep z add next first
    fun E => by have := σ.mass_nonneg E; rw [last, mul_zero]; positivity
  replace small := small X (fun i => d / weight c n d (univ.sup m * ρ i)) (fun i => (div_pos d0 (w _)).le) fun i u v f k => by
    grw [st.mass_le, near i u v f k, mul_div_cancel₀ _ (by positivity)]
  simp only [mul_div_cancel₀ d (w _).ne', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at small
  have := H X root
  grw [small, st.mass_le, size, le_abs_self M, zero] at this
  exact this.trans (by linarith)

variable (𝔸) in
abbrev pad : Axes 𝒜 (r + 1) := ⟨𝔸.h, Fin.cons 0 𝔸.x, Fin.cases (zero_mem _) 𝔸.mem, Fin.cases Commute.zero_left 𝔸.central, fun g => Fin.cases ⟨1, by simp⟩ (𝔸.strong g)⟩

theorem noZero_pad {s} (h : 𝔸.NoZero s) : (pad 𝔸).NoZero s := Fin.cases ⟨1, by simp⟩ h

variable (𝔸) in
abbrev toPad : AxesMap 𝔸 (pad 𝔸) := ⟨.id G, .id B, fun _ _ => id, 𝔸.central, noZero_pad fun i => ⟨1, Ideal.subset_span ⟨i, by simp⟩⟩⟩

theorem good_pad {R : Type} [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {a} (h : 𝔸.Good M a) : (pad 𝔸).Good M a :=
  (good_congr (toPad 𝔸).noZero fun i => ⟨1, Ideal.subset_span ⟨i.succ, by simp⟩⟩).1 h

instance [FineAxes 𝔸] : FineAxes (pad 𝔸) :=
  ⟨r.succ_ne_zero, fun g => (FineAxes.central (𝔸 := 𝔸) g).imp fun _ => noZero_pad, (FineAxes.regular (𝔸 := 𝔸)).mono fun _ => good_pad⟩

end GradedComplexes

theorem HasRoofs.smul_eq_zero [FineAxes 𝔸] {L : Fin n → 𝔸.Line} {P : PolyFun G} (h : HasRoofs L P) {ζ} (null : (∏ i, .X (L i).deg) * ζ ∈ nullOn 𝔸 ∅) :
    ζ • P = 0 := by
  suffices ∀ ζ, (∏ i, .X (L i).deg) * ζ ∈ nullOn 𝔸 ∅ → ∀ a, (ζ • P) a ≤ 0 from
    PolyFun.ext fun a => (this ζ null a).antisymm (by simpa using this (-ζ) (by simpa) a)
  clear null ζ
  refine fun ζ null a => le_of_forall_gt_imp_ge_of_dense fun δ pos => ?_
  let L' i : (pad 𝔸).Line := { L i with noZero := noZero_pad (L i).noZero }
  choose e z using fun i => exists_forms (pad 𝔸) (-(L i).deg)
  choose m root using fun i => exists_rooted (L' i) (z i)
  obtain ⟨b, c, c0, round⟩ := exists_round (𝔸 := pad 𝔸) rfl n (univ.sup e)
  obtain ⟨g, h⟩ := h b
  obtain ⟨η, η0, desc⟩ := GradedComplexes.exists_descent L' (ζ := ζ) (MvPolynomial.rename_id_apply (_ * ζ) ▸ (toPad 𝔸).rename_mem_nullOn null nofun) (a - g) m
    (∑ d ∈ range (r + 2), P (d • 𝔸.h + g)) pos
  obtain ⟨K, _, _, C, N, ρ, T, h⟩ := h (η · / c) fun l => div_pos (η0 l) c0
  have U := C.enlarge
  have := Abelian.hasFiniteBiproducts (C := C)
  have : Algebra ℚ U.R := .compHom _ (algebraMap ℚ K)
  have good d := add_comm g _ ▸ good_pad (good_transfer h.good U.F d)
  obtain ⟨X, ⟨i⟩, near, sep⟩ := round U.R (N ⋙ GrMod.mapCoefficientsFunctor 𝒜 U.F ⋙ GrMod.twistF 𝒜 _ g) (fun i => η (ρ i)) (fun _ => η0 _)
    (fun _ _ => (U.elen_obj _).trans_ne (by simp))
    (fun v d => by
      have := @h.mono v d
      rw [add_assoc, ← succ_nsmul, add_comm g, add_comm g] at this
      have : Mono (biproduct.lift fun i => (N.obj v).act (d • 𝔸.h + g) ((d + 1) • 𝔸.h + g) (𝔸.x i)) :=
        Preadditive.mono_of_cancel_zero _ fun f z => this f fun i => by simpa using z =≫ biproduct.π _ i
      refine fun u z => (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 (@Functor.map_mono _ _ _ _ U.F _ _ _ _ this))).1
        ((sumEquiv U.F _).map_eq_zero_iff.1 (funext fun i => ?_))
      exact congr($((U.F.map_comp ..).symm.trans (U.F.congr_map (biproduct.lift_π _ i))) u).trans (z i.succ))
    (fun d => good_twist.2 (good d)) fun i u v f k d l => by
      have := h.near i u v f k d l
      rw [add_comm, isoError_eq, sub_le_iff_le_add'] at this
      refine (congrArg₂ (· + ·) (U.elen_obj _) (U.elen_obj _)).trans_le (le_of_le_of_eq ?_ congr(2 * $(U.erank_map _) + _).symm)
      grw [← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), this, ENNReal.ofReal_add_le, ENNReal.ofReal_mul two_pos.le]; simp
  let A : (pad 𝔸).Mod U.R := ⟨_, fin_of_good fun d => ⟨good_pad (good_transfer h.good U.F d), (U.elen_obj _).trans_ne (by simp)⟩⟩
  have chi : hilbert A = P := PolyFun.ext_ray 𝔸.h fun g => (h.hilbert g).mono fun d ⟨k, e⟩ =>
    (chi_of_good (by simpa using good_pad (good_transfer k U.F 0))).trans (by simpa [U.elen_obj] using e)
  replace i := i ≪≫ (((pad 𝔸).twistOf U.R g).app ((N.obj .corner).map U.F)).symm
  refine le_of_eq_of_le ?_ (desc X T ρ (le_of_eq ?_) h.disjoint h.card (fun v i s k => root i _ _ ?_) near)
  · rw [show hilbert (X.obj _) = .shift g P from chi ▸ PolyFun.ext fun a => (congrFun (chi_congr i) a).trans (chi_twist a), ← map_smul,
      PolyFun.shift_apply, sub_add_cancel]
  · have e d j : (X.obj .corner).obj.hl (d • 𝔸.h) j = _ := (Large.cohomologyLength_congr₂ i ..).trans ((cohomologyLength_twist₂ ..).trans (Large.cohomologyLength_of_good₂ (good d) j))
    rw [FinPart.norm_def, Large.esize_eq 0 (by simp +contextual [e])]
    simp only [e, tsum_ite_eq]
    exact (ENNReal.toReal_sum (by simp [U.elen_obj])).trans (sum_congr rfl fun d _ => (chi_of_good (good d)).symm.trans congr($chi _))
  have d : (L' i).deg + (-(L i).deg + e i • 𝔸.h) = e i • 𝔸.h := add_neg_cancel_left ..
  rw [d]
  have mem {x} (h : x ∈ 𝒜 (L i).deg) (z : {z : Form 𝒜 // z.g = -(L i).deg + e i • 𝔸.h}) : x * z.1.x ∈ 𝒜 (e i • 𝔸.h) := by
    simpa [z.2] using SetLike.mul_mem_graded h z.1.mem
  obtain ⟨τ, z, w⟩ := h.ratio v i s k
  have : (GrMod.mapCoefficientsFunctor 𝒜 U.F ⋙ GrMod.twistF 𝒜 _ g).Linear K := ⟨fun f c => GrMod.hom_ext fun _ => U.F.map_smul c (f.app _)⟩
  refine sep _ _ _ v _ (le_sup (mem_univ i)) (mem (L i).x_mem) (mem (L i).y_mem)
    ⟨(GrMod.mapCoefficientsFunctor 𝒜 U.F ⋙ GrMod.twistF 𝒜 _ g).map τ, (map_aeval ..).trans ((Functor.congr_map _ z).trans (Functor.map_zero ..)), fun z a b _ => ?_⟩
  refine (U.F.map_comp ..).symm.trans (U.F.congr_map (show _ ≫ (N.obj v).act _ _ (_ * z.1.x) = (N.obj v).act _ _ (_ * z.1.x) from ?_))
  rw [← z.1.central, ← z.1.central, GrMod.act_mul _ _ _ (L i).x_mem (add_comm ..), GrMod.act_mul _ _ _ (L i).y_mem (add_comm ..), reassoc_of% w]

theorem ToricAlg.chi_eq_zero {E : Type} [AddCommGroup E] {𝒜 : ToricAlg E} {τ : Fin n → E} {χ : Chow E →ₗ[ℝ] ℝ}
    (h : ∃ᶠ X in fine, ∀ m : ∀ i, Toric.seg (τ i) ∈ X.G, HasRoofs (fun i => unitLine 𝒜 X _ (m i)) fun D => χ (Chow.ch D.1)) {ζ}
    (null : (∏ i, Chow.fibre (τ i)) * ζ ∈ 𝒜.null) : χ ζ = 0 := by
  obtain ⟨p, rfl⟩ := Chow.mk_surjective ζ
  replace null : Chow.mk ((∏ i, .X (Toric.seg (τ i))) * p) ∈ 𝒜.null := by simp only [map_mul, map_prod, Chow.mk_X]; exact null
  obtain ⟨X, h, m, e, z, _⟩ := (h.and_eventually ((eventually_all.2 fun i => eventually_mem (Toric.isToric_seg (τ i))).and
    ((eventually_cls_res p).and ((mk_mem_nullAt.1 null).and (eventually_fineAxes 𝒜))))).exists
  simpa [X.smul_hilbert, e] using congr($(HasRoofs.smul_eq_zero (P := X.hilbert χ) (h m) (ζ := X.res p) (by simpa [m] using z)) 0)

end Grand
